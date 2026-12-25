/* hexpr_c_dump2e.c -- dump of hexpr's two-electron spin tensors for the
 * comparison with LeanFS (checks/HexprExport2e.lean, check_hexpr_c2e.py).
 *
 * For norb = 1 .. 4, every pair of step vectors (0..3 = e,u,d,f, lowest
 * orbital first, any electron number and spin) and the six types (k1 k2)K:
 *   "norb k1 k2 K p q r s brasteps ketsteps R"
 * R = hexpr_rank2e_pair's reduced element (Edmonds) of O^{(k1 k2)K}(pqrs).
 * p, q, r, s from 0. Only the terms that hexpr returns (|R| > 1e-12).
 *
 * Build (WSL), with HEXPR = .../hexpr/libhexpr/c:
 *   gcc -O2 -std=c11 -I$HEXPR/include -o hexpr_c_dump2e hexpr_c_dump2e.c \
 *       $HEXPR/libhexpr.a -lm
 */
#include "hexpr.h"

#include <stdio.h>
#include <stdlib.h>

#define NMAX 4
#define CSF_MAX 256

typedef struct { unsigned char s[NMAX]; } csf_t;

/* all step vectors of norb orbitals: partial spin >= 0 at every orbital */
static int enumerate(int norb, csf_t *out)
{
    int n = 0, total = 1;
    for (int j = 0; j < norb; j++) total *= 4;
    for (int code = 0; code < total; code++) {
        csf_t c; int x = code, b = 0, ok = 1;
        for (int j = 0; j < norb; j++) {
            c.s[j] = (unsigned char)(x & 3); x >>= 2;
            b += (c.s[j] == 1) ? 1 : (c.s[j] == 2 ? -1 : 0);
            if (b < 0) { ok = 0; break; }
        }
        if (ok) out[n++] = c;
    }
    return n;
}

static void steps(int norb, const unsigned char *s, char *buf)
{
    for (int j = 0; j < norb; j++) buf[j] = (char)('0' + s[j]);
    buf[norb] = 0;
}

int main(void)
{
    static const int T[6][3] = { {0,0,0}, {1,0,1}, {0,1,1}, {1,1,0}, {1,1,1}, {1,1,2} };
    static csf_t cs[CSF_MAX];
    for (int norb = 1; norb <= NMAX; norb++) {
        int n = enumerate(norb, cs), cap = hexpr_rank2e_max_terms(norb);
        int32_t *p = malloc(sizeof(int32_t) * 4 * (size_t)cap);
        double *v = malloc(sizeof(double) * (size_t)cap);
        if (!p || !v) return 2;
        int32_t *q = p + cap, *r = q + cap, *s = r + cap;
        for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) for (int t = 0; t < 6; t++) {
            char sb[NMAX + 1], sk[NMAX + 1];
            int cnt = 0;
            steps(norb, cs[i].s, sb); steps(norb, cs[j].s, sk);
            hexpr_status_t st = hexpr_rank2e_pair(norb, cs[i].s, cs[j].s, T[t][0], T[t][1], T[t][2],
                                                  &cnt, p, q, r, s, v);
            if (st != HEXPR_OK) { fprintf(stderr, "rank2e %s %s: %s\n", sb, sk, hexpr_last_error()); return 1; }
            for (int k = 0; k < cnt; k++)
                printf("%d %d %d %d %d %d %d %d %s %s %.17g\n", norb, T[t][0], T[t][1], T[t][2],
                       (int)p[k], (int)q[k], (int)r[k], (int)s[k], sb, sk, v[k]);
        }
        free(p); free(v);
    }
    return 0;
}
