/* hexpr_c_dump.c -- dump of hexpr's one-electron elements for the comparison
 * with LeanFS (checks/HexprExport.lean, checks/check_hexpr_c.py).
 *
 * For norb = 2 .. NMAX (argv[1], default 4) and every pair of step vectors
 * (0..3 = e,u,d,f, lowest orbital first, any electron number and spin):
 *   "norb 1 p q brasteps ketsteps R"   R = Edmonds reduced element of
 *                                      (a+_p a~_q)^1   (hexpr_rank1_pair)
 *   "norb 0 p q brasteps ketsteps E"   E = <bra|E_pq|ket> (hexpr_rank0_pair)
 * p, q from 0. Only the terms that hexpr returns (|value| > 1e-12).
 *
 * Build (WSL), with HEXPR = .../hexpr/libhexpr/c:
 *   gcc -O2 -std=c11 -I$HEXPR/include -o hexpr_c_dump hexpr_c_dump.c \
 *       $HEXPR/libhexpr.a -lm
 */
#include "hexpr.h"

#include <stdio.h>
#include <stdlib.h>

#define NORB_MAX 6
#define CSF_MAX 4096

typedef struct { unsigned char s[NORB_MAX]; } csf_t;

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

int main(int argc, char **argv)
{
    static csf_t cs[CSF_MAX];
    int nmax = argc > 1 ? atoi(argv[1]) : 4;
    if (nmax < 2 || nmax > NORB_MAX) { fprintf(stderr, "norb 2..%d\n", NORB_MAX); return 2; }
    for (int norb = 2; norb <= nmax; norb++) {
        int n = enumerate(norb, cs);
        int cap1 = hexpr_rank1_max_terms(norb), cap0 = hexpr_rank0_max_terms(norb);
        int cap = cap1 > cap0 ? cap1 : cap0;
        int32_t *p = malloc(sizeof(int32_t) * (size_t)cap);
        int32_t *q = malloc(sizeof(int32_t) * (size_t)cap);
        double *v = malloc(sizeof(double) * (size_t)cap);
        if (!p || !q || !v) return 2;
        for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) {
            char sb[NORB_MAX + 1], sk[NORB_MAX + 1];
            int cnt = 0;
            steps(norb, cs[i].s, sb); steps(norb, cs[j].s, sk);
            hexpr_status_t st = hexpr_rank1_pair(norb, cs[i].s, cs[j].s, &cnt, p, q, v);
            if (st != HEXPR_OK) { fprintf(stderr, "rank1 %s %s: %s\n", sb, sk, hexpr_last_error()); return 1; }
            for (int k = 0; k < cnt; k++)
                printf("%d 1 %d %d %s %s %.17g\n", norb, (int)p[k], (int)q[k], sb, sk, v[k]);
            cnt = 0;
            st = hexpr_rank0_pair(norb, cs[i].s, cs[j].s, &cnt, p, q, v);
            if (st != HEXPR_OK) { fprintf(stderr, "rank0 %s %s: %s\n", sb, sk, hexpr_last_error()); return 1; }
            for (int k = 0; k < cnt; k++)
                printf("%d 0 %d %d %s %s %.17g\n", norb, (int)p[k], (int)q[k], sb, sk, v[k]);
        }
        free(p); free(q); free(v);
    }
    return 0;
}
