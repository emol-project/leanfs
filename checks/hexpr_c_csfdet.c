/* hexpr_c_csfdet.c -- dump of hexpr's CSFs in Slater determinants, for
 * checks/check_hexpr_csfdet.py.
 *
 * For norb = 2 .. NMAX (argv[1], default 4), every step vector (0..3 =
 * e,u,d,f, lowest orbital first, any electron number and spin) and every
 * M = -S .. S:
 *   "norb steps ms_x2 alpha beta coef"
 * one line for each determinant that hexpr_csf_to_dets returns (zero
 * coefficients included): alpha, beta = bit masks of the spatial orbitals
 * (bit p = orbital p); the determinant is all alpha operators in ascending
 * orbital order, then all beta operators (the block convention of hexpr.h).
 *
 * Build (WSL), with HEXPR = .../hexpr/libhexpr/c:
 *   gcc -O2 -std=c11 -I$HEXPR/include -o hexpr_c_csfdet hexpr_c_csfdet.c \
 *       $HEXPR/libhexpr.a -lm
 */
#include "hexpr.h"

#include <stdio.h>
#include <stdlib.h>

#define NORB_MAX 6
#define DET_MAX 64

int main(int argc, char **argv)
{
    int nmax = argc > 1 ? atoi(argv[1]) : 4;
    if (nmax < 2 || nmax > NORB_MAX) { fprintf(stderr, "norb 2..%d\n", NORB_MAX); return 2; }
    if (hexpr_init() != HEXPR_OK) { fprintf(stderr, "init: %s\n", hexpr_last_error()); return 1; }
    for (int norb = 2; norb <= nmax; norb++) {
        int total = 1;
        for (int j = 0; j < norb; j++) total *= 4;
        for (int code = 0; code < total; code++) {
            unsigned char s[NORB_MAX]; char buf[NORB_MAX + 1];
            int x = code, b = 0, ok = 1;
            for (int j = 0; j < norb; j++) {
                s[j] = (unsigned char)(x & 3); x >>= 2;
                b += (s[j] == 1) ? 1 : (s[j] == 2 ? -1 : 0);
                if (b < 0) { ok = 0; break; }
                buf[j] = (char)('0' + s[j]);
            }
            if (!ok) continue;
            buf[norb] = 0;
            hexpr_drt_t *drt = hexpr_drt_from_csfset(norb, s, 1);
            if (!drt) { fprintf(stderr, "drt %s: %s\n", buf, hexpr_last_error()); return 1; }
            for (int ms = -b; ms <= b; ms += 2) {
                uint64_t al[DET_MAX], be[DET_MAX]; double co[DET_MAX];
                int nd = 0, cnt = 0;
                if (hexpr_csf_ndets(drt, 0, ms, &nd) != HEXPR_OK || nd > DET_MAX) {
                    fprintf(stderr, "ndets %s %d: %s\n", buf, ms, hexpr_last_error()); return 1;
                }
                if (hexpr_csf_to_dets(drt, 0, ms, &cnt, al, be, co) != HEXPR_OK || cnt != nd) {
                    fprintf(stderr, "to_dets %s %d: %s\n", buf, ms, hexpr_last_error()); return 1;
                }
                for (int k = 0; k < cnt; k++)
                    printf("%d %s %d %llu %llu %.17g\n", norb, buf, ms,
                           (unsigned long long)al[k], (unsigned long long)be[k], co[k]);
            }
            hexpr_drt_destroy(drt);
        }
    }
    hexpr_shutdown();
    return 0;
}
