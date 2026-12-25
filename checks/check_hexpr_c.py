#!/usr/bin/env python3
"""Compare LeanFS's reduced elements (Hexpr.redQ) with the C library hexpr.

  python3 check_hexpr_c.py [--no-csf-phase] LEAN_DUMP C_DUMP

LEAN_DUMP: output of checks/HexprExport.lean, lines
  norb K p q brasteps ketsteps qnum qden rnum rden
  R_L = (qnum/qden) sqrt(rnum/rden): the reduced element, with the unitary
  couplings, of the orbital-ordered chain ((a+_p a~_q)^K for p > q,
  (a~_q a+_p)^K for p < q, [a+ a~]^K on p for p = q).
C_DUMP: output of checks/hexpr_c_dump.c, lines
  norb K p q brasteps ketsteps value
  K = 1: Edmonds' reduced element of (a+_p a~_q)^1 (hexpr_rank1_pair);
  K = 0: <bra|E_pq|ket>, E_pq = -sqrt2 (a+_p a~_q)^0 (hexpr_rank0_pair).

Relations checked (S', S = spins of bra, ket, from the step vectors):
  (a+_p a~_q)^K = s (chain),  s = -1 for p < q and K = 1, else +1
     (anticommutation, and the exchange of the two spins 1/2 in the
      Clebsch-Gordan coefficient: -(-1)^(1/2+1/2-K));
  Edmonds = (-1)^(K+S'-S) sqrt(2S'+1) * unitary;
  K = 1:  R_C = (-1)^(1+S'-S) sqrt(2S'+1) s R_L;
  K = 0:  E_C = -sqrt2 R_L   (S' = S; the unitary reduced element of a
          scalar is the matrix element).
Phase of the CSFs. Lean's CSFs are those of Eq. (5) of the hexpr paper (the
new orbital on the left: the creation operators in descending orbital order);
the C library's are the same with the operators in ascending orbital order
(libhexpr/c/src/csf/csf2det.c, convention (3)):
  |CSF>_C = eps |CSF>_Lean,  eps = (-1)^(sum_{p<q} n_p n_q) = (-1)^(k(k-1)/2),
  k = number of singly occupied orbitals.
The value expected from hexpr is multiplied by eps(bra) eps(ket); this is -1
exactly when the number of open shells changes (n_q, n_p = 2, 0 or 1, 1 in the
ket). With --no-csf-phase the factor is left out (these entries then fail by
the factor -1).

Every entry of either dump is compared; an entry missing on one side counts
as 0 there. Tolerance 1e-12. Last line: FAILURES n; exit status 1 if n > 0.
"""
import math
import sys
from collections import defaultdict

TOL = 1e-12


def twice_spin(steps):
    return sum(1 if c == "1" else -1 if c == "2" else 0 for c in steps)


def eps(steps):
    """Phase of hexpr's CSF (ascending operators) against Eq. (5) (descending)."""
    k = sum(1 for c in steps if c in "12")
    return -1.0 if (k * (k - 1) // 2) % 2 else 1.0


def expected_from_lean(K, p, q, bra, ket, rl):
    """The value hexpr should return, from Lean's R_L (without the CSF phases)."""
    if K == 0:
        return -math.sqrt(2.0) * rl
    s = -1.0 if p < q else 1.0
    y, x = twice_spin(bra), twice_spin(ket)  # doubled S', S
    phase = -1.0 if ((2 * K + y - x) // 2) % 2 else 1.0
    return phase * math.sqrt(y + 1.0) * s * rl


def kind(p, q):
    return "p>q" if p > q else "p<q" if p < q else "p=q"


def main():
    args = [a for a in sys.argv[1:] if a != "--no-csf-phase"]
    csf_phase = "--no-csf-phase" not in sys.argv[1:]
    if len(args) != 2:
        print(__doc__)
        return 2
    lean, c = {}, {}
    nflip = 0
    with open(args[0]) as f:
        for line in f:
            w = line.split()
            if len(w) != 10:
                continue
            key = (int(w[0]), int(w[1]), int(w[2]), int(w[3]), w[4], w[5])
            rl = int(w[6]) / int(w[7]) * math.sqrt(int(w[8]) / int(w[9]))
            if key in lean:
                print("duplicate Lean entry", key)
                print("FAILURES 1")
                return 1
            v = expected_from_lean(key[1], key[2], key[3], key[4], key[5], rl)
            if csf_phase and eps(key[4]) * eps(key[5]) < 0:
                v = -v
                nflip += 1
            lean[key] = v
    with open(args[1]) as f:
        for line in f:
            w = line.split()
            if len(w) != 7:
                continue
            key = (int(w[0]), int(w[1]), int(w[2]), int(w[3]), w[4], w[5])
            if key in c:
                print("duplicate C entry", key)
                print("FAILURES 1")
                return 1
            c[key] = float(w[6])

    stat = defaultdict(lambda: [0, 0, 0, 0, 0.0])  # both, lean only, c only, failures, max diff
    failures = 0
    shown = 0
    worst = 0.0
    bad = defaultdict(int)
    for key in sorted(set(lean) | set(c)):
        a, b = lean.get(key, 0.0), c.get(key, 0.0)
        st = stat[(key[0], key[1])]
        st[0 if (key in lean and key in c) else 1 if key in lean else 2] += 1
        d = abs(a - b)
        st[4] = max(st[4], d)
        worst = max(worst, d)
        if d > TOL:
            failures += 1
            st[3] += 1
            y, x = twice_spin(key[4]), twice_spin(key[5])
            ratio = "%.6g" % (b / a) if abs(a) > TOL else "lean=0"
            bad[(key[1], kind(key[2], key[3]), "2S'-2S=%d" % (y - x), ratio)] += 1
            if shown < 20:
                shown += 1
                print("FAIL", key, "from Lean", repr(a), "hexpr", repr(b))

    print("norb K  in_both lean_only c_only failures max_diff")
    for (norb, K) in sorted(stat):
        s = stat[(norb, K)]
        print("%4d %d %8d %9d %6d %8d %.3e" % (norb, K, s[0], s[1], s[2], s[3], s[4]))
    if csf_phase:
        print("CSF phase eps(bra) eps(ket) applied; it is -1 for %d Lean entries" % nflip)
    else:
        print("CSF phase eps(bra) eps(ket) NOT applied")
    print("entries: Lean %d, hexpr %d; largest difference %.3e" % (len(lean), len(c), worst))
    if bad:
        print("disagreements by (K, order, spin change, hexpr/expected):")
        for k in sorted(bad):
            print("  ", k, bad[k])
    if not lean or not c:
        print("empty dump")
        failures += 1
    print("FAILURES %d" % failures)
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
