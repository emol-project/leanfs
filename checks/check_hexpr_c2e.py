#!/usr/bin/env python3
"""Compare Hexpr.Row.edmR (LeanFS) with hexpr_rank2e_pair of the C library hexpr.

  python3 check_hexpr_c2e.py LEAN_DUMP C_DUMP

LEAN_DUMP: output of checks/HexprExport2e.lean: for the 222 rows of hexpr's chain table the terms of Row.redR
  (tag R: the row on its own orbitals; tag S: its chains spread over 2 to 4 orbitals, with spectators).
C_DUMP: output of checks/hexpr_c_dump2e.c: every value of hexpr_rank2e_pair for 1 to 4 orbitals.

Relation checked, with S', S the spins of bra and ket:
  R_C(ijkl) = eps(bra) eps(ket) edmR,   edmR = (-1)^(S+K-S') sqrt(2S'+1) redR,
eps = (-1)^(k(k-1)/2), k = number of open shells: the phase between the CSFs of the C library and Eq. (5), found from
determinants in check_hexpr_csfdet.py.

 1. tag R, all rows, every pair of CSFs: both directions (a value on one side only counts as 0 on the other).
 2. tag S, the same with spectators. (That the spread chains give the operator is not a theorem of LeanFS.)
 3. the quadruples whose pattern is the adjoint of a table pattern; the C library evaluates them through
      R_pqrs(bra, ket) = (-1)^(k1+k2+K) (-1)^(S'-S) R_qpsr(ket, bra);
    expected value: this rule applied to the Lean values of 1 and 2.
 4. every value of the C library is reached by 1, 2 or 3.
 Controls that must fail: 1 without eps; 1 without (-1)^(S+K-S'); 1 with the sign of the first term of rows with
 several chains changed.
Standard library only. Last line: FAILURES n; exit status 1 if n > 0.
"""
import math
import sys

TOL = 1e-12


def spin2(steps):
    return sum(1 if c == "1" else -1 if c == "2" else 0 for c in steps)


def eps(steps):
    k = sum(1 for c in steps if c in "12")
    return -1.0 if (k * (k - 1) // 2) % 2 else 1.0


def edm(key, terms, csf=True, sign=True, flip=False):
    norb, k1, k2, K, i, j, k, l, bra, ket = key
    s = 0.0
    for a, (sg, num, den, qn, qd, rn, rd) in enumerate(terms):
        t = sg * math.sqrt(num / den) * (qn / qd) * math.sqrt(rn / rd)
        s += -t if flip and a == 0 else t
    y, x = spin2(bra), spin2(ket)
    v = math.sqrt(y + 1.0) * s
    if sign and ((x + 2 * K - y) // 2) % 2: v = -v
    if csf: v *= eps(bra) * eps(ket)
    return v


def main():
    if len(sys.argv) != 3:
        print(__doc__)
        return 2
    lean = {"R": {}, "S": {}}
    nrows = 0
    for line in open(sys.argv[1]):
        w = line.split()
        if w and w[0] == "rows": nrows = int(w[1])
        if not w or w[0] not in lean: continue
        key = tuple(int(x) for x in w[1:9]) + (w[9], w[10])
        n = int(w[11])
        nums = [int(x) for x in w[12:]]
        if len(nums) != 7 * n or key in lean["R"] or key in lean["S"]:
            print("bad or repeated line:", line.strip())
            print("FAILURES 1")
            return 1
        lean[w[0]][key] = [nums[7 * a:7 * a + 7] for a in range(n)]
    c = {}
    for line in open(sys.argv[2]):
        w = line.split()
        c[tuple(int(x) for x in w[:8]) + (w[8], w[9])] = float(w[10])
    fails = 0

    def op(key): return key[:8]
    def cells(ls):
        i, j, k, l = ls
        return tuple(3 * ((i == o) + (k == o)) + ((j == o) + (l == o)) for o in sorted({i, j, k, l}))
    own = {op(k) for k in lean["R"]}
    allops = own | {op(k) for k in lean["S"]}
    pats = {cells(o[4:]) for o in allops}
    print(f"rows {nrows}; operators with a nonzero value: {len(own)} on their own orbitals, "
          f"{len(allops) - len(own)} with spectators; {len(pats)} patterns; C values {len(c)}")
    fails += nrows != 222 or not c

    reached = set()
    def compare(name, table, ops):
        keys = set(table) | {k for k in c if op(k) in ops}
        worst = bad = nz = 0
        for k in keys:
            a, b = table.get(k, 0.0), c.get(k, 0.0)
            nz += abs(b) > TOL
            d = abs(a - b)
            worst = max(worst, d)
            if d > TOL:
                bad += 1
                if bad <= 5: print("  differs", k, "Lean", a, "C", b)
        reached.update(keys)
        ok = bad == 0 and nz > 0
        print(f"{name}: {len(keys)} compared, {nz} nonzero in C, largest difference {worst:.1e}, bad {bad}:"
              f" {'ok' if ok else 'FAIL'}")
        return not ok

    vR = {k: edm(k, t) for k, t in lean["R"].items()}
    vS = {k: edm(k, t) for k, t in lean["S"].items()}
    fails += compare("1. rows on their own orbitals", vR, own)
    fails += compare("2. rows with spectators", vS, allops - own)
    adj = {}
    for k, v in list(vR.items()) + list(vS.items()):
        n, k1, k2, K, i, j, kk, l, bra, ket = k
        if cells((j, i, l, kk)) in pats: continue
        y, x = spin2(ket), spin2(bra)
        ph = (-1) ** (k1 + k2 + K + (y - x) // 2)
        adj[(n, k1, k2, K, j, i, l, kk, ket, bra)] = ph * v
    fails += compare("3. adjoint patterns through the adjoint rule", adj, {op(k) for k in adj})
    left = set(c) - reached
    print(f"4. C values reached by none: {len(left)}: {'ok' if not left else 'FAIL'}")
    for k in sorted(left)[:5]: print("  ", k, c[k])
    fails += bool(left)

    for name, kw in (("without eps", dict(csf=False)), ("without (-1)^(S+K-S')", dict(sign=False)),
                     ("the first chain with the other sign", dict(flip=True))):
        bad = sum(abs(edm(k, t, **kw) - c.get(k, 0.0)) > TOL for k, t in lean["R"].items()
                  if len(t) > 1 or not kw.get("flip"))
        print(f"control on 1, {name}: {bad} values differ: {'ok' if bad else 'FAIL (control passed)'}")
        fails += bad == 0
    print(f"FAILURES {fails}")
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())
