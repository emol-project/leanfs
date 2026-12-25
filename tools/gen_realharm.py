#!/usr/bin/env python3
"""The real spherical harmonics r of docs/SHELL_ENGINE.md, section 24, item 1, as Cartesian polynomials, l <= 6
(hexpr R40, item 1). Writes tables/lf/real_harmonics.json (kind "real_harmonics"). Standard library only, exact.

On the unit sphere r_(l, m, c/s) = N Q_lm(z, r^2) A_m(x, y) (c) or B_m(x, y) (s), r^2 = x^2 + y^2 + z^2:
  * Q_lm: d^m P_l(z) / dz^m made homogeneous of degree l - m with r^2; A_m = Re (x + i y)^m, B_m = Im (x + i y)^m;
  * Q, A, B are integer polynomials with greatest common divisor 1 and a positive leading coefficient (the highest power
    of z in Q, the highest power of x in A_m and in B_m); the positive numbers taken out go into N;
  * N = sqrt((2l + 1)/(4 pi) (l - m)!/(l + m)!) (times sqrt 2 for m > 0) times those numbers; stored as N^2 pi, a fraction.
These are the components r_0 = |l 0>, r_mc = (|l -m> + (-1)^m |l m>)/sqrt 2, r_ms = i (|l -m> - (-1)^m |l m>)/sqrt 2 of
section 24, item 1 with Condon-Shortley phases; for l <= 3 the table of that item. Off the unit sphere divide by |x|^l.
Fields: "lmax", "functions": [{"l", "m", "kind" ("0", "c", "s"), "index" (the position in the order 0, 1c, 1s, 2c, 2s,
...), "N2_pi" ("p/q"), "Q" [[power of z, power of r^2, coefficient]], "AB" [[power of x, power of y, coefficient]],
"poly" [[i, j, k, coefficient]] (the product expanded: x^i y^j z^k, also with greatest common divisor 1)}].
Usage: python tools/gen_realharm.py
"""
import json
import math
import os
import sys
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
PATH = os.path.join(ROOT, "tables", "lf", "real_harmonics.json")
LMAX = 6
CONTRACT = "shell-contract/1"


def _prim(c):
    den = math.lcm(*[v.denominator for v in c.values()])
    g = math.gcd(*[int(v * den) for v in c.values()])
    return Fr(g, den), {k: int(v * den) // g for k, v in c.items()}


def harm(l, m, kind):
    """(N^2 pi, Q {(power of z, power of r2): int}, AB {(power of x, power of y): int}); kind "c" or "s" ("c" for m = 0)"""
    Q = {(l - 2 * k - m, k): Fr((-1) ** k * math.comb(l, k) * math.comb(2 * l - 2 * k, l) * math.factorial(l - 2 * k),
                                 2 ** l * math.factorial(l - 2 * k - m)) for k in range((l - m) // 2 + 1)}
    AB = {(m - j, j): Fr((-1) ** (j // 2) * math.comb(m, j)) for j in range(m + 1) if j % 2 == (kind == "s")}
    cq, Q = _prim(Q)
    ca, AB = _prim(AB)
    n2 = Fr(2 * l + 1, 4) * Fr(math.factorial(l - m), math.factorial(l + m)) * (2 if m else 1) * (cq * ca) ** 2
    return n2, Q, AB


def expand(Q, AB):
    """{(i, j, k): int} of Q(z, x^2 + y^2 + z^2) AB(x, y)"""
    P = {}
    for (a, b), c in Q.items():
        for i in range(b + 1):
            for j in range(b - i + 1):
                t = c * math.factorial(b) // (math.factorial(i) * math.factorial(j) * math.factorial(b - i - j))
                for (u, v), d in AB.items():
                    key = (u + 2 * i, v + 2 * j, a + 2 * (b - i - j))
                    P[key] = P.get(key, 0) + t * d
    return {k: c for k, c in P.items() if c}


def comps(l):
    return [(0, "0")] + [(m, k) for m in range(1, l + 1) for k in "cs"]


def value(f, x, y, z):
    """r at the point (x, y, z) on the unit sphere, from a row of the table"""
    n2 = Fr(f["N2_pi"])
    return math.sqrt(n2 / math.pi) * sum(c * x ** i * y ** j * z ** k for i, j, k, c in f["poly"])


def build():
    funcs = []
    for l in range(LMAX + 1):
        for idx, (m, kind) in enumerate(comps(l)):
            n2, Q, AB = harm(l, m, "c" if kind == "0" else kind)
            P = expand(Q, AB)
            assert math.gcd(*P.values()) == 1
            funcs.append({"l": l, "m": m, "kind": kind, "index": idx, "N2_pi": f"{n2.numerator}/{n2.denominator}",
                          "Q": [[a, b, c] for (a, b), c in sorted(Q.items(), reverse=True)],
                          "AB": [[a, b, c] for (a, b), c in sorted(AB.items(), reverse=True)],
                          "poly": [[i, j, k, c] for (i, j, k), c in sorted(P.items(), reverse=True)]})
    doc = __doc__.split("Usage:")[0].strip()
    return {"format": "leanfs-table/1", "kind": "real_harmonics", "name": "real spherical harmonics r, l <= 6",
            "description": "the components of the real basis r of docs/SHELL_ENGINE.md section 24, item 1, as Cartesian "
                           "polynomials with positive constants", "convention": doc, "generator": "tools/gen_realharm.py",
            "lean": [], "contract": CONTRACT, "lmax": LMAX, "functions": funcs}


def main():
    t = build()
    with open(PATH, "w", encoding="utf-8", newline="\n") as fh:
        json.dump(t, fh, indent=1, ensure_ascii=False)
        fh.write("\n")
    print(f"{len(t['functions'])} functions, l <= {LMAX} -> {os.path.relpath(PATH, ROOT)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
