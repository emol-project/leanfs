#!/usr/bin/env python3
"""Coefficients of fractional parentage of the j shells, j^n, n = 1 .. 2j+1, j = 3/2, 5/2, 7/2, in exact arithmetic:
tables/lf/cfp_j3_2.json, cfp_j5_2.json, cfp_j7_2.json (format `leanfs-table/1`, kind "cfp"). Standard library only.

States [v, 2J]: seniority and J fix a state up to j = 7/2 (at j = 9/2 they do not any more).
  * The orbitals are e_0 = |j j>, e_(k+1) = J- e_k: |e_k|^2 = B_k, B_(k+1) = (k+1)(2j-k) B_k, J- and J+ have integer
    matrices. A determinant is the increasing product of a+_(e_k) on the vacuum, the order is k = 0 .. 2j.
  * A primitive state of seniority v is a vector of v electrons with M = J killed by J+ and the pair annihilation
    operator; n = v + 2p : P+^p applied to it, P+ = sum over k < 2j - k of (-1)^k e+_k e+_(2j-k).
  * Sign of a state: the first determinant (lexicographic) of the primitive vector has a positive coefficient.
The reduced element is, as in tables/cfp_d.json (LeanFS `IsCfpN`, the new electron coupled first),
    R(x, x0) = sqrt(2J+1) <x, M = J|(a+ (x) x0)_J>,   sum over the parents of R^2 = n (2J+1),
so the normalized cfp with the new electron first is R / sqrt(n (2J+1)).
The states of all M (J- applied to M = J) with their norms are used by tools/gen_lean_cfpj.py.
Usage: python tools/gen_cfp_j.py
"""
import itertools
import math
import os
import sys
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import lftab as L  # noqa: E402
from gen_cfp_f import ann, axpy, cg2, cre, nullspace  # noqa: E402


class JShell:
    def __init__(self, e):
        """e = 2j"""
        self.e, self.m = e, e + 1
        self.B = [1]
        for k in range(e):
            self.B.append(self.B[-1] * (k + 1) * (e - k))

    def order(self, d):
        return tuple(i for i in range(self.m) if d >> i & 1)

    def gram(self, d):
        return math.prod(self.B[i] for i in self.order(d))

    def dot(self, u, v):
        return sum((c * v[d] * self.gram(d) for d, c in u.items() if d in v), Fr(0))

    def jm(self, v):
        out = {}
        for k in range(self.e):
            axpy(out, cre(k + 1, ann(k, v)))
        return out

    def jp(self, v):
        out = {}
        for k in range(self.e):
            axpy(out, cre(k, ann(k + 1, v)), (k + 1) * (self.e - k))
        return out

    # B_k B_(2j-k) = (2j)!^2 does not depend on k, so the pair operators have the coefficients (-1)^k here too
    def pair(self, v, up):
        out = {}
        for k in range((self.e + 1) // 2):
            q = self.e - k
            if up:
                axpy(out, cre(k, cre(q, v)), (-1) ** k)
            else:
                axpy(out, ann(q, ann(k, v)), (-1) ** k)
        return out

    def primitive(self, v):
        """{2J: vector}"""
        out = {}
        for J in range(v * self.e, -1, -1):
            D = sorted((sum(1 << k for k in s) for s in itertools.combinations(range(self.m), v)
                        if sum(self.e - 2 * k for k in s) == J), key=self.order)
            rows = {}
            for i, d in enumerate(D):
                for tag, f in (("J", self.jp), ("P", lambda x: self.pair(x, False))):
                    for d2, c in f({d: Fr(1)}).items():
                        rows.setdefault((tag, d2), {})[i] = Fr(c)
            ns = nullspace(list(rows.values()), len(D)) if D else []
            assert len(ns) <= 1, "v and J do not fix the state"
            if ns:
                w = {D[i]: c for i, c in ns[0].items()}
                den = math.lcm(*(c.denominator for c in w.values()))
                num = math.gcd(*(int(c * den) for c in w.values()))
                if w[min(w, key=self.order)] < 0:
                    num = -num
                out[J] = {d: c * den / num for d, c in w.items()}
        return out

    def states(self):
        """{n: {(v, 2J): vector with M = J}}"""
        st = {n: {} for n in range(self.m + 1)}
        for v in range(self.m // 2 + 1):
            for J, w in self.primitive(v).items():
                n = v
                while n <= self.m - v:
                    st[n][(v, J)] = w
                    w = self.pair(w, True)
                    n += 2
        return st

    def reduced(self, J, x, J0, x0):
        """signed square of R"""
        m = J - J0
        if abs(m) > self.e or not abs(J0 - self.e) <= J:
            return Fr(0)
        k = (self.e - m) // 2
        amp = self.dot(x, cre(k, x0))
        a, s = cg2(self.e, m, J0, J0, J, J)
        if amp == 0:
            return Fr(0)
        r2 = amp * amp / (self.dot(x, x) * self.dot(x0, x0) * self.B[k]) / a * (J + 1)
        return r2 if (amp > 0) == (s > 0) else -r2


def make(e):
    sh = JShell(e)
    st = sh.states()
    t = {"format": L.FORMAT, "kind": "cfp", "name": f"j = {e}/2 shell",
         "description": "Reduced elements <j^n x || a+ || j^(n-1) x0>; labels [v, 2J]",
         "convention": __doc__.split("Usage:")[0].strip(), "generator": "tools/gen_cfp_j.py",
         "lean": ["IsCfpN", "jn_normalized", "Seniority", f"TabShJ{e}2"], "shell": {"group": "SU(2)", "j": f"{e}/2"},
         "labels": ["v", "2J"], "states": {}, "cfp": []}
    for n in range(sh.m + 1):
        ks = sorted(st[n])
        t["states"][str(n)] = [list(k) for k in ks]
        assert sum(k[1] + 1 for k in ks) == math.comb(sh.m, n)
        for x in ks if n else []:
            tot = Fr(0)
            for x0 in sorted(st[n - 1]):
                r = sh.reduced(x[1], st[n][x], x0[1], st[n - 1][x0])
                if r:
                    tot += abs(r)
                    t["cfp"].append({"n": n, "child": list(x), "parent": list(x0),
                                     "value": math.copysign(math.sqrt(abs(r)), r), "value_ssq": str(r)})
            assert tot == n * (x[1] + 1), (n, x, tot)
    return t


def main():
    for e in (3, 5, 7):
        t = make(e)
        p = os.path.join(ROOT, "tables", "lf", f"cfp_j{e}_2.json")
        L.dump(t, p)
        print(f"j = {e}/2: {sum(len(s) for s in t['states'].values())} terms, {len(t['cfp'])} elements, "
              f"{os.path.getsize(p) // 1024} kB")


if __name__ == "__main__":
    main()
