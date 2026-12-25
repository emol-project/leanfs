#!/usr/bin/env python3
"""Operators inside the atomic shells from the tables of fractional parentage, in exact arithmetic (standard library).

A number is a signed square: a Fraction s standing for sign(s) sqrt|s|. `add` adds numbers whose ratios are rational (all
the sums below are of this kind: the radicand belongs to the two outer states) and fails otherwise.

  Shell(path)                  a table of kind "cfp" with the labels [v, 2S, 2L, ...] (l^n) or [v, 2J] (j^n)
  .U(n, k, x, y)               l^n: <x||U^k||y>, U^k = sum_i u^k(i), <l||u^k||l> = 1 (Racah); j^n: the same with j
  .V(n, k, x, y)               l^n: <x||V^(k1)||y>, V^(k1) = sum_i s(i) u^k(i), <s||s||s> = sqrt(3/2)
  .pair(n, x, y, (k, J))       <x||(a+ (x) a+)^(kappa k)||y>, x in l^n, y in l^(n-2) (j^n: (J,)), the product coupled with
                               the left factor first, as `PairOps.prodOps`
  .slater(n, k, x, y)          the coefficient f_k (Condon and Shortley's integral F^k) of the Coulomb energy of l^n
The states are those of the cfp with the new electron first. Tables that use the same cfp with the new electron last
(Nielson and Koster) have the states (-1)^(L+S) times a sign of n, so their U is (-1)^(Lx-Ly) times the one here and
their V^(k1) is (-1)^(Lx-Ly+Sx-Sy) times the one here.
The reduced elements are those of Edmonds: <x m|T^k_q|y m'> = (-1)^(Jx - m) (Jx k Jy; -m q m') <x||T^k||y>.
"""
import json
import math
from fractions import Fraction as Fr


def isqrt(x):
    """sqrt of a Fraction that is a square, else None"""
    a, b = math.isqrt(x.numerator), math.isqrt(x.denominator)
    return Fr(a, b) if a * a == x.numerator and b * b == x.denominator else None


def mul(*xs):
    s = Fr(1)
    for x in xs:
        s *= x
    return s


def ssq(x):
    """the signed square of a rational number"""
    return x * abs(x)


def add(xs):
    xs = [x for x in xs if x]
    if not xs:
        return Fr(0)
    tot = Fr(0)
    for x in xs:
        r = isqrt(abs(x / xs[0]))
        if r is None:
            raise ValueError("different radicands")
        tot += r if x / xs[0] > 0 else -r
    return xs[0] * ssq(tot)


def val(s):
    return math.copysign(math.sqrt(abs(s)), s)


_F = [1]


def fac(n):
    while len(_F) <= n:
        _F.append(_F[-1] * len(_F))
    return _F[n]


def tri(a, b, c):
    return abs(a - b) <= c <= a + b and (a + b + c) % 2 == 0


_six = {}


def sixj(a, b, c, d, e, f):
    """signed square of the 6j symbol {a b c; d e f}, doubled arguments"""
    k = (a, b, c, d, e, f)
    if k in _six:
        return _six[k]
    T = [(a, b, c), (a, e, f), (d, b, f), (d, e, c)]
    if not all(tri(*t) for t in T):
        r = Fr(0)
    else:
        pre = Fr(1)
        for x, y, z in T:
            pre *= Fr(fac((x + y - z) // 2) * fac((x - y + z) // 2) * fac((-x + y + z) // 2), fac((x + y + z) // 2 + 1))
        lo = [sum(t) // 2 for t in T]
        hi = [(a + b + d + e) // 2, (b + c + e + f) // 2, (a + c + d + f) // 2]
        s = 0
        s = sum(Fr((-1) ** t * fac(t + 1), math.prod([fac(t - x) for x in lo] + [fac(x - t) for x in hi]))
                for t in range(max(lo), min(hi) + 1))
        r = pre * ssq(Fr(s))
    _six[k] = r
    return r


def threej0(l1, k, l2):
    """signed square of (l1 k l2; 0 0 0), integers"""
    g = l1 + k + l2
    if g % 2 or not abs(l1 - l2) <= k <= l1 + l2:
        return Fr(0)
    g //= 2
    x = Fr(fac(2 * g - 2 * l1) * fac(2 * g - 2 * k) * fac(2 * g - 2 * l2), fac(2 * g + 1))
    return (-1) ** g * x * Fr(fac(g), fac(g - l1) * fac(g - k) * fac(g - l2)) ** 2


class Shell:
    def __init__(self, path):
        with open(path, encoding="utf-8") as f:
            self.t = json.load(f)
        sh = self.t["shell"]
        self.jj = "l" not in sh
        self.l2 = int(sh["j"].split("/")[0]) if self.jj else 2 * sh["l"]
        self.states = {int(n): [tuple(x) for x in v] for n, v in self.t["states"].items()}
        self.par = {}
        for c in self.t["cfp"]:
            self.par.setdefault((c["n"], tuple(c["child"])), {})[tuple(c["parent"])] = Fr(c["value_ssq"])

    def am(self, x):
        """(2S, 2L), or (0, 2J) in a j shell"""
        return (0, x[1]) if self.jj else (x[1], x[2])

    def R(self, n, x):
        return self.par.get((n, x), {})

    # R(x, z)^2 = n (2S+1)(2L+1) cfp^2, so n cfp cfp' [L L']^(1/2) = R R' / [S]
    def U(self, n, k, x, y):
        (S, Lx), (T, Ly) = self.am(x), self.am(y)
        if S != T or not tri(Lx, Ly, 2 * k):
            return Fr(0)
        P, Q = self.R(n, x), self.R(n, y)
        out = []
        for z in P:
            if z in Q:
                Lz = self.am(z)[1]
                ph = (-1) ** ((self.l2 + Lz + Ly) // 2 + k)                  # Edmonds (7.1.7), the electron first
                out.append(ph * mul(P[z], Q[z], sixj(Lx, 2 * k, Ly, self.l2, Lz, self.l2)) / (S + 1) ** 2)
        return add(out)

    def V(self, n, k, x, y):
        (S, Lx), (T, Ly) = self.am(x), self.am(y)
        if not tri(S, T, 2) or not tri(Lx, Ly, 2 * k):
            return Fr(0)
        P, Q = self.R(n, x), self.R(n, y)
        out = []
        for z in P:
            if z in Q:
                Sz, Lz = self.am(z)
                ph = (-1) ** ((self.l2 + Lz + Ly) // 2 + k + (1 + Sz + T) // 2 + 1)
                out.append(ph * Fr(3, 2) * mul(P[z], Q[z], sixj(Lx, 2 * k, Ly, self.l2, Lz, self.l2),
                                               sixj(S, 2, T, 1, Sz, 1)))
        return add(out)

    def pair(self, n, x, y, kJ):
        """sqrt of the dimensions times the two recoupling coefficients, summed over the states between"""
        ka, k = kJ if len(kJ) == 2 else (0, kJ[0])
        (S, Lx), (T, Ly) = self.am(x), self.am(y)
        out = []
        for z, r in self.R(n, x).items():
            r2 = self.R(n - 1, z).get(y)
            if r2 is None:
                continue
            Sz, Lz = self.am(z)
            # a+ (x) (a+ (x) y)_z -> ((a+ a+)_k (x) y)_x
            c = (-1) ** ((self.l2 + self.l2 + Ly + Lx) // 2) * (2 * k + 1) * (Lz + 1) * sixj(self.l2, self.l2, 2 * k, Ly, Lx, Lz)
            if not self.jj:
                c = mul(c, (-1) ** ((1 + 1 + T + S) // 2) * (2 * ka + 1) * (Sz + 1) * sixj(1, 1, 2 * ka, T, S, Sz))
            # the reduced elements carry sqrt of the dimension of the result: divide by that of z
            out.append(mul(r, r2, c) / ((Sz + 1) * (Lz + 1)))
        return add(out)

    def slater(self, n, k, x, y):
        """rational part is not split off: the number itself (a signed square)"""
        if self.am(x) != self.am(y):
            return Fr(0)
        _, Lx = self.am(x)
        c2 = abs(threej0(self.l2 // 2, k, self.l2 // 2)) * (self.l2 + 1) ** 2           # <l||C^k||l>^2
        s = [mul(self.U(n, k, x, z), self.U(n, k, y, z)) for z in self.states[n] if self.am(z)[0] == self.am(x)[0]]
        out = [q * (c2 / 2 / (Lx + 1)) ** 2 for q in s]
        if x == y:
            out.append(ssq(-c2 * n / 2 / (self.l2 + 1)))
        return add(out)
