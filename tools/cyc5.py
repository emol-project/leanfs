"""Helpers for Lean proofs in Q(eps), eps a primitive 5th root of unity: polynomials as lists of Fractions (index =
degree). quotient(P) : P = Q * Phi5 (exact); bezout(c) : u c + v Phi5 = 1."""
from fractions import Fraction as F
import sys

PHI5 = [F(1)] * 5


def trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p


def add(p, q):
    n = max(len(p), len(q))
    return trim([(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)])


def mul(p, q):
    if not p or not q:
        return []
    r = [F(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i + j] += a * b
    return trim(r)


def scal(c, p):
    return trim([c * a for a in p])


def divmod_(p, d):
    p = trim(p)
    d = trim(d)
    q = [F(0)] * max(1, len(p) - len(d) + 1)
    while len(p) >= len(d) and p:
        c = p[-1] / d[-1]
        k = len(p) - len(d)
        q[k] = c
        p = add(p, scal(-c, [F(0)] * k + d))
    return trim(q), p


def quotient(P):
    q, r = divmod_(P, PHI5)
    assert not r, f"not divisible: remainder {r}"
    return q


def bezout(c):
    """u, v with u c + v Phi5 = 1 (extended Euclid)."""
    r0, r1 = trim(PHI5), trim(c)
    s0, s1 = [F(0)], [F(1)]          # coefficients of c
    t0, t1 = [F(1)], [F(0)]          # coefficients of Phi5
    while r1:
        q, r = divmod_(r0, r1)
        r0, r1 = r1, r
        s0, s1 = s1, add(s0, scal(-1, mul(q, s1)))
        t0, t1 = t1, add(t0, scal(-1, mul(q, t1)))
    assert len(r0) == 1, f"gcd not constant: {r0}"
    g = r0[0]
    return scal(1 / g, s0), scal(1 / g, t0)


def lean(p, var="ε"):
    terms = []
    for i, a in enumerate(p):
        if a == 0:
            continue
        coef = f"({a.numerator}/{a.denominator} : ℂ)" if a.denominator != 1 else f"({a.numerator} : ℂ)"
        mon = "1" if i == 0 else (var if i == 1 else f"{var} ^ {i}")
        terms.append(f"{coef} * {mon}")
    return " + ".join(terms) if terms else "0"


def parse(s):
    """'1 0 2 -2 -1' -> [1, 0, 2, -2, -1] (coefficients of eps^0, eps^1, ...); fractions allowed (a/b)."""
    return trim([F(x) for x in s.split()])


if __name__ == "__main__":
    mode, poly = sys.argv[1], parse(" ".join(sys.argv[2:]))
    if mode == "q":
        print(lean(quotient(poly)))
    elif mode == "b":
        u, v = bezout(poly)
        print("u =", lean(u))
        print("v =", lean(v))
