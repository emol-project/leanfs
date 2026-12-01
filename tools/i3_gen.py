"""I3 generator: ab12_j lemmas (from products of ab6 lemmas) and the T2-invariance certificate of f12.
Polynomials in eps: dict {k: Fraction}; reduction mod 1+e+e^2+e^3+e^4.
Usage: python tools/i3_gen.py (writes i3_out.txt in the current directory, read by i3_build.py)."""
from fractions import Fraction as F
from math import comb
import cmath

# ab6_k : aT^(6-k) bT^k = c0 + c2 e^2 + c3 e^3 (from IStarSub.lean)
ab6 = {0: (F(-3, 25), 0, F(4, 25), F(4, 25)), 1: (F(1, 25), 0, F(-3, 25), F(-3, 25)),
       2: (F(-2, 25), 0, F(1, 25), F(1, 25)), 3: (F(-1, 25), 0, F(-2, 25), F(-2, 25)),
       4: (F(-3, 25), 0, F(-1, 25), F(-1, 25)), 5: (F(-4, 25), 0, F(-3, 25), F(-3, 25)),
       6: (F(-7, 25), 0, F(-4, 25), F(-4, 25))}
ab6 = {k: {i: c for i, c in enumerate(v) if c} for k, v in ab6.items()}


def mul(p, q):
    r = {}
    for i, a in p.items():
        for j, b in q.items():
            r[i + j] = r.get(i + j, 0) + a * b
    return {k: v for k, v in r.items() if v}


def divmod_phi(p):
    """p = q * (1+e+..+e^4) + r with deg r <= 3."""
    p = dict(p)
    q = {}
    for d in range(max(p, default=0), 3, -1):
        c = p.get(d, 0)
        if c:
            q[d - 4] = c
            for t in range(5):
                p[d - 4 + t] = p.get(d - 4 + t, 0) - c
    return {k: v for k, v in q.items() if v}, {k: v for k, v in p.items() if v}


def fr(c):
    return f"{c.numerator}" if c.denominator == 1 else f"{c.numerator} / {c.denominator}"


def epoly(p, var="ε"):
    out = []
    for k in sorted(p):
        c = p[k]
        mon = "" if k == 0 else (f"{var}" if k == 1 else f"{var} ^ {k}")
        a = abs(c)
        s = fr(a) if not mon else (mon if a == 1 else f"{fr(a)} * {mon}")
        out.append(("-" if c < 0 else "+", s))
    if not out:
        return "0"
    r = ("-" if out[0][0] == "-" else "") + out[0][1]
    for sg, s in out[1:]:
        r += f" {sg} {s}"
    return r


def ab(i, j):
    if i == 0:
        return f"bT ^ {j}"
    if j == 0:
        return f"aT ^ {i}"
    a = "aT" if i == 1 else f"aT ^ {i}"
    b = "bT" if j == 1 else f"bT ^ {j}"
    return f"{a} * {b}"


lines = []
ab12 = {}
for j in range(13):
    k = max(0, j - 6)
    l = j - k
    prod = mul(ab6[k], ab6[l])
    q, r = divmod_phi(prod)
    ab12[j] = r
    lines.append(f"lemma ab12_{j} : {ab(12 - j, j)} = {epoly(r)} := by")
    rws = f"ab6_{k}" if k == l else f"ab6_{k}, ab6_{l}"
    lines.append(f"  rw [show {ab(12 - j, j)} = ({ab(6 - k, k)}) * ({ab(6 - l, l)}) by ring, {rws}]")
    lines.append(f"  linear_combination ({epoly(q)}) * eps_sum")

# numeric check of ab12
eps = cmath.exp(2j * cmath.pi / 5)
aT = -(eps + 2 * eps ** 2 - 2 * eps ** 3 - eps ** 4) / 5
bT = (2 * eps - eps ** 2 + eps ** 3 - 2 * eps ** 4) / 5
for j in range(13):
    v = sum(float(c) * eps ** k for k, c in ab12[j].items())
    assert abs(v - aT ** (12 - j) * bT ** j) < 1e-9, j

# f12 = x^11 y + 11 x^6 y^6 - x y^11 ; T2 : x -> aT x + bT y, y -> bT x - aT y
f12 = {(11, 1): 1, (6, 6): 11, (1, 11): -1}
# sub f12 = sum over monomials of (a x + b y)^p (b x - a y)^q ; collect coefficient of x^m y^(12-m) as poly in (i, j) a^i b^j
P = {}  # j -> {m: int}  (coefficient of a^(12-j) b^j x^m y^(12-m))
for (p, qq), c in f12.items():
    for s in range(p + 1):  # (a x)^(p-s) (b y)^s
        for t in range(qq + 1):  # (b x)^(qq-t) (-a y)^t
            ia = (p - s) + t
            ib = s + (qq - t)
            m = (p - s) + (qq - t)
            coef = c * comb(p, s) * comb(qq, t) * (-1) ** t
            d = P.setdefault(ib, {})
            d[m] = d.get(m, 0) + coef
# check: sum_j P_j * ab12_j == f12  (as polys in x with Q(eps) coeffs)
tot = {}
for j, d in P.items():
    for m, c in d.items():
        for k, e in ab12[j].items():
            tot[(m, k)] = tot.get((m, k), 0) + c * e
tot = {k: v for k, v in tot.items() if v}
want = {(11, 0): 1, (6, 0): 11, (1, 0): -1}
assert tot == want, (tot, want)


def xpoly(d):
    out = []
    for m in sorted(d, reverse=True):
        c = d[m]
        if not c:
            continue
        n = 12 - m
        parts = []
        if m:
            parts.append("x 0" if m == 1 else f"x 0 ^ {m}")
        if n:
            parts.append("x 1" if n == 1 else f"x 1 ^ {n}")
        mon = " * ".join(parts)
        a = abs(c)
        s = mon if a == 1 else f"{a} * {mon}"
        out.append(("-" if c < 0 else "+", s))
    r = ("-" if out[0][0] == "-" else "") + out[0][1]
    for sg, s in out[1:]:
        r += f" {sg} {s}"
    return r


terms = [f"({xpoly(P[j])}) * ab12_{j}" for j in sorted(P) if any(P[j].values())]
lines.append("LC: " + " + ".join(terms))
open("i3_out.txt", "w", encoding="utf-8").write("\n".join(lines) + "\n")
print("ok", len(" + ".join(terms)))
