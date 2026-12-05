# Three electrons in I' of I*: /\^3 I' = 2 G' + 2 I' (LeanFS stage 251, `IStarWedge3`), standard library only.
#  * characters: on /\^3 of spin 5/2 restricted to I* (Klein's generators S = diag(e^3, e^2), T), the channels G'
#    (spin 3/2) and I' (spin 5/2) occur twice each, dimension 20 = 2*4 + 2*6, nothing else;
#  * the four maps of the Lean file, from transvectants (binary forms, trv(r+1) f v = trv r f_y v_x - trv r f_x v_y):
#      p3(u, w) = (w, u)_3 - (u, w)_3                       /\^2 I' -> spin 2 (degree 4)
#      t(a, b, c) = (p3(b, c), a)_s - (p3(a, c), b)_s + (p3(a, b), c)_s   /\^3 I' -> V(9 - 2s)
#      aI0 = t with s = 2 (degree 5), aG0 = t with s = 3 (degree 3), a9 = t with s = 0 (degree 9),
#      aI1 = (f12, a9)_8 (degree 5), aG1 = (f12, a9)_9 (degree 3), f12 = x^11 y + 11 x^6 y^6 - x y^11 (Klein);
#    they commute with I* (numerically, on all 120 elements), and together /\^3 I' -> V3 + V3 + V5 + V5 is a bijection
#    (an exact rational 20 x 20 determinant), so they are a complete set of couplings;
#  * the values at (1, 1) used in Lean (`ind2`): two triples of monomials with a nonzero 2 x 2 determinant per channel;
#  * controls: two maps onto V5 from SU(2) routes only ((r, s) = (3, 2) and (1, 4)) are proportional (rank 1);
#    x^12 + y^12 in place of f12 breaks the commutation with I*.
# Usage: python3 check_istar_wedge3.py
import cmath
import itertools
import math
from fractions import Fraction as Fr

FAIL = []


def report(label, ok, detail=""):
    print(("ok   " if ok else "FAIL ") + label + (": " + detail if detail else ""))
    if not ok:
        FAIL.append(label)


# ---------------------------------------------------------------- binary forms: dict (i, j) -> coefficient, x^i y^j
def padd(p, q, c=1):
    r = dict(p)
    for k, v in q.items():
        r[k] = r.get(k, 0) + c * v
    return {k: v for k, v in r.items() if v != 0}


def pmul(p, q):
    r = {}
    for (a, b), u in p.items():
        for (c, d), v in q.items():
            r[(a + c, b + d)] = r.get((a + c, b + d), 0) + u * v
    return {k: v for k, v in r.items() if v != 0}


def dx(p):
    return {(i - 1, j): i * v for (i, j), v in p.items() if i > 0}


def dy(p):
    return {(i, j - 1): j * v for (i, j), v in p.items() if j > 0}


def trv(r, f, v):
    if r == 0:
        return pmul(f, v)
    return padd(trv(r - 1, dy(f), dx(v)), trv(r - 1, dx(f), dy(v)), -1)


def mono(n, k):
    return {(n - k, k): Fr(1)}


def p3(u, w):
    return padd(trv(3, w, u), trv(3, u, w), -1)


def tmap(s, a, b, c):
    return padd(padd(trv(s, p3(b, c), a), trv(s, p3(a, c), b), -1), trv(s, p3(a, b), c))


F12 = {(11, 1): Fr(1), (6, 6): Fr(11), (1, 11): Fr(-1)}
F12BAD = {(12, 0): Fr(1), (0, 12): Fr(1)}


def aI0(a, b, c): return tmap(2, a, b, c)
def aG0(a, b, c): return tmap(3, a, b, c)
def a9(a, b, c): return tmap(0, a, b, c)
def aI1(a, b, c, f=F12): return trv(8, f, a9(a, b, c))
def aG1(a, b, c, f=F12): return trv(9, f, a9(a, b, c))


def coords(p, n):
    for (i, j) in p:
        assert i + j == n, (i, j, n)
    return [p.get((n - k, k), 0) for k in range(n + 1)]


def ev11(p):
    return sum(p.values())


TRIPLES = list(itertools.combinations(range(6), 3))
M5 = [mono(5, k) for k in range(6)]

# ---------------------------------------------------------------- the group (numerically)
eps = cmath.exp(2j * math.pi / 5)
aT = -(eps + 2 * eps ** 2 - 2 * eps ** 3 - eps ** 4) / 5
bT = (2 * eps - eps ** 2 + eps ** 3 - 2 * eps ** 4) / 5
S = ((eps ** 3, 0j), (0j, (eps ** 3).conjugate()))
T = ((aT, -bT.conjugate()), (bT, aT.conjugate()))


def mul2(A, B):
    return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(2)) for j in range(2)) for i in range(2))


def key(U):
    return tuple(round(v.real, 6) + 0.0 for r in U for v in r) + tuple(round(v.imag, 6) + 0.0 for r in U for v in r)


def closure(gens):
    one = ((1 + 0j, 0j), (0j, 1 + 0j))
    els = {key(one): one}
    fr = [one]
    while fr:
        new = []
        for g in fr:
            for h in gens:
                x = mul2(g, h)
                if key(x) not in els:
                    els[key(x)] = x
                    new.append(x)
        fr = new
    return list(els.values())


G = closure([S, T])
report("|I*| = 120 from Klein's S, T", len(G) == 120, str(len(G)))


def subst(g, p):
    """p(a x + b y, c x + d y) for g = ((a, b), (c, d)), complex coefficients."""
    (a, b), (c, d) = g
    X = {(1, 0): a, (0, 1): b}
    Y = {(1, 0): c, (0, 1): d}
    r = {}
    for (i, j), v in p.items():
        t = {(0, 0): v}
        for _ in range(i):
            t = pmul(t, X)
        for _ in range(j):
            t = pmul(t, Y)
        r = padd(r, t)
    return r


def close(p, q, tol=1e-8):
    keys = set(p) | set(q)
    return all(abs(complex(p.get(k, 0)) - complex(q.get(k, 0))) < tol for k in keys)


inv12 = all(close(subst(g, F12), F12) for g in G)
inv12bad = all(close(subst(g, F12BAD), F12BAD) for g in G)
report("f12 is invariant under I* (this substitution); control x^12 + y^12 is not", inv12 and not inv12bad)

# ---------------------------------------------------------------- characters
def chi(n2, g):
    # trace of spin n2/2: sum of lambda^(n2 - 2k), lambda an eigenvalue of g
    tr = g[0][0] + g[1][1]
    disc = cmath.sqrt(tr * tr - 4)
    lam = (tr + disc) / 2
    if abs(lam) < 1e-12:
        lam = (tr - disc) / 2
    return sum(lam ** (n2 - 2 * k) for k in range(n2 + 1))


def chi_w3(g):
    c1, c2, c3 = chi(5, g), chi(5, mul2(g, g)), chi(5, mul2(mul2(g, g), g))
    return (c1 ** 3 - 3 * c2 * c1 + 2 * c3) / 6


def inner(f, h):
    return sum(f(g) * h(g).conjugate() for g in G) / len(G)


mG = inner(chi_w3, lambda g: chi(3, g))
mI = inner(chi_w3, lambda g: chi(5, g))
norm = inner(chi_w3, chi_w3)
report("/\\^3 I' = 2 G' + 2 I' (characters; <chi, chi> = 8 = 2^2 + 2^2, nothing else)",
       abs(mG - 2) < 1e-9 and abs(mI - 2) < 1e-9 and abs(norm - 8) < 1e-9,
       f"{mG.real:.6f}, {mI.real:.6f}, {norm.real:.6f}")

# ---------------------------------------------------------------- the maps commute with I*
def wedge_act(g, t):
    """g on e_a ^ e_b ^ e_c, e_k = x^(5-k) y^k: the coordinates in the basis of sorted triples."""
    imgs = [coords(subst(g, M5[k]), 5) for k in t]
    out = []
    for s in TRIPLES:
        out.append(sum(imgs[0][s[p[0]]] * imgs[1][s[p[1]]] * imgs[2][s[p[2]]] * sgn
                       for p, sgn in PERMS))
    return out


PERMS = [((0, 1, 2), 1), ((1, 2, 0), 1), ((2, 0, 1), 1), ((0, 2, 1), -1), ((2, 1, 0), -1), ((1, 0, 2), -1)]
MAPS = {"aI0": (aI0, 5), "aI1": (aI1, 5), "aG0": (aG0, 3), "aG1": (aG1, 3)}
VAL = {nm: [coords(f(*[M5[k] for k in t]), n) for t in TRIPLES] for nm, (f, n) in MAPS.items()}

def same(u, v, big=1.0):
    """equal up to 1e-9 of the scale `big` (the largest value of the map: the entries reach 1e15)"""
    sc = max([abs(complex(x)) for x in u] + [abs(complex(y)) for y in v] + [big])
    return all(abs(complex(x) - complex(y)) < 1e-9 * sc for x, y in zip(u, v))


BIG = {nm: float(max(abs(x) for r in VAL[nm] for x in r)) for nm in VAL}
ok = True
for g in G[::7]:
    for nm, (f, n) in MAPS.items():
        for t in TRIPLES[::3]:
            lhs = coords(subst(g, f(*[M5[k] for k in t])), n)
            w = wedge_act(g, t)
            rhs = [sum(w[i] * VAL[nm][i][k] for i in range(20)) for k in range(n + 1)]
            ok &= same(lhs, rhs, BIG[nm])
report("the four maps commute with I* (18 elements, 7 triples each)", ok)
bad = [coords(aI1(*[M5[k] for k in t], f=F12BAD), 5) for t in TRIPLES]
g = G[5]
okc = True
for t in TRIPLES[:4]:
    lhs = coords(subst(g, aI1(*[M5[k] for k in t], f=F12BAD)), 5)
    w = wedge_act(g, t)
    rhs = [sum(w[i] * bad[i][k] for i in range(20)) for k in range(6)]
    okc &= same(lhs, rhs, float(max(abs(x) for r in bad for x in r)))
report("control: with x^12 + y^12 the second map onto I' does not commute", not okc)


# ---------------------------------------------------------------- bijection: exact determinant
def det(M):
    M = [row[:] for row in M]
    n = len(M)
    d = Fr(1)
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c] != 0), None)
        if p is None:
            return Fr(0)
        if p != c:
            M[c], M[p] = M[p], M[c]
            d = -d
        d *= M[c][c]
        for r in range(c + 1, n):
            f = M[r][c] / M[c][c]
            M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return d


A = [VAL["aG0"][i] + VAL["aG1"][i] + VAL["aI0"][i] + VAL["aI1"][i] for i in range(20)]
D = det(A)
report("/\\^3 I' -> V3 + V3 + V5 + V5 is a bijection (exact 20 x 20 determinant)", D != 0, f"det = {D}")


def rank(rows):
    rows = [list(r) for r in rows]
    rk = 0
    for c in range(len(rows[0])):
        p = next((r for r in range(rk, len(rows)) if rows[r][c] != 0), None)
        if p is None:
            continue
        rows[rk], rows[p] = rows[p], rows[rk]
        for r in range(len(rows)):
            if r != rk and rows[r][c] != 0:
                f = rows[r][c] / rows[rk][c]
                rows[r] = [x - f * y for x, y in zip(rows[r], rows[rk])]
        rk += 1
    return rk


def tmap1(s, a, b, c):          # the SU(2) route through degree 8: p1(u, w) = (w, u)_1 - (u, w)_1
    def p1(u, w):
        return padd(trv(1, w, u), trv(1, u, w), -1)
    return padd(padd(trv(s, p1(b, c), a), trv(s, p1(a, c), b), -1), trv(s, p1(a, b), c))


su2 = [coords(tmap1(4, *[M5[k] for k in t]), 5) for t in TRIPLES]
rk = rank([VAL["aI0"][i] + su2[i] for i in range(20)])
rk1 = rank([[VAL["aI0"][i][k] for i in range(20)] for k in range(6)] + [[su2[i][k] for i in range(20)] for k in range(6)])
report("control: the two SU(2) routes onto V5 give proportional maps (rank 6 together, not 12)", rk1 == 6,
       f"rank {rk1}")

# ---------------------------------------------------------------- values at (1, 1) for Lean
vals = {nm: {t: ev11(f(*[M5[k] for k in t])) for t in TRIPLES} for nm, (f, n) in MAPS.items()}


def pick(n0, n1):
    for t1, t2 in itertools.combinations(TRIPLES, 2):
        d = vals[n0][t1] * vals[n1][t2] - vals[n0][t2] * vals[n1][t1]
        if d != 0:
            return t1, t2, d
    return None


for n0, n1 in (("aI0", "aI1"), ("aG0", "aG1")):
    t1, t2, d = pick(n0, n1)
    print(f"  {n0}, {n1}: triples {t1}, {t2}; values {vals[n0][t1]}, {vals[n1][t2]}, {vals[n0][t2]}, "
          f"{vals[n1][t1]}; determinant {d}")
    report(f"{n0}, {n1} are real-linearly independent (2 x 2 determinant at (1, 1))", d != 0)
print("FAIL" if FAIL else "all checks passed")
assert not FAIL
