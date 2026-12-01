"""Probe of the icosahedral double group I* (binary icosahedral group, 120 elements in SU(2)) for LeanFS.

Not a check of Lean files: it was run before the I* files were written, to plan them.
  1. I* from the unit icosians (quaternions), order 120, its classes;
  2. the nine irreducible characters from the spins restricted to I*: which spins stay irreducible, how
     spins 3, 7/2, 4 split; Frobenius-Schur indicators (with time reversal T: D = R for all, as for O*?);
  3. the products of the shells (orbital H = spin 2; spinor shells G' = spin 3/2, I' = spin 5/2) and
     their multiplicities, the exterior powers;
  4. a pair of generators with simple entries, the eigenvalues of C5 on the spins (to separate channels).
Standard library only.
"""
import cmath
import itertools
import math

PHI = (1 + math.sqrt(5)) / 2
TOL = 1e-9


def qmul(p, q):
    a1, b1, c1, d1 = p
    a2, b2, c2, d2 = q
    return (a1 * a2 - b1 * b2 - c1 * c2 - d1 * d2, a1 * b2 + b1 * a2 + c1 * d2 - d1 * c2,
            a1 * c2 - b1 * d2 + c1 * a2 + d1 * b2, a1 * d2 + b1 * c2 - c1 * b2 + d1 * a2)


def key(q):
    return tuple(round(x, 7) + 0.0 for x in q)


def closure(gens):
    one = (1.0, 0.0, 0.0, 0.0)
    elems = {key(one): one}
    frontier = [one]
    while frontier:
        new = []
        for a in frontier:
            for g in gens:
                b = qmul(a, g)
                if key(b) not in elems:
                    elems[key(b)] = b
                    new.append(b)
        frontier = new
    return list(elems.values())


def su2(q):
    a, b, c, d = q
    return [[complex(a, b), complex(c, d)], [complex(-c, d), complex(a, -b)]]


# generators: a 5-fold element and a 3-fold one (unit icosians)
s5 = (PHI / 2, 1 / (2 * PHI), 0.5, 0.0)            # (phi + phi^-1 i + j) / 2
s3 = (0.5, 0.5, 0.5, 0.5)                           # (1 + i + j + k) / 2
G = closure([s5, s3])
order = len(G)


def angle(q):
    """q = cos(t/2) + ...: the rotation angle t; the eigenvalues of su2(q) are exp(+-i t/2)."""
    return 2 * math.acos(max(-1.0, min(1.0, q[0])))


def chi_spin(n, q):
    """Character of spin n/2 at q: sum_k exp(i (n - 2k) t/2)."""
    t = angle(q)
    return sum(cmath.exp(1j * (n - 2 * k) * t / 2) for k in range(n + 1)).real


classes = {}
for q in G:
    classes.setdefault(round(q[0], 6), []).append(q)
print(f"order of I* = {order};  classes (by Re q = cos(t/2)): {len(classes)}, sizes "
      f"{sorted(len(v) for v in classes.values())}")

chars = {n: [chi_spin(n, q) for q in G] for n in range(13)}


def ip(f, g):
    return sum(a * b for a, b in zip(f, g)) / order


def comb(*terms):
    return [sum(c * chars[n][i] for c, n in terms) for i in range(order)]


irr = {
    'A': chars[0], 'T1': chars[2], 'H': chars[4], "E1'": chars[1], "G'": chars[3], "I'": chars[5],
    'G': comb((1, 8), (-1, 4)),                    # spin 4 = G + H
    'T2': comb((1, 6), (-1, 8), (1, 4)),           # spin 3 = T2 + G
    "E2'": comb((1, 7), (-1, 5)),                  # spin 7/2 = E2' + I'
}
dims = {k: round(v[0]) for k, v in irr.items()}
gram_bad = sum(1 for a in irr for b in irr if abs(ip(irr[a], irr[b]) - (1 if a == b else 0)) > 1e-8)
print(f"nine characters: dims {dims}, sum dim^2 = {sum(d * d for d in dims.values())};  orthonormality bad {gram_bad}")
irreducible_spins = [n for n in range(13) if abs(ip(chars[n], chars[n]) - 1) < 1e-8]
print(f"spins n/2 irreducible on I*: n = {irreducible_spins}")


def decompose(ch):
    out = {k: round(ip(ch, v)) for k, v in irr.items()}
    return " + ".join(f"{c} {k}" if c > 1 else k for k, c in out.items() if c)


for n in range(13):
    print(f"  spin {n}/2 = {decompose(chars[n])}")

# Frobenius-Schur indicators: sum chi(g^2) / |G|  (+1 real, -1 quaternionic, 0 complex)
ind = {k: round(sum(v[G.index(next(q for q in G if key(q) == key(qmul(g, g))))]
                    for g in G for v in [irr[k]]) / order) for k in irr}
print(f"Frobenius-Schur indicators: {ind}  (all +-1: every channel is self-dual; with T (T^2 = +1 on integer, -1 on"
      f" half-integer spins) the division algebra is R exactly when the indicator agrees with T^2)")


def prod(a, b):
    return [x * y for x, y in zip(irr[a], irr[b])]


for a, b in (("H", "H"), ("G'", "G'"), ("I'", "I'"), ("G'", "I'"), ("H", "G'"), ("H", "I'"), ("G", "G"),
             ("T1", "H"), ("I'", "H")):
    print(f"  {a} x {b} = {decompose(prod(a, b))}")


def wedge(ch_list_fn, k, name):
    """Characters of wedge^k from power sums (Newton), via the eigenvalues of the spin restricted."""
    out = []
    for q in G:
        t = angle(q)
        n = {"H": 4, "G'": 3, "I'": 5, "T1": 2}[name]
        ev = [cmath.exp(1j * (n - 2 * j) * t / 2) for j in range(n + 1)]
        e = sum(math.prod(c) for c in itertools.combinations(ev, k))
        out.append(e.real)
    return out


for name, d in (("G'", 4), ("I'", 6), ("H", 5)):
    for k in range(2, d // 2 + 1):
        print(f"  wedge^{k} {name} = {decompose(wedge(None, k, name))}")

# eigenvalues of the 5-fold element on the spins: separate the channels of equal dimension
t5 = angle(s5)
print(f"angle of s5 = {math.degrees(t5):.1f} deg;  traces of s5: " +
      ", ".join(f"{k} {irr[k][G.index(s5)]:+.4f}" for k in irr))
s5c = su2(s5)
print(f"s5 in SU(2) = [[{s5c[0][0]:.4f}, {s5c[0][1]:.4f}], [{s5c[1][0]:.4f}, {s5c[1][1]:.4f}]] "
      f"(entries phi/2 + i/(2 phi), 1/2)")

# ---------------------------------------------------------------- 5. Klein's generators (C5 diagonal, entries in Q(eps))
EPS = cmath.exp(2j * math.pi / 5)
S = [[EPS ** 3, 0], [0, EPS ** 2]]
r5 = EPS - EPS ** 2 - EPS ** 3 + EPS ** 4                      # = sqrt 5 (Gauss sum)
T = [[-(EPS - EPS ** 4) / r5, (EPS ** 2 - EPS ** 3) / r5], [(EPS ** 2 - EPS ** 3) / r5, (EPS - EPS ** 4) / r5]]


def m2(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(2)) for j in range(2)] for i in range(2)]


def mclosure(gens):
    kf = lambda M: tuple(complex(round(x.real, 6), round(x.imag, 6)) for row in M for x in row)
    el = {kf([[1, 0], [0, 1]]): [[1, 0], [0, 1]]}
    fr = list(el.values())
    while fr:
        nw = []
        for A in fr:
            for g in gens:
                B = m2(A, g)
                if kf(B) not in el:
                    el[kf(B)] = B
                    nw.append(B)
        fr = nw
    return list(el.values())


GK = mclosure([S, T])
detT = T[0][0] * T[1][1] - T[0][1] * T[1][0]
print(f"Klein: sqrt5 = eps - eps^2 - eps^3 + eps^4: {abs(r5 - math.sqrt(5)) < TOL};  det T = {detT:.6f};  "
      f"order of <S, T> = {len(GK)};  T^2 = -1: {abs(m2(T, T)[0][0] + 1) < TOL}")


def act(M, n):
    """Spin n/2 on V n (basis x^(n-k) y^k): x -> M00 x + M10 y, y -> M01 x + M11 y (Lean `sub`)."""
    cols = []
    for k in range(n + 1):
        poly = {0: 1}
        for _ in range(n - k):
            poly = {a + i: poly.get(a, 0) * 0 + 0 for a in poly for i in (0, 1)} if False else poly
        # expand (M00 x + M10 y)^(n-k) (M01 x + M11 y)^k as a vector over y-degree
        v = [0j] * (n + 1)
        for a in range(n - k + 1):
            for b in range(k + 1):
                c = (math.comb(n - k, a) * M[1][0] ** a * M[0][0] ** (n - k - a)
                     * math.comb(k, b) * M[1][1] ** b * M[0][1] ** (k - b))
                v[a + b] += c
        cols.append(v)
    return [[cols[j][i] for j in range(n + 1)] for i in range(n + 1)]


def chiK(name, M):
    t = 2 * math.acos(max(-1.0, min(1.0, ((M[0][0] + M[1][1]) / 2).real)))
    q = (math.cos(t / 2), math.sin(t / 2), 0, 0)
    return irr[name][[key(x) for x in G].index(key(min(G, key=lambda p: abs(p[0] - q[0]))))]


def projector(name, n):
    """(dim / |G|) sum chi(g) rho_n(g): the projection of V n onto the isotypic part of `name`."""
    d = dims[name]
    P = [[0j] * (n + 1) for _ in range(n + 1)]
    for M in GK:
        c = chiK(name, M)
        A = act(M, n)
        for i in range(n + 1):
            for j in range(n + 1):
                P[i][j] += d * c * A[i][j] / len(GK)
    return P


def colspace(P):
    out = []
    for j in range(len(P)):
        v = [P[i][j] for i in range(len(P))]
        for u in out:
            c = sum(a.conjugate() * b for a, b in zip(u, v))
            v = [b - c * a for a, b in zip(u, v)]
        nv = math.sqrt(sum(abs(a) ** 2 for a in v))
        if nv > 1e-8:
            out.append([a / nv for a in v])
    return out


def weight(k, n):
    """S acts on x^(n-k) y^k by eps^(3 (n - k) + 2 k)."""
    return (3 * (n - k) + 2 * k) % 5


for name, n in (("T2", 6), ("G", 6), ("E2'", 7), ("G", 8), ("A", 12)):
    P = projector(name, n)
    basis = colspace(P)
    # reduce each vector to its support: the S-weight spaces it uses
    sup = [sorted({k for k, a in enumerate(v) if abs(a) > 1e-8}) for v in basis]
    print(f"  {name} in V {n}: dim {len(basis)};  monomials y^k used: {sorted(set(sum(sup, [])))};  "
          f"S-weights of the monomials {[weight(k, n) for k in range(n + 1)]}")

# the S-weight decomposition: a basis of the subspace with one vector per weight (ratios of coefficients)
for name, n in (("T2", 6), ("G", 6), ("E2'", 7)):
    P = projector(name, n)
    for w in range(5):
        ks = [k for k in range(n + 1) if weight(k, n) == w]
        # the part of the projector on the weight space w
        vs = [[P[i][j] for i in ks] for j in ks]
        vs = [v for v in vs if max(abs(a) for a in v) > 1e-8]
        if vs:
            v = vs[0]
            lead = next(a for a in v if abs(a) > 1e-8)
            ratios = [a / lead for a in v]
            print(f"    {name} in V {n}, weight eps^{w}: y^k for k = {ks}, coefficients "
                  f"{[f'{r.real:+.6f}{r.imag:+.6f}i' for r in ratios]}")
klein = {(11, 1): 1, (6, 6): 11, (1, 11): -1}
print("Klein's invariant x y (x^10 + 11 x^5 y^5 - y^10) of degree 12 is the A in V 12 (S-weight 0 monomials: "
      "x^11 y, x^6 y^6, x y^11)")
