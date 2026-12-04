# The abelian double groups of point groups (LeanFS stage 218), standard library only.
# A point group G is generated as SU(2) matrices with a parity (as in check_point_groups.py); its double group G*.
# The 13 crystallographic point groups whose double groups are abelian (C1, Ci, Cs, C2, C2h, C3, S6, C4, S4, C4h, C6,
# C3h, C6h), and the families C_n, S_2n, C_nh for n <= 8, are checked:
#  * |G*| = 2|G| and G* is abelian;
#  * without the inversion, (U, pi) -> U is injective and its image is cyclic of order N (it has an element of order
#    N = |image|): G* = Z_N (`AbelPG.csysZ N`); with the inversion G* = Z_N x C_i (`AbelPG.csysZi N`);
#  * the channels of Z_N are chi_k(g^j) = w^(kj), w = e^(2 pi i / N), k in Z/N: they are N one-dimensional
#    representations with orthonormal characters, and chi_k (x) chi_l = chi_(k+l); the 6-Gamma and the 9-Gamma of the
#    couplings z (x) w -> z w are 1 (the coupling maps compose to the identity of C);
#  * the branching of SU(2): with the generator diag(e^(-i pi/n'), e^(i pi/n')) (the rotation by 2 pi/n'), the state
#    |j m> has the channel k = -2m mod N (j half-integer: k odd, spinor channels);
#  * time reversal maps chi_k to chi_(-k): self-conjugate only for 2k = 0 mod N (D = R); the other channels pair into
#    corepresentations with D = C (left out, as for T* and D_n*, n odd).
# Usage: python3 check_abelian_pg.py
import cmath
import itertools
import math

FAIL = []


def report(label, ok, detail=""):
    print(("ok   " if ok else "FAIL ") + label + (": " + detail if detail else ""))
    if not ok:
        FAIL.append(label)


def su2(axis, angle):
    x, y, z = axis
    nrm = math.sqrt(x * x + y * y + z * z)
    x, y, z = x / nrm, y / nrm, z / nrm
    c, s = math.cos(angle / 2), math.sin(angle / 2)
    return ((complex(c, -s * z), complex(-s * y, -s * x)), (complex(s * y, -s * x), complex(c, s * z)))


def mul(A, B):
    return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(2)) for j in range(2)) for i in range(2))


def key(g):
    U, p = g
    return (tuple(round(v.real, 7) + 0.0 for r in U for v in r) + tuple(round(v.imag, 7) + 0.0 for r in U for v in r), p)


def gmul(g, h):
    return (mul(g[0], h[0]), g[1] ^ h[1])


ONE = (((1 + 0j, 0j), (0j, 1 + 0j)), 0)
MINUS = (((-1 + 0j, 0j), (0j, -1 + 0j)), 0)


def closure(gens):
    els = {key(ONE): ONE}
    frontier = [ONE]
    while frontier:
        new = []
        for g in frontier:
            for h in gens:
                x = gmul(g, h)
                if key(x) not in els:
                    els[key(x)] = x
                    new.append(x)
        frontier = new
    return list(els.values())


def order(g):
    x, n = g, 1
    while key(x) != key(ONE):
        x, n = gmul(x, g), n + 1
    return n


Z = (0, 0, 1)


def rot(k):                 # rotation by 2 pi / k about z, parity 0
    return (su2(Z, 2 * math.pi / k), 0)


def inv_(g):
    return (g[0], 1 - g[1])


SIGMA_H = inv_(rot(2))      # the mirror z -> -z: the inversion times C_2


def S(k):                   # S_k = sigma_h C_k
    return gmul(SIGMA_H, rot(k))


GROUPS = [("C1", [ONE], 1), ("Ci", [inv_(ONE)], 2), ("Cs", [SIGMA_H], 2)]
for n in range(2, 9):
    GROUPS.append((f"C{n}", [rot(n)], n))
    GROUPS.append((f"C{n}h", [rot(n), SIGMA_H], 2 * n))
    GROUPS.append((f"S{2 * n}", [S(2 * n)], 2 * n))
CRYST = {"C1", "Ci", "Cs", "C2", "C2h", "C3", "S6", "C4", "S4", "C4h", "C6", "C3h", "C6h"}

rows, bad = [], 0
for name, gens, og in GROUPS:
    gens = gens + [MINUS]       # the double group contains -1 (the rotation by 2 pi)
    G = closure(gens)
    abelian = all(key(gmul(a, b)) == key(gmul(b, a)) for a in G for b in G)
    has_I = any(g[1] == 1 and abs(g[0][0][0] - 1) < 1e-9 and abs(g[0][1][1] - 1) < 1e-9 for g in G)
    image = closure([(g[0], 0) for g in gens])
    N = len(image)
    cyclic = any(order(g) == N for g in image)
    ok_size = (2 * N == len(G)) if has_I else (N == len(G))
    ok = len(G) == 2 * og and abelian and cyclic and ok_size
    bad += not ok
    rows.append((name, len(G), N, has_I))
print(f"{'group':6} {'|G*|':>5}  core")
for name, o, N, hI in rows:
    print(f"{name:6} {o:5}  Z_{N}{' x C_i' if hI else ''}{'  (crystallographic)' if name in CRYST else ''}")
report("every group: |G*| = 2|G|, abelian, the image of (U, pi) -> U cyclic, G* = Z_N or Z_N x C_i", bad == 0,
       f"{len(GROUPS)} groups")
report("all 13 abelian crystallographic point groups are in the list", CRYST <= {r[0] for r in rows})
core = {r[0]: (r[2], r[3]) for r in rows}
claims = {"C1": (2, False), "Ci": (2, True), "Cs": (4, False), "C2": (4, False), "C2h": (4, True), "C3": (6, False),
          "S6": (6, True), "C4": (8, False), "S4": (8, False), "C4h": (8, True), "C6": (12, False),
          "C3h": (12, False), "C6h": (12, True)}
report("the cores: C1 Z2, Ci Z2 x Ci, Cs Z4, C2 Z4, C2h Z4 x Ci, C3 Z6, S6 Z6 x Ci, C4 Z8, S4 Z8, C4h Z8 x Ci, "
       "C6 Z12, C3h Z12, C6h Z12 x Ci", all(core[g] == c for g, c in claims.items()))
fam = all(core[f"C{n}"] == (2 * n, False) and core[f"S{2 * n}"] == ((4 * n, False) if n % 2 == 0 else (2 * n, True))
          and core[f"C{n}h"] == ((2 * n, True) if n % 2 == 0 else (4 * n, False)) for n in range(2, 9))
report("families: C_n = Z_2n; S_2n = Z_4n (n even), Z_2n x C_i (n odd); C_nh = Z_2n x C_i (n even), Z_4n (n odd)", fam)


# ---------------------------------------------------------------- the channels of Z_N
def chi(N, k, j):
    return cmath.exp(2j * math.pi * k * j / N)


okc = True
for N in range(1, 13):
    for k, l in itertools.product(range(N), repeat=2):
        ip = sum(chi(N, k, j) * chi(N, l, j).conjugate() for j in range(N)) / N
        okc &= abs(ip - (1 if k == l else 0)) < 1e-9
        okc &= all(abs(chi(N, k, j) * chi(N, l, j) - chi(N, (k + l) % N, j)) < 1e-9 for j in range(N))
        okc &= all(abs(chi(N, k, j + i) - chi(N, k, j) * chi(N, k, i)) < 1e-9 for j in range(N) for i in range(N))
report("Z_N, N <= 12: N channels, homomorphisms, orthonormal characters (pairwise inequivalent), chi_k chi_l = chi_k+l",
       okc)
# the 6-Gamma: (e (x) x) (x) y -> e (x) (x (x) y) with the couplings z (x) w -> z w; on C this is the identity
okr = all(abs((a * b) * c - a * (b * c)) < 1e-12 and abs(a * b - b * a) < 1e-12
          for a, b, c in itertools.product([1, 1j, -0.5 + 2j, 3 - 1j], repeat=3))
report("the couplings z (x) w -> z w: associativity and the swap are the identity (6-Gamma = 1, swap = 1, 9-Gamma = 1)",
       okr)
# control: a coupling with a phase that depends on the labels gives a 6-Gamma different from 1
ph = lambda k, l: cmath.exp(1j * 0.3 * k * l)
N = 5
kap = [ph(e, x) * ph((e + x) % N, y) / (ph(x, y) * ph(e, (x + y) % N)) for e, x, y in itertools.product(range(N), repeat=3)]
report("control: phases phi(k, l) = e^(0.3 i k l) on the couplings give 6-Gamma != 1 (a gauge, not 1 in general)",
       any(abs(c - 1) > 1e-6 for c in kap) and all(abs(abs(c) - 1) < 1e-9 for c in kap))


# ---------------------------------------------------------------- branching from SU(2)
def jz_phase(n2, m2, n):    # the generator rot(n) on |j m>, j = n2/2, m = m2/2: e^(-i m 2 pi / n)
    return cmath.exp(-1j * (m2 / 2) * 2 * math.pi / n)


okb, spin = True, True
for n in range(1, 9):
    N = 2 * n
    for n2 in range(0, 9):
        for m2 in range(-n2, n2 + 1, 2):
            k = (-m2) % N
            okb &= abs(jz_phase(n2, m2, n) - chi(N, k, 1)) < 1e-9
            spin &= (k % 2 == 1) == (n2 % 2 == 1)
    U = rot(n)[0]
    okb &= abs(U[0][0] - cmath.exp(-1j * math.pi / n)) < 1e-9 and abs(U[1][1] - cmath.exp(1j * math.pi / n)) < 1e-9
report("C_n = Z_2n: |j m> has the channel k = -2m mod 2n (the generator diag(e^(-i pi/n), e^(i pi/n)))", okb)
report("half-integer j: odd k (spinor channels, the element -1 = g^n acts by -1)", spin)

# ---------------------------------------------------------------- time reversal
real = {N: [k for k in range(N) if (2 * k) % N == 0] for N in (2, 4, 6, 8, 12)}
report("time reversal chi_k -> chi_-k: self-conjugate (D = R) only for k = 0 and k = N/2",
       all(r == [0, N // 2] for N, r in real.items()))
print("FAIL" if FAIL else "all checks passed")
assert not FAIL
