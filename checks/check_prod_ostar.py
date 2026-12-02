"""Numerical check of stage 163 (F6): spatial group x spin SU(2) -> double group (ProdOStar, ProdLin).

Rebuilds, with the definitions of the Lean files, the group O* (generators C4, C3), the integer channels A1, A2, E,
T1, T2 of O (the spatial channels), spin 1/2, and checks:
  1. the branching `card_labS`: A1 x 1/2 = E1, A2 x 1/2 = E2, E x 1/2 = U, T1 x 1/2 = E1 + U, T2 x 1/2 = E2 + U,
     by characters of the 48 elements;
  2. the coupling `aEU` : E x 1/2 -> U, u (x) w -> (u, w)_1 (Lean `trvB 1 4 1 3` on E inside spin 2): it commutes
     with all 48 elements and with T, and its 4 x 4 determinant is not zero (so `DEh` is a complete set);
  3. the two ways (`two_ways_O`) for T1 x 1/2: the spin-adapted couplings (the transvectants to spins 1/2, 3/2, as
     in `coupO 2 1` up to a number) and an independent convention of O* (group average of a random map, made
     T-covariant) differ by one real nonzero number per channel: a 1 x 1 real gauge matrix with nonzero
     determinant, as `D = R` and multiplicity one demand;
  4. the spin-orbit operator l.s on T1 x 1/2 commutes with O* (the diagonal) but not with O x SU(2) (so it is
     outside `two_ways_rmat_O`), and in the couplings of O* it is -1 on E1 and +1/2 on U;
  5. the linear molecule (`chans_half`): Sigma+- x 1/2 = E1 and Lambda x 1/2 = E_{2 Lambda + 1} + E_{2 Lambda - 1},
     for Lambda = 1..5, by characters of the axial group (rotations, flips).
Controls: a wrong table entry, a map that misses the T-symmetrization, and the spin-orbit operator against the
spin rotations must fail.
Standard library only. Polynomials are dicts {(a, b): c} for x^a y^b; V n has the basis x^(n-k) y^k, k = 0..n.
"""
import cmath
import math
import random

TOL = 1e-8
random.seed(7)
fails = 0

def report(name, ok, detail=""):
    global fails
    print(f"{'ok  ' if ok else 'FAIL'} {name} {detail}")
    if not ok:
        fails += 1

# ---------------------------------------------------------------- polynomials (as in check_ostar.py)
def padd(p, q, s=1):
    r = dict(p)
    for k, v in q.items():
        r[k] = r.get(k, 0) + s * v
    return {k: v for k, v in r.items() if abs(v) > 1e-13}

def pmul(p, q):
    r = {}
    for (a, b), c in p.items():
        for (d, e), f in q.items():
            r[(a + d, b + e)] = r.get((a + d, b + e), 0) + c * f
    return {k: v for k, v in r.items() if abs(v) > 1e-13}

def pscal(c, p):
    return {k: c * v for k, v in p.items() if abs(c * v) > 1e-13}

def ppow(p, n):
    r = {(0, 0): 1}
    for _ in range(n):
        r = pmul(r, p)
    return r

def dx(p):
    return {(a - 1, b): c * a for (a, b), c in p.items() if a > 0}

def dy(p):
    return {(a, b - 1): c * b for (a, b), c in p.items() if b > 0}

def it(f, k, p):
    for _ in range(k):
        p = f(p)
    return p

def trv(r, f, v):
    """Lean `Trv.trv r f v`."""
    out = {}
    for i in range(r + 1):
        t = pmul(it(dx, i, it(dy, r - i, f)), it(dy, i, it(dx, r - i, v)))
        out = padd(out, pscal((-1) ** i * math.comb(r, i), t))
    return out

def sub(M, p):
    """Lean `sub M`: X i -> sum_j M j i X j."""
    X = {(1, 0): M[0][0], (0, 1): M[1][0]}
    Y = {(1, 0): M[0][1], (0, 1): M[1][1]}
    out = {}
    for (a, b), c in p.items():
        out = padd(out, pscal(c, pmul(ppow(X, a), ppow(Y, b))))
    return out

EPS = [[0, -1], [1, 0]]

def mono(n, k):
    return {(n - k, k): 1}

def vec(p, n):
    return [p.get((n - k, k), 0) for k in range(n + 1)]

# ---------------------------------------------------------------- linear algebra
def matmul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]

def kron(A, B):
    return [[A[i][j] * B[k][l] for j in range(len(A[0])) for l in range(len(B[0]))]
            for i in range(len(A)) for k in range(len(B))]

def conjm(A):
    return [[complex(x).conjugate() for x in row] for row in A]

def maxdiff(A, B):
    return max(abs(a - b) for ra, rb in zip(A, B) for a, b in zip(ra, rb))

def det(A):
    n = len(A)
    M = [list(map(complex, row)) for row in A]
    d = 1
    for c in range(n):
        p = max(range(c, n), key=lambda r: abs(M[r][c]))
        if abs(M[p][c]) < 1e-14:
            return 0
        if p != c:
            M[c], M[p] = M[p], M[c]
            d = -d
        d *= M[c][c]
        for r in range(c + 1, n):
            f = M[r][c] / M[c][c]
            M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return d

def inverse(A):
    n = len(A)
    M = [list(map(complex, row)) + [1 if i == j else 0 for j in range(n)] for i, row in enumerate(A)]
    for c in range(n):
        p = max(range(c, n), key=lambda r: abs(M[r][c]))
        M[c], M[p] = M[p], M[c]
        piv = M[c][c]
        M[c] = [x / piv for x in M[c]]
        for r in range(n):
            if r != c:
                f = M[r][c]
                M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return [row[n:] for row in M]

# ---------------------------------------------------------------- O*
zeta = cmath.exp(1j * math.pi / 4)
ca, cb = (1 - 1j) / 2, (1 + 1j) / 2
C4 = [[zeta, 0], [0, zeta.conjugate()]]
C3 = [[ca, -cb], [ca, cb]]

def closure(gens):
    els = [[[1, 0], [0, 1]]]
    frontier = list(els)
    while frontier:
        new = []
        for a in frontier:
            for g in gens:
                b = matmul(a, g)
                if all(maxdiff(b, c) > 1e-9 for c in els):
                    els.append(b)
                    new.append(b)
        frontier = new
    return els

G = closure([C4, C3])

def R(M, n):
    """Spin n/2: the matrix of `sub M` on V n (columns = images of the monomials)."""
    cs = [vec(sub(M, mono(n, k)), n) for k in range(n + 1)]
    return [[cs[k][i] for k in range(n + 1)] for i in range(n + 1)]

pA2 = {(5, 1): 1, (1, 5): -1}

def chi(M):
    return 1 if all(abs(v - pA2.get(k, 0)) < 1e-9 for k, v in sub(M, pA2).items()) else -1

q1, q2 = {(4, 0): 1, (0, 4): 1}, {(2, 2): 1}

def coords_E(p):
    """Coordinates of p in (q1, q2) (p must lie in E)."""
    return [p.get((4, 0), 0), p.get((2, 2), 0)]

def RE(M):
    cs = [coords_E(sub(M, q)) for q in (q1, q2)]
    return [[cs[k][i] for k in range(2)] for i in range(2)]

SPAT = {  # the integer channels: character of g
    "A1": lambda M: 1, "A2": lambda M: chi(M), "E": lambda M: RE(M)[0][0] + RE(M)[1][1],
    "T1": lambda M: sum(R(M, 2)[i][i] for i in range(3)), "T2": lambda M: chi(M) * sum(R(M, 2)[i][i] for i in range(3))}
CHAN = dict(SPAT)
CHAN.update({"E1": lambda M: R(M, 1)[0][0] + R(M, 1)[1][1], "E2": lambda M: chi(M) * (R(M, 1)[0][0] + R(M, 1)[1][1]),
             "U": lambda M: sum(R(M, 3)[i][i] for i in range(4))})
CHARS = {x: [f(M) for M in G] for x, f in CHAN.items()}
half = CHARS["E1"]

# the Lean table `multS`
MULT = {("A1", "E1"): 1, ("A2", "E2"): 1, ("E", "U"): 1, ("T1", "E1"): 1, ("T1", "U"): 1, ("T2", "E2"): 1,
        ("T2", "U"): 1}

def mult(x, y, table=None):
    prod = [a * b for a, b in zip(CHARS[x], half)]
    return sum((c.conjugate() if isinstance(c, complex) else c) * p for c, p in zip(CHARS[y], prod)) / len(G)

report("O* has 48 elements", len(G) == 48)
bad = [(x, y) for x in SPAT for y in ("A1", "A2", "E", "T1", "T2", "E1", "E2", "U")
       if abs(mult(x, y) - MULT.get((x, y), 0)) > 1e-9]
report("1. card_labS: x (x) 1/2 for x = A1, A2, E, T1, T2 (40 entries)", not bad, str(bad))
wrong = dict(MULT)
wrong[("E", "U")] = 0
wrong[("E", "E2")] = 1
bad_c = [(x, y) for x in SPAT for y in CHAN if abs(mult(x, y) - wrong.get((x, y), 0)) > 1e-9]
report("   control: E (x) 1/2 = E2 is refused", bool(bad_c))

# ---------------------------------------------------------------- 2. E (x) 1/2 -> U
def aEU(u, w):
    """Lean `aEU`: u (x) w -> trv 1 w u, u in E inside V 4, w in V 1."""
    return trv(1, w, u)

EB, HB = [q1, q2], [mono(1, 0), mono(1, 1)]
A = [[0] * 4 for _ in range(4)]
for i, u in enumerate(EB):
    for j, w in enumerate(HB):
        v = vec(aEU(u, w), 3)
        for r in range(4):
            A[r][2 * i + j] = v[r]
dA = det(A)
err = 0.0
for M in G:
    lhs = matmul(A, kron(RE(M), R(M, 1)))
    rhs = matmul(R(M, 3), A)
    err = max(err, maxdiff(lhs, rhs))

def Tmat(n):
    """`Su2Corep.T` on V n is v -> S_n conj(v) with S_n = R(EPS, n)."""
    return R(EPS, n)

SE = [[x for x in row] for row in [coords_E(sub(EPS, q)) for q in (q1, q2)]]
SE = [[SE[k][i] for k in range(2)] for i in range(2)]
errT = maxdiff(matmul(A, kron(SE, Tmat(1))), matmul(Tmat(3), conjm(A)))
report("2. aEU commutes with O* (48 elements) and with T", err < TOL and errT < TOL, f"(max err {max(err, errT):.1e})")
report("   det aEU != 0 (E (x) 1/2 = U)", abs(dA) > 1e-6, f"(det = {dA.real:.6g}{dA.imag:+.3g}i)")

# ---------------------------------------------------------------- 3. two ways for T1 (x) 1/2
W = [(k, l) for k in range(3) for l in range(2)]

def coupling(r, N):
    """spin 1 (x) 1/2 -> N/2 by the transvectant trv r w u (spin-adapted, `coupO 2 1` up to a number)."""
    B = [[0] * 6 for _ in range(N + 1)]
    for c, (k, l) in enumerate(W):
        v = vec(trv(r, mono(1, l), mono(2, k)), N)
        for i in range(N + 1):
            B[i][c] = v[i]
    return B

a_sa = {"U": coupling(0, 3), "E1": coupling(1, 1)}
RW = [kron(R(M, 2), R(M, 1)) for M in G]
SW = kron(Tmat(2), Tmat(1))
SWi = inverse(SW)

def dg_coupling(N, symmetrize=True):
    """An independent convention of O*: the group average of a random map, then T-covariant."""
    M0 = [[complex(random.gauss(0, 1), random.gauss(0, 1)) for _ in range(6)] for _ in range(N + 1)]
    a = [[0] * 6 for _ in range(N + 1)]
    for M, Rw in zip(G, RW):
        t = matmul(matmul(R(M, N), M0), inverse(Rw))
        a = [[x + y for x, y in zip(ra, rt)] for ra, rt in zip(a, t)]
    if symmetrize:
        t = matmul(matmul(Tmat(N), conjm(a)), SWi)
        a = [[x + y for x, y in zip(ra, rt)] for ra, rt in zip(a, t)]
    return a

def gauge(a, b):
    """The number c with a = c b, and the residual."""
    num = sum(x * y.conjugate() for ra, rb in zip(a, b) for x, y in zip(ra, rb))
    den = sum(abs(y) ** 2 for rb in b for y in rb)
    c = num / den
    return c, maxdiff(a, [[c * y for y in rb] for rb in b])

for name, N in (("E1", 1), ("U", 3)):
    c, res = gauge(dg_coupling(N), a_sa[name])
    ok = res < 1e-7 and abs(c.imag) < 1e-7 * max(1, abs(c)) and abs(c) > 1e-6
    report(f"3. T1 (x) 1/2 -> {name}: convention of O* = c x spin-adapted, c real, det c != 0", ok,
           f"(c = {c.real:.6g}{c.imag:+.1e}i, residual {res:.1e})")
c, res = gauge(dg_coupling(3, symmetrize=False), a_sa["U"])
report("   control: without T the number is not real", res < 1e-7 and abs(c.imag) > 1e-3, f"(c = {c:.4g})")

# ---------------------------------------------------------------- 4. spin-orbit l.s
def lie(n):
    """Lz, L+, L- on V n (doubled conventions): Lz x^(n-k) y^k = (n/2 - k), L+ = x d/dy, L- = y d/dx."""
    Lz = [[(n / 2 - k) if i == k else 0 for k in range(n + 1)] for i in range(n + 1)]
    Lp = [[0] * (n + 1) for _ in range(n + 1)]
    Lm = [[0] * (n + 1) for _ in range(n + 1)]
    for k in range(n + 1):
        if k > 0:
            Lp[k - 1][k] = k
        if k < n:
            Lm[k + 1][k] = n - k
    return Lz, Lp, Lm

Lz, Lp, Lm = lie(2)
Sz, Sp, Sm = lie(1)
LS = [[x + 0.5 * (y + z) for x, y, z in zip(r1, r2, r3)]
      for r1, r2, r3 in zip(kron(Lz, Sz), kron(Lp, Sm), kron(Lm, Sp))]
err_dg = max(maxdiff(matmul(LS, Rw), matmul(Rw, LS)) for Rw in RW)
h = [[cmath.exp(0.3j), 0], [0, cmath.exp(-0.3j)]]
rot_spin = kron([[1 if i == j else 0 for j in range(3)] for i in range(3)], R(h, 1))
err_sp = maxdiff(matmul(LS, rot_spin), matmul(rot_spin, LS))
report("4. l.s commutes with O* (diagonal)", err_dg < TOL, f"(max err {err_dg:.1e})")
report("   control: l.s does not commute with a spin rotation alone", err_sp > 1e-3, f"(err {err_sp:.2g})")
for name, ev in (("E1", -1.0), ("U", 0.5)):
    a = a_sa[name]
    e = maxdiff(matmul(a, LS), [[ev * x for x in row] for row in a])
    report(f"   l.s = {ev:+g} on {name}", e < TOL, f"(err {e:.1e})")

# ---------------------------------------------------------------- 5. linear molecule
def rot_char(m, phi):
    """Character of E_m (m odd or even, m >= 1) on the rotation by phi (in [0, 4 pi)); 0+- give 1."""
    return 2 * math.cos(m * phi / 2) if m > 0 else 1.0

NPHI = 720
phis = [4 * math.pi * (k + 0.5) / NPHI for k in range(NPHI)]

def lin_mult(xm, ym):
    """Multiplicity of E_ym in (E_xm or 0+-) (x) E_1: the flips have character 0 on the product (E_1 vanishes
    there), so half the group average over the rotations."""
    return sum(rot_char(ym, p) * rot_char(xm, p) * rot_char(1, p) for p in phis) / NPHI / 2

bad = []
for lam in range(1, 6):
    for m in range(1, 14):
        want = 1 if m in (2 * lam + 1, 2 * lam - 1) else 0
        if abs(lin_mult(2 * lam, m) - want) > 1e-9:
            bad.append((lam, m))
for m in range(1, 8):
    if abs(lin_mult(0, m) - (1 if m == 1 else 0)) > 1e-9:
        bad.append(("Sigma", m))
report("5. linear: Sigma+- (x) 1/2 = E1, Lambda (x) 1/2 = E_{2L+1} + E_{2L-1} (Lambda = 1..5)", not bad, str(bad))
report("   control: pi (x) 1/2 does not contain E_5", abs(lin_mult(2, 5)) < 1e-9 and abs(lin_mult(2, 3) - 1) < 1e-9)

print(f"\n{'all checks passed' if fails == 0 else f'{fails} FAILED'}")
raise SystemExit(1 if fails else 0)
