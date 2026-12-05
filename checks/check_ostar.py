"""Numerical check of the octahedral double group O* in LeanFS (OStar*, Transvectant, OStarBranch, OStarU).

Rebuilds, with the definitions of the Lean files, the group O* (generators C4, C3), the eight channels, the
branching of spins 0..3 (`brO`), the couplings U (x) x (`DUs`, `DUt`, `DUE`) and checks:
  1. the group has order 48 and the eight channels are irreducible with sum of dim^2 = 48 (they are all);
  2. every coupling map commutes with C4, C3 and T, and each set of couplings is complete (invertible total map);
  3. the contents of the exterior powers of U (wedge^2 U = A1 + E + T2, wedge^3 U = U);
  4. the multiplicity separation of U T1 U and U T2 U against the rule of Damhus-Harnung-Schaeffer V
     (Theor. Chim. Acta 65, 419 (1984), Sect. 3): T1 from j = 1, 3 and T2 from j = 2, 3 in U (x) U (j = 3/2).
     The comparison is between invariant trilinear forms on U x T x U, which does not depend on conventions;
  5. against Koster-Dimmock-Wheeler-Statz (1963), Table 83 (Gamma_4 x Gamma_8, Gamma_5 x Gamma_8, transcribed);
  6. against Butler (1981), pp. 76-77 (U T2 U by symmetry, U T1 U carried over by the tilde map);
  7. the spin-orbit block of the two U within a quartet term 4T1, 4T2 in each separation, against the statements
     of DHS V (pp. 423-424) on d^3 (diagonal or not);
  8. why tan = 2: the overlaps of the Lean and DHS lines of U T2 U are the SU(2) 6j sqrt((2j+1)(2j'+1))
     {3/2 1 j; 3 3/2 j'} (the A2 vector has spin 3), and Butler's tilde map composed with the exchange is -1 on
     the Lean lines, so Butler's angle on U T1 U is the same angle.
Griffith (Theory of Transition-Metal Ions, p. 242) defines his separation as Lean does (T1 as L = 1 coupled with
S to J; T2 = A2 x T1), so it is the Lean (= Koster) one by construction.
Standard library only. Polynomials are dicts {(a, b): c} for x^a y^b; V n has the basis x^(n-k) y^k, k = 0..n.
"""
import cmath
import math
import random

TOL = 1e-8
random.seed(1)

# ---------------------------------------------------------------- polynomials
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
    """Lean `Trv.trv r f v` = Delta Omega^r (f(x2, y2) v(x1, y1)); `trv_succ`: f_y v_x - f_x v_y."""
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

def conjp(p):
    return {k: complex(v).conjugate() for k, v in p.items()}

EPS = [[0, -1], [1, 0]]

def Tp(p):
    """Lean `Su2Corep.T`: conjugate the coefficients, then x -> y, y -> -x."""
    return sub(EPS, conjp(p))

def mono(n, k):
    return {(n - k, k): 1}

def vec(p, n):
    return [p.get((n - k, k), 0) for k in range(n + 1)]

def poly(v, n):
    return {(n - k, k): c for k, c in enumerate(v) if abs(c) > 1e-13}

# ---------------------------------------------------------------- linear algebra
def matmul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]

def matvec(A, v):
    return [sum(A[i][k] * v[k] for k in range(len(v))) for i in range(len(A))]

def close(A, B):
    return all(abs(a - b) < TOL for ra, rb in zip(A, B) for a, b in zip(ra, rb))

def vclose(u, v):
    return all(abs(a - b) < TOL for a, b in zip(u, v))

def inverse(A):
    n = len(A)
    M = [list(map(complex, row)) + [1 if i == j else 0 for j in range(n)] for i, row in enumerate(A)]
    for c in range(n):
        p = max(range(c, n), key=lambda r: abs(M[r][c]))
        if abs(M[p][c]) < 1e-10:
            return None
        M[c], M[p] = M[p], M[c]
        piv = M[c][c]
        M[c] = [x / piv for x in M[c]]
        for r in range(n):
            if r != c and abs(M[r][c]) > 0:
                f = M[r][c]
                M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return [row[n:] for row in M]

def rank(vectors):
    rows = [list(map(complex, v)) for v in vectors]
    rk, col = 0, 0
    ncol = len(rows[0]) if rows else 0
    while rk < len(rows) and col < ncol:
        p = max(range(rk, len(rows)), key=lambda r: abs(rows[r][col]))
        if abs(rows[p][col]) < 1e-9:
            col += 1
            continue
        rows[rk], rows[p] = rows[p], rows[rk]
        for r in range(len(rows)):
            if r != rk:
                f = rows[r][col] / rows[rk][col]
                rows[r] = [x - f * y for x, y in zip(rows[r], rows[rk])]
        rk += 1
        col += 1
    return rk

def kron(A, B):
    return [[A[i][j] * B[k][l] for j in range(len(A[0])) for l in range(len(B[0]))]
            for i in range(len(A)) for k in range(len(B))]

def hstack(blocks):
    return [sum((blk[i] for blk in blocks), []) for i in range(len(blocks[0]))]

def cols(A):
    return [list(c) for c in zip(*A)]

def from_cols(cs):
    return [list(r) for r in zip(*cs)]

def conjm(A):
    return [[complex(x).conjugate() for x in row] for row in A]

# ---------------------------------------------------------------- the group
z = cmath.exp(1j * math.pi / 4)
C4 = [[z, 0], [0, z.conjugate()]]
ca, cb = (1 - 1j) / 2, (1 + 1j) / 2
C3 = [[ca, -cb], [ca, cb]]           # mk a a = !![a, -conj a; a, conj a]

def m2(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(2)) for j in range(2)] for i in range(2)]

def closure(gens):
    key = lambda M: tuple(round(x.real, 6) + 1j * round(x.imag, 6) for row in M for x in row)
    elems = {key([[1, 0], [0, 1]]): [[1, 0], [0, 1]]}
    frontier = list(elems.values())
    while frontier:
        new = []
        for A in frontier:
            for g in gens:
                B = m2(A, g)
                k = key(B)
                if k not in elems:
                    elems[k] = B
                    new.append(B)
        frontier = new
    return list(elems.values())

G = closure([C4, C3])

def R(M, n):
    """Spin n/2: the matrix of `sub M` on V n."""
    return from_cols([vec(sub(M, mono(n, k)), n) for k in range(n + 1)])

pA2 = {(5, 1): 1, (1, 5): -1}
f8 = {(8, 0): 1, (4, 4): 14, (0, 8): 1}
q1 = {(4, 0): 1, (0, 4): 1}
q2 = {(2, 2): 1}

def chi(M):
    img = sub(M, pA2)
    return img[(5, 1)] / pA2[(5, 1)]

# E: the span of q1, q2 in V 4 (coordinates in the basis q1, q2)
EB = [vec(q1, 4), vec(q2, 4)]

def coords_E(v4):
    """v4 = c1 q1 + c2 q2 -> [c1, c2] (checked)."""
    c1, c2 = v4[0], v4[2]
    assert vclose(v4, [c1 * a + c2 * b for a, b in zip(EB[0], EB[1])])
    return [c1, c2]

def RE(M):
    return from_cols([coords_E(matvec(R(M, 4), e)) for e in EB])

CH = ['a1', 'a2', 'e', 't1', 't2', 'e1', 'e2', 'u']
SPIN = {'a1': 0, 'a2': 0, 't1': 2, 't2': 2, 'e1': 1, 'e2': 1, 'u': 3}
TWIST = {'a2', 't2', 'e2'}
DIM = {'a1': 1, 'a2': 1, 'e': 2, 't1': 3, 't2': 3, 'e1': 2, 'e2': 2, 'u': 4}

def rho(x, M):
    if x == 'e':
        return RE(M)
    A = R(M, SPIN[x])
    if x in TWIST:
        A = [[chi(M) * a for a in row] for row in A]
    return A

def Tx(x, v):
    """Time reversal on a channel (coordinates): `spinH_T`, `twist_T`, and T on E (q1, q2 are T-invariant)."""
    if x == 'e':
        return [complex(c).conjugate() for c in v]
    n = SPIN[x]
    return vec(Tp(poly(v, n)), n)

# ---------------------------------------------------------------- 1. group and channels
order = len(G)
chars = {x: [sum(rho(x, M)[i][i] for i in range(DIM[x])) for M in G] for x in CH}
ip = {(x, y): sum(a.conjugate() * b for a, b in zip(chars[x], chars[y])) / order for x in CH for y in CH}
irr_bad = sum(1 for x in CH for y in CH if abs(ip[(x, y)] - (1 if x == y else 0)) > 1e-8)
sumsq = sum(DIM[x] ** 2 for x in CH)
print(f"order of O* = {order};  character orthonormality of the 8 channels: bad {irr_bad};  "
      f"sum dim^2 = {sumsq} (all irreducibles)")

# ---------------------------------------------------------------- maps
def trv_mat(r, f, m):
    d = max(a + b for a, b in f)
    N = d + m - 2 * r
    return from_cols([vec(trv(r, f, mono(m, k)), N) for k in range(m + 1)]), N

def emb(n1, n2, p, N):
    """Lean `emb n1 n2 p N`: f -> part (n1, n2) of del^p * cop f, as a matrix V N -> V n1 (x) V n2."""
    def mul4(P, Q):
        r = {}
        for a, c in P.items():
            for b, d in Q.items():
                k = tuple(i + j for i, j in zip(a, b))
                r[k] = r.get(k, 0) + c * d
        return r
    def pow4(P, n):
        r = {(0, 0, 0, 0): 1}
        for _ in range(n):
            r = mul4(r, P)
        return r
    dl = {(1, 0, 0, 1): 1, (0, 1, 1, 0): -1}          # x1 y2 - y1 x2
    X = {(1, 0, 0, 0): 1, (0, 0, 1, 0): 1}
    Y = {(0, 1, 0, 0): 1, (0, 0, 0, 1): 1}
    out = []
    for k in range(N + 1):
        f = mul4(pow4(dl, p), mul4(pow4(X, N - k), pow4(Y, k)))
        col = [0] * ((n1 + 1) * (n2 + 1))
        for (a1, b1, a2, b2), c in f.items():
            if a1 + b1 == n1 and a2 + b2 == n2:
                col[b1 * (n2 + 1) + b2] += c
        out.append(col)
    return from_cols(out)

def ident(n):
    return [[1 if i == j else 0 for j in range(n)] for i in range(n)]

def brO(N):
    """Lean `brO N`: the channels of spin N/2 and the maps X c -> V N."""
    if N == 0: return [('a1', ident(1))]
    if N == 1: return [('e1', ident(2))]
    if N == 2: return [('t1', ident(3))]
    if N == 3: return [('u', ident(4))]
    if N == 4: return [('e', from_cols(EB)), ('t2', trv_mat(2, pA2, 2)[0])]
    if N == 5: return [('e2', trv_mat(1, pA2, 1)[0]), ('u', trv_mat(3, f8, 3)[0])]
    if N == 6:
        embA2 = [vec(pA2, 6)]
        return [('a2', from_cols(embA2)), ('t1', trv_mat(2, f8, 2)[0]), ('t2', trv_mat(1, pA2, 2)[0])]
    raise ValueError(N)

def DUs(m):
    """Lean `DUs m`: labels (N, channel) and b maps X -> V 3 (x) V m."""
    out = []
    for p in range(min(3, m) + 1):
        N = 3 + m - 2 * p
        for x, b in brO(N):
            out.append(((N, x), x, matmul(emb(3, m, p, N), b)))
    return out

def rep_W(M, m, tw=False):
    A = kron(R(M, 3), R(M, m))
    if tw:
        A = [[chi(M) * a for a in row] for row in A]
    return A

def T_W(v, m):
    """T (x) T on V 3 (x) V m (coordinates b1 * (m+1) + b2)."""
    out = [0] * (4 * (m + 1))
    for i in range(4):
        for j in range(m + 1):
            c = v[i * (m + 1) + j]
            if abs(c) < 1e-14: continue
            ti = Tp(mono(3, i)); tj = Tp(mono(m, j))
            for (a, b), u in ti.items():
                for (cc, d), w in tj.items():
                    out[b * (m + 1) + d] += complex(c).conjugate() * u * w
    return out

def rand_vec(n):
    return [complex(random.gauss(0, 1), random.gauss(0, 1)) for _ in range(n)]

def check_b(x, b, repW, TW):
    bad = 0
    for M in (C4, C3):
        if not close(matmul(b, rho(x, M)), matmul(repW(M), b)):
            bad += 1
    v = rand_vec(DIM[x])
    if not vclose(matvec(b, Tx(x, v)), TW(matvec(b, v))):
        bad += 1
    return bad

def total_ok(maps, dimW):
    T = hstack([b for _, _, b in maps])
    return len(T) == dimW and len(T[0]) == dimW and inverse(T) is not None

# ---------------------------------------------------------------- 2. the couplings U (x) x
comm_bad, incomplete, nmaps = 0, 0, 0
mult = {}
for m, xname in ((0, 'a1'), (1, 'e1'), (2, 't1'), (3, 'u')):
    maps = DUs(m)
    for lab, x, b in maps:
        nmaps += 1
        comm_bad += check_b(x, b, lambda M: rep_W(M, m), lambda v: T_W(v, m))
    incomplete += 0 if total_ok(maps, 4 * (m + 1)) else 1
    mult['U x ' + xname] = {y: sum(1 for _, x, _ in maps if x == y) for y in CH}

SW = {'a1': 'a2', 'a2': 'a1', 'e': 'e', 't1': 't2', 't2': 't1', 'e1': 'e2', 'e2': 'e1', 'u': 'u'}
tU = trv_mat(3, pA2, 3)[0]
tE = from_cols([coords_E(vec(trv(3, pA2, q), 4)) for q in (q1, q2)])

def psi(x):
    if x == 'u': return tU
    if x == 'e': return tE
    return ident(DIM[x])

def DUt(m):
    """Lean `DUt m`: b'_x = b_(sw x) o psi_x^(-1)."""
    return [(lab, SW[x], matmul(b, inverse(psi(SW[x])))) for lab, x, b in DUs(m)]

for m, xname in ((0, 'a2'), (1, 'e2'), (2, 't2')):
    maps = DUt(m)
    for lab, x, b in maps:
        nmaps += 1
        comm_bad += check_b(x, b, lambda M: rep_W(M, m, True), lambda v: T_W(v, m))
    incomplete += 0 if total_ok(maps, 4 * (m + 1)) else 1
    mult['U x ' + xname] = {y: sum(1 for _, x, _ in maps if x == y) for y in CH}

# U (x) E from the maps onto the channels (`DUE`): rows a : V 3 (x) E -> X
def aUE():
    out = []
    for x, fn in (('e1', lambda u, w: trv(3, w, u)), ('e2', lambda u, w: trv(5, pA2, trv(1, w, u))),
                  ('u', lambda u, w: trv(2, w, u))):
        n = SPIN[x]
        cols_ = [vec(fn(mono(3, k), q), n) for k in range(4) for q in (q1, q2)]
        out.append((x, from_cols(cols_)))
    return out

def rep_UE(M):
    return kron(R(M, 3), RE(M))

ue_bad = 0
for x, a in aUE():
    nmaps += 1
    for M in (C4, C3):
        if not close(matmul(a, rep_UE(M)), matmul(rho(x, M), a)):
            ue_bad += 1
A_all = sum((a for _, a in aUE()), [])
incomplete += 0 if inverse(A_all) is not None else 1
mult['U x e'] = {y: sum(1 for x, _ in aUE() if x == y) for y in CH}
print(f"couplings U x x: {nmaps} maps; commutation with C4, C3, T: bad {comm_bad + ue_bad};  incomplete sets: "
      f"{incomplete}")
for k, v in mult.items():
    print(f"  {k:7s} = " + " + ".join(f"{c} {y}" if c > 1 else y for y, c in v.items() if c))

# contents against characters (independent of the maps)
def mult_char(chW):
    return {x: round((sum(a.conjugate() * b for a, b in zip(chars[x], chW)) / order).real, 6) for x in CH}

mbad = 0
for x in CH:
    chW = [chars['u'][i] * chars[x][i] for i in range(order)]
    mc = mult_char(chW)
    if any(abs(mc[y] - mult['U x ' + x][y]) > 1e-6 for y in CH):
        mbad += 1
print(f"multiplicities of U x x against the characters: bad {mbad}")

# ---------------------------------------------------------------- 3. exterior powers of U
def tr(A):
    return sum(A[i][i] for i in range(len(A)))

ext2 = [(tr(R(M, 3)) ** 2 - tr(matmul(R(M, 3), R(M, 3)))) / 2 for M in G]
ext3 = []
for M in G:
    A = R(M, 3); A2 = matmul(A, A); A3 = matmul(A2, A)
    t1, t2, t3 = tr(A), tr(A2), tr(A3)
    ext3.append((t1 ** 3 - 3 * t1 * t2 + 2 * t3) / 6)
sym2 = [(tr(R(M, 3)) ** 2 + tr(matmul(R(M, 3), R(M, 3)))) / 2 for M in G]
fmt = lambda mc: " + ".join(f"{int(c)} {y}" if c > 1 else y for y, c in mc.items() if c > 0.5)
e2, e3, s2 = mult_char(ext2), mult_char(ext3), mult_char(sym2)
print(f"wedge^2 U = {fmt(e2)};  wedge^3 U = {fmt(e3)};  Sym^2 U = {fmt(s2)}")
ext_ok = (e2 == {**{x: 0 for x in CH}, 'a1': 1, 'e': 1, 't2': 1}
          and e3 == {**{x: 0 for x in CH}, 'u': 1})

# ---------------------------------------------------------------- 4. multiplicity separation
def form(n, u, w):
    """The invariant form of spin n/2 (`formsO`): u (x) w -> trv n w u (a constant)."""
    return trv(n, poly(w, n), poly(u, n)).get((0, 0), 0)

def a_maps(maps, dimW):
    """The maps a of `decompOf`: the rows of the inverse of the total map, grouped by label."""
    T = hstack([b for _, _, b in maps])
    Ti = inverse(T)
    out, r = [], 0
    for lab, x, b in maps:
        k = len(b[0])
        out.append((lab, x, Ti[r:r + k]))
        r += k
    return out

def basis(n, k):
    return [1 if i == k else 0 for i in range(n + 1)]

def trilinear_from_UxT(a, mT, post=None):
    """F(u1, t, u3) = B_U(a(u1 (x) t), u3), a : V 3 (x) V mT -> V 3, as a list over (k1, kt, k3)."""
    F = []
    for k1 in range(4):
        for kt in range(mT + 1):
            w = [0] * (4 * (mT + 1)); w[k1 * (mT + 1) + kt] = 1
            img = matvec(a, w)
            if post is not None:
                img = matvec(post, img)
            for k3 in range(4):
                F.append(form(3, img, basis(3, k3)))
    return F

def trilinear_from_UxU(a, mT):
    """G(u1, t, u3) = B_T(a(u1 (x) u3), t), a : V 3 (x) V 3 -> V mT."""
    G_ = {}
    for k1 in range(4):
        for k3 in range(4):
            w = [0] * 16; w[k1 * 4 + k3] = 1
            img = matvec(a, w)
            for kt in range(mT + 1):
                G_[(k1, kt, k3)] = form(mT, img, basis(mT, kt))
    return [G_[(k1, kt, k3)] for k1 in range(4) for kt in range(mT + 1) for k3 in range(4)]

def swap13(F, mT):
    idx = lambda k1, kt, k3: (k1 * (mT + 1) + kt) * 4 + k3
    return [F[idx(k3, kt, k1)] for k1 in range(4) for kt in range(mT + 1) for k3 in range(4)]

MT = 2   # the spin of T1, T2

def weights(mT=MT):
    """The invariant Hermitian metric: |j m> = sqrt(C(n,k)) x^(n-k) y^k is orthonormal, so the values of a
    trilinear form on it are sqrt(C(3,k1) C(mT,kt) C(3,k3)) times the values on the monomials."""
    return [math.comb(3, k1) * math.comb(mT, kt) * math.comb(3, k3)
            for k1 in range(4) for kt in range(mT + 1) for k3 in range(4)]

def inner(F, H):
    return sum(w * a.conjugate() * b for w, a, b in zip(weights(), F, H))

def express(F, basis_vecs):
    """Coefficients c with F = sum c_i basis_i (normal equations of the invariant metric, checked)."""
    n = len(basis_vecs)
    Gm = [[inner(basis_vecs[i], basis_vecs[j]) for j in range(n)] for i in range(n)]
    rhs = [inner(basis_vecs[i], F) for i in range(n)]
    c = matvec(inverse(Gm), rhs)
    rec = [sum(c[i] * basis_vecs[i][t] for i in range(n)) for t in range(len(F))]
    assert vclose(rec, F), "not in the span"
    return c

def normalize(F):
    s = math.sqrt(inner(F, F).real)
    return [a / s for a in F]

def sym_type(F, mT):
    S = swap13(F, mT)
    if vclose(S, F): return 'symmetric'
    if vclose(S, [-a for a in F]): return 'antisymmetric'
    return 'mixed'

# DHS: in U (x) U (Lean `DUs 3`) the T1 from j = 1 (N = 2) and j = 3 (N = 6); T2 from j = 2 (N = 4), j = 3 (N = 6)
aUU = a_maps(DUs(3), 16)
dhs = {t: [(lab, normalize(trilinear_from_UxU(a, 2))) for lab, x, a in aUU if x == t] for t in ('t1', 't2')}
# Lean: U (x) T1 (`DUs 2`), the two U; U (x) T2 (`DUt 2`), the two U (a_u = tU o a, `Decomp.relabel`)
aUT1 = a_maps(DUs(2), 12)
lean_t1 = [(lab, normalize(trilinear_from_UxT(a, 2))) for lab, x, a in aUT1 if x == 'u']
aUT2 = a_maps(DUt(2), 12)
lean_t2 = [(lab, normalize(trilinear_from_UxT(a, 2))) for lab, x, a in aUT2 if x == 'u']

def report(name, lean, ref, mT):
    print(f"{name}:")
    for lab, F in ref:
        print(f"  DHS  T from j = {lab[0]}/2 in U x U: {sym_type(F, mT)}")
    C = []
    for lab, F in lean:
        c = express(F, [F_ for _, F_ in ref])
        C.append(c)
        print(f"  Lean U from j = {lab[0]}/2 in U x T: {sym_type(F, mT)};  in the DHS basis "
              f"({', '.join(f'{x.real:+.6f}{x.imag:+.6f}i' for x in c)})")
    return C

dhs_orth = all(abs(inner(dhs[t][0][1], dhs[t][1][1])) < 1e-8 for t in ('t1', 't2'))
lean_orth = [abs(inner(L[0][1], L[1][1])) for L in (lean_t1, lean_t2)]
print(f"the DHS lines are orthogonal (invariant metric): {dhs_orth};  overlap of the two Lean lines: "
      f"U T1 U {lean_orth[0]:.6f}, U T2 U {lean_orth[1]:.6f}")
C1 = report("U T1 U", lean_t1, dhs['t1'], 2)
C2 = report("U T2 U", lean_t2, dhs['t2'], 2)

def diagonal_up_to_order(C):
    d = all(abs(C[i][j]) < 1e-8 for i in range(2) for j in range(2) if i != j)
    a = all(abs(C[i][j]) < 1e-8 for i in range(2) for j in range(2) if i == j)
    return d or a

t1_same = diagonal_up_to_order(C1)
t2_same = diagonal_up_to_order(C2)
# the angles of the Lean lines from the symmetric DHS line (j = 3) for U T2 U, in the invariant metric
def angles(C):
    return [math.degrees(math.atan2(abs(c[1]), abs(c[0]))) for c in C]

ang = angles(C2)
print(f"Lean's separation of U T1 U is DHS's (up to phases and order): {t1_same};  of U T2 U: {t2_same} "
      f"(angles of the Lean lines from the symmetric line: {ang[0]:.4f}, {ang[1]:.4f} deg)")

# ---------------------------------------------------------------- 5. Koster et al. (1963), Table 83
# The two Gamma_8 (psi^8, phi^8) in Gamma_4 x Gamma_8 (p. 93) and Gamma_5 x Gamma_8 (p. 95), transcribed from the
# page images; entries are <u_a v_m' | psi_m>, keys (a, 2m'). One entry of the scan of p. 95 (phi^8_-1/2, u_zx
# v_-3/2) reads sqrt5/sqrt20; the normalization of the row requires sqrt5/sqrt12, used here (and the maps then
# intertwine). Basis: v^8_m = |3/2 m> (Condon-Shortley, x^(3/2+m) y^(3/2-m) / sqrt((3/2+m)!(3/2-m)!)), u^4 = x, y, z,
# u^5 = yz, zx, xy, with x = (|1 -1> - |1 1>)/sqrt2, y = i(|1 -1> + |1 1>)/sqrt2, z = |1 0>.
r5, r15, r20, r12, r3 = math.sqrt(5), math.sqrt(15), math.sqrt(20), math.sqrt(12), math.sqrt(3)
K4 = {
    ('psi', -3): {('x', -1): 1j / r5, ('y', -1): 1 / r5, ('z', -3): -1j * r3 / r5},
    ('psi', -1): {('x', -3): 1j / r5, ('x', 1): 2j / r15, ('y', -3): -1 / r5, ('y', 1): 2 / r15, ('z', -1): -1j / r15},
    ('psi', 1): {('x', -1): 2j / r15, ('x', 3): 1j / r5, ('y', -1): -2 / r15, ('y', 3): 1 / r5, ('z', 1): 1j / r15},
    ('psi', 3): {('x', 1): 1j / r5, ('y', 1): -1 / r5, ('z', 3): 1j * r3 / r5},
    ('phi', -3): {('x', -1): 1j / r20, ('x', 3): -1j * r5 / r12, ('y', -1): 1 / r20, ('y', 3): r5 / r12,
                  ('z', -3): 1j / r15},
    ('phi', -1): {('x', -3): 1j / r20, ('x', 1): -1j * r3 / r20, ('y', -3): -1 / r20, ('y', 1): -r3 / r20,
                  ('z', -1): -1j * r3 / r5},
    ('phi', 1): {('x', -1): -1j * r3 / r20, ('x', 3): 1j / r20, ('y', -1): r3 / r20, ('y', 3): 1 / r20,
                 ('z', 1): 1j * r3 / r5},
    ('phi', 3): {('x', -3): -1j * r5 / r12, ('x', 1): 1j / r20, ('y', -3): -r5 / r12, ('y', 1): -1 / r20,
                 ('z', 3): -1j / r15},
}
K5 = {
    ('psi', -3): {('yz', -1): 2j / r15, ('yz', 3): 1j / r5, ('zx', -1): -2 / r15, ('zx', 3): 1 / r5,
                  ('xy', 1): 1j / r15},
    ('psi', -1): {('yz', 1): -1j / r5, ('zx', 1): 1 / r5, ('xy', 3): -1j * r3 / r5},
    ('psi', 1): {('yz', -1): -1j / r5, ('zx', -1): -1 / r5, ('xy', -3): 1j * r3 / r5},
    ('psi', 3): {('yz', -3): 1j / r5, ('yz', 1): 2j / r15, ('zx', -3): -1 / r5, ('zx', 1): 2 / r15,
                 ('xy', -1): -1j / r15},
    ('phi', -3): {('yz', -1): -1j * r3 / r20, ('yz', 3): 1j / r20, ('zx', -1): r3 / r20, ('zx', 3): 1 / r20,
                  ('xy', 1): 1j * r3 / r5},
    ('phi', -1): {('yz', -3): 1j * r5 / r12, ('yz', 1): -1j / r20, ('zx', -3): r5 / r12, ('zx', 1): 1 / r20,
                  ('xy', 3): 1j / r15},
    ('phi', 1): {('yz', -1): -1j / r20, ('yz', 3): 1j * r5 / r12, ('zx', -1): -1 / r20, ('zx', 3): -r5 / r12,
                 ('xy', -3): -1j / r15},
    ('phi', 3): {('yz', -3): 1j / r20, ('yz', 1): -1j * r3 / r20, ('zx', -3): -1 / r20, ('zx', 1): -r3 / r20,
                 ('xy', -1): -1j * r3 / r5},
}
row_ok = all(abs(sum(abs(c) ** 2 for c in K[r].values()) - 1) < 1e-12 for K in (K4, K5) for r in K)

def ket(n, m2):
    """|n/2, m> in V n (coordinates), m2 = 2m."""
    k = (n - m2) // 2
    v = [0] * (n + 1)
    v[k] = 1 / math.sqrt(math.factorial(n - k) * math.factorial(k))
    return v

PX = [-0.5, 0, 0.5]           # (y^2 - x^2)/2
PY = [0.5j, 0, 0.5j]          # i (x^2 + y^2)/2
PZ = [0, 1, 0]                # xy
VEC = {'x': PX, 'y': PY, 'z': PZ}
bT2_4 = trv_mat(2, pA2, 2)[0]

def t2_coords(a, b):
    """The quadratic a b (a, b in x, y, z) as a vector of T2 = V 2: the product in V 4, pulled back along bT2_4."""
    prod = vec(pmul(poly(VEC[a], 2), poly(VEC[b], 2)), 4)
    # solve bT2_4 c = prod (3 unknowns, exact)
    Mt = [[sum(bT2_4[r][i].conjugate() * bT2_4[r][j] for r in range(5)) for j in range(3)] for i in range(3)]
    rh = [sum(bT2_4[r][i].conjugate() * prod[r] for r in range(5)) for i in range(3)]
    c = matvec(inverse(Mt), rh)
    assert vclose(matvec(bT2_4, c), prod), "not in the T2 part of spin 2"
    return c

T5 = {'yz': t2_coords('y', 'z'), 'zx': t2_coords('z', 'x'), 'xy': t2_coords('x', 'y')}

def koster_b(K, copy, Tvec):
    """The map U -> U (x) T of a copy, in our coordinates (monomials x^(3-k) y^k of V 3)."""
    colsb = []
    for k in range(4):
        m2 = 3 - 2 * k
        scale = math.sqrt(math.factorial(3 - k) * math.factorial(k))     # x^(3-k) y^k = scale |3/2, m>
        w = [0] * 12
        for (a, mp2), c in K[(copy, m2)].items():
            for i, ui in enumerate(ket(3, mp2)):
                for j, tj in enumerate(Tvec[a]):
                    w[i * 3 + j] += scale * c * ui * tj
        colsb.append(w)
    return from_cols(colsb)

def is_comm(b, tw):
    return all(close(matmul(b, R(M, 3)), matmul(rep_W(M, 2, tw), b)) for M in (C4, C3))

kb4 = {c: koster_b(K4, c, VEC) for c in ('psi', 'phi')}
kb5 = {c: koster_b(K5, c, T5) for c in ('psi', 'phi')}
k_comm = all(is_comm(b, False) for b in kb4.values()) and all(is_comm(b, True) for b in kb5.values())
print(f"Koster Table 83: rows normalized {row_ok};  psi^8, phi^8 of Gamma_4 x Gamma_8 and Gamma_5 x Gamma_8 are "
      f"intertwiners of our O* (basis |3/2 m>, x y z): {k_comm}")

def tri_from_b(b):
    """F(u1, t, u3) = (B_U x B_T)(u1 (x) t, b(u3)), a trilinear form on U x T x U."""
    F = []
    for k1 in range(4):
        for kt in range(3):
            for k3 in range(4):
                w = matvec(b, basis(3, k3))
                F.append(sum(w[i * 3 + j] * form(3, basis(3, k1), basis(3, i)) * form(2, basis(2, kt), basis(2, j))
                             for i in range(4) for j in range(3)))
    return F

def compare(name, kb, ref, leanb):
    print(f"{name}:")
    out = {}
    for c in ('psi', 'phi'):
        F = normalize(tri_from_b(kb[c]))
        cd = express(F, [F_ for _, F_ in ref])
        out[c] = cd
        print(f"  Koster {c}^8: {sym_type(F, 2)};  in the DHS basis "
              f"({', '.join(f'{x.real:+.6f}{x.imag:+.6f}i' for x in cd)})")
    Lb = [normalize(tri_from_b(b)) for b in leanb]
    outL = []
    for c in ('psi', 'phi'):
        cl = express(normalize(tri_from_b(kb[c])), Lb)
        outL.append(cl)
        print(f"  Koster {c}^8 in the Lean basis ({', '.join(f'{x.real:+.6f}{x.imag:+.6f}i' for x in cl)})")
    return out, outL

lean_b_t1 = [b for lab, x, b in DUs(2) if x == 'u']
lean_b_t2 = [b for lab, x, b in DUt(2) if x == 'u']
kc1, kl1 = compare("U T1 U, Koster", kb4, dhs['t1'], lean_b_t1)
kc2, kl2 = compare("U T2 U, Koster", kb5, dhs['t2'], lean_b_t2)
k_t2_dhs = diagonal_up_to_order([kc2['psi'], kc2['phi']])
k_t1_dhs = diagonal_up_to_order([kc1['psi'], kc1['phi']])
k_lean = diagonal_up_to_order(kl1) and diagonal_up_to_order(kl2)
print(f"Koster's separation is DHS's: U T1 U {k_t1_dhs}, U T2 U {k_t2_dhs};  "
      f"Koster's separation is Lean's (both triples): {k_lean}")

# ---------------------------------------------------------------- 6. Butler (1981), pp. 76-77
# Butler separates (3/2 3/2 1~) = U U T2 by permutational symmetry (as DHS), and (3/2 3/2 1) = U U T1 by carrying
# that separation over with the tilde map (x A2), his Eq. (3.5.8). Here: the DHS forms G on U x T2 x U carried to
# U x T1 x U by an isomorphism U -> chi (x) U on the first slot (the inverse of tU): F(u1, t, u3) = G(tU^-1 u1, t, u3).
tUi = inverse(tU)

def carry(G):
    idx = lambda k1, kt, k3: (k1 * 3 + kt) * 4 + k3
    out = []
    for k1 in range(4):
        col = [tUi[i][k1] for i in range(4)]          # tU^-1 applied to the basis vector k1
        for kt in range(3):
            for k3 in range(4):
                out.append(sum(col[i] * G[idx(i, kt, k3)] for i in range(4)))
    return out

butler_t1 = [(lab, normalize(carry(G))) for lab, G in dhs['t2']]
inv_ok = True
for lab, F in butler_t1:
    for M in (C4, C3):
        # invariance of the carried form on U x T1 x U
        gF = []
        RU, RT = R(M, 3), R(M, 2)
        for k1 in range(4):
            for kt in range(3):
                for k3 in range(4):
                    gF.append(sum(RU[i][k1] * RT[j][kt] * RU[l][k3] * F[(i * 3 + j) * 4 + l]
                                  for i in range(4) for j in range(3) for l in range(4)))
        inv_ok = inv_ok and vclose(gF, F)
print("U T1 U, Butler (carried from the DHS separation of U T2 U):")
CB = []
for lab, F in butler_t1:
    c = express(F, [F_ for _, F_ in dhs['t1']])
    CB.append(c)
    print(f"  from the T2 of j = {lab[0]}/2: {sym_type(F, 2)};  in the DHS = Lean basis "
          f"({', '.join(f'{x.real:+.6f}{x.imag:+.6f}i' for x in c)})")
butler_rot = (abs(abs(CB[0][0]) - 1 / math.sqrt(5)) < 1e-8 and abs(abs(CB[0][1]) - 2 / math.sqrt(5)) < 1e-8 and
              abs(abs(CB[1][0]) - 2 / math.sqrt(5)) < 1e-8 and abs(abs(CB[1][1]) - 1 / math.sqrt(5)) < 1e-8)
print(f"the carried forms are invariant: {inv_ok};  Butler's U T1 U is rotated from Lean's (= DHS, Koster) by "
      f"entries 1/sqrt5, 2/sqrt5 (tan = 2): {butler_rot}")

# ---------------------------------------------------------------- 7. spin-orbit coupling within a quartet term
# Within a term 4T (spin 3/2 = U, orbital T), the spin-orbit coupling is a multiple of sum_a S_a (x) L_a on
# U (x) T (Wigner-Eckart; for T2 = chi (x) T1 the same matrices). Its block on the two U of U (x) T is a 2 x 2
# matrix in each multiplicity separation; DHS V (p. 423-424) report: diagonal for the 4T1 terms in their (and
# Griffith's) separation, for 4T2 diagonal for Griffith but not with the symmetric/antisymmetric separation, and
# Butler's leads to a non-diagonal matrix for 4T1.
def jmats(n):
    """S_x, S_y, S_z on V n: J+ = x d/dy, J- = y d/dx, Jz = (x d/dx - y d/dy)/2."""
    def mat(op):
        return from_cols([vec(op(mono(n, k)), n) for k in range(n + 1)])
    Jp = mat(lambda p: pmul({(1, 0): 1}, dy(p)))
    Jm = mat(lambda p: pmul({(0, 1): 1}, dx(p)))
    Jz = mat(lambda p: padd(pscal(0.5, pmul({(1, 0): 1}, dx(p))), pscal(-0.5, pmul({(0, 1): 1}, dy(p)))))
    Jx = [[(a + b) / 2 for a, b in zip(r1, r2)] for r1, r2 in zip(Jp, Jm)]
    Jy = [[(a - b) / 2j for a, b in zip(r1, r2)] for r1, r2 in zip(Jp, Jm)]
    return [Jx, Jy, Jz]

S3, L2 = jmats(3), jmats(2)
SO = [[sum(kron(S3[a], L2[a])[i][j] for a in range(3)) for j in range(12)] for i in range(12)]
so_comm = all(close(matmul(SO, rep_W(M, 2, tw)), matmul(rep_W(M, 2, tw), SO)) for M in (C4, C3) for tw in (False, True))

GW = [[(1 / (math.comb(3, i // 3) * math.comb(2, i % 3)) if i == j else 0) for j in range(12)] for i in range(12)]
GU = [1 / math.comb(3, k) for k in range(4)]

def hs(b1, b2, A=None):
    """sum over an orthonormal basis u_k of U of <b1 u_k, A b2 u_k> (invariant metrics)."""
    tot = 0
    for k in range(4):
        u = [0] * 4; u[k] = 1 / math.sqrt(GU[k])
        w1 = matvec(b1, u); w2 = matvec(b2, u)
        if A is not None: w2 = matvec(A, w2)
        tot += sum(GW[i][i] * w1[i].conjugate() * w2[i] for i in range(12))
    return tot

def b_from_form(F):
    """The map U -> U (x) T of a trilinear form F(u1, t, u3) = (B_U x B_T)(u1 (x) t, b(u3))."""
    Bmat = [[form(3, basis(3, k1), basis(3, i)) * form(2, basis(2, kt), basis(2, j))
             for i in range(4) for j in range(3)] for k1 in range(4) for kt in range(3)]
    Bi = inverse(Bmat)
    colsb = []
    for k3 in range(4):
        rhs = [F[(k1 * 3 + kt) * 4 + k3] for k1 in range(4) for kt in range(3)]
        colsb.append(matvec(Bi, rhs))
    return from_cols(colsb)

def so_block(bs):
    """The 2 x 2 spin-orbit block in the orthonormalized pair bs (checked orthogonal)."""
    n = [math.sqrt(hs(b, b).real) for b in bs]
    bs = [[[x / n[i] for x in row] for row in b] for i, b in enumerate(bs)]
    assert abs(hs(bs[0], bs[1])) < 1e-8, "the pair is not orthogonal"
    return [[hs(bs[i], bs[j], SO) / 4 for j in range(2)] for i in range(2)]

def diag(Mx):
    return abs(Mx[0][1]) < 1e-8 and abs(Mx[1][0]) < 1e-8

seps = {
    'Lean = Koster = Griffith, 4T1': [b for _, _, b in [m for m in DUs(2) if m[1] == 'u']],
    'Lean = Koster = Griffith, 4T2': [b for _, _, b in [m for m in DUt(2) if m[1] == 'u']],
    'Koster (table), 4T1': [kb4['psi'], kb4['phi']],
    'Koster (table), 4T2': [kb5['psi'], kb5['phi']],
    'DHS, 4T1': [b_from_form(F) for _, F in dhs['t1']],
    'DHS, 4T2': [b_from_form(F) for _, F in dhs['t2']],
    'Butler, 4T1': [b_from_form(F) for _, F in butler_t1],
}
so_diag = {}
print(f"spin-orbit sum_a S_a L_a on U (x) T commutes with O* (T1 and T2): {so_comm}")
for name, bs in seps.items():
    Mx = so_block(bs)
    so_diag[name] = diag(Mx)
    ev = ", ".join(f"{Mx[i][j].real:+.4f}" for i in range(2) for j in range(2))
    print(f"  {name:32s}: U block ({ev});  diagonal: {so_diag[name]}")
so_expected = (so_diag['Lean = Koster = Griffith, 4T1'] and so_diag['Lean = Koster = Griffith, 4T2'] and
               so_diag['Koster (table), 4T1'] and so_diag['Koster (table), 4T2'] and so_diag['DHS, 4T1'] and
               not so_diag['DHS, 4T2'] and not so_diag['Butler, 4T1'])
print(f"as stated by DHS V (4T1 diagonal for DHS and Griffith; 4T2 not diagonal with the symmetric separation; "
      f"Butler's 4T1 not diagonal): {so_expected}")

# ---------------------------------------------------------------- controls
f8_bad = {(8, 0): 1, (0, 8): 1}
ctrl1 = 0 if close(matmul(trv_mat(3, f8_bad, 3)[0], R(C3, 3)), matmul(R(C3, 5), trv_mat(3, f8_bad, 3)[0])) else 1
ctrl2 = check_b('t1', trv_mat(2, pA2, 2)[0], lambda M: R(M, 4), lambda v: vec(Tp(poly(v, 4)), 4))
print(f"control: x^8 + y^8 in place of x^8 + 14 x^4 y^4 + y^8 breaks the commutation with C3: {bool(ctrl1)};  "
      f"(v, xy(x^4 - y^4))_2 from T1 (no twist by chi) into spin 2: bad {ctrl2}")

assert order == 48 and irr_bad == 0 and sumsq == 48
assert comm_bad == 0 and ue_bad == 0 and incomplete == 0 and mbad == 0 and ext_ok
exact_rot = (abs(abs(C2[0][0]) - 1 / math.sqrt(5)) < 1e-8 and abs(abs(C2[0][1]) - 2 / math.sqrt(5)) < 1e-8 and
             abs(abs(C2[1][0]) - 2 / math.sqrt(5)) < 1e-8 and abs(abs(C2[1][1]) - 1 / math.sqrt(5)) < 1e-8)
print(f"U T2 U: the rotation from the DHS lines to the Lean lines has entries of size 1/sqrt5, 2/sqrt5 "
      f"(tan = 2): {exact_rot}")
assert dhs_orth and t1_same and not t2_same and exact_rot and max(lean_orth) < 1e-8
assert ctrl1 == 1 and ctrl2 > 0
assert row_ok and k_comm and k_lean and k_t1_dhs and not k_t2_dhs
assert inv_ok and butler_rot
assert so_comm and so_expected
# control for the transcription: the misprinted entry sqrt5/sqrt20 breaks the commutation
K5[('phi', -1)][('zx', -3)] = r5 / r20
ctrl3 = is_comm(koster_b(K5, 'phi', T5), True)
print(f"control: with the scan's sqrt5/sqrt20 the map phi^8 of Gamma_5 x Gamma_8 intertwines: {ctrl3}")
assert not ctrl3

# ---------------------------------------------------------------- 8. why tan = 2, and why the same angle three times
# All the forms on U x T2 x U are SU(2) coupling trees of four legs, spins 3/2 (u1), 1 (t), 3 (the A2 vector pA2 =
# xy(x^4 - y^4)) and 3/2 (u3), evaluated at the fixed pA2: Lean's line j is ((u1 t)_j pA2)_{3/2} u3 (`DUt`: tU =
# (., pA2)_3), DHS's line j' is (u1 u3)_{j'} (t pA2)_{j'} (T2 in spin 2 and 3 as (t, pA2)_2, (t, pA2)_1). The change
# of tree is the SU(2) 6j symbol, so the overlap matrix should be sqrt((2j+1)(2j'+1)) {3/2 1 j; 3 3/2 j'}; the
# triangle conditions leave exactly j = 3/2, 5/2 and j' = 2, 3, a 2 x 2 orthogonal block, with |entries| 1/sqrt5,
# 2/sqrt5. Butler's U T1 U lines are the DHS lines carried by tU^-1 on the first slot (section 6); the carry composed
# with the exchange u1 <-> u3 is -1 on the Lean lines, so (both being isometries and the exchange fixing the DHS
# lines) Butler's angle on U T1 U is the DHS angle on U T2 U.
def sixj(j1, j2, j3, j4, j5, j6):
    """SU(2) 6j symbol {j1 j2 j3; j4 j5 j6}, Racah's formula (floats; arguments half-integers)."""
    f = lambda x: math.factorial(round(x))
    def delta(a, b, c):
        return f(a + b - c) * f(a - b + c) * f(-a + b + c) / f(a + b + c + 1)
    for a, b, c in ((j1, j2, j3), (j1, j5, j6), (j4, j2, j6), (j4, j5, j3)):
        if c > a + b or c < abs(a - b) or abs((a + b + c) - round(a + b + c)) > 1e-9:
            return 0.0
    pre = math.sqrt(delta(j1, j2, j3) * delta(j1, j5, j6) * delta(j4, j2, j6) * delta(j4, j5, j3))
    lo = round(max(j1 + j2 + j3, j1 + j5 + j6, j4 + j2 + j6, j4 + j5 + j3))
    hi = round(min(j1 + j2 + j4 + j5, j2 + j3 + j5 + j6, j3 + j1 + j6 + j4))
    return pre * sum((-1) ** t * f(t + 1) / (f(t - j1 - j2 - j3) * f(t - j1 - j5 - j6) * f(t - j4 - j2 - j6)
                     * f(t - j4 - j5 - j3) * f(j1 + j2 + j4 + j5 - t) * f(j2 + j3 + j5 + j6 - t)
                     * f(j3 + j1 + j6 + j4 - t)) for t in range(lo, hi + 1))

def sixj_block(j4):
    """sqrt((2j+1)(2j'+1)) {3/2 1 j; j4 3/2 j'} for the labels (N = 2j) of lean_t2 and (N = 2j') of dhs['t2']."""
    return [[math.sqrt((N + 1) * (Np + 1)) * sixj(1.5, 1, N / 2, j4, 1.5, Np / 2) for (Np, _), _ in dhs['t2']]
            for (N, _), _ in lean_t2]

OV = [[inner(F, H) for _, H in dhs['t2']] for _, F in lean_t2]
SJ = sixj_block(3)
def same_up_to_line_signs(A, B):
    """A = D1 B D2 with D1, D2 diagonal of signs (each line is fixed only up to sign): equal absolute values and
    equal sign-invariant product A00 A11 / (A01 A10)."""
    if any(abs(abs(A[i][k]) - abs(B[i][k])) > 1e-8 for i in range(2) for k in range(2)):
        return False
    return abs(A[0][0] * A[1][1] * B[0][1] * B[1][0] - B[0][0] * B[1][1] * A[0][1] * A[1][0]) < 1e-8

ov_6j = same_up_to_line_signs(OV, SJ)
rest = max(abs(sixj(1.5, 1, N / 2, 3, 1.5, jp)) for (N, _), _ in lean_t2 for jp in (0, 1, 4))
print(f"U T2 U: the overlaps <Lean j, DHS j'> are the SU(2) 6j sqrt((2j+1)(2j'+1)) {{3/2 1 j; 3 3/2 j'}} "
      f"(up to the sign of each line): {ov_6j};  6j with j' = 0, 1, 4 vanish: {rest < 1e-12};  "
      f"(2j+1)(2j'+1) {{3/2 1 3/2; 3 3/2 2}}^2 = {20 * sixj(1.5, 1, 1.5, 3, 1.5, 2) ** 2:.12f} (= 1/5)")
XL = [express(swap13(F, 2), [F_ for _, F_ in lean_t2]) for _, F in lean_t2]
CL = [express(normalize(carry(F)), [F_ for _, F_ in lean_t1]) for _, F in lean_t2]
# carry o exchange on the Lean U T2 U line i: sum_k XL[i][k] * carry(line k), in the Lean U T1 U basis
CX = [[sum(XL[i][k] * CL[k][l] for k in range(2)) for l in range(2)] for i in range(2)]
cx_minus = all(abs(CX[i][l] - (-1 if i == l else 0)) < 1e-8 for i in range(2) for l in range(2))
carry_iso = all(abs(sum(CL[i][l].conjugate() * CL[k][l] for l in range(2)) - (1 if i == k else 0)) < 1e-8
                for i in range(2) for k in range(2))
print(f"the carry tU^-1 (Butler's tilde map) is an isometry between the U T2 U and U T1 U forms: {carry_iso};  "
      f"carry o exchange is -1 on the Lean lines: {cx_minus}")
# control: the A2 leg as spin 2 (the wrong spin) does not give the overlaps
SJw = sixj_block(2)
ctrl4 = same_up_to_line_signs(OV, SJw)
print(f"control: with spin 2 in place of 3 for the A2 leg the 6j matches the overlaps: {ctrl4}")
assert ov_6j and rest < 1e-12 and abs(20 * sixj(1.5, 1, 1.5, 3, 1.5, 2) ** 2 - 0.2) < 1e-12
assert carry_iso and cx_minus and not ctrl4
