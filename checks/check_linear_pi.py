# Linear molecules (LeanFS stage 169, L1, `LinPi`), standard library only.
# A. The spin-orbital shell E_{2L} (x) E_1 (`ρπ`, four spin-orbitals) with the forms of `LinPi`: the Hermitian form hS,
#    beta_t(u, w) = hS(T u, w) (`βS`, `βπ`), the dual basis bs_i = T^-1 e_i (`bsπ`). Checked: beta is antisymmetric and
#    invariant, bs is dual, Lambda L|0> = -8 |0> and extForm(L|0>, L|0>) = 8 (`senQ_pi`, c^2 = 2(d + 1)(A - 2d) = 8),
#    L|0> is the channel 0+, and the primitive states of two electrons (ker Lambda) are 0+, E_2, E_{4L} (pi^2: the
#    states 3Sigma-, 1Sigma+, 1Delta in the double group). Control: with spin E_2 (T^2 = +1) beta is symmetric and
#    L|0> = 0.
# B. The 9-Gamma of `sysLin` (`nine`, gauge matrix from (12)(34) to (13)(24)) computed directly from the matrices of
#    bMap and its inverse, against `nine_sum` with the closed forms recL_lin, recW_lin, swap_lin of `LinSix`, for all
#    quadruples of the channels 0+, 0-, E_1..E_4. Control: one sign of cB changed in recL_lin breaks some entries.
# Usage: python3 check_linear_pi.py
import cmath
import itertools
import os
from functools import lru_cache

HERE = os.path.dirname(os.path.abspath(__file__))
FAIL = []


def report(label, ok, detail=""):
    print(("ok   " if ok else "FAIL ") + label + (": " + detail if detail else ""))
    if not ok:
        FAIL.append(label)


# ---------------------------------------------------------------- A. the shell E_M (x) E_1
def kron(A, B):
    return [[a * b for a in ra for b in rb] for ra in A for rb in B]


def mv(A, v):
    return [sum(a * x for a, x in zip(row, v)) for row in A]


def Kmat(m):          # flip (0, -1; 1, 0) on E_m, and T = K o conj
    return [[0, (-1) ** m], [1, 0]]


def rot(m, z):
    return [[z ** m, 0], [0, z.conjugate() ** m]]


def shell(M, s):
    """The shell E_M (x) E_s: K (flip and T = K conj), the form matrix B (beta(u, w) = u^T B w), weights."""
    K = kron(Kmat(M), Kmat(s))
    B = [list(c) for c in zip(*K)]                  # beta(u, w) = hS(K conj u, w) = u^T K^T w
    wts = [a + b for a in (M, -M) for b in (s, -s)]
    return K, B, wts


PAIRS = [(i, j) for i in range(4) for j in range(4) if i < j]


def wedge(u, w):
    return [u[i] * w[j] - u[j] * w[i] for i, j in PAIRS]


def ext2(G):          # G on the pairs
    return [[G[i][k] * G[j][l] - G[i][l] * G[j][k] for k, l in PAIRS] for i, j in PAIRS]


def form2(B, X, Y):
    return sum(X[p] * Y[q] * (B[i][k] * B[j][l] - B[i][l] * B[j][k])
               for p, (i, j) in enumerate(PAIRS) for q, (k, l) in enumerate(PAIRS))


def lam(B, bs, X):
    """Lambda on two electrons: sum_j iw(e_j) iw(bs_j) on the pair basis, then linear in X."""
    beta = lambda u, w: sum(u[a] * B[a][b] * w[b] for a in range(4) for b in range(4))
    e = [[1 if a == i else 0 for a in range(4)] for i in range(4)]
    tot = 0
    for p, (i, j) in enumerate(PAIRS):
        u1, u2 = e[i], e[j]
        tot += X[p] * sum(beta(bs[k], u1) * beta(e[k], u2) - beta(bs[k], u2) * beta(e[k], u1) for k in range(4))
    return tot


def null_space(rows, n, tol=1e-10):
    """Basis of {x : r . x = 0 for r in rows} (complex), by elimination."""
    A = [r[:] for r in rows]
    piv, r0 = [], 0
    for c in range(n):
        p = max(range(r0, len(A)), key=lambda r: abs(A[r][c]), default=None)
        if p is None or abs(A[p][c]) < tol:
            continue
        A[r0], A[p] = A[p], A[r0]
        pv = A[r0][c]
        A[r0] = [x / pv for x in A[r0]]
        for r in range(len(A)):
            if r != r0 and abs(A[r][c]) > 0:
                f = A[r][c]
                A[r] = [x - f * y for x, y in zip(A[r], A[r0])]
        piv.append(c)
        r0 += 1
        if r0 == len(A):
            break
    free = [c for c in range(n) if c not in piv]
    out = []
    for f in free:
        v = [0j] * n
        v[f] = 1
        for r, c in enumerate(piv):
            v[c] = -A[r][f]
        out.append(v)
    return out


def chan_of(w2, flip_eig):
    return ('0+' if abs(flip_eig - 1) < 1e-9 else '0-') if w2 == 0 else f'E_{abs(w2)}'


def check_shell(Lam, s=1, control=False):
    M = 2 * Lam
    K, B, wts = shell(M, s)
    n = 4
    e = [[1 if a == i else 0 for a in range(n)] for i in range(n)]
    Ti = lambda v: [-(x.conjugate() if isinstance(x, complex) else x) for x in mv(K, v)]   # T^-1 = -T if T^2 = -1
    if control:
        Ti = lambda v: mv(K, v)                                                          # T^-1 = T if T^2 = +1
    bs = [Ti(e[i]) for i in range(n)]
    beta = lambda u, w: sum(u[a] * B[a][b] * w[b] for a in range(n) for b in range(n))
    anti = max(abs(B[i][j] + B[j][i]) for i in range(n) for j in range(n))
    dual = max(abs(beta(bs[i], e[j]) - (1 if i == j else 0)) for i in range(n) for j in range(n))
    z = cmath.exp(0.37j)
    R = kron(rot(M, z), rot(s, z))
    inv_rot = max(abs(sum(R[a][i] * B[a][b] * R[b][j] for a in range(n) for b in range(n)) - B[i][j])
                  for i in range(n) for j in range(n))
    inv_flip = max(abs(sum(K[a][i] * B[a][b] * K[b][j] for a in range(n) for b in range(n)) - B[i][j])
                   for i in range(n) for j in range(n))
    L0 = [0j] * len(PAIRS)
    for i in range(n):
        L0 = [x + y for x, y in zip(L0, wedge(e[i], bs[i]))]
    if control:
        return anti, max(abs(x) for x in L0)
    lamL = lam(B, bs, L0)
    nrm = form2(B, L0, L0)
    F2 = ext2(K)
    flipL = max(abs(x - y) for x, y in zip(mv(F2, L0), L0))
    TL = max(abs(x.conjugate() - y) for x, y in zip(mv(F2, L0), L0))     # T = K conj, L0 real
    # primitive: ker Lambda, by weights
    lrow = [lam(B, bs, [1 if q == p else 0 for q in range(len(PAIRS))]) for p in range(len(PAIRS))]
    prim = null_space([lrow], len(PAIRS))
    w2 = {p: wts[i] + wts[j] for p, (i, j) in enumerate(PAIRS)}
    chans = []
    for W in sorted({w for w in w2.values()}):
        if W < 0:
            continue
        rows = [lrow] + [[1 if q == p else 0 for q in range(len(PAIRS))] for p in w2 if w2[p] != W]
        sub = null_space(rows, len(PAIRS))
        for v in sub:
            fv = mv(F2, v)
            k = next(p for p in range(len(PAIRS)) if abs(v[p]) > 1e-9)
            chans.append(chan_of(W, fv[k] / v[k]) if W == 0 else chan_of(W, 0))
    return dict(anti=anti, dual=dual, inv=max(inv_rot, inv_flip), lamL=lamL, nrm=nrm, flipL=flipL, TL=TL,
                nprim=len(prim), chans=sorted(chans))


for Lam in (1, 2, 3):
    r = check_shell(Lam)
    ok = (r['anti'] < 1e-12 and r['dual'] < 1e-12 and r['inv'] < 1e-12 and abs(r['lamL'] + 8) < 1e-12
          and abs(r['nrm'] - 8) < 1e-12 and r['flipL'] < 1e-12 and r['TL'] < 1e-12 and r['nprim'] == 5
          and r['chans'] == sorted(['0+', 'E_2', f'E_{4 * Lam}']))
    report(f"Lambda = {Lam}: beta antisymmetric, invariant, bs dual; Lambda L|0> = -8, extForm(L|0>, L|0>) = 8, "
           f"L|0> is 0+", ok, f"primitive of two electrons: {r['chans']} (dim {r['nprim']})")
anti_c, L0_c = check_shell(1, s=2, control=True)
report("control: spin E_2 (T^2 = +1): beta symmetric and L|0> = 0", anti_c > 0.5 and L0_c < 1e-12,
       f"max |B + B^T| = {anti_c}, |L|0>| = {L0_c}")

# ---------------------------------------------------------------- B. the 9-Gamma of sysLin
# the matrices of bMap and its inverse, and the formulas of LinSix, from check_linear_six.py (definitions only)
src = open(os.path.join(HERE, 'check_linear_six.py'), encoding='utf-8').read()
ns = {}
exec(src[:src.index('# ---------------------------------------------------------------- 1.')], ns)
s2 = src[src.index('# ---------------------------------------------------------------- 2.'):src.index('nL = badL')]
exec(s2, ns)
dim, chans_, Bm, Am = ns['dim'], ns['chans'], ns['Bm'], ns['Am']
recL_f, recW_f, swap_f = ns['recL_formula'], ns['recW_formula'], ns['swap_formula']


def mm(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def real(c):
    assert c != 'bad' and abs(c.imag) < 1e-9, c
    return c.real


@lru_cache(maxsize=None)
def kL(e, x, y, x1, z0, z, flip=False):
    return real(recL_f(e, x, y, x1, z0, z, flip))


@lru_cache(maxsize=None)
def kW(e1, e2, pi, z0, z1, z):
    return real(recW_f(e1, e2, pi, z0, z1, z))


@lru_cache(maxsize=None)
def kS(x, y, z):
    return real(swap_f(x, y, z))


def nine_direct(e1, e2, e3, e4, u):
    D = dim
    d1, d2, d3, d4 = D(e1), D(e2), D(e3), D(e4)
    perm = [((i1 * d3 + i3) * d2 + i2) * d4 + i4 for i1 in range(d1) for i2 in range(d2) for i3 in range(d3)
            for i4 in range(d4)]
    TaB, TbA = {}, {}
    for x in chans_(e1, e2):
        for z in chans_(e3, e4):
            if u not in chans_(x, z):
                continue
            Bt, Br, Bs = Bm(x, z, u), Bm(e1, e2, x), Bm(e3, e4, z)
            cols = []
            for j in range(D(u)):
                N = [[Bt[i * D(z) + k][j] for k in range(D(z))] for i in range(D(x))]
                cols.append([v for row in mm(mm(Br, N), [list(c) for c in zip(*Bs)]) for v in row])
            TaB[(x, z)] = cols
    for x in chans_(e1, e3):
        for z in chans_(e2, e4):
            if u not in chans_(x, z):
                continue
            At, Ar, As = Am(x, z, u), Am(e1, e3, x), Am(e2, e4, z)
            rows = []
            for i in range(D(u)):
                R = [[At[i][k * D(z) + l] for l in range(D(z))] for k in range(D(x))]
                w = [v for row in mm(mm([list(c) for c in zip(*Ar)], R), As) for v in row]
                rows.append([w[p] for p in perm])
            TbA[(x, z)] = rows
    out = {}
    for l2 in TbA:
        for l1 in TaB:
            # the entry is a multiple of the identity on X u: check, then read it off
            G = [[sum(p * q for p, q in zip(TbA[l2][i], TaB[l1][j])) for j in range(D(u))] for i in range(D(u))]
            c = G[0][0]
            assert all(abs(G[i][j] - (c if i == j else 0)) < 1e-9 for i in range(D(u)) for j in range(D(u)))
            out[(l2, l1)] = real(complex(c))
    return out


def nine_lean(e1, e2, e3, e4, u, l2, l1, flip=False):
    (x1, z1), (x, z) = l2, l1
    tot = 0.0
    for y in set(chans_(x1, e2)) & set(chans_(x, e3)):
        if u not in chans_(y, e4):
            continue
        W1 = kW(x1, e2, y, e4, z1, u)
        k1 = kL(x, e3, e4, y, z, u, flip)
        for w in chans_(e2, e3):
            if y not in chans_(e1, w):
                continue
            tot += W1 * kL(e1, e3, e2, x1, w, y) * kS(e2, e3, w) * kW(e1, e2, x, e3, w, y) * k1
    return tot


chs = [('p',), ('m',)] + [('e', m) for m in range(1, 5)]
n9 = bad9 = ctrl = nz = 0
vals = set()
for quad in itertools.product(chs, repeat=4):
    us = set()
    for x in chans_(quad[0], quad[1]):
        for z in chans_(quad[2], quad[3]):
            us |= set(chans_(x, z))
    for u in sorted(us):
        N = nine_direct(*quad, u)
        for (l2, l1), v in N.items():
            n9 += 1
            if abs(v - nine_lean(*quad, u, l2, l1)) > 1e-9:
                bad9 += 1
            if abs(v) > 1e-12:
                nz += 1
            vals.add(round(abs(v), 6))
            try:
                if abs(v - nine_lean(*quad, u, l2, l1, flip=True)) > 1e-9:
                    ctrl += 1
            except AssertionError:      # the changed table is not even consistent: the control fails too
                ctrl += 1
report("9-Gamma of sysLin: nine_sum with recL_lin, recW_lin, swap_lin against the direct gauge matrix",
       bad9 == 0, f"{n9} entries ({nz} nonzero) over {len(chs) ** 4} quadruples of 0+, 0-, E_1..E_4, bad {bad9}")
print("  values |9-Gamma|:", sorted(vals))
report("control: one sign of cB changed in recL_lin: entries of the 9-Gamma that fail", ctrl > 0, str(ctrl))
print("FAIL" if FAIL else "all checks passed")
assert not FAIL
