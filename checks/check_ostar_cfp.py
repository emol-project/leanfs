"""Numerical check of fractional parentage with multiplicity for the shell U^n of O* (LeanFS: GramMult, GramCfp,
GramON, HermPos, OStarHerm, OStarON; main theorem `OStar.cfp_U`).

Everything is built in random conventions, as in the theorems (any `Decomp`, any couplings K):
  1. couplings X_J -> W commuting with O* and with time reversal T are found as the fixed points of
     b -> T_W conj(b) T_J^(-1) in the intertwiners (random real gauge);
  2. `gram_mult`: H(b_r u, b_s w) = M_rs h_J(u, w) with M real, symmetric, positive definite (also with multiplicity);
     control: without the condition of T the Gram matrix is not real;
  3. `exists_orthonormalH`: the gauge by M^(-1/2) (Cholesky) is orthonormal, the a-maps are the adjoints, complete;
  4. `cfp_U`: c_p(t; J0 r) from a_t o create o (1 (x) b_r) = sum_p c_p P.a_p is real and
     sum_(J0, r, p) c_p(t) c_p(s) = (k + 1) delta_ts for k = 0..3 (the forms: `hStd` on spins, on E restricted:
     diag(2, 1/6) in the basis x^4 + y^4, x^2 y^2; the Slater (det) form on wedge^k U, the product form on U (x) J0);
     control: in a non-orthonormal gauge of the couplings P the sum fails.
Standard library only. Reuses the group and channels of check_ostar.py (imported, output hidden).
"""
import contextlib
import io
import itertools
import math
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
with contextlib.redirect_stdout(io.StringIO()):
    import check_ostar as O

random.seed(7)
TOL = 1e-8
mm, kron, inverse, ident = O.matmul, O.kron, O.inverse, O.ident


def dag(A):
    return [[complex(A[i][j]).conjugate() for i in range(len(A))] for j in range(len(A[0]))]


def conjm(A):
    return [[complex(x).conjugate() for x in row] for row in A]


def add(A, B, s=1):
    return [[a + s * b for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


def scal(c, A):
    return [[c * a for a in row] for row in A]


def zeros(n, m):
    return [[0] * m for _ in range(n)]


def maxabs(A):
    return max(abs(x) for row in A for x in row)


def det(A):
    n = len(A)
    M = [list(map(complex, r)) for r in A]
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


def nullspace(rows, n):
    M = [list(map(complex, r)) for r in rows]
    piv, r = [], 0
    for c in range(n):
        p = max(range(r, len(M)), key=lambda i: abs(M[i][c]), default=None)
        if p is None or abs(M[p][c]) < 1e-9:
            continue
        M[r], M[p] = M[p], M[r]
        M[r] = [x / M[r][c] for x in M[r]]
        for i in range(len(M)):
            if i != r and abs(M[i][c]) > 0:
                f = M[i][c]
                M[i] = [x - f * y for x, y in zip(M[i], M[r])]
        piv.append(c)
        r += 1
    free = [c for c in range(n) if c not in piv]
    out = []
    for f in free:
        v = [0] * n
        v[f] = 1
        for i, c in enumerate(piv):
            v[c] = -M[i][f]
        out.append(v)
    return out


def cholesky(A):
    n = len(A)
    L = [[0.0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1):
            s = A[i][j] - sum(L[i][k] * L[j][k] for k in range(j))
            if i == j:
                if s <= 1e-12:
                    return None
                L[i][i] = math.sqrt(s)
            else:
                L[i][j] = s / L[j][j]
    return L


# ---------------------------------------------------------------- channels: forms and time reversal
def h_ch(x):
    if x == 'e':
        return [[2, 0], [0, 1 / 6]]
    n = O.SPIN[x]
    return [[(1 / math.comb(n, k) if k == l else 0) for l in range(n + 1)] for k in range(n + 1)]


def tau_ch(x):
    return ident(2) if x == 'e' else O.R(O.EPS, O.SPIN[x])


GENS = (O.C4, O.C3)
hU, tU = h_ch('u'), tau_ch('u')


def compound(A, k):
    S = list(itertools.combinations(range(len(A)), k))
    return [[det([[A[i][j] for j in t] for i in s]) for t in S] for s in S]


class Space:
    def __init__(self, rep, tau, H):
        self.rep, self.tau, self.H = rep, tau, H
        self.dim = len(H)


def wedge(k):
    return Space(lambda M: compound(O.R(M, 3), k), compound(tU, k), compound(hU, k))


def tens(x):
    return Space(lambda M: kron(O.R(M, 3), O.rho(x, M)), kron(tU, tau_ch(x)), kron(hU, h_ch(x)))


def herm(H, u, w):
    return sum(complex(a).conjugate() * H[i][j] * b for i, a in enumerate(u) for j, b in enumerate(w))


def mv(A, v):
    return O.matvec(A, v)


def rand_vec(n):
    return [complex(random.gauss(0, 1), random.gauss(0, 1)) for _ in range(n)]


def intertwiners(W, x, use_T=True):
    """A random real basis of the couplings X_x -> W commuting with O* (and with T if use_T)."""
    dW, dx = W.dim, O.DIM[x]
    rows = []
    for M in GENS:
        A, B = W.rep(M), O.rho(x, M)
        for i in range(dW):
            for l in range(dx):
                row = [0] * (dW * dx)
                for j in range(dx):
                    row[i * dx + j] += B[j][l]
                for k in range(dW):
                    row[k * dx + l] -= A[i][k]
                rows.append(row)
    ns = [[[v[i * dx + j] for j in range(dx)] for i in range(dW)] for v in nullspace(rows, dW * dx)]
    m = len(ns)
    ti = inverse(tau_ch(x))
    out = []
    for _ in range(m):
        b = zeros(dW, dx)
        for n in ns:
            b = add(b, scal(complex(random.gauss(0, 1), random.gauss(0, 1)), n))
        if use_T:
            b = add(b, mm(mm(W.tau, conjm(b)), ti))
        out.append(b)
    return out


def gram(W, x, bs):
    """`gram_mult`: M with H(b_r u, b_s w) = M_rs h(u, w); returns M and the largest deviation."""
    hx = h_ch(x)
    u, w = rand_vec(O.DIM[x]), rand_vec(O.DIM[x])
    huu = herm(hx, u, u)
    M = [[herm(W.H, mv(br, u), mv(bs_, u)) / huu for bs_ in bs] for br in bs]
    dev = max(abs(herm(W.H, mv(br, u), mv(bs_, w)) - M[r][s] * herm(hx, u, w))
              for r, br in enumerate(bs) for s, bs_ in enumerate(bs))
    return M, dev


def decomp(W, use_T=True):
    """Couplings of W into all channels, in a random gauge, then orthonormalized; checks of A1 and A3."""
    stats = {'gram_dev': 0, 'imag': 0, 'asym': 0, 'notpd': 0, 'orth': 0, 'mult': 0}
    D = {}
    for x in O.CH:
        bs = intertwiners(W, x, use_T)
        if not bs:
            continue
        stats['mult'] = max(stats['mult'], len(bs))
        M, dev = gram(W, x, bs)
        stats['gram_dev'] = max(stats['gram_dev'], dev)
        stats['imag'] = max(stats['imag'], max(abs(v.imag) for row in M for v in row))
        Mr = [[v.real for v in row] for row in M]
        stats['asym'] = max(stats['asym'], max(abs(Mr[i][j] - Mr[j][i]) for i in range(len(M)) for j in range(len(M))))
        L = cholesky(Mr)
        if L is None:
            stats['notpd'] += 1
            continue
        U = dag(inverse(L))                    # U = L^(-T): U^T M U = 1
        bo = []
        for s in range(len(bs)):
            b = zeros(W.dim, O.DIM[x])
            for r in range(len(bs)):
                b = add(b, scal(U[r][s], bs[r]))
            bo.append(b)
        Mo, _ = gram(W, x, bo)
        stats['orth'] = max(stats['orth'], maxabs(add(Mo, ident(len(bo)), -1)))
        D[x] = bo
    # the a-maps: adjoints a = h^(-1) b^dagger H
    A = {x: [mm(mm(inverse(h_ch(x)), dag(b)), W.H) for b in bo] for x, bo in D.items()}
    tot = zeros(W.dim, W.dim)
    for x in D:
        for b, a in zip(D[x], A[x]):
            tot = add(tot, mm(b, a))
    stats['complete'] = maxabs(add(tot, ident(W.dim), -1))
    stats['ab'] = max((maxabs(add(mm(A[x][r], D[x][s]), ident(O.DIM[x]) if r == s else zeros(O.DIM[x], O.DIM[x]), -1))
                       for x in D for r in range(len(D[x])) for s in range(len(D[x]))), default=0)
    return D, A, stats


def create(k):
    """U (x) wedge^k U -> wedge^(k+1) U, e_i (x) e_S -> e_i ^ e_S."""
    S0 = list(itertools.combinations(range(4), k))
    S1 = list(itertools.combinations(range(4), k + 1))
    C = zeros(len(S1), 4 * len(S0))
    for i in range(4):
        for j, s in enumerate(S0):
            if i in s:
                continue
            t = tuple(sorted(s + (i,)))
            sign = (-1) ** sum(1 for q in s if q < i)
            C[S1.index(t)][i * len(S0) + j] = sign
    return C


# ---------------------------------------------------------------- 1-3. Gram matrices and orthonormal gauges
spaces = {f'wedge^{k} U': wedge(k) for k in range(5)}
spaces.update({f'U x {x}': tens(x) for x in O.CH})
dec, worst = {}, {}
for name, W in spaces.items():
    dec[name] = decomp(W)
    for key, v in dec[name][2].items():
        worst[key] = max(worst.get(key, 0), v)
print(f"Gram matrices of random real conventions (13 spaces, largest multiplicity {worst['mult']}): "
      f"H(b_r u, b_s w) = M_rs h(u, w) dev {worst['gram_dev']:.1e};  Im M {worst['imag']:.1e};  "
      f"M - M^T {worst['asym']:.1e};  not positive definite {worst['notpd']}")
print(f"after the gauge M^(-1/2): orthonormal dev {worst['orth']:.1e};  a b = delta dev {worst['ab']:.1e};  "
      f"sum b a = 1 dev {worst['complete']:.1e}")
_, _, ctl = decomp(tens('t2'), use_T=False)
print(f"control: without time reversal the Gram matrix of U x T2 -> U (multiplicity 2) has Im M up to "
      f"{ctl['imag']:.2f} (not real)")


# ---------------------------------------------------------------- 4. fractional parentage
def cfp_sums(k, P, PA):
    D0, A0 = dec[f'wedge^{k} U'][:2]
    D1, A1 = dec[f'wedge^{k + 1} U'][:2]
    C = create(k)
    I4 = ident(4)
    worst_sum, worst_im, worst_exp = 0, 0, 0
    for J in D1:
        nt = len(D1[J])
        S = [[0] * nt for _ in range(nt)]
        for t in range(nt):
            for J0 in D0:
                for r, b0 in enumerate(D0[J0]):
                    L = mm(mm(A1[J][t], C), kron(I4, b0))
                    cs = []
                    rec = zeros(len(L), len(L[0]))
                    for pb, pa in zip(P[J0].get(J, []), PA[J0].get(J, [])):
                        cm = mm(L, pb)
                        c = cm[0][0]
                        worst_exp = max(worst_exp, maxabs(add(cm, scal(c, ident(len(cm))), -1)))
                        worst_im = max(worst_im, abs(c.imag))
                        cs.append(c.real)
                        rec = add(rec, scal(c, pa))
                    worst_exp = max(worst_exp, maxabs(add(L, rec, -1)))
                    for s in range(nt):
                        Ls = mm(mm(A1[J][s], C), kron(I4, b0))
                        for p, pb in enumerate(P[J0].get(J, [])):
                            S[t][s] += cs[p] * mm(Ls, pb)[0][0].real
        worst_sum = max(worst_sum, max(abs(S[t][s] - ((k + 1) if t == s else 0)) for t in range(nt) for s in range(nt)))
    return worst_sum, worst_im, worst_exp


P = {x: dec[f'U x {x}'][0] for x in O.CH}
PA = {x: dec[f'U x {x}'][1] for x in O.CH}
mults = {(x, J): len(v) for x in O.CH for J, v in P[x].items() if len(v) > 1}
print("couplings U x J0 with multiplicity: " + ", ".join(f"U x {x} -> {m} {J}" for (x, J), m in mults.items()))
ok_all = True
for k in range(4):
    ws, wi, we = cfp_sums(k, P, PA)
    ok_all = ok_all and ws < 1e-7 and wi < 1e-7 and we < 1e-7
    print(f"k = {k}: a_t create (1 (x) b_r) = sum_p c_p P.a_p dev {we:.1e};  Im c {wi:.1e};  "
          f"sum_(J0 r p) c_p(t) c_p(s) - (k+1) delta_ts dev {ws:.1e}")
print(f"cfp_U holds numerically for U^1 .. U^4: {ok_all}")

# control: a non-orthonormal (but real, complete) gauge of the couplings P: b -> 2 b, a -> a / 2 on U x T2 -> U
P2 = {x: {J: list(v) for J, v in P[x].items()} for x in O.CH}
PA2 = {x: {J: list(v) for J, v in PA[x].items()} for x in O.CH}
P2['t2']['u'] = [scal(2, P2['t2']['u'][0])] + P2['t2']['u'][1:]
PA2['t2']['u'] = [scal(0.5, PA2['t2']['u'][0])] + PA2['t2']['u'][1:]
ws, _, we = cfp_sums(2, P2, PA2)
print(f"control: with b_1 -> 2 b_1 in U x T2 -> U (still complete, not orthonormal), k = 2: expansion dev {we:.1e}, "
      f"sum dev {ws:.2f} (fails)")
