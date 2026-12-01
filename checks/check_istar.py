"""Numerical check of the icosahedral double group I* in LeanFS (IStar, IStarI, IStarSub, IStarCh, IStarBranch,
IStarProd, IStarMult, IStarHole, IStarON).

Rebuilds, with the definitions of the Lean files (Klein's generators S5 = diag(e^3, e^2), T2 = [[aT, bT], [bT, -aT]],
e = exp(2 pi i / 5); the bases eT2, eG, eE2; Klein's invariant f12 = xy(x^10 + 11 x^5 y^5 - y^10)), and checks:
  1. I* has order 120 and 9 classes; the nine channels (`IStar.τI`) are irreducible and pairwise inequivalent
     (orthonormal characters), with sum of dim^2 = 120;
  2. T2, G in V 6 and E2' in V 7 are invariant; the S5-weights `wT2`, `wG`, `wE2`, the matrices of T `mT2`, `mG`,
     `mE2` and the time reversal `rT2, sT2`, ... are those of `IStarSub`;
  3. the branching `brI N`, N <= 10: every map commutes with S5, T2 and time reversal, and the total map is invertible;
  4. the couplings `DIs n m` (n = 3, 5, m <= 5): the contents predicted by the SU(2) coupling and `cI` agree with the
     characters (`mult_GH`, ...); the six couplings of `IStarMult`: every map commutes, the total map is invertible
     (the conclusion of `decompOfM`), and the multiplicities agree with the characters;
  5. the shells G'^n, I'^n (`IStarHole`, `IStarON`): couplings in random real conventions have real symmetric
     positive Gram matrices for the forms `hI` (also with multiplicity 3), orthonormal gauges exist, and
     `cfp_shell`: sum_(J0 r p) c_p(t) c_p(s) = (k + 1) delta_ts for all k; the contents of wedge^k and wedge^(N-k)
     agree (prerequisite of `hole_G`, `hole_I`; the relation `hole_coord` itself is not recomputed here);
     control: a non-orthonormal gauge of the couplings P breaks the sum.
Standard library only. Reuses the polynomial and matrix helpers of check_ostar.py (imported,
output hidden).
"""
import cmath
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

random.seed(11)
TOL = 1e-8
mm, kron, inverse, ident, rank, vec, mono = O.matmul, O.kron, O.inverse, O.ident, O.rank, O.vec, O.mono
OK = []


def report(label, ok, detail=""):
    OK.append(ok)
    print(f"{label}: {'ok' if ok else 'FAIL'}{('  ' + detail) if detail else ''}")


def add(A, B, s=1):
    return [[a + s * b for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


def scal(c, A):
    return [[c * a for a in row] for row in A]


def zeros(n, m):
    return [[0] * m for _ in range(n)]


def dag(A):
    return [[complex(A[i][j]).conjugate() for i in range(len(A))] for j in range(len(A[0]))]


def conjm(A):
    return [[complex(x).conjugate() for x in row] for row in A]


def maxabs(A):
    return max((abs(x) for row in A for x in row), default=0)


def tr(A):
    return sum(A[i][i] for i in range(len(A)))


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


def compound(A, k):
    S = list(itertools.combinations(range(len(A)), k))
    return [[det([[A[i][j] for j in t] for i in s]) for t in S] for s in S]


# ---------------------------------------------------------------- the group and the channels
EP = cmath.exp(2j * math.pi / 5)
aT = -(EP + 2 * EP ** 2 - 2 * EP ** 3 - EP ** 4) / 5
bT = (2 * EP - EP ** 2 + EP ** 3 - 2 * EP ** 4) / 5
S5 = [[EP ** 3, 0], [0, EP ** 12]]
T2 = [[aT, bT], [bT, -aT]]
GENS = (S5, T2)
f12 = {(11, 1): 1, (6, 6): 11, (1, 11): -1}


def lin(*terms):
    p = {}
    for c, q in terms:
        p = O.padd(p, O.pscal(c, q))
    return p


EB = {'t2': (6, [mono(6, 3), lin((3, mono(6, 1)), (-1, mono(6, 6))), lin((1, mono(6, 0)), (3, mono(6, 5)))]),
      'g': (6, [mono(6, 2), mono(6, 4), lin((2, mono(6, 1)), (1, mono(6, 6))), lin((1, mono(6, 0)), (-2, mono(6, 5)))]),
      'e2': (7, [lin((1, mono(7, 0)), (-7, mono(7, 5))), lin((7, mono(7, 2)), (1, mono(7, 7)))])}
CH = ['a', 'e1', 't1', "g'", 'h', "i'", 't2', 'g', 'e2']
SPIN = {'a': 0, 'e1': 1, 't1': 2, "g'": 3, 'h': 4, "i'": 5}
DIM = {**{x: n + 1 for x, n in SPIN.items()}, 't2': 3, 'g': 4, 'e2': 2}
EMB = {x: O.from_cols([vec(p, m) for p in ps]) for x, (m, ps) in EB.items()}       # V m <- X
LEFT = {x: mm(inverse(mm(dag(E), E)), dag(E)) for x, E in EMB.items()}           # X <- V m (left inverse)


def rho(x, M):
    if x in SPIN:
        return O.R(M, SPIN[x])
    return mm(mm(LEFT[x], O.R(M, EB[x][0])), EMB[x])


def tau(x):
    return rho(x, O.EPS)


def h_spin(n):
    return [[(1 / math.comb(n, k) if k == l else 0) for l in range(n + 1)] for k in range(n + 1)]


def h_ch(x):
    """`IStar.hI`: `hStd n` on spins, `hStd m` restricted (Gram matrix of the basis) on the subspaces."""
    if x in SPIN:
        return h_spin(SPIN[x])
    return mm(mm(dag(EMB[x]), h_spin(EB[x][0])), EMB[x])


def gdag(M):
    return [[M[j][i].conjugate() for j in range(2)] for i in range(2)]


# ---------------------------------------------------------------- 1. group and channels
print("== 1. the group and the nine channels")
G = list(O.closure(list(GENS)))
key = lambda M: tuple(round(x.real, 6) + 1j * round(x.imag, 6) for row in M for x in row)
idx = {key(M): i for i, M in enumerate(G)}
classes = set()
for M in G:
    classes.add(frozenset(idx[key(O.m2(O.m2(g, M), gdag(g)))] for g in G))
REP = {x: [rho(x, M) for M in G] for x in CH}
CHI = {x: [tr(A) for A in REP[x]] for x in CH}


def ip(u, w):
    return sum(complex(a).conjugate() * b for a, b in zip(u, w)) / len(G)


gram9 = [[ip(CHI[x], CHI[y]) for y in CH] for x in CH]
report("order 120, 9 classes", len(G) == 120 and len(classes) == 9, f"order {len(G)}, classes {len(classes)}")
report("the nine channels irreducible and pairwise inequivalent (<chi_x, chi_y> = delta)",
       maxabs(add(gram9, ident(9), -1)) < 1e-9 and sum(DIM[x] ** 2 for x in CH) == 120,
       f"dev {maxabs(add(gram9, ident(9), -1)):.1e}, sum dim^2 = {sum(DIM[x] ** 2 for x in CH)}")
tsq = {x: maxabs(add(mm(tau(x), conjm(tau(x))), scal((-1) ** (SPIN[x] if x in SPIN else EB[x][0]), ident(DIM[x])), -1))
       for x in CH}
report("T^2 = (-1)^n (G' = -1, G = +1, used in `distinct`)", max(tsq.values()) < 1e-9)

# ---------------------------------------------------------------- 2. subspaces
print("== 2. the subspaces T2, G (V 6), E2' (V 7)")
e = EP
WTS = {'t2': [0, 2, 3], 'g': [1, 4, 2, 3], 'e2': [1, 4]}
MT = {'t2': [[1 / 5 + 2 / 5 * e ** 2 + 2 / 5 * e ** 3, -1 / 25 - 2 / 25 * e ** 2 - 2 / 25 * e ** 3,
              -1 / 25 - 2 / 25 * e ** 2 - 2 / 25 * e ** 3],
             [-2 - 4 * e ** 2 - 4 * e ** 3, -3 / 5 - 1 / 5 * e ** 2 - 1 / 5 * e ** 3, 2 / 5 - 1 / 5 * e ** 2 - 1 / 5 * e ** 3],
             [-2 - 4 * e ** 2 - 4 * e ** 3, 2 / 5 - 1 / 5 * e ** 2 - 1 / 5 * e ** 3, -3 / 5 - 1 / 5 * e ** 2 - 1 / 5 * e ** 3]],
      'g': [[-1 / 5 - 2 / 5 * e ** 2 - 2 / 5 * e ** 3, 1 / 5 + 2 / 5 * e ** 2 + 2 / 5 * e ** 3,
             -3 / 25 - 1 / 25 * e ** 2 - 1 / 25 * e ** 3, -2 / 25 + 1 / 25 * e ** 2 + 1 / 25 * e ** 3],
            [1 / 5 + 2 / 5 * e ** 2 + 2 / 5 * e ** 3, -1 / 5 - 2 / 5 * e ** 2 - 2 / 5 * e ** 3,
             -2 / 25 + 1 / 25 * e ** 2 + 1 / 25 * e ** 3, -3 / 25 - 1 / 25 * e ** 2 - 1 / 25 * e ** 3],
            [-3 - e ** 2 - e ** 3, -2 + e ** 2 + e ** 3, 1 / 5 + 2 / 5 * e ** 2 + 2 / 5 * e ** 3,
             -1 / 5 - 2 / 5 * e ** 2 - 2 / 5 * e ** 3],
            [-2 + e ** 2 + e ** 3, -3 - e ** 2 - e ** 3, -1 / 5 - 2 / 5 * e ** 2 - 2 / 5 * e ** 3,
             1 / 5 + 2 / 5 * e ** 2 + 2 / 5 * e ** 3]],
      'e2': [[2 / 5 + 4 / 5 * e + 1 / 5 * e ** 2 + 3 / 5 * e ** 3, 1 / 5 + 2 / 5 * e + 3 / 5 * e ** 2 - 1 / 5 * e ** 3],
             [1 / 5 + 2 / 5 * e + 3 / 5 * e ** 2 - 1 / 5 * e ** 3, -2 / 5 - 4 / 5 * e - 1 / 5 * e ** 2 - 3 / 5 * e ** 3]]}
TRS = {'t2': ([0, 2, 1], [-1, -1, -1]), 'g': ([1, 0, 3, 2], [1, 1, 1, 1]), 'e2': ([1, 0], [1, -1])}
for x, (m, _) in EB.items():
    E = EMB[x]
    proj = add(ident(m + 1), mm(E, LEFT[x]), -1)
    inv = max(maxabs(mm(proj, mm(O.R(M, m), E))) for M in (S5, T2, O.EPS))
    w = maxabs(add(rho(x, S5), [[(EP ** WTS[x][i] if i == j else 0) for j in range(DIM[x])] for i in range(DIM[x])], -1))
    mt = maxabs(add(rho(x, T2), [list(r) for r in zip(*MT[x])], -1))       # T (e_i) = sum_j m_ij e_j
    r_, s_ = TRS[x]
    trm = maxabs(add(tau(x), [[(s_[i] if j == r_[i] else 0) for i in range(DIM[x])] for j in range(DIM[x])], -1))
    report(f"{x}: invariant, weights, Lean matrix of T, time reversal", max(inv, w, mt, trm) < 1e-9,
           f"devs {inv:.1e} {w:.1e} {mt:.1e} {trm:.1e}")

# ---------------------------------------------------------------- 3. branching
print("== 3. the branching brI N, N <= 10")


def tmat(r, m):
    return O.trv_mat(r, f12, m)[0]


def comm_err(B, x, N):
    """b : X x -> V N commutes with S5, T2 and time reversal (b real); relative to the largest entry."""
    B = scal(1 / maxabs(B), B)
    errs = [maxabs(add(mm(O.R(M, N), B), mm(B, rho(x, M)), -1)) for M in GENS]
    errs.append(maxabs(add(mm(O.R(O.EPS, N), conjm(B)), mm(B, tau(x)), -1)))
    return max(errs)


CI = {6: ['t2', 'g'], 7: ["i'", 'e2'], 8: ['h', 'g'], 9: ["g'", "i'"], 10: ['t1', 't2', 'h']}
BR = {N: [ident(N + 1)] for N in range(6)}
BR[6] = [EMB['t2'], EMB['g']]
BR[7] = [tmat(5, 5), EMB['e2']]
BR[8] = [tmat(4, 4), mm(tmat(5, 6), EMB['g'])]
BR[9] = [tmat(3, 3), tmat(4, 5)]
BR[10] = [tmat(2, 2), mm(tmat(4, 6), EMB['t2']), tmat(3, 4)]
cI = {N: ([CH[N]] if N < 6 else CI[N]) for N in range(11)}
TOT = {N: O.hstack(BR[N]) for N in range(11)}
for N in range(11):
    ce = max(comm_err(B, x, N) for B, x in zip(BR[N], cI[N]))
    report(f"brI {N}: {' + '.join(cI[N])}", ce < 1e-7 and rank(O.cols(TOT[N])) == N + 1,
           f"commutation dev {ce:.1e}, rank {rank(O.cols(TOT[N]))}/{N + 1}")

# ---------------------------------------------------------------- 4. couplings
print("== 4. the couplings G' x x, I' x x")


def contents(chiW):
    return {x: round(ip(CHI[x], chiW).real) for x in CH if round(ip(CHI[x], chiW).real)}


for n in (3, 5):
    for m in range(6):
        pred = {}
        for p in range(min(n, m) + 1):
            for x in cI[n + m - 2 * p]:
                pred[x] = pred.get(x, 0) + 1
        chiW = [a * b for a, b in zip(CHI[CH[n]], CHI[CH[m]])]
        report(f"DIs {n} {m}: {pred}", pred == contents(chiW))


def proj(N, x):
    """The projection V N -> X x of `brI N` (rows of the inverse total map)."""
    inv = inverse(TOT[N])
    off = 0
    for B, y in zip(BR[N], cI[N]):
        if y == x:
            return inv[off:off + len(B[0])]
        off += len(B[0])


PRODS = [('GG', 3, 'g', [("g'", [3]), ("i'", [2]), ("i'", [1, 7])]),
         ('IT', 5, 't2', [('e1', [5]), ("g'", [4]), ("i'", [3]), ("i'", [2, 7])]),
         ('IG', 5, 'g', [('e1', [5]), ("g'", [4]), ("g'", [1, 9]), ("i'", [3]), ("i'", [2, 7]), ('e2', [2])]),
         ('GT', 3, 't2', [("g'", [3]), ("i'", [2]), ('e2', [1])]),
         ('GE', 3, 'e2', [('h', [3]), ('t2', [2])]),
         ('IE', 5, 'e2', [('t1', [5]), ('h', [4]), ('g', [3])])]
for name, n, X, maps in PRODS:
    m, ps = EB[X]
    rows, ce, cnt = [], 0, {}
    for ch, st in maps:
        cols_ = []
        for k in range(n + 1):
            for p in ps:
                q = O.trv(st[0], p, mono(n, k))
                for r in st[1:]:
                    q = O.trv(r, f12, q)
                cols_.append(q)
        N = n + m - 2 * st[0] + sum(12 - 2 * r for r in st[1:])
        A = O.from_cols([vec(q, N) for q in cols_])
        if ch not in SPIN:
            A = mm(proj(N, ch), A)
        A = scal(1 / maxabs(A), A)                       # relative errors (the second copies have entries ~1e13)
        errs = [maxabs(add(mm(A, kron(O.R(M, n), rho(X, M))), mm(rho(ch, M), A), -1)) for M in GENS]
        errs.append(maxabs(add(mm(A, kron(O.R(O.EPS, n), tau(X))), mm(tau(ch), conjm(A)), -1)))
        ce = max(ce, max(errs))
        rows += A
        cnt[ch] = cnt.get(ch, 0) + 1
    chiW = [a * b for a, b in zip(CHI[CH[n]], CHI[X])]
    rk = rank(rows)
    report(f"D{name}: {cnt}", ce < 1e-6 and rk == (n + 1) * DIM[X] == len(rows) and cnt == contents(chiW),
           f"commutation dev {ce:.1e}, total map rank {rk}/{(n + 1) * DIM[X]}")

# ---------------------------------------------------------------- 5. shells
print("== 5. the shells G'^n, I'^n: Gram matrices, orthonormal gauges, cfp")
INVI = [idx[key(gdag(M))] for M in G]


class Space:
    def __init__(self, reps, tau_, H):
        self.reps, self.tau, self.H, self.dim = reps, tau_, H, len(H)
        self.chi = [tr(A) for A in reps]


def wedge(e, k):
    n = SPIN[e]
    return Space([compound(A, k) for A in REP[e]], compound(O.R(O.EPS, n), k), compound(h_spin(n), k))


def tens(e, x):
    return Space([kron(A, B) for A, B in zip(REP[e], REP[x])], kron(tau(e), tau(x)), kron(h_ch(e), h_ch(x)))


def herm(H, u, w):
    return sum(complex(a).conjugate() * H[i][j] * b for i, a in enumerate(u) for j, b in enumerate(w))


def rand_vec(n):
    return [complex(random.gauss(0, 1), random.gauss(0, 1)) for _ in range(n)]


def intertwiners(W, x, use_T=True):
    """Random couplings X x -> W: group averages of random maps, then made real for time reversal."""
    mult = round(ip(CHI[x], W.chi).real)
    ti = inverse(tau(x))
    out = []
    for _ in range(mult):
        B0 = [[complex(random.gauss(0, 1), random.gauss(0, 1)) for _ in range(DIM[x])] for _ in range(W.dim)]
        b = zeros(W.dim, DIM[x])
        for g, A in enumerate(W.reps):
            b = add(b, mm(mm(A, B0), REP[x][INVI[g]]))
        b = scal(1 / len(G), b)
        if use_T:
            b = add(b, mm(mm(W.tau, conjm(b)), ti))
        out.append(b)
    return out


def gram(W, x, bs):
    hx = h_ch(x)
    u, w = rand_vec(DIM[x]), rand_vec(DIM[x])
    huu = herm(hx, u, u)
    M = [[herm(W.H, O.matvec(br, u), O.matvec(bs_, u)) / huu for bs_ in bs] for br in bs]
    dev = max(abs(herm(W.H, O.matvec(br, u), O.matvec(bs_, w)) - M[r][s] * herm(hx, u, w))
              for r, br in enumerate(bs) for s, bs_ in enumerate(bs))
    return M, dev


def decomp(W, use_T=True):
    st = {'gram_dev': 0, 'imag': 0, 'asym': 0, 'notpd': 0, 'orth': 0, 'mult': 0}
    D = {}
    for x in CH:
        bs = intertwiners(W, x, use_T)
        if not bs:
            continue
        st['mult'] = max(st['mult'], len(bs))
        M, dev = gram(W, x, bs)
        st['gram_dev'] = max(st['gram_dev'], dev)
        st['imag'] = max(st['imag'], max(abs(v.imag) for row in M for v in row))
        Mr = [[v.real for v in row] for row in M]
        st['asym'] = max(st['asym'], max(abs(Mr[i][j] - Mr[j][i]) for i in range(len(M)) for j in range(len(M))))
        L = cholesky(Mr)
        if L is None:
            st['notpd'] += 1
            continue
        U = dag(inverse(L))
        bo = []
        for s in range(len(bs)):
            b = zeros(W.dim, DIM[x])
            for r in range(len(bs)):
                b = add(b, scal(U[r][s], bs[r]))
            bo.append(b)
        Mo, _ = gram(W, x, bo)
        st['orth'] = max(st['orth'], maxabs(add(Mo, ident(len(bo)), -1)))
        D[x] = bo
    A = {x: [mm(mm(inverse(h_ch(x)), dag(b)), W.H) for b in bo] for x, bo in D.items()}
    tot = zeros(W.dim, W.dim)
    for x in D:
        for b, a in zip(D[x], A[x]):
            tot = add(tot, mm(b, a))
    st['complete'] = maxabs(add(tot, ident(W.dim), -1))
    return D, A, st


def create(k, d):
    """e (x) wedge^k e -> wedge^(k+1) e, e_i (x) e_S -> e_i ^ e_S."""
    S0 = list(itertools.combinations(range(d), k))
    S1 = list(itertools.combinations(range(d), k + 1))
    C = zeros(len(S1), d * len(S0))
    for i in range(d):
        for j, s in enumerate(S0):
            if i in s:
                continue
            C[S1.index(tuple(sorted(s + (i,))))][i * len(S0) + j] = (-1) ** sum(1 for q in s if q < i)
    return C


def cfp_sums(dec, e, k, P, PA):
    d = DIM[e]
    D0, A0 = dec[('w', k)][:2]
    D1, A1 = dec[('w', k + 1)][:2]
    C, Id = create(k, d), ident(d)
    ws, wi, we = 0, 0, 0
    for J in D1:
        nt = len(D1[J])
        S = [[0] * nt for _ in range(nt)]
        Lc = {}
        for t in range(nt):
            for J0 in D0:
                for r, b0 in enumerate(D0[J0]):
                    Lc[(t, J0, r)] = mm(mm(A1[J][t], C), kron(Id, b0))
        for t in range(nt):
            for J0 in D0:
                for r in range(len(D0[J0])):
                    L = Lc[(t, J0, r)]
                    cs, rec = [], zeros(len(L), len(L[0]))
                    for pb, pa in zip(P[J0].get(J, []), PA[J0].get(J, [])):
                        cm = mm(L, pb)
                        c = cm[0][0]
                        we = max(we, maxabs(add(cm, scal(c, ident(len(cm))), -1)))
                        wi = max(wi, abs(c.imag))
                        cs.append(c.real)
                        rec = add(rec, scal(c, pa))
                    we = max(we, maxabs(add(L, rec, -1)))
                    for s in range(nt):
                        for p, pb in enumerate(P[J0].get(J, [])):
                            S[t][s] += cs[p] * mm(Lc[(s, J0, r)], pb)[0][0].real
        ws = max(ws, max(abs(S[t][s] - ((k + 1) if t == s else 0)) for t in range(nt) for s in range(nt)))
    return ws, wi, we


for e in ("g'", "i'"):
    d = DIM[e]
    dec, worst = {}, {}
    for k in range(d + 1):
        dec[('w', k)] = decomp(wedge(e, k))
    for x in CH:
        dec[('t', x)] = decomp(tens(e, x))
    for v in dec.values():
        for kk, val in v[2].items():
            worst[kk] = max(worst.get(kk, 0), val)
    report(f"{e}: Gram matrices real, symmetric, positive (largest multiplicity {worst['mult']})",
           worst['gram_dev'] < TOL and worst['imag'] < TOL and worst['asym'] < TOL and worst['notpd'] == 0,
           f"dev {worst['gram_dev']:.1e}, Im {worst['imag']:.1e}, asym {worst['asym']:.1e}")
    report(f"{e}: orthonormal gauges, complete", worst['orth'] < TOL and worst['complete'] < 1e-7,
           f"orth dev {worst['orth']:.1e}, sum b a = 1 dev {worst['complete']:.1e}")
    cont = {k: {x: len(v) for x, v in dec[('w', k)][0].items()} for k in range(d + 1)}
    print(f"   wedge^k {e}: " + "; ".join(f"k={k}: {c}" for k, c in cont.items()))
    report(f"{e}: contents of wedge^k = contents of wedge^({d}-k) (self-dual channels, `hole_*`)",
           all(cont[k] == cont[d - k] for k in range(d + 1)))
    P = {x: dec[('t', x)][0] for x in CH}
    PA = {x: dec[('t', x)][1] for x in CH}
    for k in range(d):
        ws, wi, we = cfp_sums(dec, e, k, P, PA)
        report(f"{e}: cfp_shell k = {k}", max(ws, wi, we) < 1e-7,
               f"expansion dev {we:.1e}, Im c {wi:.1e}, sum - (k+1) delta dev {ws:.1e}")
    if e == "i'":
        J0, J = 'h', "i'"
        P2 = {x: {y: list(v) for y, v in P[x].items()} for x in CH}
        PA2 = {x: {y: list(v) for y, v in PA[x].items()} for x in CH}
        P2[J0][J] = [scal(2, P2[J0][J][0])] + P2[J0][J][1:]
        PA2[J0][J] = [scal(0.5, PA2[J0][J][0])] + PA2[J0][J][1:]
        ws, _, _ = cfp_sums(dec, e, 2, P2, PA2)
        print(f"control: with b_1 -> 2 b_1 in I' x H -> I' (still complete, not orthonormal), k = 2: "
              f"sum dev {ws:.2f} (fails)")
        OK.append(ws > 1e-3)

print(f"all checks passed: {all(OK)} ({sum(OK)}/{len(OK)})")
