#!/usr/bin/env python3
"""The f shell and Racah's chain U(7) > SO(7) > G2 > SO(3) (stage 228, step C1 of notes/PLAN_fshell_20261203.md).

States of f^n in LS coupling: the Fock space of the 14 spin-orbitals (m, sigma), m = -3..3, standard library only.
V7 is the orbital space l = 3, u^k_q the unit tensors, <3 m|u^k_q|3 m'> = (-1)^(3 - m) (3 k 3; -m q m').

1. The Lie algebras (7 x 7): the odd-rank u^k (k = 1, 3, 5) span so(7) of the SO(3)-invariant symmetric form B
   (3 + 7 + 11 = 21), k = 1, 5 span a closed algebra g2 (3 + 11 = 14); controls: even ranks are not in so(B),
   k = 1, 3 is not closed (it generates all of so(7)).
2. phi: the SO(3)-invariant in wedge^3 V7 is unique (it is the 4S state of f^3, spin up); its stabilizer in gl(7)
   has dimension 14, lies in so(B) and is span(u^1, u^5): G2 = Stab(phi), and SO(3) (u^1) is inside it; u^3 and the
   even ranks move phi.
3. Casimirs (with the dual basis of the trace form; c = dim / 7 on V7): on every highest weight state (L+ = S+ = 0)
   of f^n, n = 1..7, the SO(7) and G2 Casimirs and the quasi-spin pair operator P+P commute and take the values
   f(W) / 2, f(U) / 3 and (n - v)(16 - n - v) / 4, with Racah's f(W) = w1(w1 + 5) + w2(w2 + 3) + w3(w3 + 1),
   f(U) = u1^2 + u1 u2 + u2^2 + 5 u1 + 4 u2; W is fixed by (v, S) (Howe: W = (2^a 1^b), a = v/2 - S, b = 2S, first
   column replaced by 7 - a - b when it is longer than 3).
4. The term tables: the number of LS terms of f^n is 1, 7, 17, 47, 73, 119, 119; f^2 and f^3 with (S, L, W, U) are
   Racah's; the (U, L) content of each W is the same in every f^n and has the Weyl dimension of W; the L content of
   each U is the same in every W and has the Weyl dimension of U; the (U, L) left with multiplicity (Racah's tau).
   Controls: a wrong G2 formula (4 u1 + 5 u2) does not fit; the even-rank scalar sum_q u^2 u^2 is not diagonal in
   (W, U) (it mixes 2D (210)(20) and 2D (210)(21) of f^3). The SO(7) > G2 branching of the ten W is Racah's.
"""
import itertools
import math
import time
from fractions import Fraction

FAIL = []
T0 = time.time()


def ok(msg, cond):
    print(('ok   ' if cond else 'FAIL ') + msg)
    if not cond:
        FAIL.append(msg)


# ---------- linear algebra (dense lists) ----------

def dotv(u, v):
    return sum(a * b for a, b in zip(u, v))


def gram_schmidt(vs, tol=1e-9):
    out = []
    for v in vs:
        v = list(v)
        for b in out:
            c = dotv(b, v)
            v = [x - c * y for x, y in zip(v, b)]
        n = math.sqrt(dotv(v, v))
        if n > tol:
            out.append([x / n for x in v])
    return out


def rank(vs):
    return len(gram_schmidt(vs))


def nullspace(A, ncol, tol=1e-9):
    A = [row[:] for row in A]
    piv, r = [], 0
    for c in range(ncol):
        if r == len(A):
            break
        p = max(range(r, len(A)), key=lambda i: abs(A[i][c]))
        if abs(A[p][c]) < tol:
            continue
        A[r], A[p] = A[p], A[r]
        pv = A[r][c]
        A[r] = [x / pv for x in A[r]]
        for i in range(len(A)):
            if i != r and A[i][c] != 0.0:
                f = A[i][c]
                A[i] = [x - f * y for x, y in zip(A[i], A[r])]
        piv.append(c)
        r += 1
    out = []
    for f in (c for c in range(ncol) if c not in piv):
        x = [0.0] * ncol
        x[f] = 1.0
        for i, c in enumerate(piv):
            x[c] = -A[i][f]
        out.append(x)
    return out


def inverse(M):
    n = len(M)
    A = [M[i][:] + [float(i == j) for j in range(n)] for i in range(n)]
    for c in range(n):
        p = max(range(c, n), key=lambda i: abs(A[i][c]))
        A[c], A[p] = A[p], A[c]
        pv = A[c][c]
        A[c] = [x / pv for x in A[c]]
        for i in range(n):
            if i != c:
                f = A[i][c]
                A[i] = [x - f * y for x, y in zip(A[i], A[c])]
    return [row[n:] for row in A]


def jacobi(M, sweeps=100):
    """Eigenvalues and eigenvectors (list of vectors) of a real symmetric matrix."""
    n = len(M)
    A = [row[:] for row in M]
    V = [[float(i == j) for j in range(n)] for i in range(n)]
    for _ in range(sweeps):
        if sum(A[i][j] ** 2 for i in range(n) for j in range(n) if i != j) < 1e-26:
            break
        for p in range(n):
            for q in range(p + 1, n):
                if abs(A[p][q]) < 1e-300:
                    continue
                th = (A[q][q] - A[p][p]) / (2 * A[p][q])
                t = (1.0 if th >= 0 else -1.0) / (abs(th) + math.sqrt(th * th + 1))
                c = 1 / math.sqrt(t * t + 1)
                s = t * c
                for k in range(n):
                    akp, akq = A[k][p], A[k][q]
                    A[k][p], A[k][q] = c * akp - s * akq, s * akp + c * akq
                for k in range(n):
                    apk, aqk = A[p][k], A[q][k]
                    A[p][k], A[q][k] = c * apk - s * aqk, s * apk + c * aqk
                for k in range(n):
                    vkp, vkq = V[k][p], V[k][q]
                    V[k][p], V[k][q] = c * vkp - s * vkq, s * vkp + c * vkq
    return [A[i][i] for i in range(n)], [[V[k][i] for k in range(n)] for i in range(n)]


def mmul(A, B):
    return [[sum(A[i][t] * B[t][j] for t in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def comm(A, B):
    P, Q = mmul(A, B), mmul(B, A)
    return [[x - y for x, y in zip(r, s)] for r, s in zip(P, Q)]


def flat(X):
    return [x for row in X for x in row]


def unflat(v):
    return [v[7 * i:7 * i + 7] for i in range(7)]


def tr(X):
    return sum(X[i][i] for i in range(len(X)))


# ---------- the orbital space V7 ----------

def threej(j1, j2, j3, m1, m2, m3):
    if m1 + m2 + m3 != 0 or not abs(j1 - j2) <= j3 <= j1 + j2 or max(abs(m1) - j1, abs(m2) - j2, abs(m3) - j3) > 0:
        return 0.0
    f = math.factorial
    pre = math.sqrt(Fraction(f(j1 + j2 - j3) * f(j1 - j2 + j3) * f(-j1 + j2 + j3), f(j1 + j2 + j3 + 1))
                    * f(j1 + m1) * f(j1 - m1) * f(j2 + m2) * f(j2 - m2) * f(j3 + m3) * f(j3 - m3))
    s = Fraction(0)
    for t in range(max(0, j2 - j3 - m1, j1 - j3 + m2), min(j1 + j2 - j3, j1 - m1, j2 + m2) + 1):
        s += Fraction((-1) ** t, f(t) * f(j3 - j2 + t + m1) * f(j3 - j1 + t - m2) * f(j1 + j2 - j3 - t)
                      * f(j1 - t - m1) * f(j2 - t + m2))
    return (-1) ** (j1 - j2 - m3) * pre * float(s)


def utensor(k, q):
    return [[(-1) ** (3 - (a - 3)) * threej(3, k, 3, -(a - 3), q, b - 3) for b in range(7)] for a in range(7)]


U = {k: [utensor(k, q) for q in range(-k, k + 1)] for k in range(7)}
BF = [[float((-1) ** (3 - (a - 3))) if b - 3 == -(a - 3) else 0.0 for b in range(7)] for a in range(7)]


def so_defect(X):
    XtB = mmul([list(r) for r in zip(*X)], BF)
    BX = mmul(BF, X)
    return max(abs(x + y) for x, y in zip(flat(XtB), flat(BX)))


def span_of(ks):
    return [flat(X) for k in ks for X in U[k]]


def closed(vs):
    return rank(vs + [flat(comm(unflat(a), unflat(b))) for a in vs for b in vs]) == rank(vs)


def lie_closure(vs):
    basis = gram_schmidt(vs)
    while True:
        new = gram_schmidt(basis + [flat(comm(unflat(a), unflat(b))) for a in basis for b in basis])
        if len(new) == len(basis):
            return len(basis)
        basis = new


print('== 1. so(7) and g2 from the unit tensors')
E49 = [unflat([float(t == s) for t in range(49)]) for s in range(49)]
SOIM = [flat(mmul([list(r) for r in zip(*X)], BF)) for X in E49]
SOIM = [[a + b for a, b in zip(x, flat(mmul(BF, X)))] for x, X in zip(SOIM, E49)]
so_basis = nullspace([[SOIM[s][t] for s in range(49)] for t in range(49)], 49)
ok('so(B) has dimension 21', len(so_basis) == 21)
ok('the odd ranks k = 1, 3, 5 lie in so(B), the even ranks k = 2, 4, 6 do not (control)',
   all(so_defect(X) < 1e-12 for k in (1, 3, 5) for X in U[k])
   and all(max(so_defect(X) for X in U[k]) > 0.1 for k in (2, 4, 6)))
ok('span(u^1, u^3, u^5) = so(B): dimension 21, closed', rank(span_of((1, 3, 5))) == 21
   and rank(span_of((1, 3, 5)) + so_basis) == 21 and closed(span_of((1, 3, 5))))
ok('span(u^1, u^5) = g2: dimension 14, closed', rank(span_of((1, 5))) == 14 and closed(span_of((1, 5))))
ok('span(u^1) = so(3): dimension 3, closed', rank(span_of((1,))) == 3 and closed(span_of((1,))))
ok('control: span(u^1, u^3) is not closed and generates all of so(7)',
   not closed(span_of((1, 3))) and lie_closure(span_of((1, 3))) == 21)

# ---------- the Fock space of the 14 spin-orbitals: p = (m + 3) + 7 sigma ----------


def popc(x):
    return bin(x).count('1')


def sgn(mask, p):
    return -1 if popc(mask & ((1 << p) - 1)) & 1 else 1


class Op:
    """sum c a+_p a_q + sum c a+_p a+_r a_q a_s."""

    def __init__(self):
        self.one, self.two = {}, {}

    def add1(self, p, q, c):
        d = self.one.setdefault(q, {})
        d[p] = d.get(p, 0.0) + c

    def add2(self, p, r, q, s, c):
        d = self.two.setdefault((q, s), {})
        d[(p, r)] = d.get((p, r), 0.0) + c

    def done(self, tol=1e-12):
        self.one = {q: [(p, c) for p, c in d.items() if abs(c) > tol] for q, d in self.one.items()}
        self.two = {k: [(p, r, c) for (p, r), c in d.items() if abs(c) > tol] for k, d in self.two.items()}
        return self

    def act(self, mask):
        out = {}
        for q, lst in self.one.items():
            if not mask >> q & 1:
                continue
            m1, s1 = mask ^ (1 << q), sgn(mask, q)
            for p, c in lst:
                if not m1 >> p & 1:
                    t = m1 | (1 << p)
                    out[t] = out.get(t, 0.0) + c * s1 * sgn(m1, p)
        for (q, s), lst in self.two.items():
            if q == s or not (mask >> q & 1 and mask >> s & 1):
                continue
            m1 = mask ^ (1 << s)
            m2 = m1 ^ (1 << q)
            s2 = sgn(mask, s) * sgn(m1, q)
            for p, r, c in lst:
                if m2 >> r & 1:
                    continue
                m3 = m2 | (1 << r)
                if m3 >> p & 1:
                    continue
                t = m3 | (1 << p)
                out[t] = out.get(t, 0.0) + c * s2 * sgn(m2, r) * sgn(m3, p)
        return out

    def actv(self, v):
        out = {}
        for m, a in v.items():
            for t, c in self.act(m).items():
                out[t] = out.get(t, 0.0) + a * c
        return out


def spinorb(X):
    Z = [[0.0] * 14 for _ in range(14)]
    for s in (0, 1):
        for a in range(7):
            for b in range(7):
                Z[a + 7 * s][b + 7 * s] = X[a][b]
    return Z


def onebody(Z):
    op = Op()
    for p in range(len(Z)):
        for q in range(len(Z)):
            if Z[p][q] != 0.0:
                op.add1(p, q, Z[p][q])
    return op.done()


def casimir(ks):
    """sum_i X_i X^i (dual basis of the trace form on V7) and its value dim / 7 on V7."""
    X = [M for k in ks for M in U[k]]
    gi = inverse([[tr(mmul(A, B)) for B in X] for A in X])
    Y = [[[sum(gi[i][j] * X[j][a][b] for j in range(len(X))) for b in range(7)] for a in range(7)] for i in range(len(X))]
    one = [[sum(mmul(X[i], Y[i])[a][b] for i in range(len(X))) for b in range(7)] for a in range(7)]
    c = len(X) / 7
    vec_ok = max(abs(one[a][b] - c * (a == b)) for a in range(7) for b in range(7)) < 1e-10
    op = Op()
    Z1 = spinorb(one)
    for p in range(14):
        for q in range(14):
            if Z1[p][q] != 0.0:
                op.add1(p, q, Z1[p][q])
    for i in range(len(X)):
        Xs, Ys = spinorb(X[i]), spinorb(Y[i])
        nzX = [(p, q, Xs[p][q]) for p in range(14) for q in range(14) if Xs[p][q] != 0.0]
        nzY = [(r, s, Ys[r][s]) for r in range(14) for s in range(14) if Ys[r][s] != 0.0]
        for p, q, x in nzX:
            for r, s, y in nzY:
                op.add2(p, r, q, s, -x * y)
    return op.done(), vec_ok


C7, ok7 = casimir((1, 3, 5))
C2, ok2 = casimir((1, 5))
E2, _ = casimir((2,))
ok('on V7 the Casimirs are 3 (SO(7)) and 2 (G2)', ok7 and ok2)
QP = Op()
for m in range(-3, 4):
    for mp in range(-3, 4):
        QP.add2(m + 3, -m + 3 + 7, -mp + 3 + 7, mp + 3, float((-1) ** (m + mp)))
QP.done()
LP = onebody(spinorb([[math.sqrt((3 - (b - 3)) * (4 + (b - 3))) if a == b + 1 else 0.0 for b in range(7)]
                      for a in range(7)]))
SP = onebody([[1.0 if (p < 7 and q == p + 7) else 0.0 for q in range(14)] for p in range(14)])


def sectors(n):
    out = {}
    for occ in itertools.combinations(range(14), n):
        key = (sum(p % 7 - 3 for p in occ), sum(1 if p < 7 else -1 for p in occ))
        out.setdefault(key, []).append(sum(1 << p for p in occ))
    return out


def hw_space(masks):
    rows = {}
    for j, m in enumerate(masks):
        for op in (LP, SP):
            for t, a in op.act(m).items():
                rows.setdefault(t, [0.0] * len(masks))[j] += a
    return gram_schmidt(nullspace(list(rows.values()), len(masks)))


def matrix(op, masks, B):
    idx = {m: i for i, m in enumerate(masks)}
    OB = [[0.0] * len(masks) for _ in B]
    for j, m in enumerate(masks):
        for t, a in op.act(m).items():
            i = idx[t]
            for b in range(len(B)):
                OB[b][i] += B[b][j] * a
    return [[dotv(B[a], OB[b]) for b in range(len(B))] for a in range(len(B))]


def fW(W):
    return W[0] * (W[0] + 5) + W[1] * (W[1] + 3) + W[2] * (W[2] + 1)


def fU(U_, wrong=False):
    u1, u2 = U_
    return u1 * u1 + u1 * u2 + u2 * u2 + (4 * u1 + 5 * u2 if wrong else 5 * u1 + 4 * u2)


WS = [W for W in itertools.product(range(3), repeat=3) if W[0] >= W[1] >= W[2]]
US = [(u1, u2) for u1 in range(5) for u2 in range(u1 + 1)]


def W_of(v, S2):
    a, b = (v - S2) // 2, S2
    c1, c2 = (a + b if a + b <= 3 else 7 - a - b), a
    return tuple(int(c1 >= i) + int(c2 >= i) for i in (1, 2, 3))


def find(val, cands, f):
    hit = [x for x in cands if abs(f(x) - val) < 1e-6]
    return hit[0] if len(hit) == 1 else None


print('== 2. phi and G2 = Stab(phi)')
sec3 = sectors(3)
phiB = hw_space(sec3[(0, 3)])
ok('the SO(3)-invariant in wedge^3 V7 is unique (the 4S of f^3)', len(phiB) == 1)
phi = dict(zip(sec3[(0, 3)], phiB[0]))
imgs = [onebody(spinorb([[float((a, b) == (i, j)) for b in range(7)] for a in range(7)])).actv(phi)
        for i in range(7) for j in range(7)]
keys = sorted({k for im in imgs for k in im})
stab = nullspace([[im.get(k, 0.0) for im in imgs] for k in keys], 49)


def moves(X):
    return math.sqrt(sum(a * a for a in onebody(spinorb(X)).actv(phi).values()))


ok('Stab(phi) in gl(7) has dimension 14 and lies in so(B)', len(stab) == 14 and rank(stab + so_basis) == 21)
ok('Stab(phi) = span(u^1, u^5) = g2 (so SO(3) is inside G2)', rank(stab + span_of((1, 5))) == 14
   and all(moves(X) < 1e-10 for k in (1, 5) for X in U[k]))
ok('control: u^3 and the even ranks u^2, u^4 move phi',
   all(max(moves(X) for X in U[k]) > 0.1 for k in (3, 2, 4)))

print('== 3. Casimirs on the highest weight states of f^n, n = 1..7')
TERMS = {}
bad, lamU = [], []
for n in range(1, 8):
    ts = []
    for (ML, MS2), masks in sorted(sectors(n).items()):
        if ML < 0 or MS2 < 0:
            continue
        B = hw_space(masks)
        if not B:
            continue
        M7, M2, MQ = (matrix(op, masks, B) for op in (C7, C2, QP))
        d = len(B)
        asym = max(abs(M[a][b] - M[b][a]) for M in (M7, M2, MQ) for a in range(d) for b in range(d))
        Z = [[M7[a][b] + 0.3719 * M2[a][b] + 0.0517 * MQ[a][b] for b in range(d)] for a in range(d)]
        _, vecs = jacobi(Z)
        for w in vecs:
            lam = []
            for M in (M7, M2, MQ):
                Mw = [dotv(row, w) for row in M]
                lv = dotv(w, Mw)
                if max(abs(x - lv * y) for x, y in zip(Mw, w)) > 1e-8 or asym > 1e-9:
                    bad.append((n, ML, MS2))
                lam.append(lv)
            W = find(lam[0], WS, lambda W_: fW(W_) / 2)
            U_ = find(lam[1], US, lambda u: fU(u) / 3)
            v = find(lam[2], [v for v in range(n % 2, n + 1, 2)], lambda v_: (n - v_) * (16 - n - v_) / 4)
            lamU.append(lam[1])
            if W is None or U_ is None or v is None:
                bad.append((n, ML, MS2, lam))
                continue
            ts.append((MS2, ML, W, U_, v))
    TERMS[n] = ts
    print('     f^%d: %d terms (%.1f s)' % (n, len(ts), time.time() - T0))
ok('the Casimirs and P+P are joint eigenvalues f(W)/2, f(U)/3, (n-v)(16-n-v)/4 on every term', not bad)
ok('W is fixed by (v, S) (Howe: W = (2^a 1^b), first column 7 - a - b when longer than 3)',
   all(W == W_of(v, S2) for ts in TERMS.values() for S2, L, W, U_, v in ts))
ok('control: the formula 4 u1 + 5 u2 for G2 does not fit',
   any(find(lv, US, lambda u: fU(u, True) / 3) is None for lv in lamU))

print('== 4. the term tables')
ok('number of LS terms of f^1..f^7: 1, 7, 17, 47, 73, 119, 119',
   [len(TERMS[n]) for n in range(1, 8)] == [1, 7, 17, 47, 73, 119, 119])
F2 = [(0, 0, (0, 0, 0), (0, 0)), (2, 1, (1, 1, 0), (1, 1)), (0, 2, (2, 0, 0), (2, 0)), (2, 3, (1, 1, 0), (1, 0)),
      (0, 4, (2, 0, 0), (2, 0)), (2, 5, (1, 1, 0), (1, 1)), (0, 6, (2, 0, 0), (2, 0))]
F3 = ([(3, 0, (1, 1, 1), (0, 0)), (3, 3, (1, 1, 1), (1, 0))] + [(3, L, (1, 1, 1), (2, 0)) for L in (2, 4, 6)]
      + [(1, 3, (1, 0, 0), (1, 0))] + [(1, L, (2, 1, 0), (1, 1)) for L in (1, 5)]
      + [(1, L, (2, 1, 0), (2, 0)) for L in (2, 4, 6)] + [(1, L, (2, 1, 0), (2, 1)) for L in (2, 3, 4, 5, 7, 8)])
ok("f^2 (S, L, W, U) is Racah's table", sorted(t[:4] for t in TERMS[2]) == sorted(F2))
ok("f^3 (S, L, W, U) is Racah's table (17 terms)", sorted(t[:4] for t in TERMS[3]) == sorted(F3))


def dim_so7(W):
    rho = [Fraction(5, 2), Fraction(3, 2), Fraction(1, 2)]
    l = [w + r for w, r in zip(W, rho)]
    d = Fraction(1)
    for i in range(3):
        d *= l[i] / rho[i]
        for j in range(i + 1, 3):
            d *= (l[i] ** 2 - l[j] ** 2) / (rho[i] ** 2 - rho[j] ** 2)
    return d


def dim_g2(U_):
    p, q = U_[0] - U_[1], U_[1]
    return Fraction((p + 1) * (q + 1) * (p + q + 2) * (p + 2 * q + 3) * (p + 3 * q + 4) * (2 * p + 3 * q + 5), 120)


content = {}
for n, ts in TERMS.items():
    groups = {}
    for S2, L, W, U_, v in ts:
        groups.setdefault((S2, W), []).append((U_, L))
    for (S2, W), lst in groups.items():
        content.setdefault(W, []).append(sorted(lst))
ok('the (U, L) content of each W is the same in every f^n and spin',
   all(all(c == cs[0] for c in cs) for cs in content.values()))
ok('the (U, L) content of each W has the Weyl dimension of W',
   all(sum(2 * L + 1 for U_, L in cs[0]) == dim_so7(W) for W, cs in content.items()))
Lc = {}
for W, cs in content.items():
    per = {}
    for U_, L in cs[0]:
        per.setdefault(U_, []).append(L)
    for U_, Ls in per.items():
        Lc.setdefault(U_, []).append(sorted(Ls))
base = {U_: min(ls, key=len) for U_, ls in Lc.items()}


def multiple(ls, b):
    k = len(ls) // len(b)
    return sorted(b * k) == ls


ok('the L content of each U is the same (up to a multiple) in every W',
   all(multiple(ls, base[U_]) for U_, ls in Lc.items() for ls in ls))
ok('the L content of each U has the Weyl dimension of U',
   all(sum(2 * L + 1 for L in b) == dim_g2(U_) for U_, b in base.items()))
KNOWN = {(0, 0): [0], (1, 0): [3], (1, 1): [1, 5], (2, 0): [2, 4, 6], (2, 1): [2, 3, 4, 5, 7, 8],
         (2, 2): [0, 2, 4, 5, 6, 8, 10], (3, 0): [1, 3, 4, 5, 6, 7, 9]}
ok("U = (00), (10), (11), (20), (21), (22), (30) have Racah's L content", all(base[U_] == Ls for U_, Ls in KNOWN.items()))
KNOWNW = {(0, 0, 0): [(0, 0)], (1, 0, 0): [(1, 0)], (1, 1, 0): [(1, 0), (1, 1)], (1, 1, 1): [(0, 0), (1, 0), (2, 0)],
          (2, 0, 0): [(2, 0)], (2, 1, 0): [(1, 1), (2, 0), (2, 1)], (2, 1, 1): [(1, 0), (1, 1), (2, 0), (2, 1), (3, 0)],
          (2, 2, 0): [(2, 0), (2, 1), (2, 2)], (2, 2, 1): [(1, 0), (1, 1), (2, 0), (2, 1), (3, 0), (3, 1)],
          (2, 2, 2): [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0)]}
ok("SO(7) > G2: the U content of every W is Racah's (each U once)",
   all(sorted(content[W][0]) == sorted((U_, L) for U_ in Us for L in base[U_]) for W, Us in KNOWNW.items()))
LETTERS = 'SPDFGHIKLMNOQ'
for U_ in sorted(base):
    rep = [L for L in sorted(set(base[U_])) if base[U_].count(L) > 1]
    print('     U = (%d%d), dim %d: L = %s%s' % (U_[0], U_[1], dim_g2(U_), ' '.join(LETTERS[L] for L in base[U_]),
                                               ('; repeated: ' + ' '.join(LETTERS[L] for L in rep)) if rep else ''))
for W in sorted(content):
    Uk = {}
    for U_, L in content[W][0]:
        Uk[U_] = Uk.get(U_, 0) + 1
    print('     W = (%d%d%d), dim %d: U = ' % (W + (dim_so7(W),)) + ' '.join(
        '(%d%d)%s' % (U_ + ('x%d' % (k // len(base[U_])) if k // len(base[U_]) > 1 else '',))
        for U_, k in sorted(Uk.items())))
resid = sum(1 for ts in TERMS.values() for t in set(x[:4] for x in ts)
            if sum(1 for x in ts if x[:4] == t) > 1)
print('     (n, S, L, W, U) occurring more than once (Racah tau needed): %d' % resid)
ok('residual multiplicity occurs (W, U do not separate every term)', resid > 0)

# control: the even-rank scalar sum u^2 u^2 mixes 2D (210)(20) and (210)(21) of f^3
masks = sec3[(2, 1)]
B = hw_space(masks)
M7, M2, ME = (matrix(op, masks, B) for op in (C7, C2, E2))
_, vecs = jacobi([[M7[a][b] + 0.3719 * M2[a][b] for b in range(len(B))] for a in range(len(B))])
offE = max(abs(dotv(vecs[0], [dotv(r, vecs[1]) for r in ME])), 0.0) if len(vecs) == 2 else 0.0
ok('control: sum_q u^2 u^2 mixes 2D (210)(20) and 2D (210)(21) of f^3 (off-diagonal %.3f)' % offE, offE > 1e-3)

print()
print('%.1f s' % (time.time() - T0))
print('FAIL: %d' % len(FAIL) if FAIL else 'all checks pass')
raise SystemExit(1 if FAIL else 0)
