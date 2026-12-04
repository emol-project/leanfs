#!/usr/bin/env python3
"""Racah's e operators of the Coulomb interaction in f^n and the chain SO(7) > G2 (stage 233, step C4b of
notes/PLAN_fshell_20261203.md).

The Fock space and the Casimirs are those of check_fshell.py (copied). The angular parts f_k (k = 0, 2, 4, 6) of the
Coulomb interaction sum_k f_k F^k are written in the E^j of Racah (1949): E0 = F0 - 10F2 - 33F4 - 286F6,
E1 = (70F2 + 231F4 + 2002F6)/9, E2 = (F2 - 3F4 + 7F6)/9, E3 = (5F2 + 6F4 - 91F6)/3, F2 = F^2/225, F4 = F^4/1089,
F6 = 25F^6/184041, so sum_k f_k F^k = sum_j e_j E^j.

5. The f^2 energies are Racah's: 1S = E0 + 9E1, 1D = E0 + 2E1 + 286E2 - 11E3, 1G = E0 + 2E1 - 260E2 - 4E3,
   1I = E0 + 2E1 + 70E2 + 7E3, 3P = E0 + 33E3, 3F = E0, 3H = E0 - 9E3; control: a wrong sign in E3 breaks it.
6. On the highest weight states of f^n (n = 2..7), labelled by (v, W, U) as in check_fshell.py:
   e0 = n(n - 1)/2; e1 is diagonal with a value fixed by (n, v, S) (a closed form in n, v, S(S+1) is fitted and is
   exact); e2 is diagonal in v and W and mixes U and the repeated (U, L) (Racah's tau); e3 mixes v, W and U.
   Commutators on random states: e1 commutes with so(7) (u1, u3, u5), S and the pair operator P+P; e2 with L, S,
   P+P and the SO(7) Casimir only; e3 with L and S only.
Standard library only, floating point (tolerance 1e-8).
"""
import random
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




# ---------- Racah's e operators ----------

def ck(k, m, mp):
    """Condon-Shortley c^k(3 m, 3 m') = (-1)^m 7 (3 k 3; 0 0 0)(3 k 3; -m q m'), q = m - m'."""
    return (-1) ** m * 7 * threej(3, k, 3, 0, 0, 0) * threej(3, k, 3, -m, m - mp, mp)


def fk_op(k):
    """The angular part f_k of the Coulomb interaction: (1/2) sum <ab|c^k c^k|cd> a+_a a+_b a_d a_c."""
    op = Op()
    for sa in (0, 1):
        for sb in (0, 1):
            for ma in range(-3, 4):
                for mb in range(-3, 4):
                    for mc in range(-3, 4):
                        md = ma + mb - mc
                        if abs(md) > 3:
                            continue
                        g = ck(k, ma, mc) * ck(k, md, mb)
                        if g != 0.0:
                            a, b, c, d = ma + 3 + 7 * sa, mb + 3 + 7 * sb, mc + 3 + 7 * sa, md + 3 + 7 * sb
                            op.add2(a, b, d, c, g / 2)
    return op.done()


def combo(ops, cs):
    op = Op()
    for o, c in zip(ops, cs):
        for q, lst in o.two.items():
            for p, r, x in lst:
                op.add2(p, r, q[0], q[1], c * x)
    return op.done()


# F_k = F^k / D_k (Condon-Shortley), E = A (F0, F2, F4, F6) (Racah 1949)
DK = [1.0, 225.0, 1089.0, 184041.0 / 25.0]
A = [[1, -10, -33, -286], [0, 70 / 9, 231 / 9, 2002 / 9], [0, 1 / 9, -3 / 9, 7 / 9], [0, 5 / 3, 6 / 3, -91 / 3]]
FK = [fk_op(k) for k in (0, 2, 4, 6)]


def e_ops(Am):
    """sum_k f_k F^k = sum_k (f_k D_k) F_k = sum_j e_j E^j, so e = (A^T)^-1 (f D)."""
    AiT = inverse([[float(Am[j][i]) for j in range(4)] for i in range(4)])
    return [combo(FK, [AiT[j][i] * DK[i] for i in range(4)]) for j in range(4)]


EOPS = e_ops(A)


def labelled(n, ops):
    """For every highest weight sector of f^n: the (v, W, U) labels and the matrices of ops in that basis."""
    out = []
    for (ML, MS2), masks in sorted(sectors(n).items()):
        if ML < 0 or MS2 < 0:
            continue
        B = hw_space(masks)
        if not B:
            continue
        M7, M2, MQ = (matrix(op, masks, B) for op in (C7, C2, QP))
        d = len(B)
        Z = [[M7[a][b] + 0.3719 * M2[a][b] + 0.0517 * MQ[a][b] for b in range(d)] for a in range(d)]
        _, vecs = jacobi(Z)
        lab = []
        for w in vecs:
            lam = [dotv(w, [dotv(r, w) for r in M]) for M in (M7, M2, MQ)]
            lab.append((find(lam[2], [v for v in range(n % 2, n + 1, 2)], lambda v_: (n - v_) * (16 - n - v_) / 4),
                        find(lam[0], WS, lambda W_: fW(W_) / 2), find(lam[1], US, lambda u: fU(u) / 3)))
        Ms = [matrix(op, masks, B) for op in ops]
        E = [[[dotv(vecs[a], [dotv(r, vecs[b]) for r in M]) for b in range(d)] for a in range(d)] for M in Ms]
        out.append((ML, MS2, lab, E))
    return out


print('== 5. the f^2 energies')
R2 = {(0, 0): [1, 9, 0, 0], (0, 2): [1, 2, 286, -11], (0, 4): [1, 2, -260, -4], (0, 6): [1, 2, 70, 7],
      (2, 1): [1, 0, 0, 33], (2, 3): [1, 0, 0, 0], (2, 5): [1, 0, 0, -9]}
F2E = {(MS2, ML): [E[j][0][0] for j in range(4)] for ML, MS2, lab, E in labelled(2, EOPS)}
ok("f^2: 1S = E0 + 9E1, 1D = E0 + 2E1 + 286E2 - 11E3, 1G = E0 + 2E1 - 260E2 - 4E3, 1I = E0 + 2E1 + 70E2 + 7E3, "
   "3P = E0 + 33E3, 3F = E0, 3H = E0 - 9E3 (Racah's table)",
   set(F2E) == set(R2) and all(abs(F2E[k][j] - R2[k][j]) < 1e-9 for k in R2 for j in range(4)))
Abad = [r[:] for r in A]
Abad[3] = [0, 5 / 3, -6 / 3, -91 / 3]
F2bad = {(MS2, ML): [E[j][0][0] for j in range(4)] for ML, MS2, lab, E in labelled(2, e_ops(Abad))}
ok('control: E3 with 6F4 replaced by -6F4 does not give the f^2 table',
   any(abs(F2bad[k][j] - R2[k][j]) > 1e-6 for k in R2 for j in range(4)))

print('== 6. the e operators on the terms of f^n, n = 2..7')
mixes, e1val, e0bad, nolab, dv3 = {}, {}, [], [], {}
for n in range(2, 8):
    for ML, MS2, lab, E in labelled(n, EOPS):
        d = len(lab)
        if any(None in x for x in lab):
            nolab.append((n, ML, MS2))
        for a in range(d):
            if abs(E[0][a][a] - n * (n - 1) / 2) > 1e-8:
                e0bad.append((n, ML, MS2))
            e1val.setdefault((n, lab[a][0], MS2), []).append(E[1][a][a])
            for b in range(d):
                if a == b:
                    continue
                for j in (1, 2, 3):
                    if abs(E[j][a][b]) > 1e-8:
                        for t, nm in ((0, 'v'), (1, 'W'), (2, 'U')):
                            if lab[a][t] != lab[b][t]:
                                mixes[(j, nm)] = mixes.get((j, nm), 0) + 1
                        if lab[a] == lab[b]:
                            mixes[(j, 'tau')] = mixes.get((j, 'tau'), 0) + 1
                        if j == 3 and lab[a][0] != lab[b][0]:
                            dv3.setdefault(n, set()).add(abs(lab[a][0] - lab[b][0]))
    print('     f^%d done (%.1f s)' % (n, time.time() - T0))
print('     off-diagonal elements of e_j between labels that differ in v, W, U, or equal labels (tau):')
for j in (1, 2, 3):
    print('       e%d: %s' % (j, ', '.join('%s %d' % (nm, mixes.get((j, nm), 0)) for nm in ('v', 'W', 'U', 'tau'))))
ok('every term is labelled by (v, W, U)', not nolab)
ok('e0 = n(n - 1)/2 on every term', not e0bad)
ok('e1 is diagonal and its value depends only on (n, v, S)',
   all(mixes.get((1, nm), 0) == 0 for nm in ('v', 'W', 'U', 'tau'))
   and all(max(vs) - min(vs) < 1e-8 for vs in e1val.values()))
ok('e2 is diagonal in v and W (so in (v, S)), mixes U and the repeated (U, L) (tau)',
   mixes.get((2, 'v'), 0) == 0 and mixes.get((2, 'W'), 0) == 0 and mixes.get((2, 'U'), 0) > 0
   and mixes.get((2, 'tau'), 0) > 0)
ok('e3 mixes v (seniority is not conserved by the Coulomb interaction in f^n), W and U',
   all(mixes.get((3, nm), 0) > 0 for nm in ('v', 'W', 'U')))
print('     |v - v\'| of the off-diagonal elements of e3 in f^n:', {n: sorted(s) for n, s in sorted(dv3.items())})
ok('e3 changes v by 2 or 4 only, and by 4 only in f^7 (a quasi-spin tensor of rank <= 2, M_Q = 0 at half filling)',
   all(s <= {2, 4} for s in dv3.values()) and dv3.get(7) == {4})
ok("e1 = (9/2)(n - v) + v(v + 2)/4 - S(S + 1) (Racah's form) on every (n, v, S)",
   all(abs(vs[0] - (4.5 * (n - v) + v * (v + 2) / 4 - S2 / 2 * (S2 / 2 + 1))) < 1e-8
       for (n, v, S2), vs in e1val.items()))
# Racah's closed form of e1 as a function of n, v, S: fit c0 + c1 n + c2 n^2 + c3 v + c4 v^2 + c5 S(S + 1)
data = [(n, v, S2 / 2, vs[0]) for (n, v, S2), vs in sorted(e1val.items())]
X = [[1.0, n, n * n, v, v * v, S * (S + 1)] for n, v, S, _ in data]
y = [e for _, _, _, e in data]
XtX = [[sum(r[i] * r[j] for r in X) for j in range(6)] for i in range(6)]
Xty = [sum(r[i] * t for r, t in zip(X, y)) for i in range(6)]
coef = [sum(a * b for a, b in zip(row, Xty)) for row in inverse(XtX)]
cq = [Fraction(c).limit_denominator(64) for c in coef]
res = max(abs(sum(float(c) * x for c, x in zip(cq, r)) - t) for r, t in zip(X, y))
print('     e1 = %s (rounded coefficients of 1, n, n^2, v, v^2, S(S+1)), residual %.1e, %d (n, v, S)' % (
    ', '.join(str(c) for c in cq), res, len(data)))
ok('e1 in closed form: e1 = %s, exact on all %d (n, v, S)' % (
    ' + '.join('(%s) %s' % (c, b) for c, b in zip(cq, ('1', 'n', 'n^2', 'v', 'v^2', 'S(S+1)')) if c), len(data)),
   res < 1e-8)
# commutators on random states of the largest sectors of f^3, f^4
random.seed(3)


def comm_norm(A_, B_, n):
    out = 0.0
    for key, masks in sorted(sectors(n).items(), key=lambda kv: -len(kv[1]))[:3]:
        v = {m: random.gauss(0, 1) for m in masks}
        x, y = A_.actv(B_.actv(v)), B_.actv(A_.actv(v))
        out = max([out] + [abs(x.get(k, 0) - y.get(k, 0)) for k in set(x) | set(y)])
    return out


GEN = {k: [onebody(spinorb(X)) for X in U[k]] for k in (1, 3, 5)}
CM = {(j, nm): max(comm_norm(EOPS[j], o, n) for n in (3, 4) for o in ops)
      for j in (1, 2, 3) for nm, ops in (('u1', GEN[1]), ('u3', GEN[3]), ('u5', GEN[5]), ('S+', [SP]),
                                         ('P+P', [QP]), ('C7', [C7]), ('C2', [C2]))}
for j in (1, 2, 3):
    print('     e%d: largest commutator with %s' % (j, ', '.join('%s %.1e' % (nm, CM[(j, nm)]) for nm in
                                                            ('u1', 'u3', 'u5', 'S+', 'P+P', 'C7', 'C2'))))
small = lambda j, nm: CM[(j, nm)] < 1e-9
ok('e1 commutes with so(7) (u1, u3, u5), S and P+P (an SO(7) x SU(2)_S x quasi-spin scalar)',
   all(small(1, nm) for nm in ('u1', 'u3', 'u5', 'S+', 'P+P')))
ok('e2 commutes with L, S, P+P and the SO(7) Casimir, not with u3, u5 or the G2 Casimir',
   all(small(2, nm) for nm in ('u1', 'S+', 'P+P', 'C7')) and not any(small(2, nm) for nm in ('u3', 'u5', 'C2')))
ok('e3 commutes with L and S only (not with u3, u5, P+P, C7, C2)',
   small(3, 'u1') and small(3, 'S+') and not any(small(3, nm) for nm in ('u3', 'u5', 'P+P', 'C7', 'C2')))

print()
print('%.1f s' % (time.time() - T0))
print('FAIL: %d' % len(FAIL) if FAIL else 'all checks pass')
raise SystemExit(1 if FAIL else 0)
