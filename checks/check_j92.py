#!/usr/bin/env python3
"""States not fixed by seniority: the shell (9/2)^n (stage 226).

In (9/2)^4 the multiplets J = 4 and J = 6 of seniority v = 4 occur twice: seniority does not fix them. LeanFS takes
such states as labels of any convention (`Decomp` with multiplicity); this script checks, in the m-scheme (Fock
space of the ten orbitals, standard library only):

1. the seniority content of (9/2)^3, (9/2)^4 (quasi-spin Casimir A+A, eigenvalue (n - v)(2 Omega - n - v + 2)/4);
2. only the antisymmetric pairs enter (`twoBody_antisym`): the odd-J projectors give 0 in the shell;
3. Talmi: an interaction sum_J V_J P_J mixes seniorities in (9/2)^n only through 65 V2 - 315 V4 + 403 V6 - 153 V8
   (every mixing element is proportional to it, V0 does not enter); control: in (7/2)^4 there is no mixing;
4. the special states (Escuderos-Zamick, Van Isacker-Heinze): in (9/2)^4, J = 4 and J = 6, exactly one state is an
   eigenstate of every interaction, and it has v = 4; for J = 0, 2, 8 (two states each, v mixes) there is none;
5. `two_body_ON` with multiplicity: in orthonormal conventions, <t| sum_{i!=j} g(i,j) |s> = sum_{Jp} V_Jp
   sum_{(J0, r)} c_Jp(t, r) c_Jp(s, r), c the coefficients of adding a coupled pair (create2 = a+ a+), for
   (9/2)^4 J = 4, 6 and (9/2)^5 J = 9/2 (multiplicity among the states of n - 2 electrons too); the same in a random
   orthonormal basis of the multiplicity space, where the matrix and c move by the rotation (the gauge O(m));
   symmetric pairs (odd Jp) have c = 0 (`create2M_sym`); controls: a non-orthonormal basis, a missing pair.
"""
import math
import random

random.seed(926)
FAIL = []


def ok(msg, cond):
    print(('ok   ' if cond else 'FAIL ') + msg)
    if not cond:
        FAIL.append(msg)


# ---------- vectors {mask: amplitude} ----------

def add(u, v, c=1.0):
    w = dict(u)
    for k, a in v.items():
        w[k] = w.get(k, 0.0) + c * a
    return w


def scale(u, c):
    return {k: c * a for k, a in u.items()}


def dot(u, v):
    if len(u) > len(v):
        u, v = v, u
    return sum(a * v.get(k, 0.0) for k, a in u.items())


def comb(B, x):
    w = {}
    for b, c in zip(B, x):
        if c != 0.0:
            w = add(w, b, c)
    return w


def orthonormalize(vs, tol=1e-9):
    out = []
    for v in vs:
        for b in out:
            v = add(v, b, -dot(b, v))
        n = math.sqrt(dot(v, v))
        if n > tol:
            out.append(scale(v, 1.0 / n))
    return out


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


def kernel(B, op):
    """Orthonormal basis of the vectors of span(B) killed by op."""
    imgs = [op(b) for b in B]
    keys = sorted({k for im in imgs for k in im})
    A = [[im.get(k, 0.0) for im in imgs] for k in keys]
    return orthonormalize([comb(B, x) for x in nullspace(A, len(B))])


def jacobi(M, sweeps=100):
    """Eigenvalues and eigenvectors (columns) of a real symmetric matrix."""
    n = len(M)
    A = [row[:] for row in M]
    V = [[float(i == j) for j in range(n)] for i in range(n)]
    for _ in range(sweeps):
        off = sum(A[i][j] ** 2 for i in range(n) for j in range(n) if i != j)
        if off < 1e-26:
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


def fact(n):
    return math.factorial(n)


def cg(j1, m1, j2, m2, J, M):
    """Clebsch-Gordan <j1 m1 j2 m2 | J M>, all arguments doubled."""
    if m1 + m2 != M or abs(m1) > j1 or abs(m2) > j2 or abs(M) > J:
        return 0.0
    if J > j1 + j2 or J < abs(j1 - j2) or (j1 + j2 + J) % 2 or (j1 + m1) % 2 or (j2 + m2) % 2:
        return 0.0
    a, b, c = (j1 + j2 - J) // 2, (j1 - j2 + J) // 2, (-j1 + j2 + J) // 2
    pre = math.sqrt((J + 1) * fact(a) * fact(b) * fact(c) / fact((j1 + j2 + J) // 2 + 1))
    pre *= math.sqrt(fact((j1 + m1) // 2) * fact((j1 - m1) // 2) * fact((j2 + m2) // 2) * fact((j2 - m2) // 2)
                     * fact((J + M) // 2) * fact((J - M) // 2))
    s = 0.0
    for k in range(a + 1):
        d = [k, a - k, (j1 - m1) // 2 - k, (j2 + m2) // 2 - k, (J - j2 + m1) // 2 + k, (J - j1 - m2) // 2 + k]
        if min(d) < 0:
            continue
        s += (-1) ** k / math.prod(fact(x) for x in d)
    return pre * s


# ---------- one shell j (doubled tj) ----------

class Shell:
    def __init__(self, tj):
        self.tj = tj
        self.ms = list(range(-tj, tj + 1, 2))
        self.N = tj + 1
        self.Omega = self.N // 2

    @staticmethod
    def sgn(mask, i):
        return -1.0 if bin(mask & ((1 << i) - 1)).count('1') % 2 else 1.0

    def cre(self, i, vec):
        out = {}
        for mask, a in vec.items():
            if not mask >> i & 1:
                k = mask | 1 << i
                out[k] = out.get(k, 0.0) + self.sgn(mask, i) * a
        return out

    def ann(self, i, vec):
        out = {}
        for mask, a in vec.items():
            if mask >> i & 1:
                k = mask & ~(1 << i)
                out[k] = out.get(k, 0.0) + self.sgn(mask, i) * a
        return out

    def sector(self, n, tM):
        return [{m: 1.0} for m in range(1 << self.N)
                if bin(m).count('1') == n and sum(self.ms[i] for i in range(self.N) if m >> i & 1) == tM]

    def jp(self, vec):
        w = {}
        for i in range(self.N - 1):
            tm = self.ms[i]
            w = add(w, self.cre(i + 1, self.ann(i, vec)), math.sqrt((self.tj - tm) * (self.tj + tm + 2)) / 2)
        return w

    def jm(self, vec):
        w = {}
        for i in range(1, self.N):
            tm = self.ms[i]
            w = add(w, self.cre(i - 1, self.ann(i, vec)), math.sqrt((self.tj + tm) * (self.tj - tm + 2)) / 2)
        return w

    def pair_ann(self, vec):
        """A = sum_{m>0} (-1)^(j-m) a_{-m} a_m (A+ creates the J = 0 pair, norm^2 Omega)."""
        w = {}
        for i in range(self.N // 2, self.N):
            sg = (-1) ** ((self.tj - self.ms[i]) // 2)
            w = add(w, self.ann(self.N - 1 - i, self.ann(i, vec)), sg)
        return w

    def pair_cre(self, vec):
        w = {}
        for i in range(self.N // 2, self.N):
            sg = (-1) ** ((self.tj - self.ms[i]) // 2)
            w = add(w, self.cre(i, self.cre(self.N - 1 - i, vec)), sg)
        return w

    def hw(self, n, tJ):
        """Orthonormal basis of the highest weights J = M = tJ/2 of j^n."""
        return kernel(self.sector(n, tJ), self.jp)

    def psi(self, tJp, tMp):
        """The pair |j j; Jp Mp> as a normalized tensor: {(i1, i2): CG}."""
        return {(i1, i2): cg(self.tj, self.ms[i1], self.tj, self.ms[i2], tJp, tMp)
                for i1 in range(self.N) for i2 in range(self.N)
                if self.ms[i1] + self.ms[i2] == tMp and cg(self.tj, self.ms[i1], self.tj, self.ms[i2], tJp, tMp) != 0.0}

    def g_tensor(self, V):
        """g = sum_Jp V[Jp] P_Jp on E (x) E (all Jp, both parities): {(i1, i2): {(i3, i4): value}}."""
        g = {}
        for Jp, vJ in V.items():
            for tMp in range(-2 * Jp, 2 * Jp + 1, 2):
                ps = self.psi(2 * Jp, tMp)
                for k1, a in ps.items():
                    row = g.setdefault(k1, {})
                    for k2, b in ps.items():
                        row[k2] = row.get(k2, 0.0) + vJ * a * b
        return g

    def two_body(self, g, vec):
        """sum_{i != j} g(i, j) = sum <i1 i2|g|i3 i4> a+_{i1} a+_{i2} a_{i4} a_{i3}."""
        w = {}
        cols = {}
        for k1, row in g.items():
            for k2, val in row.items():
                cols.setdefault(k2, []).append((k1, val))
        for (i3, i4), outs in cols.items():
            u = self.ann(i4, self.ann(i3, vec))
            if not u:
                continue
            for (i1, i2), val in outs:
                if abs(val) > 1e-15:
                    w = add(w, self.cre(i1, self.cre(i2, u)), val)
        return w

    def multiplet(self, h, tJ):
        """{tM: |J M>} from the normalized highest weight h by lowering."""
        out = {tJ: h}
        v, tM = h, tJ
        while tM > -tJ:
            v = scale(self.jm(v), 1.0 / math.sqrt(((tJ + tM) // 2) * ((tJ - tM) // 2 + 1)))
            tM -= 2
            out[tM] = v
        return out

    def add_pair(self, tJp, tMp, vec):
        w = {}
        for (i1, i2), a in self.psi(tJp, tMp).items():
            w = add(w, self.cre(i1, self.cre(i2, vec)), a)
        return w


def mat(sh, B, op):
    imgs = [op(b) for b in B]
    return [[dot(B[i], imgs[j]) for j in range(len(B))] for i in range(len(B))]


def seniority_blocks(sh, n, B):
    """Eigen-decompose A+A on span(B): [(v, vector)]."""
    Q = mat(sh, B, lambda x: sh.pair_cre(sh.pair_ann(x)))
    ev, vecs = jacobi(Q)
    out = []
    for e, x in zip(ev, vecs):
        vs = [v for v in range(n % 2, n + 1, 2) if abs((n - v) * (2 * sh.Omega - n - v + 2) / 4 - e) < 1e-8]
        out.append((vs[0] if vs else None, comb(B, x)))
    return out


# ---------- 1. seniority content ----------
print('== 1. seniority content of (9/2)^n (quasi-spin Casimir)')
sh = Shell(9)
content = {}
allint = True
for n in (3, 4):
    for tJ in range(n % 2, 9 * n // 2 * 2 + 1, 2):
        if tJ % 2 != (n * 9) % 2:
            continue
        B = sh.hw(n, tJ)
        if not B:
            continue
        for v, _ in seniority_blocks(sh, n, B):
            allint &= v is not None
            content.setdefault((n, tJ), []).append(v)
ok('every highest weight has an integral seniority (Casimir eigenvalue (n-v)(2 Omega-n-v+2)/4)', allint)
c4 = {tJ // 2: sorted(vs) for (n, tJ), vs in content.items() if n == 4}
print('  (9/2)^4:', c4)
ok('(9/2)^4: J = 4 and J = 6 have v = 2, 4, 4 (v = 4 twice: not fixed by seniority)',
   c4.get(4) == [2, 4, 4] and c4.get(6) == [2, 4, 4])
v4 = sorted(J for J, vs in c4.items() for v in vs if v == 4)
ok('(9/2)^4 v = 4: J = 0, 2, 3, 4, 4, 5, 6, 6, 7, 8, 9, 10, 12', v4 == [0, 2, 3, 4, 4, 5, 6, 6, 7, 8, 9, 10, 12])
c3 = {tJ: sorted(vs) for (n, tJ), vs in content.items() if n == 3}
ok('(9/2)^3: J = 9/2 is v = 1 and v = 3 (fixed by seniority), every other J once', c3.get(9) == [1, 3] and
   all(len(vs) == 1 for tJ, vs in c3.items() if tJ != 9))

# ---------- 2.-4. interactions ----------
UNIT = {J: sh.g_tensor({J: 1.0}) for J in range(10)}
cache = {}


def unit_mats(n, tJ, B, shell=sh, units=UNIT):
    return {J: mat(shell, B, lambda x, g=g: shell.two_body(g, x)) for J, g in units.items()}


print('== 2. only the antisymmetric pairs (odd Jp) enter')
B44 = sh.hw(4, 8)
M44 = unit_mats(4, 8, B44)
ok('(9/2)^4, J = 4: the odd-Jp projectors give 0', all(abs(x) < 1e-10 for J in (1, 3, 5, 7, 9) for r in M44[J] for x in r))
ok('(9/2)^4, J = 4: the even-Jp ones do not', all(any(abs(x) > 1e-3 for r in M44[J] for x in r) for J in (2, 4, 6, 8)))

print('== 3. Talmi: seniority mixing only through 65 V2 - 315 V4 + 403 V6 - 153 V8')
TAL = [0.0, 65.0, -315.0, 403.0, -153.0]


def mixing(shell, n, tJ, units):
    B = shell.hw(n, tJ)
    bl = seniority_blocks(shell, n, B)
    fs = []
    for (v1, x) in bl:
        for (v2, y) in bl:
            if v1 is not None and v2 is not None and v1 < v2:
                fs.append([dot(x, shell.two_body(units[J], y)) for J in (0, 2, 4, 6, 8)])
    return fs


def prop(f, t):
    tt = sum(a * a for a in t)
    c = sum(a * b for a, b in zip(f, t)) / tt
    return c, math.sqrt(sum((a - c * b) ** 2 for a, b in zip(f, t)))


nmix, good = 0, True
for n, tJ in ((3, 9), (4, 0), (4, 4), (4, 8), (4, 12), (4, 16)):
    for f in mixing(sh, n, tJ, UNIT):
        c, res = prop(f, TAL)
        nmix += abs(c) > 1e-6
        good &= res < 1e-9
ok('(9/2)^3 J = 9/2 and (9/2)^4 J = 0, 2, 4, 6, 8: every mixing element is c (0, 65, -315, 403, -153) '
   '(%d nonzero)' % nmix, good and nmix >= 6)
sh7 = Shell(7)
U7 = {J: sh7.g_tensor({J: 1.0}) for J in (0, 2, 4, 6, 8)}
U7[8] = {}
f7 = [x for tJ in (0, 4, 8) for f in mixing(sh7, 4, tJ, U7) for x in f]
ok('control (7/2)^4: no seniority mixing (%d elements, max %.1e)' % (len(f7), max(map(abs, f7), default=0)),
   len(f7) > 0 and max(map(abs, f7)) < 1e-10)

print('== 4. the special states: eigenstates of every interaction')


def special(n, tJ):
    B = sh.hw(n, tJ)
    Ms = unit_mats(n, tJ, B, units={J: UNIT[J] for J in (0, 2, 4, 6, 8)})
    r = {J: random.uniform(-1, 1) for J in Ms}
    Mr = [[sum(r[J] * Ms[J][i][k] for J in Ms) for k in range(len(B))] for i in range(len(B))]
    _, vecs = jacobi(Mr)
    found = []
    for x in vecs:
        res = 0.0
        for J, MJ in Ms.items():
            y = [sum(MJ[i][k] * x[k] for k in range(len(B))) for i in range(len(B))]
            lam = sum(a * b for a, b in zip(x, y))
            res = max(res, math.sqrt(sum((a - lam * b) ** 2 for a, b in zip(y, x))))
        if res < 1e-9:
            found.append((comb(B, x), [sum(x[i] * Ms[J][i][k] * x[k] for i in range(len(B)) for k in range(len(B)))
                                       for J in (0, 2, 4, 6, 8)]))
    return found


for tJ, want in ((8, 1), (12, 1), (0, 0), (4, 0), (16, 0)):
    fd = special(4, tJ)
    vv = [v for v, _ in seniority_blocks(sh, 4, [s for s, _ in fd])] if fd else []
    extra = ' v = %s, E = %s . (V0, V2, V4, V6, V8)' % (vv, [round(e, 6) for e in fd[0][1]]) if fd else ''
    ok('(9/2)^4 J = %d: %d state(s) diagonal for every interaction%s' % (tJ // 2, len(fd), extra),
       len(fd) == want and all(v == 4 for v in vv))
    if fd:
        ok('  sum rule: all V_J = 1 gives n(n-1) = 12 (twoBody counts ordered pairs)', abs(sum(fd[0][1]) - 12) < 1e-9)
    if tJ == 8:
        lit = [0, 68 / 33, 1, 13 / 15, 114 / 55]
        ok('  Escuderos-Zamick (2006): E(J = 4) = 68/33 V2 + V4 + 13/15 V6 + 114/55 V8, times 2',
           max(abs(a - 2 * b) for a, b in zip(fd[0][1], lit)) < 1e-9)

# ---------- 5. two_body_ON with multiplicity ----------
print('== 5. two_body_ON: <t|twoBody g|s> = sum V c c in orthonormal conventions, any gauge')
low = {}


def states_low(m):
    """All (tJ0, multiplet) of j^m, an orthonormal basis of each highest-weight space."""
    if m not in low:
        out = []
        for tJ0 in range((9 * m) % 2, 9 * m + 1, 2):
            for h in sh.hw(m, tJ0):
                out.append((tJ0, sh.multiplet(h, tJ0)))
        low[m] = out
    return low[m]


def cfp2(n, tJ, B, Jps):
    """c[Jp][t][r] = <t| sum CG (pair Jp) (x) (state r) >, coupled to J = M = tJ/2."""
    rs = states_low(n - 2)
    c = {}
    for Jp in Jps:
        rows = []
        for t in B:
            row = []
            for tJ0, mult in rs:
                w = {}
                for tMp in range(-2 * Jp, 2 * Jp + 1, 2):
                    tM0 = tJ - tMp
                    if abs(tM0) > tJ0:
                        continue
                    k = cg(2 * Jp, tMp, tJ0, tM0, tJ, tJ)
                    if k != 0.0:
                        w = add(w, sh.add_pair(2 * Jp, tMp, mult[tM0]), k)
                row.append(dot(t, w))
            rows.append(row)
        c[Jp] = rows
    return c


def rhs(V, c, nt):
    return [[sum(V[Jp] * sum(a * b for a, b in zip(c[Jp][t], c[Jp][s])) for Jp in c) for s in range(nt)]
            for t in range(nt)]


def maxdiff(A, B):
    return max(abs(a - b) for ra, rb in zip(A, B) for a, b in zip(ra, rb))


def rand_orth(m):
    vs = orthonormalize([{i: random.gauss(0, 1) for i in range(m)} for _ in range(m)])
    return [[v.get(i, 0.0) for i in range(m)] for v in vs]


V = {J: random.uniform(-1, 1) for J in range(10)}
g = sh.g_tensor(V)
for n, tJ in ((4, 8), (4, 12), (5, 9)):
    B = sh.hw(n, tJ)
    L = mat(sh, B, lambda x: sh.two_body(g, x))
    c = cfp2(n, tJ, B, range(10))
    lab = '(9/2)^%d J = %s' % (n, tJ // 2 if tJ % 2 == 0 else '%d/2' % tJ)
    nr = len(states_low(n - 2))
    ok('%s: %d states, %d states of %d electrons: element = sum V c c (dev %.1e)'
       % (lab, len(B), nr, n - 2, maxdiff(L, rhs(V, c, len(B)))), maxdiff(L, rhs(V, c, len(B))) < 1e-9)
    ok('%s: symmetric pairs (odd Jp) have c = 0' % lab,
       all(abs(x) < 1e-10 for Jp in (1, 3, 5, 7, 9) for r in c[Jp] for x in r))
    R = rand_orth(len(B))
    B2 = [comb(B, R[i]) for i in range(len(B))]
    L2 = mat(sh, B2, lambda x: sh.two_body(g, x))
    c2 = cfp2(n, tJ, B2, range(10))
    RLR = [[sum(R[i][a] * L[a][b] * R[k][b] for a in range(len(B)) for b in range(len(B))) for k in range(len(B))]
           for i in range(len(B))]
    Rc = max(abs(c2[Jp][i][r] - sum(R[i][a] * c[Jp][a][r] for a in range(len(B))))
             for Jp in c for i in range(len(B)) for r in range(nr))
    ok('%s: random orthonormal basis: formula (dev %.1e), matrix R L R^T (dev %.1e), c -> R c (dev %.1e)'
       % (lab, maxdiff(L2, rhs(V, c2, len(B))), maxdiff(L2, RLR), Rc),
       max(maxdiff(L2, rhs(V, c2, len(B))), maxdiff(L2, RLR), Rc) < 1e-9)
    if (n, tJ) == (4, 8):
        # both sides are bilinear in t, s; orthonormality is used for the states r of n - 2 electrons
        saved = low[n - 2]
        low[n - 2] = [(saved[0][0], {tM: scale(v, 2.0) for tM, v in saved[0][1].items()})] + saved[1:]
        d3 = maxdiff(L, rhs(V, cfp2(n, tJ, B, range(10)), len(B)))
        low[n - 2] = saved
        ok('control: one state of %d electrons scaled by 2 (not orthonormal): the formula fails (dev %.2f)'
           % (n - 2, d3), d3 > 1e-3)
        cm = {Jp: c[Jp] for Jp in c if Jp != 2}
        d4 = maxdiff(L, rhs(V, cm, len(B)))
        ok('control: the pair Jp = 2 left out: the formula fails (dev %.2f)' % d4, d4 > 1e-3)

print()
print('FAIL: %d' % len(FAIL) if FAIL else 'all checks pass')
raise SystemExit(1 if FAIL else 0)
