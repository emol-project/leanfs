#!/usr/bin/env python3
"""so(3)-decomposition of g2 and so(7, B) on the f orbitals (stages 231-232, step C4a of notes/PLAN_fshell_20261203.md).

Same basis as check_g2phi.py: e_a = L-^a e_3 (a = 0..6), integer L+-, Lz, phi, B. Exact arithmetic, standard library.

1. In g2 = Stab(phi) the ad-Lz weight-5 vectors killed by ad L+ are one line; an integer Y_0 on it and
   Y_(k+1) = [L-, Y_k] (k = 0..9) are integer, lie in g2, [L-, Y_10] = 0, [Lz, Y_k] = (5 - k) Y_k,
   [L+, Y_(k+1)] = (k + 1)(10 - k) Y_k; the doubled Casimir 2 ad Lz^2 + ad L+ ad L- + ad L- ad L+ is 60 on the Y_k
   and 4 on L+-, Lz. The 14 matrices L+, L-, Lz, Y_0..Y_10 are a basis of g2: their coordinates at the free entries of
   check_g2phi.py have an integer inverse up to a factor d (printed for LeanFS/G2Dec.lean).
2. In so(B) (dimension 21) the weight-3 highest vectors with Casimir 12 (doubled 24) are one line; Z_0 integer,
   Z_(k+1) = [L-, Z_k]; so(B) = l = 1 + l = 3 + l = 5 with the Z_k (k = 0..6) outside g2.
3. Controls: Y_0 replaced by a weight-5 vector of so(B) outside g2 does not exist (the weight-5 space of so(B) is
   the line of Y_0); Z_0 does not fix phi; the Casimir 60 is not 4 or 24.
With --lean the integer data and the inverse matrices are printed.
"""
import itertools
import sys
from fractions import Fraction as F
from math import gcd

FAIL = []


def ok(msg, cond):
    print(('ok   ' if cond else 'FAIL ') + msg)
    if not cond:
        FAIL.append(msg)


def zero():
    return [[F(0)] * 7 for _ in range(7)]


def mm(A, B):
    return [[sum(A[i][t] * B[t][j] for t in range(7)) for j in range(7)] for i in range(7)]


def lin(*terms):
    return [[sum(c * M[i][j] for c, M in terms) for j in range(7)] for i in range(7)]


def cm(A, B):
    return lin((1, mm(A, B)), (-1, mm(B, A)))


def tp(A):
    return [list(r) for r in zip(*A)]


def flat(M):
    return [x for r in M for x in r]


def as_mat(v):
    return [v[7 * i:7 * i + 7] for i in range(7)]


Lp, Lm, Lz = zero(), zero(), zero()
for a in range(7):
    Lz[a][a] = F(3 - a)
    if a < 6:
        Lm[a + 1][a] = F(1)
        Lp[a][a + 1] = F((a + 1) * (6 - a))
BETA = [F((-1) ** a) for a in range(7)]
Bf = [[BETA[a] if b == 6 - a else F(0) for b in range(7)] for a in range(7)]
PHI = {(0, 3, 6): F(-1), (0, 4, 5): F(2), (1, 2, 6): F(1), (1, 3, 5): F(-1), (2, 3, 4): F(1)}
T3 = list(itertools.combinations(range(7), 3))


def comp(phi, i, j, k):
    if len({i, j, k}) < 3:
        return F(0)
    p, s = [i, j, k], 1
    for a in range(3):
        for b in range(a + 1, 3):
            if p[a] > p[b]:
                s = -s
    return s * phi.get(tuple(sorted(p)), F(0))


def act(X, phi):
    return {t: sum(X[l][t[0]] * comp(phi, l, t[1], t[2]) + X[l][t[1]] * comp(phi, t[0], l, t[2])
                   + X[l][t[2]] * comp(phi, t[0], t[1], l) for l in range(7)) for t in T3}


def fixes(X):
    return all(v == 0 for v in act(X, PHI).values())


def in_so(X):
    return all(x == 0 for x in flat(lin((1, mm(tp(X), Bf)), (1, mm(Bf, X)))))


def kernel(rows, n):
    A = [r[:] for r in rows]
    piv, r = [], 0
    for c in range(n):
        p = next((i for i in range(r, len(A)) if A[i][c] != 0), None)
        if p is None:
            continue
        A[r], A[p] = A[p], A[r]
        pv = A[r][c]
        A[r] = [x / pv for x in A[r]]
        for i in range(len(A)):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [x - f * y for x, y in zip(A[i], A[r])]
        piv.append(c)
        r += 1
    free = [c for c in range(n) if c not in piv]
    basis = []
    for f in free:
        x = [F(0)] * n
        x[f] = F(1)
        for i, c in enumerate(piv):
            x[c] = -A[i][f]
        basis.append(x)
    return basis


def unit(i, j):
    M = zero()
    M[i][j] = F(1)
    return M


def cas2(X):
    """The doubled Casimir 2 ad Lz^2 + ad L+ ad L- + ad L- ad L+ (eigenvalue 2 l(l + 1))."""
    return lin((2, cm(Lz, cm(Lz, X))), (1, cm(Lp, cm(Lm, X))), (1, cm(Lm, cm(Lp, X))))


def integral(v):
    """The primitive integer multiple of a rational vector (first nonzero entry positive)."""
    den = 1
    for x in v:
        den = den * x.denominator // gcd(den, x.denominator)
    w = [int(x * den) for x in v]
    g = 0
    for x in w:
        g = gcd(g, x)
    s = 1 if next(x for x in w if x) > 0 else -1
    return [F(s * x // g) for x in w]


# the subspaces as kernels in gl(7) = Q^49
stab_rows = [[act(unit(*divmod(s, 7)), PHI)[t] for s in range(49)] for t in T3]
so_rows = [[flat(lin((1, mm(tp(unit(*divmod(s, 7))), Bf)), (1, mm(Bf, unit(*divmod(s, 7))))))[r] for s in range(49)]
           for r in range(49)]


def rows_eig(Xop, lam):
    cols = [flat(lin((1, Xop(unit(*divmod(s, 7)))), (-lam, unit(*divmod(s, 7))))) for s in range(49)]
    return [[cols[s][r] for s in range(49)] for r in range(49)]


def hw_rows(w):
    return rows_eig(lambda X: cm(Lz, X), w) + rows_eig(lambda X: cm(Lp, X), 0)


# 1. g2
hw5 = kernel(stab_rows + hw_rows(5), 49)
ok('in g2 the highest weight-5 vectors are one line', len(hw5) == 1)
Y = [as_mat(integral(hw5[0]))]
for k in range(10):
    Y.append(cm(Lm, Y[-1]))
ok('Y_0, ..., Y_10 are integer and lie in g2',
   all(x.denominator == 1 for M in Y for x in flat(M)) and all(fixes(M) for M in Y))
ok('[L-, Y_10] = 0, [Lz, Y_k] = (5 - k) Y_k',
   all(x == 0 for x in flat(cm(Lm, Y[10]))) and all(cm(Lz, Y[k]) == lin((5 - k, Y[k])) for k in range(11)))
ok('[L+, Y_0] = 0, [L+, Y_(k+1)] = (k + 1)(10 - k) Y_k',
   all(x == 0 for x in flat(cm(Lp, Y[0]))) and all(cm(Lp, Y[k + 1]) == lin(((k + 1) * (10 - k), Y[k])) for k in range(10)))
ok('doubled Casimir 60 = 2 * 5 * 6 on the Y_k, 4 = 2 * 1 * 2 on L+-, Lz',
   all(cas2(M) == lin((60, M)) for M in Y) and all(cas2(M) == lin((4, M)) for M in (Lp, Lm, Lz)))
g2b = kernel(stab_rows, 49)
pivfree = [s for s in range(49) if any(v[s] != 0 for v in g2b)]
# free entries as in check_g2phi.py: the echelon basis is the unit vectors at the free entries
FR = [(1, 6), (2, 6), (3, 6), (4, 5), (4, 6), (5, 4), (5, 5), (5, 6), (6, 1), (6, 2), (6, 3), (6, 4), (6, 5), (6, 6)]
B14 = [Lp, Lm, Lz] + Y
Mc = [[B14[s][i][j] for (i, j) in FR] for s in range(14)]


def inv(M):
    n = len(M)
    A = [M[i][:] + [F(int(i == j)) for j in range(n)] for i in range(n)]
    for c in range(n):
        p = next(i for i in range(c, n) if A[i][c] != 0)
        A[c], A[p] = A[p], A[c]
        pv = A[c][c]
        A[c] = [x / pv for x in A[c]]
        for i in range(n):
            if i != c and A[i][c] != 0:
                f = A[i][c]
                A[i] = [x - f * y for x, y in zip(A[i], A[c])]
    return [r[n:] for r in A]


Mi = inv(Mc)
d = 1
for r in Mi:
    for x in r:
        d = d * x.denominator // gcd(d, x.denominator)
Nc = [[int(x * d) for x in r] for r in Mi]
ok('the coordinates of L+, L-, Lz, Y_0..Y_10 at the free entries are invertible (d = %d)' % d,
   all(sum(Mc[s][t] * Nc[t][u] for t in range(14)) == d * (s == u) for s in range(14) for u in range(14)))

# 2. so(B)
sob = kernel(so_rows, 49)
ok('so(B) has dimension 21', len(sob) == 21)
hw3 = kernel(so_rows + hw_rows(3), 49)
ok('in so(B) the highest weight-3 vectors are one line', len(hw3) == 1)
Z = [as_mat(integral(hw3[0]))]
for k in range(6):
    Z.append(cm(Lm, Z[-1]))
ok('Z_0, ..., Z_6 are integer, in so(B), [L-, Z_6] = 0, [Lz, Z_k] = (3 - k) Z_k, doubled Casimir 24',
   all(x.denominator == 1 for M in Z for x in flat(M)) and all(in_so(M) for M in Z)
   and all(x == 0 for x in flat(cm(Lm, Z[6]))) and all(cm(Lz, Z[k]) == lin((3 - k, Z[k])) for k in range(7))
   and all(cas2(M) == lin((24, M)) for M in Z))
ok('[L+, Z_0] = 0, [L+, Z_(k+1)] = (k + 1)(6 - k) Z_k',
   all(x == 0 for x in flat(cm(Lp, Z[0]))) and all(cm(Lp, Z[k + 1]) == lin(((k + 1) * (6 - k), Z[k])) for k in range(6)))
FS = [(i, j) for i in range(7) for j in range(7) if i + j < 6]
B21 = B14 + Z
Ms = [[B21[s][i][j] for (i, j) in FS] for s in range(21)]
Msi = inv(Ms)
d2 = 1
for r in Msi:
    for x in r:
        d2 = d2 * x.denominator // gcd(d2, x.denominator)
Ns = [[int(x * d2) for x in r] for r in Msi]
ok('so(B) = l = 1 + l = 3 + l = 5: coordinates at the 21 entries i + j < 6 invertible (d = %d)' % d2,
   all(sum(Ms[s][t] * Ns[t][u] for t in range(21)) == d2 * (s == u) for s in range(21) for u in range(21)))
ok('an element of so(B) with zero entries at i + j < 6 vanishes (the 21 entries are coordinates)',
   all(any(v[7 * i + j] != 0 for v in sob) for (i, j) in FS) and len(FS) == 21)

# 3. controls
hw5so = kernel(so_rows + hw_rows(5), 49)
ok('control: the weight-5 highest vectors of so(B) are the line of Y_0 (no l = 5 outside g2)', len(hw5so) == 1)
ok('control: Z_0 does not fix phi', not fixes(Z[0]))
ok('control: the l = 5 Casimir is not that of l = 1 or l = 3', cas2(Y[0]) != lin((4, Y[0])) and cas2(Y[0]) != lin((24, Y[0])))

if '--lean' in sys.argv:
    def zl(x):
        return str(int(x)) if x >= 0 else '(%d)' % int(x)

    def mat(X):
        return '!![%s]' % '; '.join(', '.join(zl(x) for x in row) for row in X)
    print('def Yv : Fin 11 → Matrix (Fin 7) (Fin 7) ℤ := ![\n%s]' % ',\n'.join('  ' + mat(M) for M in Y))
    print('def Zv : Fin 7 → Matrix (Fin 7) (Fin 7) ℤ := ![\n%s]' % ',\n'.join('  ' + mat(M) for M in Z))
    print('-- d = %d' % d)
    print('def NcF : Matrix (Fin 14) (Fin 14) ℤ := !![%s]' % ';\n  '.join(', '.join(zl(x) for x in r) for r in Nc))
    print('-- d2 = %d' % d2)
    print('def NsF : Matrix (Fin 21) (Fin 21) ℤ := !![%s]' % ';\n  '.join(', '.join(zl(x) for x in r) for r in Ns))
    print('def fs : Fin 21 → Fin 7 × Fin 7 := ![%s]' % ', '.join('(%d, %d)' % e for e in FS))
    print('-- so(B): entries (a, b) with a + b >= 6 from the equation at (6 - a, b)')
    for a in range(7):
        for b in range(7):
            if a + b >= 6:
                z = '' if a + b == 6 else ' z%d' % FS.index((6 - b, 6 - a))
                print('ENTRY %d %d%s' % (a, b, z))

print()
print('FAIL: %d' % len(FAIL) if FAIL else 'all checks pass')
raise SystemExit(1 if FAIL else 0)
