#!/usr/bin/env python3
"""G2 = Stab(phi) in a basis with integer data (stage 230, step C3 of notes/PLAN_fshell_20261203.md).

V7 = the orbital space l = 3 in the basis e_a = L-^a e_3 (a = 0..6, m = 3 - a): L- e_a = e_(a+1),
L+ e_(a+1) = (a + 1)(6 - a) e_a, Lz e_a = (3 - a) e_a, all integer. Exact rational arithmetic, standard library only.

1. The l = 3 so(3): [L+, L-] = 2 Lz, [Lz, L+-] = +-L+-, Casimir Lz^2 + (L+L- + L-L+)/2 = 12.
2. The SO(3)-invariant 3-forms are one line, spanned by the integer
   phi = -e036 + 2 e045 + e126 - e135 + e234 (the 4S of f^3 of check_fshell.py in this basis);
   the invariant symmetric forms are one line, B = antidiag(beta), integer.
3. Stab(phi) in gl(7) has dimension 14 (the kernel of 35 equations in 49 unknowns), contains L+-, Lz, lies in so(B)
   (dimension 21), and is closed under the bracket; as an so(3)-module it is l = 1 + l = 5 (Casimir eigenvalues 2, 30).
   Its basis in reduced echelon form over 14 free entries has denominators 2: twice it is integer.
4. Controls: phi with 2 e045 replaced by e045 is moved by L+; the degenerate e012 + e345 has a stabilizer of
   another dimension.
With --lean the data and the linear_combination certificates for LeanFS/G2Phi.lean are printed.
"""
import itertools
import sys
from fractions import Fraction as F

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


Lp, Lm, Lz = zero(), zero(), zero()
for a in range(7):
    Lz[a][a] = F(3 - a)
    if a < 6:
        Lm[a + 1][a] = F(1)
        Lp[a][a + 1] = F((a + 1) * (6 - a))
ID = [[F(int(i == j)) for j in range(7)] for i in range(7)]
ok('[L+, L-] = 2 Lz, [Lz, L+] = L+, [Lz, L-] = -L-',
   cm(Lp, Lm) == lin((2, Lz)) and cm(Lz, Lp) == Lp and cm(Lz, Lm) == lin((-1, Lm)))
ok('Casimir Lz^2 + (L+L- + L-L+)/2 = 12 = l(l+1), l = 3',
   lin((1, mm(Lz, Lz)), (F(1, 2), mm(Lp, Lm)), (F(1, 2), mm(Lm, Lp))) == lin((12, ID)))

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
    """(X.phi)_ijk = sum_l X_li phi_ljk + X_lj phi_ilk + X_lk phi_ijl (as in LeanFS/G2Phi.lean)."""
    return {t: sum(X[l][t[0]] * comp(phi, l, t[1], t[2]) + X[l][t[1]] * comp(phi, t[0], l, t[2])
                   + X[l][t[2]] * comp(phi, t[0], t[1], l) for l in range(7)) for t in T3}


def rref(rows, n):
    """Reduced row echelon form with the combination of the original rows giving each pivot row."""
    A = [r[:] + [F(int(i == j)) for j in range(len(rows))] for i, r in enumerate(rows)]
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
    return piv, A[:r]


def kernel(rows, n):
    piv, A = rref(rows, n)
    free = [c for c in range(n) if c not in piv]
    basis = []
    for f in free:
        x = [F(0)] * n
        x[f] = F(1)
        for i, c in enumerate(piv):
            x[c] = -A[i][f]
        basis.append(x)
    return basis, piv, free, A


def unit(i, j):
    M = zero()
    M[i][j] = F(1)
    return M


def stab_rows(phi):
    cols = [act(unit(i, j), phi) for i in range(7) for j in range(7)]
    return [[cols[s][t] for s in range(49)] for t in T3]


def as_mat(v):
    return [v[7 * i:7 * i + 7] for i in range(7)]


def flat(M):
    return [x for r in M for x in r]


# invariant 3-forms
rows = []
for X in (Lp, Lm, Lz):
    cols = [act(X, {t: F(1)}) for t in T3]
    rows += [[cols[s][t] for s in range(35)] for t in T3]
inv3, _, _, _ = kernel(rows, 35)
PHI = {(0, 3, 6): F(-1), (0, 4, 5): F(2), (1, 2, 6): F(1), (1, 3, 5): F(-1), (2, 3, 4): F(1)}
ok('the SO(3)-invariant 3-forms are one line, spanned by phi = -e036 + 2 e045 + e126 - e135 + e234',
   len(inv3) == 1 and all(v == 0 for X in (Lp, Lm, Lz) for v in act(X, PHI).values())
   and all(PHI.get(t, F(0)) == inv3[0][s] * (PHI[(0, 3, 6)] / inv3[0][T3.index((0, 3, 6))]) for s, t in enumerate(T3)))
# invariant symmetric forms: X^T B + B X = 0 for X = L+-, Lz
cols = []
for s in range(49):
    Bs = as_mat([F(int(s == t)) for t in range(49)])
    cols.append([x for X in (Lp, Lm, Lz) for x in flat(lin((1, mm(tp(X), Bs)), (1, mm(Bs, X))))])
symrows = [[F(int(s == 7 * i + j)) - F(int(s == 7 * j + i)) for s in range(49)] for i in range(7) for j in range(7)]
invB, _, _, _ = kernel([[cols[s][r] for s in range(49)] for r in range(len(cols[0]))] + symrows, 49)
Bv = as_mat(invB[0])
b0 = Bv[0][6]
BETA = [Bv[a][6 - a] / b0 for a in range(7)]
Bf = [[BETA[a] if b == 6 - a else F(0) for b in range(7)] for a in range(7)]
ok('the invariant symmetric forms are one line, B = antidiag(%s)' % ', '.join(str(b) for b in BETA),
   len(invB) == 1 and Bv == lin((b0, Bf)) and all(x.denominator == 1 for x in BETA))


def in_so(X):
    return all(x == 0 for x in flat(lin((1, mm(tp(X), Bf)), (1, mm(Bf, X)))))


socols = [flat(lin((1, mm(tp(unit(*divmod(s, 7))), Bf)), (1, mm(Bf, unit(*divmod(s, 7)))))) for s in range(49)]
soB, _, _, _ = kernel([[socols[s][r] for s in range(49)] for r in range(49)], 49)
ok('so(B) has dimension 21', len(soB) == 21)

g2, piv, free, A = kernel(stab_rows(PHI), 49)
G2M = [as_mat(v) for v in g2]
ok('Stab(phi) in gl(7) has dimension 14', len(g2) == 14)
ok('L+, L-, Lz kill phi (so(3) inside Stab(phi))',
   all(all(v == 0 for v in act(X, PHI).values()) for X in (Lp, Lm, Lz)))
ok('Stab(phi) lies in so(B)', all(in_so(X) for X in G2M))


def coords(X):
    return [flat(X)[f] for f in free]


def in_span(X):
    Y = lin(*[(-c, B) for c, B in zip(coords(X), G2M)], (1, X))
    return all(x == 0 for x in flat(Y))


ok('Stab(phi) is closed under the bracket', all(in_span(cm(X, Y)) for X in G2M for Y in G2M))
# so(3)-module structure: ad Casimir on Stab(phi) in the coordinates
adC = []
for X in G2M:
    Y = lin((1, cm(Lz, cm(Lz, X))), (F(1, 2), cm(Lp, cm(Lm, X))), (F(1, 2), cm(Lm, cm(Lp, X))))
    adC.append(coords(Y))
M = [[adC[j][i] for j in range(14)] for i in range(14)]
k2, _, _, _ = kernel([[M[i][j] - 2 * (i == j) for j in range(14)] for i in range(14)], 14)
k30, _, _, _ = kernel([[M[i][j] - 30 * (i == j) for j in range(14)] for i in range(14)], 14)
ok('as an so(3)-module Stab(phi) = l = 1 + l = 5 (ad Casimir 2 on 3, 30 on 11)', len(k2) == 3 and len(k30) == 11)
ok('twice the echelon basis is integer', all((2 * x).denominator == 1 for v in g2 for x in v))
print('     free entries:', [divmod(f, 7) for f in free])

# controls
bad = dict(PHI)
bad[(0, 4, 5)] = F(1)
gb, _, _, _ = kernel(stab_rows(bad), 49)
ok('control: phi with e045 instead of 2 e045 is moved by L+ (a generic 3-form still, stabilizer %d)' % len(gb),
   any(v != 0 for v in act(Lp, bad).values()))
gd, _, _, _ = kernel(stab_rows({(0, 1, 2): F(1), (3, 4, 5): F(1)}), 49)
ok('control: the degenerate 3-form e012 + e345 has a stabilizer of dimension %d, not 14' % len(gd), len(gd) != 14)

if '--lean' in sys.argv:
    def zl(x):
        return str(int(x)) if x >= 0 else '(%d)' % int(x)
    print('-- free entries')
    print('def fr : Fin 14 → Fin 7 × Fin 7 := ![%s]' % ', '.join('(%d, %d)' % divmod(f, 7) for f in free))
    print('def gB : Fin 14 → Matrix (Fin 7) (Fin 7) ℤ := ![')
    print(',\n'.join('  !![%s]' % '; '.join(', '.join(zl(2 * x) for x in row) for row in X) for X in G2M) + ']')
    print('-- B')
    print('def Bf : Matrix (Fin 7) (Fin 7) ℤ := !![%s]' % '; '.join(', '.join(zl(x) for x in row) for row in Bf))
    print('-- equations e_ijk: (X.phi)_ijk = 0 expanded')
    for t, row in zip(T3, stab_rows(PHI)):
        print('e%d%d%d: %s = 0' % (*t, ' + '.join('(%s) * X %d %d' % (row[s], *divmod(s, 7)) for s in range(49) if row[s])))
    print('-- certificates: entry (i, j) = combination of equations e_ijk and the free entries')
    for r, c in enumerate(piv):
        comb = A[r][49:]
        terms = ['(%s) * e%d%d%d' % (comb[e], *T3[e]) for e in range(35) if comb[e] != 0]
        terms += ['(%s) * z%d' % (-A[r][f], t) for t, f in enumerate(free) if A[r][f] != 0]
        print('(%d, %d): linear_combination %s' % (*divmod(c, 7), ' + '.join(terms)))

print()
print('FAIL: %d' % len(FAIL) if FAIL else 'all checks pass')
raise SystemExit(1 if FAIL else 0)
