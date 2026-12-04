"""Stage 242 (step C4c-7): the two 27s are isomorphic g2-modules: Sym^2_0 V7 = (20) = the 27 of wedge^3 V7.

Self-contained (standard library only). The map F(S) = (B S) . phi sends a symmetric 2-tensor S to a 3-form
(B S in gl(7) acting on phi as in G2Phi.actQ). For X in g2, B X^T = -X B gives B (X^T S + S X) = [B S, X], so
X . F(S) = F(X . S) (X . phi = 0 and the bracket rule of actQ). Here, with the strings v_0..v_26 of the traceless
symmetric matrices (as in check_sym2.py):

* X . F(S) = F(X . S) for the 14 basis elements X of g2 and S = B, v_0, ..., v_26;
* F(B) = 3 phi, F(v_k) is fm-orthogonal to phi and the chi_a (so F maps the 27 into W27 of G2Wedge3);
* the 27 tensors F(v_k) have rank 27.

Control: without B (F'(S) = S . phi) the map is not equivariant.

With --lean <file>, writes the sorted coordinates of F(v_k) for LeanFS/G2Iso27.lean.
"""
import sys
import math
from fractions import Fraction as F

N = 7
R7 = range(N)
Lp = [[0] * N for _ in R7]
for a, c in enumerate([6, 10, 12, 12, 10, 6]):
    Lp[a][a + 1] = c
Lm = [[1 if i == j + 1 else 0 for j in R7] for i in R7]
Lz = [[(3 - i) if i == j else 0 for j in R7] for i in R7]
Bf = [[(-1) ** i if j == 6 - i else 0 for j in R7] for i in R7]


def mm(A, B):
    return [[sum(A[i][k] * B[k][j] for k in R7) for j in R7] for i in R7]


def tr(A):
    return [[A[j][i] for j in R7] for i in R7]


def add(A, B, c=1):
    return [[A[i][j] + c * B[i][j] for j in R7] for i in R7]


def ad(A, B):
    return add(mm(A, B), mm(B, A), -1)


def act(X, S):
    return add(mm(tr(X), S), mm(S, X))


def zero(A):
    return all(v == 0 for r in A for v in r)


def flat(A):
    return [A[i][j] for i in R7 for j in R7]


def unflat(v):
    return [[v[7 * i + j] for j in R7] for i in R7]


def tB(S):
    return sum(Bf[i][j] * S[i][j] for i in R7 for j in R7)


ok = True


def check(name, cond):
    global ok
    ok = ok and cond
    print('%-66s %s' % (name, 'ok' if cond else 'FAIL'))


def nullspace(rows, n):
    A = [[F(v) for v in r] for r in rows]
    piv = []
    r = 0
    for c in range(n):
        p = next((i for i in range(r, len(A)) if A[i][c] != 0), None)
        if p is None:
            continue
        A[r], A[p] = A[p], A[r]
        A[r] = [v / A[r][c] for v in A[r]]
        for i in range(len(A)):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [a - f * b for a, b in zip(A[i], A[r])]
        piv.append(c)
        r += 1
    out = []
    for f in [c for c in range(n) if c not in piv]:
        x = [F(0)] * n
        x[f] = F(1)
        for i, c in enumerate(piv):
            x[c] = -A[i][f]
        out.append(x)
    return out


def prim(x):
    d = 1
    for v in x:
        d = d * F(v).denominator // math.gcd(d, F(v).denominator)
    y = [int(F(v) * d) for v in x]
    g = 0
    for v in y:
        g = math.gcd(g, v)
    y = [v // g for v in y]
    s0 = next(v for v in y if v)
    return [-v for v in y] if s0 < 0 else y


Y = [[[0] * N for _ in R7]]
Y[0][0][5] = 1
Y[0][1][6] = 1
for k in range(10):
    Y.append(ad(Lm, Y[-1]))
BASIS = [Lp, Lm, Lz] + Y   # G2Dec.bZ: inl 0, 1, 2 and inr k
check('B B = 1, B symmetric', mm(Bf, Bf) == [[int(i == j) for j in R7] for i in R7] and tr(Bf) == Bf)
check('X^T B + B X = 0 on the basis of g2 (so X . B = 0)', all(zero(act(X, Bf)) for X in BASIS))
check('B X^T + X B = 0 on the basis (t is g2-invariant)', all(zero(add(mm(Bf, tr(X)), mm(X, Bf))) for X in BASIS))
check('t(B) = 7', tB(Bf) == 7)
check('control: X . B != 0 for X = E_00 (not in so(B))', not zero(act([[int(i == j == 0) for j in R7] for i in R7], Bf)))

# ---------- strings ----------
WT = [[6 - i - j for j in R7] for i in R7]
V = []
for l in (6, 4, 2):
    # symmetric S on weight l (entries i <= j with 6 - i - j = l), t(S) = 0, L- . S = 0
    sub = [(i, j) for i in R7 for j in R7 if i <= j and WT[i][j] == l]

    def mk(x):
        S = [[0] * N for _ in R7]
        for c, (i, j) in zip(x, sub):
            S[i][j] = c
            S[j][i] = c
        return S
    cols = [flat(act(Lm, mk([int(a == b) for b in range(len(sub))]))) for a in range(len(sub))]
    cols = [c + [tB(mk([int(a == b) for b in range(len(sub))]))] for a, c in enumerate(cols)]
    ns = nullspace([[cols[a][r] for a in range(len(sub))] for r in range(50)], len(sub))
    check('weight %d: the top (kernel of L-, t = 0) is one-dimensional' % l, len(ns) == 1)
    S = mk(ns[0])
    S = unflat(prim(flat(S)))
    for k in range(2 * l + 1):
        V.append(S)
        T = act(Lp, S)
        S = unflat(prim(flat(T))) if not zero(T) else T
    check('the l = %d string ends' % l, zero(S))
check('27 symmetric matrices with t = 0', len(V) == 27 and all(tr(S) == S and tB(S) == 0 for S in V))

# ---------- 3-tensors ----------
import itertools


def sign(p):
    s = 1
    for i in range(len(p)):
        for j in range(i + 1, len(p)):
            if p[i] > p[j]:
                s = -s
    return s


def e3(a, b, c):
    T = {}
    for p in itertools.permutations(range(3)):
        T[tuple([a, b, c][x] for x in p)] = sign(p)
    return T


def tadd(*terms):
    R = {}
    for c, T in terms:
        for k, v in T.items():
            R[k] = R.get(k, 0) + c * v
    return {k: v for k, v in R.items() if v}


def get(T, i, j, k):
    return T.get((i, j, k), 0)


PHI = tadd((-1, e3(0, 3, 6)), (2, e3(0, 4, 5)), (1, e3(1, 2, 6)), (-1, e3(1, 3, 5)), (1, e3(2, 3, 4)))
TRI = [(0, 3, 6)] + [t for t in itertools.combinations(R7, 3) if t != (0, 3, 6)]
IDX = {t: s for s, t in enumerate(TRI)}
NT = len(TRI)
RT = [IDX[(6 - c, 6 - b, 6 - a)] for (a, b, c) in TRI]
SG = [(-1) ** (a + b + c) for (a, b, c) in TRI]


def act3(X, T):
    R = {}
    for i in R7:
        for j in R7:
            for k in R7:
                v = sum(X[l][i] * get(T, l, j, k) + X[l][j] * get(T, i, l, k) + X[l][k] * get(T, i, j, l) for l in R7)
                if v:
                    R[(i, j, k)] = v
    return R


def Fmap(S, withB=True):
    return act3(mm(Bf, S) if withB else S, PHI)


def coords(T):
    return [get(T, *t) for t in TRI]


check('X . F(S) = F(X . S) (X in the basis of g2, S = B, v_k)', all(
    act3(X, Fmap(S)) == Fmap(act(X, S)) for X in BASIS for S in [Bf] + V))
check('F(B) = 3 phi', Fmap(Bf) == {k: 3 * v for k, v in PHI.items()})
check('control: S -> S . phi is not equivariant', not all(
    act3(X, Fmap(S, False)) == Fmap(act(X, S), False) for X in BASIS for S in V))
PhiM = [[[-sum(Bf[i][k] * get(PHI, a, k, j) for k in R7) for j in R7] for i in R7] for a in R7]
U8c = [coords(PHI)] + [coords(act3(PhiM[a], PHI)) for a in R7]
FC = [coords(Fmap(S)) for S in V]
check('F(v_k) fm-orthogonal to phi and the chi_a', all(
    sum(SG[s] * c[s] * U[RT[s]] for s in range(NT)) == 0 for c in FC for U in U8c))
check('rank of F(v_0), ..., F(v_26) = 27', len(nullspace([[c[s] for c in FC] for s in range(NT)], 27)) == 0)
print('all checks passed:', ok)


def lit(x):
    return str(x) if x >= 0 else '(%d)' % x


if '--lean' in sys.argv:
    out = 'def FZc : Fin 27 → Fin 35 → ℤ := ![%s]\n' % ',\n  '.join(
        '![%s]' % ', '.join(lit(x) for x in c) for c in FC)
    open(sys.argv[sys.argv.index('--lean') + 1], 'w', encoding='utf-8', newline='').write(out)
sys.exit(0 if ok else 1)
