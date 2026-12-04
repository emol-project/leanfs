"""Stage 246 (step C4c-11): the Casimir of so(7, B) separates Racah's W = (000), (100), (110), (111), (200), (300).

Standard library only. Basis X_0..X_20 of so(7, B): L+, L-, Lz, Y_0..Y_10 (G2Dec), Z_0..Z_6 (SoDec, Z_0 the
weight-3 top, Z_(k+1) = [L-, Z_k]). With the trace form K_ab = tr(X_a X_b):

* K^-1 has one nonzero entry per row, at a partner pi (L+ <-> L-, Lz, Y_k <-> Y_(10-k), Z_k <-> Z_(6-k)), and on
  g2 it is that of G2Casimir (the same w); w_a = D K^-1_(a, pi a) are integers;
* the structure constants dF [X_a, X_b] = sum_d f_abd X_d are integers and the invariance identity
  w_(pi y) f_(a, pi y, x) + w_x f_(a, pi x, y) = 0 holds;
* the values of C = sum w_a X_a X_(pi a) / D: on V7 (matrices), so(7) (adjoint, = wedge^2 V7), wedge^3 V7 (all 35
  basis tensors), Sym^2_0 V7 and Sym^3_0 V7 (every string vector of check_sym2, check_sym3), and 0 on B;
* the values are proportional to Racah's G(W) = [w1(w1 + 5) + w2(w2 + 3) + w3(w3 + 1)] / 10, the same factor for
  all six W, so they are distinct.

Controls: on wedge^3 V7 the g2 part of C alone is not scalar (it separates 1, 7, 27); without the Z-weights the
invariance identity fails.

With --lean <file>, writes the data of LeanFS/SoCasimirData.lean.
"""
import contextlib
import io
import itertools
import math
import os
import sys
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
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


def lin(*terms):
    return [[sum(c * M[i][j] for c, M in terms) for j in R7] for i in R7]


def ad(A, B):
    return lin((1, mm(A, B)), (-1, mm(B, A)))


def tr(A):
    return sum(A[i][i] for i in R7)


def tp(A):
    return [[A[j][i] for j in R7] for i in R7]


Y = [[[0] * N for _ in R7]]
Y[0][0][5] = 1
Y[0][1][6] = 1
for k in range(10):
    Y.append(ad(Lm, Y[-1]))
Z = [[[0] * N for _ in R7]]
for (i, j), v in {(0, 3): 1, (1, 4): 2, (2, 5): 2, (3, 6): 1}.items():
    Z[0][i][j] = v
for k in range(6):
    Z.append(ad(Lm, Z[-1]))
X = [Lp, Lm, Lz] + Y + Z
NB = len(X)

ok = True


def check(name, cond):
    global ok
    ok = ok and cond
    print('%-72s %s' % (name, 'ok' if cond else 'FAIL'))


def solve(A, b):
    n = len(A[0])
    M = [[F(v) for v in row] + [F(bb)] for row, bb in zip(A, b)]
    r = 0
    piv = []
    for c in range(n):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        M[r] = [v / M[r][c] for v in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [a - f * bb for a, bb in zip(M[i], M[r])]
        piv.append(c)
        r += 1
    if any(M[i][n] != 0 for i in range(r, len(M))) or len(piv) < n:
        return None
    return [M[i][n] for i in range(n)]


def lcm_den(vals):
    d = 1
    for v in vals:
        d = d * F(v).denominator // math.gcd(d, F(v).denominator)
    return d


check('the 21 matrices are in so(7, B) (X^T B + B X = 0)', all(
    lin((1, mm(tp(M), Bf)), (1, mm(Bf, M))) == [[0] * N for _ in R7] for M in X))
K = [[tr(mm(X[a], X[b])) for b in range(NB)] for a in range(NB)]
cols = [solve(K, [int(i == j) for i in range(NB)]) for j in range(NB)]
check('the trace form is nondegenerate on so(7, B)', None not in cols)
Kinv = [[cols[j][i] for j in range(NB)] for i in range(NB)]
PI = []
for a in range(NB):
    nz = [b for b in range(NB) if Kinv[a][b] != 0]
    PI.append(nz[0] if len(nz) == 1 else None)
check('K^-1 has one nonzero entry per row (the partner)', None not in PI)
check('partner: L+ <-> L-, Lz, Y_k <-> Y_(10-k), Z_k <-> Z_(6-k)',
      PI[:3] == [1, 0, 2] and PI[3:14] == [13 - k for k in range(11)] and PI[14:] == [20 - k for k in range(7)])
D = lcm_den(Kinv[a][PI[a]] for a in range(NB))
W = [int(Kinv[a][PI[a]] * D) for a in range(NB)]
check('w symmetric under the partner', all(W[PI[a]] == W[a] for a in range(NB)))
check('on g2 the weights are those of G2Casimir (168 K^-1)', [Kinv[a][PI[a]] * 168 for a in range(14)] ==
      [3, 3, 6, -2, 2, -2, 2, -2, 2, -2, 2, -2, 2, -2])

flat = [[X[d][i][j] for d in range(NB)] for i in R7 for j in R7]
fr = {}
for a in range(NB):
    for b in range(NB):
        br = ad(X[a], X[b])
        fr[a, b] = solve(flat, [br[i][j] for i in R7 for j in R7])
check('[X_a, X_b] lies in the span of the basis', all(v is not None for v in fr.values()))
dF = lcm_den(v for f in fr.values() for v in f)
fZ = {k: [int(v * dF) for v in f] for k, f in fr.items()}


def inv_ok(w):
    return all(w[PI[y]] * fZ[a, PI[y]][x] + w[x] * fZ[a, PI[x]][y] == 0
               for a in range(NB) for x in range(NB) for y in range(NB))


check('invariance: w_(pi y) f_(a, pi y, x) + w_x f_(a, pi x, y) = 0', inv_ok(W))
check('control: without the Z-weights the invariance fails', not inv_ok(W[:14] + [0] * 7))

C7 = lin(*[(W[b], mm(X[b], X[PI[b]])) for b in range(NB)])
c7 = F(C7[0][0], D)
check('C on V7 is scalar (matrices)', all(C7[i][j] == (C7[0][0] if i == j else 0) for i in R7 for j in R7))
adC = [lin(*[(W[b], ad(X[b], ad(X[PI[b]], X[a]))) for b in range(NB)]) for a in range(NB)]
i0, j0 = next((i, j) for i in R7 for j in R7 if X[0][i][j])
c21 = F(adC[0][i0][j0], X[0][i0][j0] * D)
check('C on so(7) (adjoint) is scalar', all(adC[a] == lin((c21 * D, X[a])) for a in range(NB)))


def act3(M, T):
    return {(i, j, k): sum(M[l][i] * T.get((l, j, k), 0) + M[l][j] * T.get((i, l, k), 0) + M[l][k] * T.get((i, j, l), 0)
                           for l in R7) for i in R7 for j in R7 for k in R7}


def cas3(T, idx):
    out = {}
    for b in idx:
        U = act3(X[b], act3(X[PI[b]], T))
        for key, v in U.items():
            out[key] = out.get(key, 0) + W[b] * v
    return out


def ratio3(U, T):
    key = next(k for k in T if T[k])
    lam = F(U.get(key, 0), T[key])
    return lam if all(F(U.get(k, 0)) == lam * T.get(k, 0) for k in set(U) | set(T)) else None


def sign(p):
    s = 1
    for i in range(3):
        for j in range(i + 1, 3):
            if p[i] > p[j]:
                s = -s
    return s


ALL = range(NB)
E3 = [{p: sign([t.index(x) for x in p]) for p in itertools.permutations(t)} for t in itertools.combinations(R7, 3)]
r35 = [ratio3(cas3(T, ALL), T) for T in E3]
check('C is scalar on wedge^3 V7 (all 35 basis tensors)', None not in r35 and len(set(r35)) == 1)
c35 = r35[0] / D
g2part = {ratio3(cas3(T, range(14)), T) for T in E3[:5]}
check('control: the g2 part alone is not scalar on wedge^3 V7', None in g2part or len(g2part) > 1)


def actS(M, S):
    return lin((1, mm(tp(M), S)), (1, mm(S, M)))


def casS(S):
    return lin(*[(W[b], actS(X[b], actS(X[PI[b]], S))) for b in range(NB)])


check('C B = 0', all(v == 0 for row in casS(Bf) for v in row))


def load(name):
    g = {'__name__': 'loaded_' + name}
    argv = sys.argv
    sys.argv = [name]
    try:
        with contextlib.redirect_stdout(io.StringIO()):
            exec(compile(open(os.path.join(HERE, name), encoding='utf-8').read(), name, 'exec'), g)
    except SystemExit:
        pass
    finally:
        sys.argv = argv
    assert g.get('ok'), name
    return g


g2 = load('check_sym2.py')
E00 = g2['V'][0]
c27 = F(casS(E00)[0][0], D)
check('C = %s on every string vector of Sym^2_0' % c27, all(casS(S) == lin((c27 * D, S)) for S in g2['V']))
g3 = load('check_sym3.py')
V3 = [g3['full'](v) for v in g3['V']]
r77 = [ratio3(cas3(T, ALL), T) for T in V3]
check('C is scalar on every string vector of Sym^3_0', None not in r77 and len(set(r77)) == 1)
c77 = r77[0] / D


def racah(w):
    return F(w[0] * (w[0] + 5) + w[1] * (w[1] + 3) + w[2] * (w[2] + 1), 10)


vals = {(0, 0, 0): F(0), (1, 0, 0): c7, (1, 1, 0): c21, (1, 1, 1): c35, (2, 0, 0): c27, (3, 0, 0): c77}
fac = {w: (v / racah(w) if racah(w) else None) for w, v in vals.items()}
check('C / G(W) is the same factor for the five nontrivial W',
      len({f for f in fac.values() if f is not None}) == 1)
check('the six values are distinct', len(set(vals.values())) == 6)
print('all checks passed:', ok)
print('D', D, 'dF', dF, 'w', W)
print('values', {str(w): str(v) for w, v in vals.items()}, 'C / G(W)', str(fac[(1, 0, 0)]))


def lit(x):
    return str(x) if x >= 0 else '(%d)' % x


if '--lean' in sys.argv:
    out = ['def pc21 : Fin 21 → Fin 21 := ![%s]' % ', '.join(str(p) for p in PI),
           'def wc21 : Fin 21 → ℤ := ![%s]' % ', '.join(lit(w) for w in W),
           'def fZ21 : Fin 21 → Fin 21 → Fin 21 → ℤ := ![%s]' % ',\n  '.join(
               '![%s]' % ', '.join('![%s]' % ', '.join(lit(v) for v in fZ[a, b]) for b in range(NB))
               for a in range(NB))]
    open(sys.argv[sys.argv.index('--lean') + 1], 'w', encoding='utf-8', newline='').write('\n\n'.join(out) + '\n')
sys.exit(0 if ok else 1)
