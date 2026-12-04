"""Stage 245 (step C4c-10): the Casimir of g2 separates 1, 7, 14, 27, 77 (Racah's G(U)).

Standard library only. Basis X_0..X_13 of g2: L+, L-, Lz, Y_0..Y_10 (G2Dec.bZ through finSumFinEquiv). With the
trace form K_ab = tr(X_a X_b):

* K^-1 has one nonzero entry per row, at a partner pi(a) (pi an involution: L+ <-> L-, Lz, Y_k <-> Y_(10-k));
  w_a = D K^-1_(a, pi a) are integers for D below;
* the structure constants dF [X_a, X_b] = sum_d f_abd X_d are integers, and the invariance of K gives
  w_(pi y) f_(a, pi y, x) + w_x f_(a, pi x, y) = 0 for all a, x, y (so C = sum_a w_a X_a X_(pi a) commutes with g2
  in every representation);
* the values of C / D: on V7 (as matrices), on g2 (adjoint), on the tops e_0 ^ e_1 ^ e_2 of (wedge^3)_27,
  E_00 of Sym^2_0 (action X^T S + S X), e_0 e_0 e_0 of Sym^3_0 (action of G2Phi.actQ), and on phi and B (zero);
* the values are distinct, in the ratio 0 : 12 : 24 : 28 : 48 for 1, 7, 14, 27, 77 (C = 2, 4, 14/3, 8), and the 27s agree;
* on every string vector of check_irr27, check_sym2, check_sym3 (run silently) C v_k = c v_k.

Controls: without the Y-terms C is not scalar on the 27 (it is the so(3) Casimir there); with the Y-weights
doubled the invariance identity fails.

With --lean <file>, writes the data of LeanFS/G2Casimir.lean.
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
X = [Lp, Lm, Lz] + Y
NB = len(X)

ok = True


def check(name, cond):
    global ok
    ok = ok and cond
    print('%-72s %s' % (name, 'ok' if cond else 'FAIL'))


def solve(A, b):
    """Solve A x = b exactly (A has independent columns); None if inconsistent."""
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


# trace form and its inverse
K = [[tr(mm(X[a], X[b])) for b in range(NB)] for a in range(NB)]
Kinv = [solve(K, [int(i == j) for i in range(NB)]) for j in range(NB)]   # columns
Kinv = [[Kinv[j][i] for j in range(NB)] for i in range(NB)]
PI = []
for a in range(NB):
    nz = [b for b in range(NB) if Kinv[a][b] != 0]
    PI.append(nz[0] if len(nz) == 1 else None)
check('K^-1 has one nonzero entry per row (the partner)', None not in PI)
check('the partner is an involution: L+ <-> L-, Lz, Y_k <-> Y_(10-k)',
      all(PI[PI[a]] == a for a in range(NB)) and PI[:3] == [1, 0, 2] and PI[3:] == [13 - k for k in range(11)])
D = lcm_den(Kinv[a][PI[a]] for a in range(NB))
W = [int(Kinv[a][PI[a]] * D) for a in range(NB)]
check('w symmetric under the partner', all(W[PI[a]] == W[a] for a in range(NB)))

# structure constants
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
check('control: with the Y-weights doubled the invariance fails', not inv_ok(W[:3] + [2 * w for w in W[3:]]))

# Casimir on V7 and on g2
C7 = lin(*[(W[b], mm(X[b], X[PI[b]])) for b in range(NB)])
c7 = F(C7[0][0], D)
check('C on V7 is scalar (matrices)', all(C7[i][j] == (C7[0][0] if i == j else 0) for i in R7 for j in R7))
check('C on V7 with the action v -> X^T v is the same scalar',
      lin(*[(W[b], mm(tp(X[b]), tp(X[PI[b]]))) for b in range(NB)]) == C7)
adC = [lin(*[(W[b], ad(X[b], ad(X[PI[b]], X[a]))) for b in range(NB)]) for a in range(NB)]
c14 = F(next(adC[0][i][j] for i in R7 for j in R7 if X[0][i][j]), X[0][next(
    (i, j) for i in R7 for j in R7 if X[0][i][j])[0]][next((i, j) for i in R7 for j in R7 if X[0][i][j])[1]] * D)
check('C on g2 (adjoint) is scalar', all(adC[a] == lin((c14 * D, X[a])) for a in range(NB)))


# tensors
def act3(M, T):
    return {(i, j, k): sum(M[l][i] * T.get((l, j, k), 0) + M[l][j] * T.get((i, l, k), 0) + M[l][k] * T.get((i, j, l), 0)
                           for l in R7) for i in R7 for j in R7 for k in R7}


def cas3(T):
    out = {}
    for b in range(NB):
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


T27 = {p: sign(p) for p in itertools.permutations((0, 1, 2))}
T77 = {(0, 0, 0): 1}
c27 = ratio3(cas3(T27), T27)
c77 = ratio3(cas3(T77), T77)
c27 = c27 / D if c27 is not None else None
c77 = c77 / D if c77 is not None else None
check('top e0^e1^e2 of (wedge^3)_27 is a C-eigenvector', c27 is not None)
check('top e0 e0 e0 of Sym^3_0 is a C-eigenvector', c77 is not None)
E00 = [[int(i == 0 and j == 0) for j in R7] for i in R7]


def actS(M, S):
    return lin((1, mm(tp(M), S)), (1, mm(S, M)))


def casS(S):
    return lin(*[(W[b], actS(X[b], actS(X[PI[b]], S))) for b in range(NB)])


c27s = F(casS(E00)[0][0], D)
check('top E00 of Sym^2_0 is a C-eigenvector', casS(E00) == lin((c27s * D, E00)))
PHI = {}
for (sg, (a, b, c)) in [(-1, (0, 3, 6)), (2, (0, 4, 5)), (1, (1, 2, 6)), (-1, (1, 3, 5)), (1, (2, 3, 4))]:
    for p in itertools.permutations((a, b, c)):
        PHI[p] = sg * sign([(a, b, c).index(x) for x in p])
check('C phi = 0 and C B = 0', all(v == 0 for v in cas3(PHI).values()) and all(
    v == 0 for row in casS(Bf) for v in row))
vals = {'1': F(0), '7': c7, '14': c14, '27': c27, '77': c77}
check('the two 27s have the same value', c27 == c27s)
check('the values of 1, 7, 14, 27, 77 are distinct', len(set(vals.values())) == 5)
check('ratio 0 : 12 : 24 : 28 : 48 (2, 4, 14/3, 8; k(k + 5)/3 on k w_1)', all(vals[k] * 12 == c7 * r for k, r in
                                          (('1', 0), ('7', 12), ('14', 24), ('27', 28), ('77', 48))))


# every string vector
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


g1 = load('check_irr27.py')
g2 = load('check_sym2.py')
g3 = load('check_sym3.py')
V1 = [{(i, j, k): sum(v[s] * g1['get'](g1['e3'](*g1['TRI'][s]), i, j, k) for s in range(35) if v[s])
       for i in R7 for j in R7 for k in R7} for v in g1['V']]
check('C = %s on all 27 strings vectors of (wedge^3)_27' % c27, all(ratio3(cas3(T), T) == c27 * D for T in V1))
check('C = %s on all 27 strings vectors of Sym^2_0' % c27s, all(casS(S) == lin((c27s * D, S)) for S in g2['V']))
V3 = [g3['full'](v) for v in g3['V']]
check('C = %s on all 77 strings vectors of Sym^3_0' % c77, all(ratio3(cas3(T), T) == c77 * D for T in V3))


def cas_noY(T):
    out = {}
    for b in range(3):
        U = act3(X[b], act3(X[PI[b]], T))
        for key, v in U.items():
            out[key] = out.get(key, 0) + W[b] * v
    return out


check('control: without the Y-terms C is not scalar on (wedge^3)_27',
      len({ratio3(cas_noY(T), T) for T in V1}) > 1)
print('all checks passed:', ok)
print('D', D, 'w', W, 'dF', dF, 'values', {k: str(v) for k, v in vals.items()})


def lit(x):
    return str(x) if x >= 0 else '(%d)' % x


if '--lean' in sys.argv:
    out = ['def pc : Fin 14 → Fin 14 := ![%s]' % ', '.join(str(p) for p in PI),
           'def wc : Fin 14 → ℤ := ![%s]' % ', '.join(lit(w) for w in W),
           'def fZ : Fin 14 → Fin 14 → Fin 14 → ℤ := ![%s]' % ',\n  '.join(
               '![%s]' % ', '.join('![%s]' % ', '.join(lit(v) for v in fZ[a, b]) for b in range(NB))
               for a in range(NB))]
    open(sys.argv[sys.argv.index('--lean') + 1], 'w', encoding='utf-8', newline='').write('\n\n'.join(out) + '\n')
sys.exit(0 if ok else 1)
