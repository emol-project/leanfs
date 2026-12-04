"""Stage 247 (step C4c-12): wedge^3 V7 is an irreducible so(7, B)-module (Racah's W = (111)), with C = 6.

Self-contained except for the last check (standard library only). In the sorted coordinates of wedge^3 V7 (the 35
triples of PhiUnique.tri) the action T -> X . T of G2Phi.actQ is x -> x R_X. With the 21 matrices of
so(7, B) (L+, L-, Lz, Y_0..Y_10, Z_0..Z_6, the order of SoCasimirData.cX):

* the five so(3) strings of wedge^3 V7: the tops of weights 6, 4, 3, 2, 0 (the kernel of R_(L-) on the weight
  space, one-dimensional each) and their images under R_(L+), made primitive: v_0..v_12 (l = 6), v_13..v_21
  (l = 4), v_22..v_28 (l = 3), v_29..v_33 (l = 2), v_34 (l = 0);
* H = R_(L-) R_(L+) + R_(Lz)^2 is diagonal on them with 35 distinct integer eigenvalues (they are a basis);
* the edges: L- and L+ along the strings, and one generator per top (k = 13, 22, 29, 34) joining it to an earlier
  vector in both directions; the tops 22 (the 7) and 34 (the 1) need a Z_k (g2 alone keeps 1, 7, 27 apart);
* the so(7) Casimir of SoCasimir (w = wc21 / 168) is 6 on the top v_0 = e_0 ^ e_1 ^ e_2.

Controls: with g2 alone (L+-, Lz, Y_k) the edges from v_0 reach only the 27 (the strings l = 6, 4, 2); with
R_(L-) R_(L+) alone the eigenvalues are not distinct.

With --lean <file>, writes the data of LeanFS/SoIrr35Data.lean.
"""
import sys
import itertools
import math
from fractions import Fraction as F

N = 7
R7 = range(N)
Lp = [[0] * N for _ in R7]
for a, c in enumerate([6, 10, 12, 12, 10, 6]):
    Lp[a][a + 1] = c
Lm = [[1 if i == j + 1 else 0 for j in R7] for i in R7]
Lz = [[(3 - i) if i == j else 0 for j in R7] for i in R7]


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


def get(T, i, j, k):
    return T.get((i, j, k), 0)


TRI = [(0, 3, 6)] + [t for t in itertools.combinations(R7, 3) if t != (0, 3, 6)]
NT = len(TRI)
WT = [9 - sum(t) for t in TRI]


def act_at(X, T, i, j, k):
    return sum(X[l][i] * get(T, l, j, k) + X[l][j] * get(T, i, l, k) + X[l][k] * get(T, i, j, l) for l in R7)


def Rmat(X):
    return [[act_at(X, e3(*TRI[s]), *TRI[u]) for u in range(NT)] for s in range(NT)]


def vm(x, R):
    return [sum(x[s] * R[s][u] for s in range(NT)) for u in range(NT)]


def mm(A, B):
    return [[sum(A[i][k] * B[k][j] for k in R7) for j in R7] for i in R7]


def ad(A, B):
    P, Q = mm(A, B), mm(B, A)
    return [[P[i][j] - Q[i][j] for j in R7] for i in R7]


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


ok = True


def check(name, cond):
    global ok
    ok = ok and cond
    print('%-72s %s' % (name, 'ok' if cond else 'FAIL'))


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
RX = [Rmat(M) for M in X]
RP, RM, RZ = RX[0], RX[1], RX[2]

V, TOPS = [], []
for l in (6, 4, 3, 2, 0):
    sub = [s for s in range(NT) if WT[s] == l]
    ns = nullspace([[RM[s][u] for s in sub] for u in range(NT)], len(sub))
    check('weight %d: the kernel of R_(L-) is one-dimensional' % l, len(ns) == 1)
    v = [0] * NT
    for i, s in enumerate(sub):
        v[s] = ns[0][i]
    v = prim(v)
    TOPS.append(len(V))
    for k in range(2 * l + 1):
        V.append(v)
        w = vm(v, RP)
        v = prim(w) if any(w) else w
    check('the l = %d string ends' % l, not any(v))
check('35 vectors, tops %s' % TOPS, len(V) == 35 and TOPS == [0, 13, 22, 29, 34])
NZ = [next(s for s in range(NT) if v[s]) for v in V]
VM = [vm(v, RM) for v in V]
HZ = [F(vm(v, RZ)[NZ[k]], v[NZ[k]]) for k, v in enumerate(V)]
check('R_Lz v_k = hz_k v_k', all(vm(v, RZ) == [HZ[k] * a for a in v] for k, v in enumerate(V)))
HV = [F([a + HZ[k] ** 2 * b for a, b in zip(vm(VM[k], RP), v)][NZ[k]], v[NZ[k]]) for k, v in enumerate(V)]
check('H = R_(L-) R_(L+) + R_Lz^2 diagonal on the v_k', all(
    [a + HZ[k] ** 2 * b for a, b in zip(vm(VM[k], RP), v)] == [HV[k] * a for a in v] for k, v in enumerate(V)))
check('35 distinct integer eigenvalues of H', len(set(HV)) == 35 and all(h.denominator == 1 for h in HV + HZ))
HV0 = [F(vm(VM[k], RP)[NZ[k]], v[NZ[k]]) for k, v in enumerate(V)]
check('control: R_(L-) R_(L+) alone has repeated eigenvalues', len(set(HV0)) < 35)

# expansion in the basis v (a basis of all 35 coordinates)
Aug = [[F(V[j][s]) for j in range(35)] + [F(int(s == u)) for u in range(NT)] for s in range(NT)]
for c in range(35):
    p = next(i for i in range(c, NT) if Aug[i][c] != 0)
    Aug[c], Aug[p] = Aug[p], Aug[c]
    Aug[c] = [x / Aug[c][c] for x in Aug[c]]
    for i in range(NT):
        if i != c and Aug[i][c] != 0:
            f = Aug[i][c]
            Aug[i] = [a - f * b for a, b in zip(Aug[i], Aug[c])]
KL = [row[35:] for row in Aug]


def expand(w):
    return [sum(KL[j][s] * w[s] for s in range(NT) if w[s]) for j in range(35)]


def intify(a):
    d = 1
    for v in a:
        d = d * v.denominator // math.gcd(d, v.denominator)
    return d, [int(v * d) for v in a]


# cross edges at the tops
CROSS = {}
for t in TOPS[1:]:
    found = None
    for b in range(3, 21):
        ex = expand(vm(V[t], RX[b]))
        dn = [j for j in range(t) if ex[j] != 0]
        ups = [j for j in range(t) if expand(vm(V[j], RX[b]))[t] != 0]
        if dn and ups:
            found = (b, dn[0], ups[0])
            break
    check('top v_%d joined to an earlier vector by X_%s' % (t, found[0] if found else None), found is not None)
    CROSS[t] = found
check('the tops of the 7 and the 1 need a Z_k', CROSS[22][0] >= 14 and CROSS[34][0] >= 14)
GEN = sorted({0, 1, 2} | {c[0] for c in CROSS.values()})
gi = {b: i for i, b in enumerate(GEN)}
PDN, BDN, PUP, BUP = [], [], [], []
for k in range(35):
    if k == 0:
        PDN.append(0); BDN.append(gi[2]); PUP.append(0); BUP.append(gi[2])
    elif k in CROSS:
        b, jd, ju = CROSS[k]
        PDN.append(jd); BDN.append(gi[b]); PUP.append(ju); BUP.append(gi[b])
    else:
        PDN.append(k - 1); BDN.append(gi[1]); PUP.append(k - 1); BUP.append(gi[0])
DD, AD, DU, AU = [], [], [], []
for k in range(35):
    d, a = intify(expand(vm(V[k], RX[GEN[BDN[k]]])))
    DD.append(d); AD.append(a)
    d, a = intify(expand(vm(V[PUP[k]], RX[GEN[BUP[k]]])))
    DU.append(d); AU.append(a)
check('down edges: dd v_k R = sum_j Ad_kj v_j, Ad_k(pdn k) != 0', all(
    [DD[k] * x for x in vm(V[k], RX[GEN[BDN[k]]])] == [sum(AD[k][j] * V[j][u] for j in range(35)) for u in range(NT)]
    and AD[k][PDN[k]] != 0 for k in range(35)))
check('up edges: du v_(pup k) R = sum_j Au_kj v_j, Au_kk != 0', all(
    [DU[k] * x for x in vm(V[PUP[k]], RX[GEN[BUP[k]]])] == [sum(AU[k][j] * V[j][u] for j in range(35))
                                                           for u in range(NT)] and AU[k][k] != 0 for k in range(35)))
check('pdn k < k, pup k < k (k != 0)', all(PDN[k] < k and PUP[k] < k for k in range(1, 35)))
reach = {0}
for _ in range(40):
    for k in list(reach):
        for b in range(14):
            reach |= {j for j, a in enumerate(expand(vm(V[k], RX[b]))) if a != 0}
check('control: g2 alone reaches only the 27 (l = 6, 4, 2) from v_0',
      reach == set(range(22)) | set(range(29, 34)))

# the so(7) Casimir at the top (SoCasimirData: wc21, pc21, 168)
WC = [3, 3, 6, -2, 2, -2, 2, -2, 2, -2, 2, -2, 2, -2, -28, 28, -28, 28, -28, 28, -28]
PC = [1, 0, 2] + [13 - k for k in range(11)] + [20 - k for k in range(7)]
T0 = e3(0, 1, 2)
top = {(i, j, k): sum(WC[b] * act_at(X[b], {(a, bb, c): act_at(X[PC[b]], T0, a, bb, c) for a in R7 for bb in R7
                                             for c in R7}, i, j, k) for b in range(21))
       for i in R7 for j in R7 for k in R7}
check('v_0 = e_0 ^ e_1 ^ e_2 (the sorted coordinate tri 1)', V[0] == [int(s == 1) for s in range(NT)])
check('C v_0 = 6 v_0 (168 C = 1008 on e_0 ^ e_1 ^ e_2)', all(top[key] == 1008 * get(T0, *key) for key in top))
print('all checks passed:', ok)
print('tops', TOPS, 'cross (top, generator, down, up)', [(t,) + CROSS[t] for t in TOPS[1:]], 'GEN', GEN)


def lit(x):
    return str(x) if x >= 0 else '(%d)' % x


def vec(v):
    return '![%s]' % ', '.join(lit(x) for x in v)


def mat(M):
    return '![%s]' % ',\n  '.join(vec(r) for r in M)


if '--lean' in sys.argv:
    out = ['def gsel : Fin %d → Fin 21 := %s' % (len(GEN), vec(GEN)),
           'def RG : Fin %d → Fin 35 → Fin 35 → ℤ := ![%s]' % (len(GEN), ',\n  '.join(mat(RX[b]) for b in GEN)),
           'def VA : Fin 35 → Fin 35 → ℤ := %s' % mat(V),
           'def VAM : Fin 35 → Fin 35 → ℤ := %s' % mat(VM),
           'def hzA : Fin 35 → ℤ := %s' % vec([int(h) for h in HZ]),
           'def hvA : Fin 35 → ℤ := %s' % vec([int(h) for h in HV]),
           'def nzA : Fin 35 → Fin 35 := %s' % vec(NZ),
           'def pdnA : Fin 35 → Fin 35 := %s' % vec(PDN),
           'def bdnA : Fin 35 → Fin %d := %s' % (len(GEN), vec(BDN)),
           'def ddA : Fin 35 → ℤ := %s' % vec(DD),
           'def AdA : Fin 35 → Fin 35 → ℤ := %s' % mat(AD),
           'def pupA : Fin 35 → Fin 35 := %s' % vec(PUP),
           'def bupA : Fin 35 → Fin %d := %s' % (len(GEN), vec(BUP)),
           'def duA : Fin 35 → ℤ := %s' % vec(DU),
           'def AuA : Fin 35 → Fin 35 → ℤ := %s' % mat(AU)]
    open(sys.argv[sys.argv.index('--lean') + 1], 'w', encoding='utf-8', newline='').write('\n\n'.join(out) + '\n')
sys.exit(0 if ok else 1)
