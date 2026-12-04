"""Stage 240 (step C4c-5): the 27 of wedge^3 V7 is an irreducible g2-module (Racah's (20)).

Self-contained (standard library only). In the sorted coordinates of wedge^3 V7 (the 35 triples of
PhiUnique.tri) the action T -> X . T of G2Phi.actQ is x -> x R_X (row vector times a 35 x 35 integer matrix).
With L+, L-, Lz, Y_5 of G2Dec (actQ is an anti-homomorphism: R_(L-) raises the Lz weight 9 - a - b - c):

* the three so(3) strings of W27: the top vectors of weights 6, 4, 2 (the kernel of R_(L-) on the weight space,
  one-dimensional each) and their images under R_(L+), made primitive: v_0..v_12 (l = 6), v_13..v_21 (l = 4),
  v_22..v_26 (l = 2), all fm-orthogonal to phi and the chi_a (so in W27);
* H = R_(L-) R_(L+) + R_(Lz)^2 is diagonal on them with 27 distinct integer eigenvalues (so they are linearly
  independent and span W27);
* the edges: v_k R_(L-) and v_(k-1) R_(L+) join neighbours of a string, and v R_(Y_5) joins the tops v_13, v_22
  to v_2, v_4 of the l = 6 string; from v_0 every v_k is reached and every v_k reaches v_0.

Controls: without Y_5 (so(3) alone) the edges do not join the strings, and with H = R_(L-) R_(L+) alone the
eigenvalues are not distinct.

With --lean, prints the data of LeanFS/G2Irr27.lean.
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
Bf = [[(-1) ** i if j == 6 - i else 0 for j in R7] for i in R7]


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
WT = [9 - sum(t) for t in TRI]


def act_at(X, T, i, j, k):
    return sum(X[l][i] * get(T, l, j, k) + X[l][j] * get(T, i, l, k) + X[l][k] * get(T, i, j, l) for l in R7)


def act(X, T):
    R = {}
    for i in R7:
        for j in R7:
            for k in R7:
                v = act_at(X, T, i, j, k)
                if v:
                    R[(i, j, k)] = v
    return R


def Rmat(X):
    """R[s][u] = (X . e_(tri s)) at tri u, as G2Wedge3.ev_act."""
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
    print('%-66s %s' % (name, 'ok' if cond else 'FAIL'))


# Y_0 = e05 + e16, Y_(k+1) = [L-, Y_k] (G2Dec.Yv)
Y = [[[0] * N for _ in R7]]
Y[0][0][5] = 1
Y[0][1][6] = 1
for k in range(10):
    Y.append(ad(Lm, Y[-1]))
check('Y_k kill phi', all(not act(X, PHI) for X in Y))
RL = [Rmat(X) for X in (Lp, Lm, Lz, Y[5])]   # G2Irr27.bsel = inl 0, inl 1, inl 2, inr 5
RP, RM, RZ, RY = RL
check('R_Lz diagonal with the weights 9 - a - b - c',
      all(RZ[s][u] == (WT[s] if s == u else 0) for s in range(NT) for u in range(NT)))

# ---------- the strings ----------
V = []
for l in (6, 4, 2):
    sub = [s for s in range(NT) if WT[s] == l]
    ns = nullspace([[RM[s][u] for s in sub] for u in range(NT)], len(sub))
    check('weight %d: the kernel of R_(L-) is one-dimensional' % l, len(ns) == 1)
    v = [0] * NT
    for i, s in enumerate(sub):
        v[s] = ns[0][i]
    v = prim(v)
    for k in range(2 * l + 1):
        V.append(v)
        w = vm(v, RP)
        v = prim(w) if any(w) else w
    check('the l = %d string ends' % l, not any(v))
check('27 vectors', len(V) == 27)

# ---------- in W27 ----------
PhiM = [[[-sum(Bf[i][k] * get(PHI, a, k, j) for k in R7) for j in R7] for i in R7] for a in R7]
U8c = [[get(PHI, *t) for t in TRI]] + [[get(act(PhiM[a], PHI), *t) for t in TRI] for a in R7]
check('fm(v_k, U8_j) = 0', all(sum(SG[s] * v[s] * U[RT[s]] for s in range(NT)) == 0 for v in V for U in U8c))
NZ = [next(s for s in range(NT) if v[s]) for v in V]

# ---------- H ----------
VM = [vm(v, RM) for v in V]
HZ = [F(vm(v, RZ)[NZ[k]], v[NZ[k]]) for k, v in enumerate(V)]
check('R_Lz v_k = hz_k v_k', all(vm(v, RZ) == [HZ[k] * a for a in v] for k, v in enumerate(V)))
HV = []
for k, v in enumerate(V):
    h = [a + HZ[k] * HZ[k] * b for a, b in zip(vm(VM[k], RP), v)]
    HV.append(F(h[NZ[k]], v[NZ[k]]))
    check_h = h == [HV[k] * a for a in v]
    if not check_h:
        check('H v_%d = h v_%d' % (k, k), False)
check('H = R_(L-) R_(L+) + R_Lz^2 diagonal on the v_k', all(
    [a + HZ[k] ** 2 * b for a, b in zip(vm(VM[k], RP), v)] == [HV[k] * a for a in v] for k, v in enumerate(V)))
check('27 distinct eigenvalues of H', len(set(HV)) == 27 and all(h.denominator == 1 for h in HV + HZ))
HV0 = [F(vm(VM[k], RP)[NZ[k]], v[NZ[k]]) for k, v in enumerate(V)]
check('control: R_(L-) R_(L+) alone has repeated eigenvalues', len(set(HV0)) < 27)


# ---------- edges ----------
def expand(w):
    """w = sum_j a_j v_j (exact, the v_j independent)."""
    A = [[F(V[j][s]) for j in range(27)] + [F(w[s])] for s in range(NT)]
    r = 0
    for c in range(27):
        p = next(i for i in range(r, NT) if A[i][c] != 0)
        A[r], A[p] = A[p], A[r]
        A[r] = [v / A[r][c] for v in A[r]]
        for i in range(NT):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [a - f * b for a, b in zip(A[i], A[r])]
        r += 1
    assert all(A[i][27] == 0 for i in range(27, NT))
    return [A[i][27] for i in range(27)]


def intify(a):
    d = 1
    for v in a:
        d = d * v.denominator // math.gcd(d, v.denominator)
    return d, [int(v * d) for v in a]


TOPS = {13: 2, 22: 4}
# down: v_k -> v_(pdn k); up: v_(pup k) -> v_k
PDN, BDN, PUP, BUP = [], [], [], []
for k in range(27):
    if k == 0:
        PDN.append(0); BDN.append(2); PUP.append(0); BUP.append(2)
    elif k in TOPS:
        PDN.append(TOPS[k]); BDN.append(3); PUP.append(TOPS[k]); BUP.append(3)
    else:
        PDN.append(k - 1); BDN.append(1); PUP.append(k - 1); BUP.append(0)
DD, AD, DU, AU = [], [], [], []
for k in range(27):
    d, a = intify(expand(vm(V[k], RL[BDN[k]])))
    DD.append(d); AD.append(a)
    d, a = intify(expand(vm(V[PUP[k]], RL[BUP[k]])))
    DU.append(d); AU.append(a)
check('down edges: dd v_k R = sum_j Ad_kj v_j, Ad_k(pdn k) != 0', all(
    [DD[k] * x for x in vm(V[k], RL[BDN[k]])] == [sum(AD[k][j] * V[j][u] for j in range(27)) for u in range(NT)]
    and AD[k][PDN[k]] != 0 for k in range(27)))
check('up edges: du v_(pup k) R = sum_j Au_kj v_j, Au_kk != 0', all(
    [DU[k] * x for x in vm(V[PUP[k]], RL[BUP[k]])] == [sum(AU[k][j] * V[j][u] for j in range(27))
                                                        for u in range(NT)] and AU[k][k] != 0 for k in range(27)))
check('pdn k < k, pup k < k (k != 0)', all(PDN[k] < k and PUP[k] < k for k in range(1, 27)))
# control: under so(3) alone the strings are not joined
reach = {0}
for _ in range(30):
    for k in range(27):
        for b in (0, 1, 2):
            a = expand(vm(V[k], RL[b]))
            if k in reach:
                reach |= {j for j in range(27) if a[j] != 0}
check('control: so(3) alone reaches only the l = 6 string from v_0', reach == set(range(13)))
print('all checks passed:', ok)


def lit(x):
    return str(x) if x >= 0 else '(%d)' % x


def vec(v):
    return '![%s]' % ', '.join(lit(x) for x in v)


def mat(M):
    return '![%s]' % ',\n  '.join(vec(r) for r in M)


if '--lean' in sys.argv:
    out = []
    for name, M in (('Rp', RP), ('Rm', RM), ('Rz', RZ), ('RY', RY)):
        out.append('def %s : Fin 35 → Fin 35 → ℤ := %s' % (name, mat(M)))
    out.append('def U8c : Fin 8 → Fin 35 → ℤ := %s' % mat(U8c))
    out.append('def VZ : Fin 27 → Fin 35 → ℤ := %s' % mat(V))
    out.append('def VM : Fin 27 → Fin 35 → ℤ := %s' % mat(VM))
    out.append('def hz : Fin 27 → ℤ := %s' % vec([int(h) for h in HZ]))
    out.append('def hv : Fin 27 → ℤ := %s' % vec([int(h) for h in HV]))
    out.append('def nz : Fin 27 → Fin 35 := %s' % vec(NZ))
    out.append('def pdn : Fin 27 → Fin 27 := %s' % vec(PDN))
    out.append('def bdn : Fin 27 → Fin 4 := %s' % vec(BDN))
    out.append('def dd : Fin 27 → ℤ := %s' % vec(DD))
    out.append('def Ad : Fin 27 → Fin 27 → ℤ := %s' % mat(AD))
    out.append('def pup : Fin 27 → Fin 27 := %s' % vec(PUP))
    out.append('def bup : Fin 27 → Fin 4 := %s' % vec(BUP))
    out.append('def du : Fin 27 → ℤ := %s' % vec(DU))
    out.append('def Au : Fin 27 → Fin 27 → ℤ := %s' % mat(AU))
    open(sys.argv[sys.argv.index('--lean') + 1], 'w', encoding='utf-8', newline='').write('\n\n'.join(out) + '\n')
sys.exit(0 if ok else 1)
