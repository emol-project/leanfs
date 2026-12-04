"""Stage 241 (step C4c-6): Sym^2 V7 = 1 + 27 under G2 (Racah's (200) -> (00) + (20)).

Self-contained (standard library only). Symmetric 2-tensors are symmetric 7 x 7 matrices S, with the action
X . S = X^T S + S X (the convention of G2Phi.actQ). With L+, L-, Lz, Y_k of G2Dec and B of G2Phi:

* X . B = 0 for X in g2 (g2 is inside so(B) = {X^T B + B X = 0}), B B = 1, and the trace form t(S) = tr(B S)
  is killed by g2 (t(X . S) = tr((B X^T + X B) S) = 0), with t(B) = 7;
* the three so(3) strings of W27s = {S symmetric, t(S) = 0}: the tops of weights 6, 4, 2 (the kernel of L- on
  the weight space, one-dimensional each) and their images under L+, made primitive: v_0..v_12 (l = 6),
  v_13..v_21 (l = 4), v_22..v_26 (l = 2);
* H = L+ . L- . + Lz . Lz . is diagonal on B, v_0, ..., v_26 with 28 distinct integer eigenvalues (0 on B);
* the edges X . v_k = sum_j a_j v_j along the strings (L-, L+) and through Y_5 (between the tops v_13, v_22 and
  v_2, v_4) lead from every v_k to v_0 and back.

Controls: without Y_5 the strings are not joined; with H = L+ . L- . alone the eigenvalues repeat.

With --lean <file>, writes the data of LeanFS/G2Sym2.lean.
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


def Hop(S, with_z=True):
    T = act(Lp, act(Lm, S))
    return add(T, act(Lz, act(Lz, S))) if with_z else T


def eig(S, T):
    i, j = next((i, j) for i in R7 for j in R7 if S[i][j])
    lam = F(T[i][j], S[i][j])
    return lam if all(F(T[a][b]) == lam * S[a][b] for a in R7 for b in R7) else None


HV = [eig(S, Hop(S)) for S in V]
check('H v_k = h_k v_k', all(h is not None and h.denominator == 1 for h in HV))
check('H B = 0', zero(Hop(Bf)))
check('28 distinct eigenvalues (0 on B)', len(set(HV + [F(0)])) == 28)
check('control: L+ . L- . alone has repeated eigenvalues', len(set(eig(S, Hop(S, False)) for S in V)) < 27)


def expand(T):
    cols = [flat(S) for S in V]
    A = [[F(cols[j][r]) for j in range(27)] + [F(flat(T)[r])] for r in range(49)]
    r = 0
    for c in range(27):
        p = next(i for i in range(r, 49) if A[i][c] != 0)
        A[r], A[p] = A[p], A[r]
        A[r] = [v / A[r][c] for v in A[r]]
        for i in range(49):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [a - f * b for a, b in zip(A[i], A[r])]
        r += 1
    assert all(A[i][27] == 0 for i in range(27, 49))
    return [A[i][27] for i in range(27)]


def intify(a):
    d = 1
    for v in a:
        d = d * v.denominator // math.gcd(d, v.denominator)
    return d, [int(v * d) for v in a]


TOPS = {13: 2, 22: 4}
# basis index: 0 = L+, 1 = L-, 2 = Lz, 3 + k = Y_k ; Lean: inl 0, inl 1, inl 2, inr k
PDN, BDN, PUP, BUP = [], [], [], []
for k in range(27):
    if k == 0:
        PDN.append(0); BDN.append(2); PUP.append(0); BUP.append(2)
    elif k in TOPS:
        PDN.append(TOPS[k]); BDN.append(8); PUP.append(TOPS[k]); BUP.append(8)
    else:
        PDN.append(k - 1); BDN.append(1); PUP.append(k - 1); BUP.append(0)
DD, AD, DU, AU = [], [], [], []
for k in range(27):
    d, a = intify(expand(act(BASIS[BDN[k]], V[k])))
    DD.append(d); AD.append(a)
    d, a = intify(expand(act(BASIS[BUP[k]], V[PUP[k]])))
    DU.append(d); AU.append(a)


def comb(a):
    return [[sum(a[j] * V[j][r][c] for j in range(27)) for c in R7] for r in R7]


check('down edges: dd X . v_k = sum_j Ad_kj v_j, Ad_k(pdn k) != 0', all(
    [[DD[k] * v for v in r] for r in act(BASIS[BDN[k]], V[k])] == comb(AD[k]) and AD[k][PDN[k]] != 0
    for k in range(27)))
check('up edges: du X . v_(pup k) = sum_j Au_kj v_j, Au_kk != 0', all(
    [[DU[k] * v for v in r] for r in act(BASIS[BUP[k]], V[PUP[k]])] == comb(AU[k]) and AU[k][k] != 0
    for k in range(27)))
check('pdn k < k, pup k < k (k != 0)', all(PDN[k] < k and PUP[k] < k for k in range(1, 27)))
reach = {0}
for _ in range(30):
    for k in list(reach):
        for b in (0, 1, 2):
            a = expand(act(BASIS[b], V[k]))
            reach |= {j for j in range(27) if a[j] != 0}
check('control: so(3) alone reaches only the l = 6 string from v_0', reach == set(range(13)))
print('all checks passed:', ok)


def lit(x):
    return str(x) if x >= 0 else '(%d)' % x


def vec(v):
    return '![%s]' % ', '.join(lit(x) for x in v)


def mat(M):
    return '!![%s]' % '; '.join(', '.join(lit(x) for x in r) for r in M)


def bsum(b):
    return 'Sum.inl %d' % b if b < 3 else 'Sum.inr %d' % (b - 3)


if '--lean' in sys.argv:
    out = ['def SZ : Fin 27 → Matrix (Fin 7) (Fin 7) ℤ := ![%s]' % ',\n  '.join(mat(S) for S in V)]
    out.append('def hvS : Fin 27 → ℤ := %s' % vec([int(h) for h in HV]))
    out.append('def pdnS : Fin 27 → Fin 27 := %s' % vec(PDN))
    out.append('def bdnS : Fin 27 → Fin 3 ⊕ Fin 11 := ![%s]' % ', '.join(bsum(b) for b in BDN))
    out.append('def ddS : Fin 27 → ℤ := %s' % vec(DD))
    out.append('def AdS : Fin 27 → Fin 27 → ℤ := ![%s]' % ',\n  '.join(vec(a) for a in AD))
    out.append('def pupS : Fin 27 → Fin 27 := %s' % vec(PUP))
    out.append('def bupS : Fin 27 → Fin 3 ⊕ Fin 11 := ![%s]' % ', '.join(bsum(b) for b in BUP))
    out.append('def duS : Fin 27 → ℤ := %s' % vec(DU))
    out.append('def AuS : Fin 27 → Fin 27 → ℤ := ![%s]' % ',\n  '.join(vec(a) for a in AU))
    PR = [(i, j) for i in R7 for j in R7 if i <= j]
    out.append('def pr : Fin 28 → Fin 7 × Fin 7 := ![%s]' % ', '.join('(%d, %d)' % p for p in PR))
    open(sys.argv[sys.argv.index('--lean') + 1], 'w', encoding='utf-8', newline='').write('\n\n'.join(out) + '\n')
sys.exit(0 if ok else 1)
