"""Stage 239 (step C4c-4): wedge^3 V7 = 1 + 7 + 27 under G2 (Racah's (111) -> (00) + (10) + (20)).

Self-contained (standard library only). In the basis e_a = L_-^a e_3 of the f orbitals (as in check_g2phi.py):

* g2 = Stab(phi) (dimension 14) and so(7, B) (dimension 21) are computed here as null spaces;
* the form fm(S, T) = sum_s sg_s S_s T_(rt s) on alternating 3-tensors, rt the reversed sorted triple
  (a, b, c) -> (6 - c, 6 - b, 6 - a) and sg_s = (-1)^(a + b + c), is invariant under so(B), hence under g2;
* chi_a = Phi_a . phi with Phi_a = -B phi(e_a, ., .) (G2Wedge2.PhiM) is integer, X . chi_a = -sum_b X_ba chi_b
  for X in g2, and the Gram matrix G8 of phi, chi_0, ..., chi_6 is invertible (integer H8 with G8 H8 = d 1);
* the g2 Casimir on wedge^3 is 0 on phi, c7 on the chi's and c27 = (7/3) c7 on the fm-orthogonal complement
  W27 (dimension 27), whose L_z weights are those of l = 2 + 4 + 6 (Racah's (20) -> D + G + I).

With --lean, prints rt, sg, G8, H8 and d for LeanFS/G2Wedge3.lean.
"""
import sys
import itertools
from fractions import Fraction as F

N = 7
R7 = range(N)

# ---------- the orbitals ----------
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


PHI = tadd((-1, e3(0, 3, 6)), (2, e3(0, 4, 5)), (1, e3(1, 2, 6)), (-1, e3(1, 3, 5)), (1, e3(2, 3, 4)))


def get(T, i, j, k):
    return T.get((i, j, k), 0)


# sorted triples: (0, 3, 6) first, then the others in lexicographic order (as PhiUnique.tri)
TRI = [(0, 3, 6)] + [t for t in itertools.combinations(R7, 3) if t != (0, 3, 6)]
IDX = {t: s for s, t in enumerate(TRI)}
NT = len(TRI)


def act_at(X, T, i, j, k):
    return sum(X[l][i] * get(T, l, j, k) + X[l][j] * get(T, i, l, k) + X[l][k] * get(T, i, j, l) for l in R7)


def act(X, T):
    """X . T on all entries (T alternating gives X . T alternating)."""
    R = {}
    for i in R7:
        for j in R7:
            for k in R7:
                v = act_at(X, T, i, j, k)
                if v:
                    R[(i, j, k)] = v
    return R


def coords(T):
    return [get(T, *t) for t in TRI]


def from_coords(c):
    return tadd(*[(c[s], e3(*TRI[s])) for s in range(NT) if c[s]])


def act_c(X, c):
    """X . T in sorted coordinates (only the sorted entries are evaluated)."""
    T = from_coords(c)
    return [act_at(X, T, *t) for t in TRI]


RT = [IDX[(6 - c, 6 - b, 6 - a)] for (a, b, c) in TRI]
SG = [(-1) ** (a + b + c) for (a, b, c) in TRI]


def fm_c(x, y):
    return sum(SG[s] * x[s] * y[RT[s]] for s in range(NT))


# ---------- linear algebra over Q ----------
def nullspace(rows, n):
    """Basis of {x : rows x = 0}."""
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
    free = [c for c in range(n) if c not in piv]
    basis = []
    for f in free:
        x = [F(0)] * n
        x[f] = F(1)
        for i, c in enumerate(piv):
            x[c] = -A[i][f]
        basis.append(x)
    return basis


def rank(rows):
    return len(rows[0]) - len(nullspace(rows, len(rows[0]))) if rows else 0


def inverse(M):
    n = len(M)
    A = [[F(v) for v in r] + [F(int(i == j)) for j in range(n)] for i, r in enumerate(M)]
    for c in range(n):
        p = next(i for i in range(c, n) if A[i][c] != 0)
        A[c], A[p] = A[p], A[c]
        A[c] = [v / A[c][c] for v in A[c]]
        for i in range(n):
            if i != c and A[i][c] != 0:
                f = A[i][c]
                A[i] = [a - f * b for a, b in zip(A[i], A[c])]
    return [r[n:] for r in A]


def mat(v):
    return [[v[7 * i + j] for j in R7] for i in R7]


def mm(A, B):
    return [[sum(A[i][k] * B[k][j] for k in R7) for j in R7] for i in R7]


# g2 = {X : X . phi = 0}: linear equations in the 49 entries of X
rows = []
for (i, j, k) in itertools.combinations(R7, 3):
    row = []
    for a in R7:
        for b in R7:
            E = [[int(x == a and y == b) for y in R7] for x in R7]
            row.append(act_at(E, PHI, i, j, k))
    rows.append(row)
G2 = [mat(v) for v in nullspace(rows, 49)]
rows = []
for i in R7:
    for j in R7:
        row = []
        for a in R7:
            for b in R7:
                # (X^T B + B X)_ij with X = E_ab
                row.append((Bf[a][j] if b == i else 0) + (Bf[i][a] if b == j else 0))
        rows.append(row)
SOB = [mat(v) for v in nullspace(rows, 49)]
ok = True


def check(name, cond):
    global ok
    ok = ok and cond
    print('%-62s %s' % (name, 'ok' if cond else 'FAIL'))


check('dim g2 = 14, dim so(B) = 21', len(G2) == 14 and len(SOB) == 21)
check('L+, L-, Lz kill phi', all(not act(X, PHI) for X in (Lp, Lm, Lz)))

# ---------- the form ----------
E = [[int(s == u) for u in range(NT)] for s in range(NT)]
check('rt is an involution, sg(rt s) = sg s', all(RT[RT[s]] == s and SG[RT[s]] == SG[s] for s in range(NT)))
check('fm symmetric', all(fm_c(E[a], E[b]) == fm_c(E[b], E[a]) for a in range(NT) for b in range(NT)))
A_so = [[act_c(X, E[s]) for s in range(NT)] for X in SOB]
check('fm so(B)-invariant (basis)', all(fm_c(A[s1], E[s2]) + fm_c(E[s1], A[s2]) == 0
                                        for A in A_so for s1 in range(NT) for s2 in range(NT)))
A_g2 = [[act_c(X, E[s]) for s in range(NT)] for X in G2]
check('control: with sg = 1 the form is not g2-invariant', not all(
    sum(A[s1][s] * E[s2][RT[s]] + E[s1][s] * A[s2][RT[s]] for s in range(NT)) == 0
    for A in A_g2 for s1 in range(NT) for s2 in range(NT)))
check('fm g2-invariant (basis)', all(fm_c(A[s1], E[s2]) + fm_c(E[s1], A[s2]) == 0
                                     for A in A_g2 for s1 in range(NT) for s2 in range(NT)))

# ---------- phi and chi ----------
PhiM = [[[-sum(Bf[i][k] * get(PHI, a, k, j) for k in R7) for j in R7] for i in R7] for a in R7]
check('Phi_a in so(B)', all(all(v == 0 for r in [[sum(P[k][i] * Bf[k][j] + Bf[i][k] * P[k][j] for k in R7)
                                                 for j in R7] for i in R7] for v in r) for P in PhiM))
chi = [coords(act(PhiM[a], PHI)) for a in R7]
phic = coords(PHI)
U8 = [phic] + chi
check('chi_a integer and nonzero', all(isinstance(v, int) for c in chi for v in c) and all(any(c) for c in chi))
check('X . chi_a = -sum_b X_ba chi_b (X in g2)', all(
    act_c(X, chi[a]) == [-sum(X[b][a] * chi[b][s] for b in R7) for s in range(NT)] for X in G2 for a in R7))
G8 = [[fm_c(U8[i], U8[j]) for j in range(8)] for i in range(8)]
check('G8 symmetric', all(G8[i][j] == G8[j][i] for i in range(8) for j in range(8)))
Gi = inverse(G8)
d = 1
for r in Gi:
    for v in r:
        d = d * v.denominator // __import__('math').gcd(d, v.denominator)
H8 = [[int(v * d) for v in r] for r in Gi]
check('G8 H8 = d 1 (d = %d)' % d, all(sum(G8[i][j] * H8[j][k] for j in range(8)) == (d if i == k else 0)
                                     for i in range(8) for k in range(8)))

# ---------- W27 and the Casimir ----------
W27 = nullspace([[sum(SG[s] * U[RT[s]] * int(s == t) for s in range(NT)) for t in range(NT)] for U in U8], NT)
check('dim W27 = 27, rank(U8 + W27) = 35', len(W27) == 27 and rank(U8 + W27) == 35)
K = [[sum(mm(X, Y)[i][i] for i in R7) for Y in G2] for X in G2]
Ki = inverse(K)


def cas(c):
    out = [F(0)] * NT
    for i in range(14):
        for j in range(14):
            if Ki[i][j]:
                v = act_c(G2[i], act_c(G2[j], c))
                out = [o + Ki[i][j] * w for o, w in zip(out, v)]
    return out


c_phi = cas(phic)
c7 = cas(chi[0])
lam7 = next(c7[s] / chi[0][s] for s in range(NT) if chi[0][s])
check('Casimir: 0 on phi', all(v == 0 for v in c_phi))
check('Casimir: scalar on the chi', all(cas(c) == [lam7 * v for v in c] for c in chi))
lam27 = None
scal = True
for w in W27:
    cw = cas(w)
    s0 = next(s for s in range(NT) if w[s])
    lam = cw[s0] / w[s0]
    lam27 = lam if lam27 is None else lam27
    scal = scal and lam == lam27 and cw == [lam * v for v in w]
check('Casimir: scalar on W27, ratio %s/%s = 7/3' % (lam27, lam7), scal and lam27 / lam7 == F(7, 3))
wt = sorted(3 * 3 - sum(TRI[s]) for s in range(NT))  # Lz weight of e_a ^ e_b ^ e_c is 9 - a - b - c
# weights of W27: Lz is diagonal in the sorted basis, so count via the rank of W27 on each weight space
cnt = {}
for m in range(-6, 7):
    sub = [s for s in range(NT) if 9 - sum(TRI[s]) == m]
    cnt[m] = rank([[w[s] for s in sub] for w in W27]) if sub else 0
expect = {m: sum(1 for l in (2, 4, 6) if abs(m) <= l) for m in range(-6, 7)}
check('Lz weights of W27 = those of l = 2 + 4 + 6', cnt == expect)
print('all checks passed:', ok)

if '--lean' in sys.argv:
    print('rt  ![%s]' % ', '.join(map(str, RT)))
    print('sg  ![%s]' % ', '.join(str(v) if v >= 0 else '(%d)' % v for v in SG))
    for name, M in (('G8', G8), ('H8', H8)):
        print('%s  !![%s]' % (name, '; '.join(', '.join(str(v) if v >= 0 else '(%d)' % v for v in r) for r in M)))
    print('d  %d' % d)
sys.exit(0 if ok else 1)
