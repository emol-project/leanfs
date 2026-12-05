# The three parameters of an invariant two-body operator in the shells U^n of O* (LeanFS stage 250,
# `OStarCoulomb3`), standard library only.
#  * A = (1 - swap)/2 on U (x) U. The invariant pair operators X (11 = 1 + 1 + 1 + 4 + 4 complex dimensions,
#    U (x) U = A1 + A2 + E + 2 T1 + 2 T2) give A X A in a space of dimension 3 (the commutant of /\^2 U = A1 + E + T2),
#    but A X alone in a space of dimension 4 (T2 of Sym^2 U goes to T2 of /\^2 U): the antisymmetry on the input side
#    is needed for 3.
#  * the two-body operator V(X) = sum X_(ab,cd) a+_a a+_b a_d a_c on /\^n U (n = 2, 3, 4) is unchanged by X -> X A and
#    by X -> A X (so V(X) = V(A X A)), and V(X S) = V(S X) = 0 for S = (1 + swap)/2 while X S, S X are not 0;
#  * V(X) for invariant X is a combination of V(P1), V(PE), V(PT2), P the projections of /\^2 U onto its channels
#    put on U (x) U; on U^2 these three are independent (rank 3); on U^3 = U, U^4 = A1 they have rank 1;
#  * control: a non-invariant X gives V(X) outside the span.
# Usage: python3 check_coulomb_three.py
import itertools
import math
import random

FAIL = []
random.seed(11)


def report(label, ok, detail=""):
    print(("ok   " if ok else "FAIL ") + label + (": " + detail if detail else ""))
    if not ok:
        FAIL.append(label)


def su2(axis, angle):
    x, y, z = axis
    nrm = math.sqrt(x * x + y * y + z * z)
    x, y, z = x / nrm, y / nrm, z / nrm
    c, s = math.cos(angle / 2), math.sin(angle / 2)
    return ((complex(c, -s * z), complex(-s * y, -s * x)), (complex(s * y, -s * x), complex(c, s * z)))


def mul2(A, B):
    return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(2)) for j in range(2)) for i in range(2))


def key(U):
    return tuple(round(v.real, 7) + 0.0 for r in U for v in r) + tuple(round(v.imag, 7) + 0.0 for r in U for v in r)


def closure(gens):
    one = ((1 + 0j, 0j), (0j, 1 + 0j))
    els = {key(one): one}
    frontier = [one]
    while frontier:
        new = []
        for g in frontier:
            for h in gens:
                x = mul2(g, h)
                if key(x) not in els:
                    els[key(x)] = x
                    new.append(x)
        frontier = new
    return list(els.values())


def spin(n2, U):
    (a, b), (c, d) = U
    N = n2 + 1
    M = [[0j] * N for _ in range(N)]
    for k in range(N):
        for i in range(n2 - k + 1):
            for l in range(k + 1):
                coef = math.comb(n2 - k, i) * math.comb(k, l) * a ** i * c ** (n2 - k - i) * b ** l * d ** (k - l)
                kk = n2 - (i + l)
                M[kk][k] += coef * math.sqrt(math.factorial(kk) * math.factorial(n2 - kk) /
                                             (math.factorial(k) * math.factorial(n2 - k)))
    return M


def mmul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def dag(A):
    return [[A[j][i].conjugate() for j in range(len(A))] for i in range(len(A[0]))]


def kron(A, B):
    n, m = len(A), len(B)
    return [[A[i // m][j // m] * B[i % m][j % m] for j in range(n * m)] for i in range(n * m)]


def flat(M):
    return [x for r in M for x in r]


def rank(vecs, tol=1e-8):
    rows = [list(v) for v in vecs]
    r = 0
    for col in range(len(rows[0]) if rows else 0):
        piv = max(range(r, len(rows)), key=lambda i: abs(rows[i][col]), default=None)
        if piv is None or abs(rows[piv][col]) < tol:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        for i in range(len(rows)):
            if i != r and abs(rows[i][col]) > 0:
                f = rows[i][col] / rows[r][col]
                rows[i] = [x - f * y for x, y in zip(rows[i], rows[r])]
        r += 1
        if r == len(rows):
            break
    return r


def norm(M):
    return math.sqrt(sum(abs(x) ** 2 for x in flat(M)))


def sub(A, B):
    return [[a - b for a, b in zip(r, s)] for r, s in zip(A, B)]


Z = (0, 0, 1)
G = closure([su2(Z, math.pi / 2), su2((1, 1, 1), 2 * math.pi / 3)])
report("|O*| = 48", len(G) == 48)
d = 4
N = d * d
DD = [kron(spin(3, g), spin(3, g)) for g in G]


def average(X):
    S = [[0j] * N for _ in range(N)]
    for D in DD:
        Y = mmul(mmul(D, X), dag(D))
        for i in range(N):
            for j in range(N):
                S[i][j] += Y[i][j] / len(G)
    return S


def rand_op():
    return [[complex(random.gauss(0, 1), random.gauss(0, 1)) for _ in range(N)] for _ in range(N)]


SW = [[1.0 if (i == (j % d) * d + j // d) else 0.0 for j in range(N)] for i in range(N)]
ID = [[1.0 if i == j else 0.0 for j in range(N)] for i in range(N)]
A = [[(ID[i][j] - SW[i][j]) / 2 for j in range(N)] for i in range(N)]
S = [[(ID[i][j] + SW[i][j]) / 2 for j in range(N)] for i in range(N)]

inv = [average(rand_op()) for _ in range(16)]
r_all = rank([flat(X) for X in inv])
r_AXA = rank([flat(mmul(mmul(A, X), A)) for X in inv])
r_AX = rank([flat(mmul(A, X)) for X in inv])
report("invariant pair operators: 11; A X A: 3; A X: 4 (input antisymmetry needed)",
       (r_all, r_AXA, r_AX) == (11, 3, 4), f"{r_all}, {r_AXA}, {r_AX}")


# ---------------------------------------------------------------- second quantization on /\^n U
def apply_V(g, det):
    out = {}
    occ = list(det)
    for ci, c in enumerate(occ):
        for di, dd in enumerate(occ):
            if c == dd:
                continue
            s1 = (-1) ** ci
            rest = occ[:ci] + occ[ci + 1:]
            j = rest.index(dd)
            s2 = (-1) ** j
            rest2 = rest[:j] + rest[j + 1:]
            for a in range(d):
                if a in rest2:
                    continue
                for b in range(d):
                    if b == a or b in rest2:
                        continue
                    coef = g[a * d + b][c * d + dd]
                    if abs(coef) < 1e-14:
                        continue
                    lst = sorted(rest2 + [b])
                    sb = (-1) ** lst.index(b)
                    lst2 = sorted(lst + [a])
                    sa = (-1) ** lst2.index(a)
                    t = tuple(lst2)
                    out[t] = out.get(t, 0) + coef * s1 * s2 * sb * sa
    return out


def V_matrix(g, n):
    B = list(itertools.combinations(range(d), n))
    idx = {b: i for i, b in enumerate(B)}
    M = [[0j] * len(B) for _ in B]
    for j, b in enumerate(B):
        for t, v in apply_V(g, b).items():
            M[idx[t]][j] += v
    return M


ok = True
for n in (2, 3, 4):
    for X in inv[:4]:
        V = V_matrix(X, n)
        ok &= norm(sub(V, V_matrix(mmul(X, A), n))) < 1e-9 and norm(sub(V, V_matrix(mmul(A, X), n))) < 1e-9
        ok &= norm(V_matrix(mmul(X, S), n)) < 1e-9 and norm(V_matrix(mmul(S, X), n)) < 1e-9
        ok &= norm(mmul(X, S)) > 1e-3 and norm(mmul(S, X)) > 1e-3
report("V(X) = V(X A) = V(A X), V(X S) = V(S X) = 0 (X S, S X not 0), n = 2, 3, 4", ok)

# the projections of /\^2 U onto its channels, as operators on U (x) U: the minimal central idempotents of the
# commutant {A X A}; found from a generic element (three distinct eigenvalues, with multiplicities 1, 2, 3)
Y = mmul(mmul(A, inv[0]), A)
Y = [[(Y[i][j] + Y[j][i].conjugate()) / 2 for j in range(N)] for i in range(N)]      # Hermitian, still invariant
# Y satisfies a cubic on the range of A (its minimal polynomial there, three simple roots): Y^3 = c2 Y^2 + c1 Y + c0 A
Y2 = mmul(Y, Y)
Y3 = mmul(Y2, Y)
B3 = [flat(A), flat(Y), flat(Y2)]
t3 = flat(Y3)
Gm = [[sum(x.conjugate() * y for x, y in zip(B3[i], B3[j])) for j in range(3)] for i in range(3)]
rhs = [sum(x.conjugate() * y for x, y in zip(B3[i], t3)) for i in range(3)]


def solve(M, v):
    n = len(M)
    M = [row[:] + [v[i]] for i, row in enumerate(M)]
    for c in range(n):
        p_ = max(range(c, n), key=lambda r: abs(M[r][c]))
        M[c], M[p_] = M[p_], M[c]
        for r in range(n):
            if r != c:
                f = M[r][c] / M[c][c]
                M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return [M[i][n] / M[i][i] for i in range(n)]


c0, c1, c2 = solve(Gm, rhs)
res = norm(sub(Y3, [[c0 * A[i][j] + c1 * Y[i][j] + c2 * Y2[i][j] for j in range(N)] for i in range(N)]))
lam = [complex(0.4, 0.9) ** k for k in range(3)]
for _ in range(300):
    lam = [z - (z ** 3 - c2 * z ** 2 - c1 * z - c0) / math.prod(z - w for k, w in enumerate(lam) if k != i)
           for i, z in enumerate(lam)]

P = []
for i, l in enumerate(lam):
    Pm = [row[:] for row in A]
    for j, m in enumerate(lam):
        if j != i:
            Q = [[(Y[r][s] - m * A[r][s]) / (l - m) for s in range(N)] for r in range(N)]
            Pm = mmul(Pm, Q)
    P.append(Pm)
mults = sorted(round(sum(Pm[i][i] for i in range(N)).real) for Pm in P)
report("a generic Hermitian A X A on /\\^2 U satisfies a cubic (residual %.1e) with 3 distinct real roots; the "
       "projections have ranks 1, 2, 3 (A1, E, T2)" % res,
       res < 1e-8 and mults == [1, 2, 3] and min(abs(lam[i] - lam[j]) for i in range(3) for j in range(i)) > 1e-3
       and max(abs(z.imag) for z in lam) < 1e-8, str(mults))
ok = all(norm(sub(mmul(P[i], P[j]), P[i] if i == j else [[0] * N for _ in range(N)])) < 1e-7
         for i in range(3) for j in range(3))
ok &= norm(sub([[sum(P[k][r][s] for k in range(3)) for s in range(N)] for r in range(N)], A)) < 1e-7
ok &= all(norm(sub(mmul(D, P[k]), mmul(P[k], D))) < 1e-7 for D in DD for k in range(3))
report("the three projections P1, PE, PT2: orthogonal, invariant, sum A", ok)

# (on /\\^4 U, one-dimensional, every operator is a number: no control there)
for n, ex, exc in ((2, 3, 4), (3, 1, 2), (4, 1, 1)):
    VP = [flat(V_matrix(Pk, n)) for Pk in P]
    r = rank(VP)
    rs = rank(VP + [flat(V_matrix(X, n)) for X in inv])
    rc = rank(VP + [flat(V_matrix(rand_op(), n))])
    report(f"/\\^{n} U: V(P1), V(PE), V(PT2) rank {ex}; every invariant V(X) in their span; "
           f"a non-invariant one: rank {exc}", (r, rs, rc) == (ex, ex, exc), f"{r}, {rs}, {rc}")
pairs = list(itertools.combinations(range(d), 2))
Wb = [[(1 if k == a * d + b else 0) - (1 if k == b * d + a else 0) for k in range(N)] for a, b in pairs]
# on U^2 the two-body operator of P is 4 times P on /\^2 U (both orders of the pair, and the 2 of A)
ok = True
for Pk in P:
    V2 = V_matrix(Pk, 2)
    for j, w in enumerate(Wb):
        y = [sum(Pk[i][k] * w[k] for k in range(N)) for i in range(N)]
        for i, (a, b) in enumerate(pairs):
            ok &= abs(V2[i][j] - 2 * y[a * d + b]) < 1e-8
report("on U^2, V(P) acts on a ^ b as 2 P (a (x) b - b (x) a), i.e. as 4 P on the antisymmetric pairs", ok)
print("FAIL" if FAIL else "all checks passed")
assert not FAIL
