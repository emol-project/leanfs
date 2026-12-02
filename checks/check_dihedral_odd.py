# The dihedral double groups D_n*, n odd, without time reversal (LeanFS stage 176: `DicOdd`, `DicOddCoup`),
# standard library only. The channels of `DicOdd` (A1 = 0+, A2 = 0-, E_m for 1 <= m <= n - 1, B1, B2: the lines of
# (1, -i) and (1, i) in E_n) by the generators r (rotation by 2 pi / n) and flip (`comm_genO`). The couplings are
# solved numerically: all intertwiners X_z -> X_x (x) X_y commuting with r and flip (a complex-linear system).
# 1. The channels: r and flip on B1, B2 are -1 and +i, -i (`B_r`, `B_f`); time reversal (complex conjugation with
#    K = flip of E_n) maps the line of B1 onto that of B2, so with time reversal they form one corepresentation
#    (D = C), the reason for `CMSys`.
# 2. Every tensor product of two channels is multiplicity-free and complete, with the rules of n even except
#    B B -> A2 and B1 B2 -> A1 (flip: i * i = -1).
# 3. The branching `ex_br_e`: E_m restricted to D_n* is E_r (0 < r < n), E_{2n-r} (r > n), B1 + B2 (r = n),
#    A1 + A2 (r = 0), r = m mod 2n; m up to 3n.
# 4. `CMSys.nine_sum` for `csysO`: the 9-Gamma (gauge matrix from (12)(34) to (13)(24)) against the sum of the
#    complex recoupling numbers IsRecL, IsRecW, IsSwap (in the gauge of the numerical couplings), all quadruples,
#    n = 1, 3, 5, each coupling in a random complex gauge (b -> c b, a -> a / c). Control: one recoupling number with the wrong sign breaks some entries.
# Usage: python3 check_dihedral_odd.py
import cmath
import itertools
import random

FAIL = []


def report(label, ok, detail=""):
    print(("ok   " if ok else "FAIL ") + label + (": " + detail if detail else ""))
    if not ok:
        FAIL.append(label)


# ---------------------------------------------------------------- linear algebra
def mm(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def kron(A, B):
    return [[a * b for a in ra for b in rb] for ra in A for rb in B]


def null_complex(rows, n, tol=1e-9):
    A = [list(map(complex, r)) for r in rows]
    piv, r0 = [], 0
    for c in range(n):
        if r0 >= len(A):
            break
        p = max(range(r0, len(A)), key=lambda r: abs(A[r][c]))
        if abs(A[p][c]) < tol:
            continue
        A[r0], A[p] = A[p], A[r0]
        pv = A[r0][c]
        A[r0] = [x / pv for x in A[r0]]
        for r in range(len(A)):
            if r != r0 and abs(A[r][c]) > 0:
                f = A[r][c]
                A[r] = [x - f * y for x, y in zip(A[r], A[r0])]
        piv.append(c)
        r0 += 1
    out = []
    for f in (c for c in range(n) if c not in piv):
        v = [0j] * n
        v[f] = 1
        for r, c in enumerate(piv):
            v[c] = -A[r][f]
        out.append(v)
    return out


def inv(A):
    n = len(A)
    a = [list(map(complex, row)) + [1 if i == j else 0 for j in range(n)] for i, row in enumerate(A)]
    for c in range(n):
        p = max(range(c, n), key=lambda r: abs(a[r][c]))
        a[c], a[p] = a[p], a[c]
        pv = a[c][c]
        a[c] = [v / pv for v in a[c]]
        for r in range(n):
            if r != c:
                f = a[r][c]
                a[r] = [x - f * y for x, y in zip(a[r], a[c])]
    return [row[n:] for row in a]


# ---------------------------------------------------------------- the channels of D_n*, n odd
def channels(n):
    return [('A', 1), ('A', 2)] + [('E', m) for m in range(1, n)] + [('B', 1), ('B', 2)]


def gens_E(n, m):
    z = cmath.exp(1j * cmath.pi / n)
    return [[z ** m, 0], [0, z.conjugate() ** m]], [[0, (-1) ** m], [1, 0]]


def gens(n, c):
    """(R, F) in the coordinates of `DicOdd`."""
    if c[0] == 'E':
        return gens_E(n, c[1])
    if c[0] == 'A':
        return [[1]], [[1 if c[1] == 1 else -1]]
    return [[-1]], [[1j if c[1] == 1 else -1j]]


def dim(c):
    return 2 if c[0] == 'E' else 1


def homs(Gs, Gt, ds, dt):
    """Basis of the intertwiners B : source -> target (Mt B = B Ms for R and F)."""
    nv = dt * ds
    rows = []
    for Ms, Mt in zip(Gs, Gt):
        for i in range(dt):
            for j in range(ds):
                row = [0j] * nv
                for k in range(dt):
                    row[k * ds + j] += Mt[i][k]
                for k in range(ds):
                    row[i * ds + k] -= Ms[k][j]
                rows.append(row)
    return [[[v[i * ds + j] for j in range(ds)] for i in range(dt)] for v in null_complex(rows, nv)]


# ---------------------------------------------------------------- 1. the lines B1, B2 of E_n and time reversal
bad0 = 0
for n in (1, 3, 5, 7):
    R, F = gens_E(n, n)
    for s, (v, f) in enumerate((([1, -1j], 1j), ([1, 1j], -1j))):
        Rv = [sum(R[i][k] * v[k] for k in range(2)) for i in range(2)]
        Fv = [sum(F[i][k] * v[k] for k in range(2)) for i in range(2)]
        if max(abs(Rv[i] + v[i]) for i in range(2)) > 1e-12 or max(abs(Fv[i] - f * v[i]) for i in range(2)) > 1e-12:
            bad0 += 1
    # time reversal on E_n: v -> F conj(v); (1, -i) -> (-i, 1) = -i (1, i)
    Tv = [sum(F[i][k] * complex(x).conjugate() for k, x in enumerate([1, -1j])) for i in range(2)]
    if abs(Tv[0] * 1j - Tv[1] * 1) > 1e-12 or abs(Tv[0] + 1j) > 1e-12:
        bad0 += 1
report("B1, B2 in E_n: r = -1, flip = i, -i; time reversal maps B1 onto B2 (n = 1, 3, 5, 7)", bad0 == 0,
       f"bad {bad0}")


# ---------------------------------------------------------------- 2. tensor products
def tgens(n, x, y):
    return [kron(a, b) for a, b in zip(gens(n, x), gens(n, y))]


def couplings(n, x, y, rng=None):
    """{z: (b, a)} with b : X z -> X x (x) X y, a its dual (inverse of the total), and the multiplicities; with
    `rng`, each b is multiplied by a random complex number c (and a by 1 / c)."""
    G = tgens(n, x, y)
    d = dim(x) * dim(y)
    bs, mult = {}, {}
    for z in channels(n):
        H = homs(gens(n, z), G, dim(z), d)
        mult[z] = len(H)
        if H:
            bs[z] = H[0]
    T = [sum((bs[z][r] for z in bs), []) for r in range(d)] if bs else []
    if len(T) and len(T[0]) == d:
        iv = inv(T)
        o, out = 0, {}
        for z in bs:
            c = complex(rng.gauss(0, 1), rng.gauss(0, 1)) if rng else 1
            out[z] = ([[c * t for t in r] for r in bs[z]], [[t / c for t in r] for r in iv[o:o + dim(z)]])
            o += dim(z)
        return out, mult
    return None, mult


def rule(n, x, y):
    def e(m):
        m %= 2 * n
        if m == 0:
            return [('A', 1), ('A', 2)]
        if m == n:
            return [('B', 1), ('B', 2)]
        return [('E', m if m < n else 2 * n - m)]
    (tx, ix), (ty, iy) = x, y
    if tx == 'A' and ix == 1:
        return [y]
    if ty == 'A' and iy == 1:
        return [x]
    if tx == 'A' and ty == 'A':
        return [('A', 1)]
    if tx == 'A':
        return [y] if ty == 'E' else [('B', 3 - iy)]
    if ty == 'A':
        return [x] if tx == 'E' else [('B', 3 - ix)]
    if tx == 'B' and ty == 'B':
        return [('A', 2 if ix == iy else 1)]
    if tx == 'B':
        return [('E', n - iy)]
    if ty == 'B':
        return [('E', n - ix)]
    return e(ix + iy) + e(ix - iy)


bad1 = n1 = 0
for n in (1, 3, 5, 7):
    for x, y in itertools.product(channels(n), repeat=2):
        n1 += 1
        cp, mult = couplings(n, x, y)
        got = sorted(z for z, k in mult.items() for _ in range(k))
        if cp is None or got != sorted(rule(n, x, y)) or max(mult.values()) > 1:
            bad1 += 1
report("D_n* tensor products (n = 1, 3, 5, 7): multiplicity-free, complete, by the rules", bad1 == 0,
       f"{n1} pairs, bad {bad1}")
cp, mult = couplings(3, ('B', 1), ('B', 1))
report("control: the rule of n even (B1 B1 -> A1) fails for n odd", mult[('A', 1)] == 0 and mult[('A', 2)] == 1)

# ---------------------------------------------------------------- 3. branching of the linear molecule
bad2 = n2 = 0
for n in (1, 3, 5):
    for m in range(1, 3 * n + 1):
        n2 += 1
        got = sorted(z for z in channels(n) for _ in homs(gens(n, z), gens_E(n, m), dim(z), 2))
        r = m % (2 * n)
        pred = sorted([('A', 1), ('A', 2)] if r == 0 else [('B', 1), ('B', 2)] if r == n else
                      [('E', r if r < n else 2 * n - r)])
        if got != pred:
            bad2 += 1
report("branching ex_br_e of E_m (m <= 3n) to D_n*, n = 1, 3, 5", bad2 == 0, f"{n2} cases, bad {bad2}")


# ---------------------------------------------------------------- 4. the 9-Gamma by nine_sum
def trace(M):
    return sum(M[i][i] for i in range(len(M)))


def eye(k):
    return [[1 if i == j else 0 for j in range(k)] for i in range(k)]


def swapP(dx, dy):
    P = [[0] * (dx * dy) for _ in range(dy * dx)]
    for a in range(dx):
        for b in range(dy):
            P[b * dx + a][a * dy + b] = 1
    return P


def numbers(C):
    D = dim

    def b(x, y, z):
        return C[(x, y)][z][0]

    def a(x, y, z):
        return C[(x, y)][z][1]

    memo = {}

    def recL(e, x, y, x1, z0, z):
        k = ('L', e, x, y, x1, z0, z)
        if k not in memo:
            V = mm(kron(eye(D(e)), b(x, y, z0)), b(e, z0, z))
            V = mm(a(x1, y, z), mm(kron(a(e, x, x1), eye(D(y))), V))
            memo[k] = trace(V) / D(z)
        return memo[k]

    def recW(e1, e2, pi, z0, z1, z):
        k = ('W', e1, e2, pi, z0, z1, z)
        if k not in memo:
            V = mm(kron(b(e1, e2, pi), eye(D(z0))), b(pi, z0, z))
            V = mm(a(e1, z1, z), mm(kron(eye(D(e1)), a(e2, z0, z1)), V))
            memo[k] = trace(V) / D(z)
        return memo[k]

    def swap(x, y, z):
        k = ('S', x, y, z)
        if k not in memo:
            memo[k] = trace(mm(a(y, x, z), mm(swapP(D(x), D(y)), b(x, y, z)))) / D(z)
        return memo[k]
    return recL, recW, swap


def nine_direct(C, e1, e2, e3, e4, u):
    D = dim
    d1, d2, d3, d4 = D(e1), D(e2), D(e3), D(e4)
    perm = [((i1 * d3 + i3) * d2 + i2) * d4 + i4 for i1 in range(d1) for i2 in range(d2) for i3 in range(d3)
            for i4 in range(d4)]
    TaB, TbA = {}, {}
    for x in C[(e1, e2)]:
        for z in C[(e3, e4)]:
            if u not in C[(x, z)]:
                continue
            Bt, Br, Bs = C[(x, z)][u][0], C[(e1, e2)][x][0], C[(e3, e4)][z][0]
            TaB[(x, z)] = [[v for row in mm(mm(Br, [[Bt[i * D(z) + k][j] for k in range(D(z))] for i in range(D(x))]),
                                            [list(c) for c in zip(*Bs)]) for v in row] for j in range(D(u))]
    for x in C[(e1, e3)]:
        for z in C[(e2, e4)]:
            if u not in C[(x, z)]:
                continue
            At, Ar, As = C[(x, z)][u][1], C[(e1, e3)][x][1], C[(e2, e4)][z][1]
            rows = []
            for i in range(D(u)):
                Rm = [[At[i][k * D(z) + l] for l in range(D(z))] for k in range(D(x))]
                w = [v for row in mm(mm([list(c) for c in zip(*Ar)], Rm), As) for v in row]
                rows.append([w[q] for q in perm])
            TbA[(x, z)] = rows
    return {(l2, l1): sum(sum(p * q for p, q in zip(TbA[l2][i], TaB[l1][i])) for i in range(D(u))) / D(u)
            for l2 in TbA for l1 in TaB}


def nine_lean(C, recL, recW, swap, e1, e2, e3, e4, u, l2, l1, flip=False):
    (x1, z1), (x, z) = l2, l1
    tot = 0j
    for y in set(C[(x1, e2)]) & set(C[(x, e3)]):
        if u not in C[(y, e4)]:
            continue
        k1 = recL(x, e3, e4, y, z, u) * (-1 if flip and (x, e3, e4) == (e1, e3, e4) else 1)
        W1 = recW(x1, e2, y, e4, z1, u)
        for w in C[(e2, e3)]:
            if y not in C[(e1, w)]:
                continue
            tot += W1 * recL(e1, e3, e2, x1, w, y) * swap(e2, e3, w) * recW(e1, e2, x, e3, w, y) * k1
    return tot


for n in (1, 3, 5):
    chs = channels(n)
    rng = random.Random(176 + n)
    C = {(x, y): couplings(n, x, y, rng)[0] for x, y in itertools.product(chs, repeat=2)}
    recL, recW, swap = numbers(C)
    n3 = bad3 = ctrl = ncx = 0
    worst = 0.0
    for quad in itertools.product(chs, repeat=4):
        us = {u for x in C[(quad[0], quad[1])] for z in C[(quad[2], quad[3])] for u in C[(x, z)]}
        for u in us:
            for (l2, l1), v in nine_direct(C, *quad, u).items():
                n3 += 1
                if abs(v.imag) > 1e-8:
                    ncx += 1
                dv = abs(v - nine_lean(C, recL, recW, swap, *quad, u, l2, l1))
                worst = max(worst, dv)
                if dv > 1e-8:
                    bad3 += 1
                if abs(v) > 1e-8 and abs(v - nine_lean(C, recL, recW, swap, *quad, u, l2, l1, flip=True)) > 1e-8:
                    ctrl += 1
    report(f"D_{n}*: CMSys.nine_sum against the direct 9-Gamma", bad3 == 0,
           f"{n3} entries over {len(chs) ** 4} quadruples ({ncx} not real), max dev {worst:.1e}")
    report(f"D_{n}*: control (kappa_1 with the wrong sign when x = e1)", ctrl > 0, f"{ctrl} entries fail")

print("FAIL" if FAIL else "all checks passed")
assert not FAIL
