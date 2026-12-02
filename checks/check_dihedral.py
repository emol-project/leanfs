# The dihedral double groups D_n*, n even (LeanFS stages 172-173, K3: `DicCh`, `DicCoup`), standard library only.
# The channels of `DicCh` (A1 = 0+, A2 = 0-, E_m for 1 <= m <= n - 1, B1, B2 in E_n) by the generators r (rotation
# by 2 pi / n), flip and T (`comm_gen`). The couplings are solved numerically: all intertwiners X_z -> X_x (x) X_y
# commuting with r, flip and T (a real-linear system, D = R).
# 1. Every tensor product of two channels is multiplicity-free and complete, with the rules E_a E_b -> E_{a+b} (or
#    B1 + B2 at n, E_{2n-a-b} above n) + E_|a-b| (A1 + A2 for a = b), E_m B -> E_{n-m}, B B' -> A, A2 B -> B'.
# 2. The branching `ex_br_e`: E_m of the linear molecule restricted to D_n* is E_r (0 < r < n), E_{2n-r} (r > n),
#    B1 + B2 (r = n), A1 + A2 (r = 0), r = m mod 2n; m up to 3n.
# 3. `MSys.nine_sum` for `msysD`: the 9-Gamma (gauge matrix from (12)(34) to (13)(24)) against the sum of the
#    recoupling numbers IsRecL, IsRecW, IsSwap (in the gauge of the numerical couplings), all quadruples, n = 2, 4.
#    Control: one recoupling number with the wrong sign breaks some entries.
# Usage: python3 check_dihedral.py
import cmath
import itertools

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


def conjm(A):
    return [[complex(x).conjugate() for x in r] for r in A]


def null_real(rows, n, tol=1e-9):
    A = [r[:] for r in rows]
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
    free = [c for c in range(n) if c not in piv]
    out = []
    for f in free:
        v = [0.0] * n
        v[f] = 1.0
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


# ---------------------------------------------------------------- the channels of D_n*
def channels(n):
    return [('A', 1), ('A', 2)] + [('E', m) for m in range(1, n)] + [('B', 1), ('B', 2)]


def gens_E(n, m):
    z = cmath.exp(1j * cmath.pi / n)
    R = [[z ** m, 0], [0, z.conjugate() ** m]]
    F = [[0, (-1) ** m], [1, 0]]
    return R, F, F                      # T = K o conj with K = F


def gens(n, c):
    """(R, F, K) with T = K conj; the 1-dimensional channels in the coordinates of `DicCh`."""
    if c[0] == 'E':
        return gens_E(n, c[1])
    if c[0] == 'A':
        return [[1]], [[1 if c[1] == 1 else -1]], [[1]]
    return [[-1]], [[1 if c[1] == 1 else -1]], [[1]]


def dim(c):
    return 2 if c[0] == 'E' else 1


def homs(Gs, Gt, ds, dt):
    """Real basis of the intertwiners B : source -> target (commuting with R, F and T = K conj)."""
    nv = 2 * dt * ds
    rows = []
    for (Ms, Mt, anti) in ((Gs[0], Gt[0], False), (Gs[1], Gt[1], False), (Gs[2], Gt[2], True)):
        for i in range(dt):
            for j in range(ds):
                # (Mt B)_{ij} - (B Ms)_{ij}, or (Mt conj B)_{ij} - (B Ms)_{ij} for T (Ms, Mt real here)
                re, im = [0.0] * nv, [0.0] * nv
                for k in range(dt):
                    c = Mt[i][k]
                    # B_{kj} = x + i y  at indices 2(k ds + j), +1
                    ix = 2 * (k * ds + j)
                    if not anti:
                        re[ix] += c.real if isinstance(c, complex) else c
                        re[ix + 1] -= c.imag if isinstance(c, complex) else 0
                        im[ix] += c.imag if isinstance(c, complex) else 0
                        im[ix + 1] += c.real if isinstance(c, complex) else c
                    else:
                        cr = complex(c)
                        re[ix] += cr.real
                        re[ix + 1] += cr.imag
                        im[ix] += cr.imag
                        im[ix + 1] -= cr.real
                for k in range(ds):
                    c = complex(Ms[k][j])
                    ix = 2 * (i * ds + k)
                    re[ix] -= c.real
                    re[ix + 1] += c.imag
                    im[ix] -= c.imag
                    im[ix + 1] -= c.real
                rows += [re, im]
    sols = null_real(rows, nv)
    return [[[complex(v[2 * (i * ds + j)], v[2 * (i * ds + j) + 1]) for j in range(ds)] for i in range(dt)]
            for v in sols]


def tgens(n, x, y):
    gx, gy = gens(n, x), gens(n, y)
    return [kron(a, b) for a, b in zip(gx, gy)]


def couplings(n, x, y):
    """{z: (b, a)} with b : X z -> X x (x) X y, a its dual (inverse of the total), and the multiplicities."""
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
            out[z] = (bs[z], iv[o:o + dim(z)])
            o += dim(z)
        return out, mult
    return None, mult


def rule(n, x, y):
    """The predicted channels of x (x) y."""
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
        return [('A', 1 if ix == iy else 2)]
    if tx == 'B':
        return [('E', n - iy)]
    if ty == 'B':
        return [('E', n - ix)]
    return e(ix + iy) + e(ix - iy)


bad1 = n1 = 0
for n in (2, 4, 6, 8):
    for x, y in itertools.product(channels(n), repeat=2):
        n1 += 1
        cp, mult = couplings(n, x, y)
        pred = sorted(rule(n, x, y))
        got = sorted(z for z, k in mult.items() for _ in range(k))
        if cp is None or got != pred or max(mult.values()) > 1:
            bad1 += 1
report("D_n* tensor products (n = 2, 4, 6, 8): multiplicity-free, complete, by the rules", bad1 == 0,
       f"{n1} pairs, bad {bad1}")

# ---------------------------------------------------------------- 2. branching of the linear molecule
bad2 = n2 = 0
for n in (2, 4, 6):
    for m in range(1, 3 * n + 1):
        n2 += 1
        R, F, K = gens_E(n, m)            # E_m of the linear molecule restricted: the same generators
        got = sorted(z for z in channels(n) for _ in homs(gens(n, z), (R, F, K), dim(z), 2))
        r = m % (2 * n)
        pred = sorted([('A', 1), ('A', 2)] if r == 0 else [('B', 1), ('B', 2)] if r == n else
                      [('E', r if r < n else 2 * n - r)])
        if got != pred:
            bad2 += 1
report("branching ex_br_e of E_m (m <= 3n) to D_n*, n = 2, 4, 6", bad2 == 0, f"{n2} cases, bad {bad2}")

# ---------------------------------------------------------------- 3. the 9-Gamma by nine_sum
def make_sys(n):
    C = {}
    for x, y in itertools.product(channels(n), repeat=2):
        cp, _ = couplings(n, x, y)
        C[(x, y)] = cp
    return C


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


def numbers(n, C):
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
            memo[k] = (trace(V) / D(z)).real
        return memo[k]

    def recW(e1, e2, pi, z0, z1, z):
        k = ('W', e1, e2, pi, z0, z1, z)
        if k not in memo:
            V = mm(kron(b(e1, e2, pi), eye(D(z0))), b(pi, z0, z))
            V = mm(a(e1, z1, z), mm(kron(eye(D(e1)), a(e2, z0, z1)), V))
            memo[k] = (trace(V) / D(z)).real
        return memo[k]

    def swap(x, y, z):
        k = ('S', x, y, z)
        if k not in memo:
            memo[k] = (trace(mm(a(y, x, z), mm(swapP(D(x), D(y)), b(x, y, z)))) / D(z)).real
        return memo[k]
    return b, a, recL, recW, swap


def nine_direct(n, C, e1, e2, e3, e4, u):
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
    return {(l2, l1): (sum(sum(p * q for p, q in zip(TbA[l2][i], TaB[l1][i])) for i in range(D(u))) / D(u)).real
            for l2 in TbA for l1 in TaB}


def nine_lean(n, C, recL, recW, swap, e1, e2, e3, e4, u, l2, l1, flip=False):
    (x1, z1), (x, z) = l2, l1
    tot = 0.0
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


for n in (2, 4):
    C = make_sys(n)
    b, a, recL, recW, swap = numbers(n, C)
    chs = channels(n)
    n3 = bad3 = ctrl = 0
    worst = 0.0
    for quad in itertools.product(chs, repeat=4):
        us = {u for x in C[(quad[0], quad[1])] for z in C[(quad[2], quad[3])] for u in C[(x, z)]}
        for u in us:
            N = nine_direct(n, C, *quad, u)
            for (l2, l1), v in N.items():
                n3 += 1
                dv = abs(v - nine_lean(n, C, recL, recW, swap, *quad, u, l2, l1))
                worst = max(worst, dv)
                if dv > 1e-8:
                    bad3 += 1
                if abs(v) > 1e-8 and abs(v - nine_lean(n, C, recL, recW, swap, *quad, u, l2, l1, flip=True)) > 1e-8:
                    ctrl += 1
    report(f"D_{n}*: MSys.nine_sum against the direct 9-Gamma", bad3 == 0,
           f"{n3} entries over {len(chs) ** 4} quadruples, max dev {worst:.1e}")
    report(f"D_{n}*: control (kappa_1 with the wrong sign when x = e1)", ctrl > 0, f"{ctrl} entries fail")

print("FAIL" if FAIL else "all checks passed")
assert not FAIL
