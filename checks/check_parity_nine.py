# Groups with inversion (LeanFS stage 171, K2, `ParNine`), standard library only, on D_inf_h (`LinMol.sysLinP`).
# The channels (x, pi) of D_inf_h: the channel x of a linear molecule with the inversion I = (-1)^pi; the couplings of
# `Sys.par` are the maps bMap x y z for (z, pi + pi'), none else.
# 1. The maps bMap intertwine the generators (rotations, the flip, T, and I) of D_inf_h exactly when the parities
#    add: all triples of 0+, 0-, E_1..E_5 with all parities. Control: the rule pi'' = pi * pi' fails.
# 2. The 9-Gamma of D_inf_h computed directly (the parity channels as X x (x) C_pi, couplings b (x) 1, the gauge
#    matrix from (12)(34) to (13)(24)) against the 9-Gamma of the linear molecule (`Sys.par_nine`), for all
#    quadruples of 0+, 0-, E_1..E_3 with all parities; the parity labels that are not allowed have no coupling.
# Usage: python3 check_parity_nine.py
import cmath
import itertools
import os

HERE = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(HERE, 'check_linear_six.py'), encoding='utf-8').read()
ns = {}
exec(src[:src.index('# ---------------------------------------------------------------- 1.')], ns)
dim, chans, Bm, Am, kron, mul = ns['dim'], ns['chans'], ns['Bm'], ns['Am'], ns['kron'], ns['mul']
FAIL = []


def report(label, ok, detail=""):
    print(("ok   " if ok else "FAIL ") + label + (": " + detail if detail else ""))
    if not ok:
        FAIL.append(label)


# ---------------------------------------------------------------- generators on the channels (Lean `τ`)
def gens(c, pi):
    """(matrix, antilinear?) for rotZ(z), flip, T, inversion on the channel c with parity pi."""
    z = cmath.exp(0.41j)
    if c[0] == 'p':
        R, F, K = [[1]], [[1]], [[1]]
    elif c[0] == 'm':
        R, F, K = [[1]], [[-1]], [[1]]
    else:
        m = c[1]
        R = [[z ** m, 0], [0, z.conjugate() ** m]]
        F = [[0, (-1) ** m], [1, 0]]
        K = [[0, (-1) ** m], [1, 0]]
    d = dim(c)
    Iv = [[(-1) ** pi if i == j else 0 for j in range(d)] for i in range(d)]
    return [(R, False), (F, False), (K, True), (Iv, False)]


def apply(M, anti, v):
    w = [x.conjugate() if anti else x for x in v]
    return [sum(M[i][k] * w[k] for k in range(len(w))) for i in range(len(M))]


def intertwines(x, px, y, py, z, pz):
    B = Bm(x, y, z)
    for (Mx, ax), (My, ay), (Mz, az) in zip(gens(x, px), gens(y, py), gens(z, pz)):
        Mt = kron(Mx, My)
        for j in range(dim(z)):
            col = [B[i][j] for i in range(len(B))]
            e = [1 if k == j else 0 for k in range(dim(z))]
            lhs = [sum(B[i][k] * v for k, v in enumerate(apply(Mz, az, e))) for i in range(len(B))]
            rhs = apply(Mt, ax, col)
            if max(abs(a - b) for a, b in zip(lhs, rhs)) > 1e-12:
                return False
    return True


chs = [('p',), ('m',)] + [('e', m) for m in range(1, 6)]
n1 = bad1 = ctrl = 0
for x, y in itertools.product(chs, repeat=2):
    for z in chans(x, y):
        for px, py, pz in itertools.product((0, 1), repeat=3):
            n1 += 1
            ok = intertwines(x, px, y, py, z, pz)
            if ok != (pz == (px + py) % 2):
                bad1 += 1
            if ok != (pz == px * py):
                ctrl += 1
report("bMap intertwines rotations, flip, T and I of D_inf_h exactly when the parities add", bad1 == 0,
       f"{n1} cases, bad {bad1}")
report("control: the rule pi'' = pi * pi' fails", ctrl > 0, f"{ctrl} cases")

# ---------------------------------------------------------------- 2. the 9-Gamma with parities
def mm(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def pch(x, y):
    (a, p), (b, q) = x, y
    return [(c, (p + q) % 2) for c in chans(a, b)]


def nine(quad, u, par):
    """The 9-Gamma by `nine` (as in check_linear_pi.py); with par, the channels carry parities (couplings b (x) 1)."""
    if not par:
        quad = [(e, 0) for e in quad]
        u = (u, 0)
    D = lambda c: dim(c[0])
    d1, d2, d3, d4 = (D(e) for e in quad)
    e1, e2, e3, e4 = quad
    perm = [((i1 * d3 + i3) * d2 + i2) * d4 + i4 for i1 in range(d1) for i2 in range(d2) for i3 in range(d3)
            for i4 in range(d4)]
    TaB, TbA = {}, {}
    for x in pch(e1, e2):
        for z in pch(e3, e4):
            if u not in pch(x, z):
                continue
            Bt, Br, Bs = Bm(x[0], z[0], u[0]), Bm(e1[0], e2[0], x[0]), Bm(e3[0], e4[0], z[0])
            TaB[(x, z)] = [[v for row in mm(mm(Br, [[Bt[i * D(z) + k][j] for k in range(D(z))] for i in range(D(x))]),
                                            [list(c) for c in zip(*Bs)]) for v in row] for j in range(D(u))]
    for x in pch(e1, e3):
        for z in pch(e2, e4):
            if u not in pch(x, z):
                continue
            At, Ar, As = Am(x[0], z[0], u[0]), Am(e1[0], e3[0], x[0]), Am(e2[0], e4[0], z[0])
            rows = []
            for i in range(D(u)):
                R = [[At[i][k * D(z) + l] for l in range(D(z))] for k in range(D(x))]
                w = [v for row in mm(mm([list(c) for c in zip(*Ar)], R), As) for v in row]
                rows.append([w[p] for p in perm])
            TbA[(x, z)] = rows
    return {(l2, l1): sum(p * q for p, q in zip(TbA[l2][0], TaB[l1][0])) for l2 in TbA for l1 in TaB}


chs9 = [('p',), ('m',)] + [('e', m) for m in range(1, 4)]
n2 = bad2 = 0
for quad in itertools.product(chs9, repeat=4):
    us = {u for x in chans(quad[0], quad[1]) for z in chans(quad[2], quad[3]) for u in chans(x, z)}
    for u in us:
        N0 = nine(quad, u, False)
        for pars in itertools.product((0, 1), repeat=4):
            pq = [(e, p) for e, p in zip(quad, pars)]
            pu = (u, sum(pars) % 2)
            N = nine(pq, pu, True)
            for (l2, l1), v in N.items():
                n2 += 1
                k = (((l2[0][0], 0), (l2[1][0], 0)), ((l1[0][0], 0), (l1[1][0], 0)))
                if abs(v - N0[k]) > 1e-9:
                    bad2 += 1
            if len(N) != len(N0):
                bad2 += 1
            if nine(pq, (u, (sum(pars) + 1) % 2), True):
                bad2 += 1                       # the other parity of u has no coupling at all
report("9-Gamma of D_inf_h with parities = 9-Gamma of the linear molecule (Sys.par_nine)", bad2 == 0,
       f"{n2} entries over {len(chs9) ** 4} quadruples x 16 parities, bad {bad2}")
print("FAIL" if FAIL else "all checks passed")
assert not FAIL
