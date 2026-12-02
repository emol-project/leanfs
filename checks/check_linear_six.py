# Linear molecules: the recoupling numbers of LinSix against a direct numerical computation (standard library).
# The couplings b = bMap x y z are written out as in check_linear.py (basis e0 = weight +m, e1 = weight -m of E_m).
# Direct: the dual maps a are the blocks of the inverse of the total map [b_z1 b_z2 ...] (complete couplings), and the
# recoupling numbers are read off from the definitions IsRecL, IsRecW, IsSwap (Lean: Transfer, PairCreate, NineSys).
# Formula: the tables cB (LinSix.cB) and cA = nrm conj cB (LinSix.cA) in weights, and recL_lin, recW_lin, swap_lin.
# Also: the values that occur, and kappa = 0 exactly when no path of weights connects the two couplings.
# Control: one sign of cB changed must fail.
# Usage: python3 check_linear_six.py
import itertools
from collections import Counter

# ---------------------------------------------------------------- small complex linear algebra
def mat(r, c): return [[0j] * c for _ in range(r)]
def mul(A, B): return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
def kron(A, B):
    return [[A[i][j] * B[k][l] for j in range(len(A[0])) for l in range(len(B[0]))]
            for i in range(len(A)) for k in range(len(B))]
def eye(n): return [[1 + 0j if i == j else 0j for j in range(n)] for i in range(n)]
def inv(A):
    n = len(A); a = [row[:] + [1 if i == j else 0 for j in range(n)] for i, row in enumerate(A)]
    for c in range(n):
        p = max(range(c, n), key=lambda r: abs(a[r][c])); a[c], a[p] = a[p], a[c]
        pv = a[c][c]; a[c] = [v / pv for v in a[c]]
        for r in range(n):
            if r != c:
                f = a[r][c]; a[r] = [x - f * y for x, y in zip(a[r], a[c])]
    return [row[n:] for row in a]

# ---------------------------------------------------------------- channels and couplings (Lean bMap)
# ('p',) = 0+, ('m',) = 0-, ('e', m) = E_m (m >= 1, Lean .e (m - 1))
def dim(c): return 2 if c[0] == 'e' else 1
def chans(x, y):
    if x[0] == 'p': return [y]
    if y[0] == 'p': return [x]
    if x[0] == 'm' and y[0] == 'm': return [('p',)]
    if x[0] == 'm': return [y]
    if y[0] == 'm': return [x]
    m, n = x[1], y[1]
    return [('e', m + n), ('p',), ('m',)] if m == n else [('e', m + n), ('e', abs(m - n))]

def bmap(x, y, z):
    """Lean's bMap x y z on the basis of z: tensors {(a, b): coeff} (as in check_linear.py)."""
    I = 1j
    if x[0] == 'p': return [{(0, i): 1} for i in range(dim(z))]
    if y[0] == 'p': return [{(i, 0): 1} for i in range(dim(z))]
    if x[0] == 'm' and y[0] == 'm': return [{(0, 0): 1}]
    if x[0] == 'm': return [{(0, 0): I}, {(0, 1): -I}]
    if y[0] == 'm': return [{(0, 0): -I}, {(1, 0): I}]
    m, n = x[1], y[1]
    if z[0] == 'p': return [{(0, 1): 1, (1, 0): (-1) ** m}]
    if z[0] == 'm': return [{(0, 1): I, (1, 0): -I * (-1) ** m}]
    if z[1] == m + n: return [{(0, 0): 1}, {(1, 1): 1}]
    if m > n: return [{(0, 1): 1}, {(1, 0): (-1) ** n}]
    s = (-1) ** m
    return [{(1, 0): s}, {(0, 1): s * (-1) ** m}]

def Bm(x, y, z):
    M = mat(dim(x) * dim(y), dim(z))
    for i, t in enumerate(bmap(x, y, z)):
        for (a, b), c in t.items(): M[a * dim(y) + b][i] = c
    return M

_A = {}
def Am(x, y, z):
    if (x, y) not in _A:
        zs = chans(x, y)
        T = [sum((Bm(x, y, w)[r] for w in zs), []) for r in range(dim(x) * dim(y))]
        iv = inv(T); o = 0; out = {}
        for w in zs:
            out[w] = iv[o:o + dim(w)]; o += dim(w)
        _A[(x, y)] = out
    return _A[(x, y)][z]

# ---------------------------------------------------------------- weights and the Lean tables
def Wt(c): return [c[1], -c[1]] if c[0] == 'e' else [0]
def idx(c, nu): return 0 if (c[0] != 'e' or nu == c[1]) else 1

def cB(x, y, z, a, b, flip=False):
    """LinSix.cB in weights (m = k + 1)."""
    I = 1j
    X, Y, Z = x[0], y[0], z[0]
    if X == 'p' and Y == 'p' and Z == 'p': return 1 if a == 0 and b == 0 else 0
    if X == 'p' and Y == 'm' and Z == 'm': return 1 if a == 0 and b == 0 else 0
    if X == 'p' and Y == 'e' and Z == 'e':
        return 1 if z == y and a == 0 and b in (y[1], -y[1]) else 0
    if X == 'm' and Y == 'p' and Z == 'm': return 1 if a == 0 and b == 0 else 0
    if X == 'm' and Y == 'm' and Z == 'p': return 1 if a == 0 and b == 0 else 0
    if X == 'm' and Y == 'e' and Z == 'e':
        if z != y or a != 0: return 0
        return I if b == y[1] else (-I if b == -y[1] else 0)
    if X == 'e' and Y == 'p' and Z == 'e': return 1 if z == x and b == 0 and a in (x[1], -x[1]) else 0
    if X == 'e' and Y == 'm' and Z == 'e':
        if z != x or b != 0: return 0
        return -I if a == x[1] else (I if a == -x[1] else 0)
    if X == 'e' and Y == 'e' and Z == 'e':
        m, n, j = x[1], y[1], z[1]
        if j == m + n: return 1 if (a, b) in ((m, n), (-m, -n)) else 0
        if j + n == m:
            if (a, b) == (m, -n): return 1
            return (-1) ** n * (-1 if flip else 1) if (a, b) == (-m, n) else 0
        if j + m == n:
            if (a, b) == (-m, n): return (-1) ** m
            return 1 if (a, b) == (m, -n) else 0
        return 0
    if X == 'e' and Y == 'e' and Z == 'p':
        m = x[1]
        if x != y: return 0
        return 1 if (a, b) == (m, -m) else ((-1) ** m if (a, b) == (-m, m) else 0)
    if X == 'e' and Y == 'e' and Z == 'm':
        m = x[1]
        if x != y: return 0
        return I if (a, b) == (m, -m) else (-I * (-1) ** m if (a, b) == (-m, m) else 0)
    return 0

def nrm(x, y, z): return 0.5 if x[0] == 'e' and y[0] == 'e' and z[0] in 'pm' else 1
def cA(x, y, z, a, b, flip=False):
    if a not in Wt(x) or b not in Wt(y): return 0
    return nrm(x, y, z) * complex(cB(x, y, z, a, b, flip)).conjugate()

# ---------------------------------------------------------------- 1. the tables are the matrices of b and a
chs = [('p',), ('m',)] + [('e', m) for m in range(1, 6)]
tbad = 0
for x, y in itertools.product(chs, repeat=2):
    for z in chans(x, y):
        B, A = Bm(x, y, z), Am(x, y, z)
        for mu in Wt(z):
            for a in Wt(x):
                for b in Wt(y):
                    r = idx(x, a) * dim(y) + idx(y, b)
                    lb = cB(x, y, z, a, b) if a + b == mu else 0
                    if abs(B[r][idx(z, mu)] - lb) > 1e-12: tbad += 1
                    if abs(A[idx(z, a + b)][r] - cA(x, y, z, a, b)) > 1e-12 and a + b in Wt(z): tbad += 1
print("tables cB, cA against the matrices of bMap and of its inverse: bad", tbad)

# ---------------------------------------------------------------- 2. the recoupling numbers
def ratio(L, R):
    k = None
    for i in range(len(L)):
        for j in range(len(L[0])):
            if abs(R[i][j]) > 1e-12:
                q = L[i][j] / R[i][j]
                if k is None: k = q
                elif abs(q - k) > 1e-9: return 'bad'
            elif abs(L[i][j]) > 1e-9: return 'bad'
    return k

def recL_direct(e, x, y, x1, z0, z):
    de, dx, dy = dim(e), dim(x), dim(y)
    L = mat(dim(z), de * dim(z0))
    for i in range(de):
        v = [[1 if r == i else 0] for r in range(de)]
        P = mul(Am(x1, y, z), mul(kron(mul(Am(e, x, x1), kron(v, eye(dx))), eye(dy)), Bm(x, y, z0)))
        for a in range(dim(z)):
            for b in range(dim(z0)): L[a][i * dim(z0) + b] = P[a][b]
    return ratio(L, Am(e, z0, z))

def assoc(da, db, dc):  # (A (x) B) (x) C -> A (x) (B (x) C): the identity on index order
    return eye(da * db * dc)

def recW_direct(e1, e2, pi, z0, z1, z):
    # (coup e1 z1).a z (lTensor a_{e2 z0 z1}) assoc (b_{e1 e2 pi} v (x) u)  vs  w (coup pi z0).a z (v (x) u)
    M = mul(Am(e1, z1, z), mul(kron(eye(dim(e1)), Am(e2, z0, z1)), kron(Bm(e1, e2, pi), eye(dim(z0)))))
    return ratio(M, Am(pi, z0, z))

def comm(dx, dy):
    P = mat(dy * dx, dx * dy)
    for a in range(dx):
        for b in range(dy): P[b * dx + a][a * dy + b] = 1
    return P

def swap_direct(x, y, z):
    return ratio(mul(Am(y, x, z), mul(comm(dim(x), dim(y)), Bm(x, y, z))), eye(dim(z)))

def recL_formula(e, x, y, x1, z0, z, flip=False):
    ks = []
    for eps in Wt(e):
        for mu in Wt(z0):
            if eps + mu not in Wt(z): continue
            rhs = sum((cB(x, y, z0, b, g, flip) if b + g == mu else 0) * cA(e, x, x1, eps, b, flip)
                      * cA(x1, y, z, eps + b, g, flip) for b in Wt(x) for g in Wt(y))
            den = cA(e, z0, z, eps, mu, flip)
            if abs(den) > 1e-12: ks.append(rhs / den)
            elif abs(rhs) > 1e-12: return 'bad'
    if not ks or any(abs(k - ks[0]) > 1e-9 for k in ks): return 'bad'
    return ks[0]

def recW_formula(e1, e2, pi, z0, z1, z):
    ks = []
    for rho in Wt(pi):
        for mu in Wt(z0):
            if rho + mu not in Wt(z): continue
            rhs = sum((cB(e1, e2, pi, a, b) if a + b == rho else 0) * cA(e2, z0, z1, b, mu) * cA(e1, z1, z, a, b + mu)
                      for a in Wt(e1) for b in Wt(e2))
            den = cA(pi, z0, z, rho, mu)
            if abs(den) > 1e-12: ks.append(rhs / den)
            elif abs(rhs) > 1e-12: return 'bad'
    if not ks or any(abs(k - ks[0]) > 1e-9 for k in ks): return 'bad'
    return ks[0]

def swap_formula(x, y, z):
    vals = [sum((cB(x, y, z, a, b) if a + b == mu else 0) * cA(y, x, z, b, a) for a in Wt(x) for b in Wt(y))
            for mu in Wt(z)]
    return 'bad' if any(abs(v - vals[0]) > 1e-9 for v in vals) else vals[0]

def paths(e, x, y, x1, z0, z):
    return [(a, b, c) for a in Wt(e) for b in Wt(x) for c in Wt(y)
            if a + b + c in Wt(z) and a + b in Wt(x1) and b + c in Wt(z0)]

nL = badL = badpath = 0; valsL = Counter(); ctrl = 0
for e, x, y in itertools.product(chs, repeat=3):
    for x1 in chans(e, x):
        for z0 in chans(x, y):
            for z in chans(x1, y):
                if z not in chans(e, z0): continue
                nL += 1
                kd, kf = recL_direct(e, x, y, x1, z0, z), recL_formula(e, x, y, x1, z0, z)
                if kd == 'bad' or kf == 'bad' or abs(kd - kf) > 1e-9: badL += 1; continue
                valsL[round(kf.real, 6) + 0.0] += 1
                if abs(kf.imag) > 1e-9: badL += 1
                if (abs(kf) < 1e-9) != (len(paths(e, x, y, x1, z0, z)) == 0): badpath += 1
                kc = recL_formula(e, x, y, x1, z0, z, flip=True)
                if kc == 'bad' or abs(kc - kd) > 1e-9: ctrl += 1
print(f"6-Gamma (IsRecL): {nL} cases (channels 0+, 0-, E_1..E_5), recL_lin against the direct computation: bad {badL}")
print("  values:", dict(sorted(valsL.items())))
print("  kappa = 0 exactly when no path of weights connects the two couplings: bad", badpath)

nW = badW = 0
for e1, e2, z0 in itertools.product(chs, repeat=3):
    for pi in chans(e1, e2):
        for z1 in chans(e2, z0):
            for z in chans(e1, z1):
                if z not in chans(pi, z0): continue
                nW += 1
                wd, wf = recW_direct(e1, e2, pi, z0, z1, z), recW_formula(e1, e2, pi, z0, z1, z)
                if wd == 'bad' or wf == 'bad' or abs(wd - wf) > 1e-9 or abs(wf.imag) > 1e-9: badW += 1
print(f"IsRecW: {nW} cases, recW_lin against the direct computation: bad {badW}")

nS = badS = 0; valsS = Counter()
for x, y in itertools.product(chs, repeat=2):
    for z in chans(x, y):
        nS += 1
        sd, sf = swap_direct(x, y, z), swap_formula(x, y, z)
        if sd == 'bad' or sf == 'bad' or abs(sd - sf) > 1e-9: badS += 1; continue
        valsS[round(sf.real, 6) + 0.0] += 1
print(f"IsSwap: {nS} cases, swap_lin against the direct computation: bad {badS}; values {dict(sorted(valsS.items()))}")
print(f"control: one sign of cB (E_m (x) E_m' -> E_|m-m'|, m > m') changed: IsRecL cases that fail {ctrl}")
assert tbad == 0 and badL == 0 and badpath == 0 and badW == 0 and badS == 0 and ctrl > 0
