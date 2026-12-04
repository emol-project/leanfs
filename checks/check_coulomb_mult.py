# Two-body operators (the Coulomb interaction) in the shells U^n of O* and G'^n, I'^n of I* (LeanFS stages 219-221,
# `TwoBodyM`, `CoulombMult`), standard library only.
# The shells are the spins 3/2 (U of O*, G' of I*) and 5/2 (I' of I*) restricted to the double groups.
#  * the commutant of the group on the pairs /\^2 e: its complex dimension (1/|G|) sum |chi_/\2(g)|^2 is the sum of the
#    squared multiplicities: /\^2 U = A1 + E + T2 (3), /\^2 G' = A + H (2), /\^2 I' = A + G + 2H (6); with time reversal
#    and D = R the real invariant Hermitian pair operators have dimension sum m(m+1)/2: 3, 2, 5 (SU(2), j = 3/2: 2);
#  * every invariant two-body operator V = sum g_(ab,cd) a+_a a+_b a_d a_c on /\^n e (n = 2, 3; second quantization;
#    /\^3 of a 4-dimensional shell is one hole, a single channel, where V is a multiple of 1)
#    lies in the span of the operators built from a basis of the invariant pair operators on /\^2 e: so the Coulomb
#    interaction in e^n has that many parameters (the symmetric part of g on e (x) e gives 0);
#  * control: a pair operator that is not invariant gives V outside that span.
# Usage: python3 check_coulomb_mult.py
import cmath
import itertools
import math
import random

FAIL = []
random.seed(7)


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
    """The spin n2/2 on the binary forms x^(n2-k) y^k / sqrt((n2-k)! k!), (x, y) -> (a x + c y, b x + d y)."""
    (a, b), (c, d) = U
    N = n2 + 1
    M = [[0j] * N for _ in range(N)]
    for k in range(N):           # the image of x^(n2-k) y^k
        # (a x + c y)^(n2-k) (b x + d y)^k
        for i in range(n2 - k + 1):
            for l in range(k + 1):
                coef = math.comb(n2 - k, i) * math.comb(k, l) * a ** i * c ** (n2 - k - i) * b ** l * d ** (k - l)
                p = i + l                                       # power of x
                kk = n2 - p                                     # power of y
                M[kk][k] += coef * math.sqrt(math.factorial(kk) * math.factorial(n2 - kk) /
                                             (math.factorial(k) * math.factorial(n2 - k)))
    return M


def mmul(A, B):
    n, m, p = len(A), len(B), len(B[0])
    return [[sum(A[i][k] * B[k][j] for k in range(m)) for j in range(p)] for i in range(n)]


def dag(A):
    return [[A[j][i].conjugate() for j in range(len(A))] for i in range(len(A[0]))]


Z = (0, 0, 1)
PHI = (1 + 5 ** 0.5) / 2
OSTAR = closure([su2(Z, math.pi / 2), su2((1, 1, 1), 2 * math.pi / 3)])
ISTAR = closure([su2((0, 1, PHI), 2 * math.pi / 5), su2((1, 1, 1), 2 * math.pi / 3)])
report("|O*| = 48, |I*| = 120", len(OSTAR) == 48 and len(ISTAR) == 120, f"{len(OSTAR)}, {len(ISTAR)}")

# ---------------------------------------------------------------- the commutant of the pairs, by characters
def chi(n2, U):
    return sum(spin(n2, U)[i][i] for i in range(n2 + 1))


def U2(U):
    return mul2(U, U)


def comm_dim(G, n2):
    s = 0
    for g in G:
        c1, c2 = chi(n2, g), chi(n2, U2(g))
        w = (c1 * c1 - c2) / 2
        s += abs(w) ** 2
    return s / len(G)


dims = {"U (O*, j = 3/2)": comm_dim(OSTAR, 3), "G' (I*, j = 3/2)": comm_dim(ISTAR, 3),
        "I' (I*, j = 5/2)": comm_dim(ISTAR, 5)}
for k, v in dims.items():
    print(f"  complex dimension of the commutant on /\\^2 {k}: {v:.6f}")
report("/\\^2 U: 3 = 1 + 1 + 1 (A1 + E + T2); /\\^2 G': 2 (A + H); /\\^2 I': 6 = 1 + 1 + 4 (A + G + 2H)",
       all(abs(dims[k] - v) < 1e-9 for k, v in zip(dims, (3, 2, 6))))


# ---------------------------------------------------------------- second quantization on /\^n e
def wedge_basis(d, n):
    return list(itertools.combinations(range(d), n))


def apply_V(g, d, det):
    """sum g[(a,b),(c,d)] a+_a a+_b a_d a_c on the determinant det (a sorted tuple): dict det' -> coefficient."""
    out = {}
    occ = list(det)
    for ci, c in enumerate(occ):
        for di, dd in enumerate(occ):
            if c == dd:
                continue
            # a_d a_c |det>: remove c then d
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
                    # a+_a a+_b |rest2>: insert b then a
                    lst = sorted(rest2 + [b])
                    sb = (-1) ** lst.index(b)
                    lst2 = sorted(lst + [a])
                    sa = (-1) ** lst2.index(a)
                    t = tuple(lst2)
                    out[t] = out.get(t, 0) + coef * s1 * s2 * sb * sa
    return out


def V_matrix(g, d, n):
    B = wedge_basis(d, n)
    idx = {b: i for i, b in enumerate(B)}
    M = [[0j] * len(B) for _ in B]
    for j, b in enumerate(B):
        for t, v in apply_V(g, d, b).items():
            M[idx[t]][j] += v
    return [x for row in M for x in row]


def rank(vecs, tol=1e-8):
    rows = [list(v) for v in vecs]
    r = 0
    ncol = len(rows[0]) if rows else 0
    for col in range(ncol):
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


def kron(A, B):
    n, m = len(A), len(B)
    return [[A[i // m][j // m] * B[i % m][j % m] for j in range(n * m)] for i in range(n * m)]


def average(G, n2, X):
    """The group average of an operator X on e (x) e."""
    d = n2 + 1
    S = [[0j] * (d * d) for _ in range(d * d)]
    for g in G:
        D = spin(n2, g)
        DD = kron(D, D)
        Y = mmul(mmul(DD, X), dag(DD))
        for i in range(d * d):
            for j in range(d * d):
                S[i][j] += Y[i][j] / len(G)
    return S


def rand_op(N):
    return [[complex(random.gauss(0, 1), random.gauss(0, 1)) for _ in range(N)] for _ in range(N)]


def check_shell(name, G, n2, npars):
    npar = max(npars.values())
    d = n2 + 1
    basis = [average(G, n2, rand_op(d * d)) for _ in range(npar + 3)]      # invariant pair operators
    ok = True
    for n, ex in npars.items():
        Vs = [V_matrix(g, d, n) for g in basis]
        r = rank(Vs)
        ok &= r == ex
        # control: a non-invariant pair operator is outside the span
        rc = rank(Vs + [V_matrix(rand_op(d * d), d, n)])
        ok &= rc == ex + 1
        print(f"  {name}: n = {n}, rank of the invariant two-body operators {r} (expected {ex}), with a "
              f"non-invariant one {rc}")
    return ok


report("U^n of O*: the invariant two-body operators have 3 parameters (n = 2); U^3 is one hole (rank 1)",
       check_shell("U", OSTAR, 3, {2: 3, 3: 1}))
report("G'^n of I*: 2 parameters (n = 2); G'^3 is one hole (rank 1)", check_shell("G'", ISTAR, 3, {2: 2, 3: 1}))
report("I'^n of I* (n = 2, 3): 6 complex parameters (A, G, and the 2 x 2 block of H)",
       check_shell("I'", ISTAR, 5, {2: 6, 3: 6}))
print("  with time reversal (D = R) the real Hermitian parameters are sum m(m+1)/2: U 3, G' 2, I' 1 + 1 + 3 = 5")
print("FAIL" if FAIL else "all checks passed")
assert not FAIL
