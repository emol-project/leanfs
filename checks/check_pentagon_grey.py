"""The pentagon over D for the grey group C4 + theta C4 (`Pentagon.pentagon`, `edge_inner`).

Newmarch and Golding (J. Math. Phys. 24, 441 (1983), Sec. 6) note that for corepresentations with D = C
the recoupling coefficient need not be constant in the m-values, and that then the recoupling of four to
a fifth "cannot be expressed as a product of three". In LeanFS the recoupling coefficients are the
gauge matrices between trees, with entries in the division algebra D of the target channel. This script
builds random conventions for grey C4 (channels A, B with D = R and E with D = C), computes the gauge
matrices between the five trees T1..T5 of `Pentagon.lean`, and checks: (1) every entry commutes with the
group and with theta; (2) the pentagon; (3) the inner edges T1->T2, T3->T4 are the inner gauge matrices
transported through the outer coupling, B.a (g x 1) B.b (`edge_inner`, `edge_inner_right`).
Control: using the inner entry g as a number (g[0][0] times the identity) instead of transporting it
must break the pentagon. Standard library only.
"""
import random
import sys

random.seed(1)
TOL = 1e-9


def mul(a, b):
    return [[sum(a[i][k] * b[k][j] for k in range(len(b))) for j in range(len(b[0]))] for i in range(len(a))]


def dag(a):
    return [[a[j][i].conjugate() for j in range(len(a))] for i in range(len(a[0]))]


def conj(a):
    return [[x.conjugate() for x in r] for r in a]


def kron(a, b):
    return [[a[i][j] * b[k][l] for j in range(len(a[0])) for l in range(len(b[0]))]
            for i in range(len(a)) for k in range(len(b))]


def eye(n):
    return [[complex(i == j) for j in range(n)] for i in range(n)]


def add(a, b, s=1):
    return [[x + s * y for x, y in zip(r, q)] for r, q in zip(a, b)]


def scal(c, a):
    return [[c * x for x in r] for r in a]


def dist(a, b):
    return max(abs(x - y) for r, q in zip(a, b) for x, y in zip(r, q))


# corepresentation = (C, U): generator c of C4 and theta v = U conj(v)
CH = {'A': ([[1 + 0j]], [[1 + 0j]]), 'B': ([[-1 + 0j]], [[1 + 0j]]),
      'E': ([[1j, 0], [0, -1j]], [[0j, 1], [1, 0j]])}


def tprod(r, s):
    return (kron(r[0], s[0]), kron(r[1], s[1]))


def hom(r, s):
    """Real basis of the intertwiners M : r -> s (M C_r = C_s M, M U_r = U_s conj M)."""
    m, n = len(s[0]), len(r[0])
    nv = 2 * m * n
    rows = []
    for (p, q, anti) in ((r[0], s[0], False), (r[1], s[1], True)):
        for i in range(m):
            for j in range(n):
                re, im = [0.0] * nv, [0.0] * nv
                for k in range(n):  # (M p)_ij = sum_k M_ik p_kj
                    c = p[k][j]
                    re[2 * (i * n + k)] += c.real; re[2 * (i * n + k) + 1] -= c.imag
                    im[2 * (i * n + k)] += c.imag; im[2 * (i * n + k) + 1] += c.real
                for k in range(m):  # - (q M)_ij or - (q conj M)_ij
                    c, sg = q[i][k], (-1 if anti else 1)
                    re[2 * (k * n + j)] -= c.real; re[2 * (k * n + j) + 1] += sg * c.imag
                    im[2 * (k * n + j)] -= c.imag; im[2 * (k * n + j) + 1] -= sg * c.real
                rows += [re, im]
    piv, row = [], 0
    for col in range(nv):  # reduced row echelon form
        pr = max(range(row, len(rows)), key=lambda t: abs(rows[t][col]), default=None)
        if pr is None or abs(rows[pr][col]) < TOL:
            continue
        rows[row], rows[pr] = rows[pr], rows[row]
        rows[row] = [x / rows[row][col] for x in rows[row]]
        for t in range(len(rows)):
            if t != row and abs(rows[t][col]) > TOL:
                f = rows[t][col]
                rows[t] = [x - f * y for x, y in zip(rows[t], rows[row])]
        piv.append(col); row += 1
    basis = []
    for free in (c for c in range(nv) if c not in piv):
        v = [0.0] * nv; v[free] = 1.0
        for t, pc in enumerate(piv):
            v[pc] = -rows[t][free]
        basis.append([[complex(v[2 * (i * n + j)], v[2 * (i * n + j) + 1]) for j in range(n)] for i in range(m)])
    return basis


def decomp(w):
    """A random convention: for each channel x, pairs (a, b) with a b = 1, sum b a = 1."""
    out = {}
    for x, cx in CH.items():
        basis, dbasis, emb = hom(cx, w), hom(cx, cx), []
        for _ in basis:
            b = [[0j] * len(cx[0]) for _ in w[0]]
            for e in basis:
                b = add(b, scal(random.gauss(0, 1), e))
            for e in emb:
                b = add(b, mul(e, mul(dag(e), b)), -1)
            t = mul(dag(b), b)[0][0].real
            if t < 1e-6:
                continue
            q = [[0j] * len(cx[0]) for _ in cx[0]]
            for e in dbasis:
                q = add(q, scal(random.gauss(0, 1), e))
            q = scal(1 / abs(mul(dag(q), q)[0][0]) ** 0.5, q)  # a unit of D(x): random gauge
            emb.append(mul(scal(1 / t ** 0.5, b), q))
        out[x] = [(dag(b), b) for b in emb]
    n = len(w[0])
    tot = [[0j] * n for _ in range(n)]
    for x in out:
        for a, b in out[x]:
            tot = add(tot, mul(b, a))
    assert dist(tot, eye(n)) < TOL, "incomplete"
    return out


def tree(A, B, dv):  # (W -> x) (x) V -> y
    return {y: [(mul(B[x][y][s][0], kron(a, eye(dv))), mul(kron(b, eye(dv)), B[x][y][s][1]))
                for x in A for (a, b) in A[x] for s in range(len(B[x][y]))] for y in CH}


def rtree(A, B, dv):  # V (x) (W -> x) -> y
    return {y: [(mul(B[x][y][s][0], kron(eye(dv), a)), mul(kron(eye(dv), b), B[x][y][s][1]))
                for x in A for (a, b) in A[x] for s in range(len(B[x][y]))] for y in CH}


def gauge(P, Q, u):  # entry (r', r) = Q.a r' . P.b r, an element of D(u)
    return [[mul(a2, b1) for (_, b1) in P[u]] for (a2, _) in Q[u]]


def gmul(G2, G1):  # product of matrices with entries in D(u)
    out = []
    for i in range(len(G2)):
        row = []
        for k in range(len(G1[0])):
            s = mul(G2[i][0], G1[0][k])
            for m in range(1, len(G1)):
                s = add(s, mul(G2[i][m], G1[m][k]))
            row.append(s)
        out.append(row)
    return out


def gdist(G, H):
    return max([dist(g, h) for r, q in zip(G, H) for g, h in zip(r, q)] + [0])


def run(names, naive=False):
    rho = [CH[n] for n in names]
    d = [len(r[0]) for r in rho]
    A12, A23, A34 = decomp(tprod(rho[0], rho[1])), decomp(tprod(rho[1], rho[2])), decomp(tprod(rho[2], rho[3]))
    B1 = {x: decomp(tprod(rho[0], CH[x])) for x in CH}
    B2 = {x: decomp(tprod(rho[1], CH[x])) for x in CH}
    B3 = {x: decomp(tprod(CH[x], rho[2])) for x in CH}
    B4 = {x: decomp(tprod(CH[x], rho[3])) for x in CH}
    B5 = {x: {z: decomp(tprod(CH[x], CH[z])) for z in CH} for x in CH}
    P1, P2 = tree(A12, B3, d[2]), rtree(A23, B1, d[0])          # ((12)3), (1(23))
    P3, P4 = tree(A23, B4, d[3]), rtree(A34, B2, d[1])          # ((23)4), (2(34))
    T1, T2 = tree(P1, B4, d[3]), tree(P2, B4, d[3])
    T3, T4 = rtree(P3, B1, d[0]), rtree(P4, B1, d[0])
    T5 = tree(A12, {x: rtree(A34, {z: B5[x][z] for z in CH}, len(CH[x][0])) for x in CH}, d[2] * d[3])
    bad, comm, n, nonreal = 0, 0, 0, 0
    for u in CH:
        G = {k: gauge(Pa, Pb, u) for k, (Pa, Pb) in
             {'12': (T1, T2), '23': (T2, T3), '34': (T3, T4), '15': (T1, T5), '54': (T5, T4)}.items()}
        for k in G:  # (1) entries in D(u)
            for row in G[k]:
                for g in row:
                    comm += dist(mul(g, CH[u][0]), mul(CH[u][0], g)) > TOL
                    comm += dist(mul(g, CH[u][1]), mul(CH[u][1], conj(g))) > TOL
        # (3) inner edges: transport of the inner gauge matrices (labels of T1, T2 are (y, i, t))
        for (Ga, inner, Bo, left) in (('12', (P1, P2), B4, False), ('34', (P3, P4), B1, True)):
            lab = [(y, i, t) for y in CH for i in range(len(inner[0][y])) for t in range(len(Bo[y][u]))]
            lab2 = [(y, i, t) for y in CH for i in range(len(inner[1][y])) for t in range(len(Bo[y][u]))]
            for c2, (y2, i2, t2) in enumerate(lab2):
                for c1, (y1, i1, t1) in enumerate(lab):
                    if y1 != y2:
                        bad += dist(G[Ga][c2][c1], scal(0, G[Ga][c2][c1])) > TOL; continue
                    g = mul(inner[1][y1][i2][0], inner[0][y1][i1][1])
                    dd, do = len(g), (d[0] if left else d[3])
                    gt = kron(eye(do), g) if left else kron(g, eye(do))
                    tr = mul(Bo[y1][u][t2][0], mul(gt, Bo[y1][u][t1][1]))
                    bad += dist(G[Ga][c2][c1], tr) > TOL
                    nonreal += dd == 2 and dist(g, scal(g[0][0].real, eye(2))) > 1e-6
                    if naive:  # control: the inner entry used as a number
                        G[Ga][c2][c1] = scal(g[0][0], eye(len(CH[u][0])))
                    n += 1
        if not G['12']:
            continue  # u does not occur in rho1 x rho2 x rho3 x rho4
        lhs = gmul(G['34'], gmul(G['23'], G['12']))  # (2) pentagon
        rhs = gmul(G['54'], G['15'])
        if gdist(lhs, rhs) > 1e-8:
            bad += 1 if not naive else 0
            if naive:
                return 'control fails'
    return (bad, comm, n, nonreal)


assert [len(hom(c, c)) for c in CH.values()] == [1, 1, 2]  # D = R, R, C
CASES = [('A', 'E', 'B', 'B'), ('E', 'B', 'E', 'E'), ('E', 'E', 'E', 'E'), ('B', 'E', 'E', 'A')]
fail = 0
for c in CASES:
    bad, comm, n, nonreal = run(c)
    print(' '.join(c), ': inner entries', n, '(not real in D = C:', nonreal, '), mismatches', bad,
          ', entries outside D', comm)
    fail += bad + comm
ctrl = [run(c, naive=True) for c in CASES]
print('control (inner entries as numbers):', [x if isinstance(x, str) else 'pentagon holds' for x in ctrl])
if ctrl.count('control fails') == 0:
    print('the control did not fail'); fail += 1
print('FAIL' if fail else 'all agree')
sys.exit(1 if fail else 0)
