"""One- and two-electron integrals over contracted Cartesian Gaussians (McMurchie and Davidson, J. Comput. Phys. 26,
218 (1978)), standard library only, slow. Used by check_orbital_molecule.py to have the integrals of a real molecule
without an external program. Also `jacobi`, eigenvalues of a symmetric matrix."""
import itertools
import math


def boys(nmax, t):
    """[F_0(t), ..., F_nmax(t)], F_n(t) = int_0^1 u^(2n) exp(-t u^2) du."""
    if t > 35:
        out = [0.5 * math.sqrt(math.pi / t) * math.erf(math.sqrt(t))]
        e = math.exp(-t)
        for n in range(nmax):
            out.append(((2 * n + 1) * out[n] - e) / (2 * t))
        return out
    term = 1.0 / (2 * nmax + 1)
    s, k = term, 0
    while term > 1e-17 * s:
        k += 1
        term *= 2 * t / (2 * nmax + 2 * k + 1)
        s += term
    e = math.exp(-t)
    out = [0.0] * (nmax + 1)
    out[nmax] = e * s
    for n in range(nmax, 0, -1):
        out[n - 1] = (2 * t * out[n] + e) / (2 * n - 1)
    return out


def hermite_e(i, j, a, b, x):
    """[E_0, ..., E_(i+j)] of x_A^i x_B^j exp(-a x_A^2 - b x_B^2), x = A - B, by recursion."""
    p = a + b
    q = a * b / p
    if i == j == 0:
        return [math.exp(-q * x * x)]
    if i > 0:
        e, pa = hermite_e(i - 1, j, a, b, x), -b / p * x
    else:
        e, pa = hermite_e(i, j - 1, a, b, x), a / p * x
    e = e + [0.0, 0.0]
    return [(e[t - 1] / (2 * p) if t else 0.0) + pa * e[t] + (t + 1) * e[t + 1] for t in range(i + j + 1)]


def point(z):
    """A point: (x, y, z), or a number for a point on the z axis."""
    return tuple(z) if isinstance(z, (tuple, list)) else (0.0, 0.0, float(z))


class Gauss:
    """A contracted real function with one centre: sum of coefficient x^i y^j z^k exp(-a r^2), normalized."""

    def __init__(self, z, poly, prims):
        self.z, self.terms = point(z), [(c * w, m, a) for a, w in prims for m, c in poly.items()]
        n = overlap(self, self)
        self.terms = [(c / math.sqrt(n), m, a) for c, m, a in self.terms]

    def mapped(self, f, z=None):
        """The function with every monomial replaced by the polynomial f(monomial), and the centre by z."""
        g = object.__new__(Gauss)
        g.z = self.z if z is None else point(z)
        g.terms = [(c * c2, m2, a) for c, m, a in self.terms for m2, c2 in f(m).items()]
        return g


def contraction(l, prims):
    """[(exponent, coefficient of a normalized primitive of angular momentum l)] -> coefficients of the bare ones."""
    return [(a, w * a ** (0.75 + l / 2)) for a, w in prims]


def pair(f, g):
    """The product as Hermite Gaussians: [(p, P, {(t, u, v): coefficient})]."""
    out = {}
    for c, m, a in f.terms:
        for c2, m2, b in g.terms:
            p = a + b
            ex, ey, ez = (hermite_e(m[i], m2[i], a, b, f.z[i] - g.z[i]) for i in range(3))
            d = out.setdefault((p, tuple((a * f.z[i] + b * g.z[i]) / p for i in range(3))), {})
            for (t, x), (u, y), (v, z) in itertools.product(enumerate(ex), enumerate(ey), enumerate(ez)):
                w = c * c2 * x * y * z
                if w:
                    d[(t, u, v)] = d.get((t, u, v), 0.0) + w
    return [(p, z, d) for (p, z), d in out.items()]


def overlap(f, g):
    return sum((math.pi / p) ** 1.5 * d.get((0, 0, 0), 0.0) for p, _, d in pair(f, g))


def kinetic(f, g):
    """-1/2 Laplacian acting on g."""
    terms = []
    for c, m, b in g.terms:
        terms.append((c * b * (2 * sum(m) + 3), m, b))
        for ax in range(3):
            up, dn = list(m), list(m)
            up[ax] += 2
            terms.append((-2 * b * b * c, tuple(up), b))
            if m[ax] > 1:
                dn[ax] -= 2
                terms.append((-0.5 * m[ax] * (m[ax] - 1) * c, tuple(dn), b))
    h = object.__new__(Gauss)
    h.z, h.terms = g.z, terms
    return overlap(f, h)


def hermite_r(n, alpha, P, Q):
    """{(t, u, v): R^0_tuv} for t + u + v <= n and the vector P - Q."""
    w = [a - b for a, b in zip(P, Q)]
    F = boys(n, alpha * sum(x * x for x in w))
    R = [{(0, 0, 0): (-2 * alpha) ** m * F[m]} for m in range(n + 1)]
    for tot in range(1, n + 1):
        for t in range(tot + 1):
            for u in range(tot - t + 1):
                v = tot - t - u
                k = (t, u, v)
                ax = next(i for i in range(3) if k[i])
                k1 = tuple(x - (i == ax) for i, x in enumerate(k))
                k2 = tuple(x - 2 * (i == ax) for i, x in enumerate(k))
                for m in range(n - tot + 1):
                    val = w[ax] * R[m + 1][k1]
                    if k2[ax] >= 0:
                        val += k1[ax] * R[m + 1][k2]
                    R[m][k] = val
    return R[0]


def attraction(f, g, nuclei):
    s = 0.0
    for p, z, d in pair(f, g):
        n = max(map(sum, d), default=0)
        for q, zc in nuclei:
            R = hermite_r(n, p, z, point(zc))
            s -= q * 2 * math.pi / p * sum(w * R[k] for k, w in d.items())
    return s


def repulsion(pq, rs):
    """(pq|rs) from two `pair`s."""
    s = 0.0
    for p, z, d in pq:
        n1 = max(map(sum, d), default=0)
        for q, z2, d2 in rs:
            n2 = max(map(sum, d2), default=0)
            R = hermite_r(n1 + n2, p * q / (p + q), z, z2)
            x = sum(w * sum(w2 * (-1) ** sum(k2) * R[(k[0] + k2[0], k[1] + k2[1], k[2] + k2[2])]
                            for k2, w2 in d2.items()) for k, w in d.items())
            s += 2 * math.pi ** 2.5 / (p * q * math.sqrt(p + q)) * x
    return s


def integrals(basis, nuclei):
    """(S, h, g, D, R): overlap, core Hamiltonian, (pq|rs), <p|d/dphi|q>, <p|reflection y -> -y|q>."""
    n = len(basis)
    sym = [(p, q) for p in range(n) for q in range(p + 1)]
    S = [[0.0] * n for _ in range(n)]
    h = [[0.0] * n for _ in range(n)]
    prs = {}
    for p, q in sym:
        prs[(p, q)] = pair(basis[p], basis[q])
        S[p][q] = S[q][p] = overlap(basis[p], basis[q])
        h[p][q] = h[q][p] = kinetic(basis[p], basis[q]) + attraction(basis[p], basis[q], nuclei)

    def dphi(m):
        i, j, k = m
        out = {}
        if j:
            out[(i + 1, j - 1, k)] = float(j)
        if i:
            out[(i - 1, j + 1, k)] = -float(i)
        return out
    db = [b.mapped(dphi) for b in basis]
    rb = [b.mapped(lambda m: {m: (-1.0) ** m[1]}) for b in basis]
    D = [[overlap(a, b) for b in db] for a in basis]
    R = [[overlap(a, b) for b in rb] for a in basis]
    g = [[[[0.0] * n for _ in range(n)] for _ in range(n)] for _ in range(n)]
    for i, (p, q) in enumerate(sym):
        for r, s in sym[:i + 1]:
            v = repulsion(prs[(p, q)], prs[(r, s)])
            for a, b, c, d in {(p, q, r, s), (q, p, r, s), (p, q, s, r), (q, p, s, r)}:
                g[a][b][c][d] = g[c][d][a][b] = v
    return S, h, g, D, R


def jacobi(M, sweeps=100):
    """Eigenvalues and eigenvectors (list of vectors) of a real symmetric matrix."""
    n = len(M)
    A = [row[:] for row in M]
    V = [[float(i == j) for j in range(n)] for i in range(n)]
    for _ in range(sweeps):
        if sum(A[i][j] ** 2 for i in range(n) for j in range(n) if i != j) < 1e-26:
            break
        for p in range(n):
            for q in range(p + 1, n):
                if abs(A[p][q]) < 1e-300:
                    continue
                th = (A[q][q] - A[p][p]) / (2 * A[p][q])
                t = (1.0 if th >= 0 else -1.0) / (abs(th) + math.sqrt(th * th + 1))
                c = 1 / math.sqrt(t * t + 1)
                s = t * c
                for k in range(n):
                    akp, akq = A[k][p], A[k][q]
                    A[k][p], A[k][q] = c * akp - s * akq, s * akp + c * akq
                for k in range(n):
                    apk, aqk = A[p][k], A[q][k]
                    A[p][k], A[q][k] = c * apk - s * aqk, s * apk + c * aqk
                for k in range(n):
                    vkp, vkq = V[k][p], V[k][q]
                    V[k][p], V[k][q] = c * vkp - s * vkq, s * vkp + c * vkq
    return [A[i][i] for i in range(n)], [[V[k][i] for k in range(n)] for i in range(n)]


def inverse(A):
    n = len(A)
    M = [list(r) + [float(i == j) for j in range(n)] for i, r in enumerate(A)]
    for i in range(n):
        p = max(range(i, n), key=lambda k: abs(M[k][i]))
        M[i], M[p] = M[p], M[i]
        M[i] = [v / M[i][i] for v in M[i]]
        for k in range(n):
            if k != i and M[k][i]:
                M[k] = [a - M[k][i] * b for a, b in zip(M[k], M[i])]
    return [r[n:] for r in M]
