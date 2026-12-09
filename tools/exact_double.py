"""Exact reconstruction of a double-group table whose couplings leave Q(sqrt2, sqrt3, sqrt5, i).

    python tools/exact_double.py tables/lf/I_double.json

tools/gen_double.py normalizes each coupling: a projected seed w is divided by |w|, and |w|^2 is an element of
K = Q(sqrt2, sqrt3, sqrt5, i) whose square root need not lie in K (for I* it does not: 1/sqrt7 appears). So the
table's numbers are not all in K, and tools/gen_lean_tabq.py cannot read them. Here the construction of
gen_double.py is repeated in exact arithmetic over K, keeping every normalization apart: each coupling is
c = c0 / sqrt(nu) with c0 exact in K, c0^H c0 = nu 1, nu in K positive. The irreps are read from the table (or,
for a spinor irrep that the reader cannot recognize, computed from |j m> as gen_double.py does), the seeds,
Gram-Schmidt, the real form and the signs are those of gen_double.py; every coupling c0 / sqrt(nu) is compared with
the table (to 1e-9), and every 6-Gamma block F of the table with F0[i][j] / sqrt(lambda_i mu_j), where
F0[i][j] = (L0_i^H R0_j)_00 for the unnormalized trees and lambda_i, mu_j the products of the nu of their couplings.

`exact(path)` returns the data for tools/gen_lean_col.py. Standard library only.
"""
import math
import os
import sys
import time
from fractions import Fraction as Fr

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen_lean_tabq as G  # noqa: E402
import lftab as L  # noqa: E402

Q, ZERO, ONE = G.Q, G.ZERO, G.ONE


def need(c, msg):
    G.need(c, msg)


# ---------------------------------------------------------------- K arithmetic
def gal(x, f):
    """The automorphism of K that flips the signs of the generators in the mask f (bits: sqrt2 sqrt3 sqrt5 i)."""
    return Q({k: (-c if bin(k & f).count("1") % 2 else c) for k, c in x.v.items()})


def norm_cofactor(x):
    """c with x c rational: the product of the other conjugates of x; and x c."""
    orbit = []
    for f in range(16):
        y = gal(x, f)
        if y not in orbit:
            orbit.append(y)
    c = ONE
    for y in orbit[1:]:
        c = c * y
    r = x * c
    need(set(r.v) <= {0}, "norm not rational")
    return c, r.v.get(0, Fr(0))


def inv(x):
    need(not x.iszero(), "inverse of 0")
    c, N = norm_cofactor(x)
    return c.scale(1 / N)


def re(x):
    return Q({k: c for k, c in x.v.items() if not k & 8})


def sqrt_rat(r):
    """sqrt of a positive rational whose primes are 2, 3, 5, as an element of K."""
    r = Fr(r)
    num, den = r.numerator * r.denominator, r.denominator
    out, mask = Fr(1, den), 0
    for b, p in enumerate(G.PR):
        e = 0
        while num % p == 0:
            num //= p
            e += 1
        out *= p ** (e // 2)
        if e % 2:
            mask |= 1 << b
    need(num == 1, f"sqrt of {r}")
    return Q({mask: out})


def dot(u, v):
    return sum((a.conj() * b for a, b in zip(u, v)), ZERO)


def cl(v):
    return v.cplx()


# ---------------------------------------------------------------- the irreps
def wigner(j2, U):
    """D^j(U) as lftab.wigner, exactly."""
    a, b, c, d = U[0][0], U[1][0], U[0][1], U[1][1]
    n = j2

    def pw(x, e):
        r = ONE
        for _ in range(e):
            r = r * x
        return r
    D = [[ZERO] * (n + 1) for _ in range(n + 1)]
    for k in range(n + 1):
        p, q = n - k, k
        coef = {}
        for s in range(p + 1):
            for t in range(q + 1):
                e = s + t
                term = (pw(a, s) * pw(b, p - s) * pw(c, t) * pw(d, q - t)).scale(math.comb(p, s) * math.comb(q, t))
                coef[e] = coef.get(e, ZERO) + term
        for e, v in coef.items():
            k2 = n - e
            D[k2][k] = v * sqrt_rat(Fr(math.factorial(n - k2) * math.factorial(k2), math.factorial(p) * math.factorial(q)))
    return D


def rec_mat(M):
    try:
        return G.rmat(M)
    except ValueError:
        return None


# ---------------------------------------------------------------- the construction of gen_double.py
class Eng:
    def __init__(self, t):
        self.t = t
        self.irr = t["irreps"]
        self.labels = [r["label"] for r in self.irr]
        self.dim = [r["dim"] for r in self.irr]
        self.n = t["group"]["order"]
        self.mul = t["_mul"]
        els = t["group"]["elements"]
        self.U = [G.rmat(L.mat(U) if isinstance(U[0][0], list) else U) for U, p in els]
        for Ue, (U, p) in zip(self.U, els):
            need(G.close(Ue, L.mat(U)), "group element")
        self.rep = []
        for r in self.irr:
            mats = [rec_mat(M) for M in r["matrices"]]
            if any(m is None for m in mats):
                need(r["spinor"], f"{r['label']}: not recognized")
                j2 = int("".join(ch for ch in r["label"].split("/")[0] if ch.isdigit()))
                mats = [wigner(j2, U) for U in self.U]
            for M, Mf in zip(mats, r["matrices"]):
                need(G.close(M, Mf), f"{r['label']}: exact matrix")
            self.rep.append(mats)
        self.T = [None if r.get("T") is None else G.rmat(r["T"]) for r in self.irr]
        # exact checks: unitary homomorphisms (on generators and all pairs is too slow: all pairs with one row)
        for x, mats in enumerate(self.rep):
            for g in range(self.n):
                need(G.mm(mats[g], G.adj(mats[g])) == G.eye(self.dim[x]), f"{self.labels[x]} unitary")
        E, GS, _, _, _ = G.words(self.mul)
        for x, mats in enumerate(self.rep):
            for g in range(self.n):
                for h in GS:
                    need(G.mm(mats[g], mats[h]) == mats[self.mul[g][h]], f"{self.labels[x]} homomorphism")
        self.E, self.GS = E, GS
        self.cyc = {}

    def cyc_els(self, z):
        """elements g_l with the vectors rho_z(g_l) e0 independent, and the exact inverse of their matrix."""
        if z in self.cyc:
            return self.cyc[z]
        d = self.dim[z]
        els, cols = [], []
        for g in range(self.n):
            v = [self.rep[z][g][q][0] for q in range(d)]
            if rank_c([[cl(x) for x in c] for c in cols] + [[cl(x) for x in v]]) > len(cols):
                els.append(g)
                cols.append(v)
                if len(cols) == d:
                    break
        Pm = [[cols[l][q] for l in range(d)] for q in range(d)]
        Pi = inverse(Pm)
        self.cyc[z] = (els, Pi)
        return self.cyc[z]

    def proj00(self, x, y, z, w):
        """P^z_00 w for a vector w of x (x) y."""
        dx, dy, dz = self.dim[x], self.dim[y], self.dim[z]
        acc = [ZERO] * (dx * dy)
        W = [[w[i * dy + j] for j in range(dy)] for i in range(dx)]
        for g in range(self.n):
            c = self.rep[z][g][0][0].conj()
            if c.iszero():
                continue
            v = apply_kr(self.rep[x][g], self.rep[y][g], W)
            acc = [a + c * b for a, b in zip(acc, v)]
        return [a.scale(Fr(dz, self.n)) for a in acc]

    def from_col(self, x, y, z, w):
        """the intertwiner z -> x (x) y with first column w: B rho_z(g_l) e0 = rho_x(g_l) (x) rho_y(g_l) w."""
        dy, dz = self.dim[y], self.dim[z]
        els, Pi = self.cyc_els(z)
        W = [[w[i * dy + j] for j in range(dy)] for i in range(self.dim[x])]
        cols = [apply_kr(self.rep[x][g], self.rep[y][g], W) for g in els]
        N = len(w)
        return [[sum((cols[l][p] * Pi[l][k] for l in range(dz)), ZERO) for k in range(dz)] for p in range(N)]


def apply_kr(A, B, W):
    """(A (x) B) w with w as the matrix W (rows of A, columns of B): A W B^T, flattened."""
    dx, dy = len(A), len(B)
    AW = [[sum((A[p][i] * W[i][j] for i in range(dx) if not W[i][j].iszero() and not A[p][i].iszero()), ZERO)
           for j in range(dy)] for p in range(dx)]
    return [sum((AW[p][j] * B[q][j] for j in range(dy) if not AW[p][j].iszero() and not B[q][j].iszero()), ZERO)
            for p in range(dx) for q in range(dy)]


def rank_c(vecs):
    rows = [list(v) for v in vecs]
    r = 0
    m = len(rows[0]) if rows else 0
    for c in range(m):
        piv = max(range(r, len(rows)), key=lambda i: abs(rows[i][c]), default=None)
        if piv is None or abs(rows[piv][c]) < 1e-9:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        for i in range(len(rows)):
            if i != r:
                f = rows[i][c] / rows[r][c]
                rows[i] = [a - f * b for a, b in zip(rows[i], rows[r])]
        r += 1
    return r


def inverse(A):
    """exact inverse over K by Gauss-Jordan."""
    n = len(A)
    M = [list(row) + [ONE if i == j else ZERO for j in range(n)] for i, row in enumerate(A)]
    for c in range(n):
        piv = max((i for i in range(c, n) if not M[i][c].iszero()), key=lambda i: abs(cl(M[i][c])), default=None)
        need(piv is not None, "singular")
        M[c], M[piv] = M[piv], M[c]
        iv = inv(M[c][c])
        M[c] = [v * iv for v in M[c]]
        for i in range(n):
            if i != c and not M[i][c].iszero():
                f = M[i][c]
                M[i] = [a - f * b for a, b in zip(M[i], M[c])]
    return [row[n:] for row in M]


def first_phase(B):
    for col in range(len(B[0])):
        for row in B:
            v = cl(row[col])
            if abs(v) > 1e-8:
                if abs(v.real) > 1e-8:
                    return 1 if v.real > 0 else -1
                return 1 if v.imag > 0 else -1
    return 1


def ipm(P, Qm, dz):
    """Re tr(P^H Q) / dz, exactly."""
    s = ZERO
    for r1, r2 in zip(P, Qm):
        for p, q in zip(r1, r2):
            if not p.iszero() and not q.iszero():
                s = s + p.conj() * q
    return re(s).scale(Fr(1, dz))


def copies(E, x, y, z, cands, m):
    """gen_groups.copies, exactly: [(B0, nu)] with B = B0 / sqrt(nu), and the names of the seeds."""
    firsts, out, how = [], [], []
    for name, c in cands:
        if len(out) == m:
            break
        w = E.proj00(x, y, z, c)
        for u0, nu in firsts:
            co = dot(u0, w) * inv(nu)
            w = [b - co * a for a, b in zip(u0, w)]
        nw = re(dot(w, w))
        if abs(cl(nw)) ** 0.5 > 1e-7:
            firsts.append((w, nw))
            out.append((E.from_col(x, y, z, w), nw))
            how.append(name)
    need(len(out) == m, "copies")
    return out, how


def real_form(E, Bs, x, y, z):
    """gen_double.real_form, exactly: [(U0, mu)]."""
    Ax, Ay, Az = E.T[x], E.T[y], E.T[z]
    Axy = G.kr(Ax, Ay)
    Azi = G.adj(Az)
    dz = E.dim[z]
    cands = []
    for B0, nu in Bs:
        TB = G.mm(G.mm(Axy, [[v.conj() for v in row] for row in B0]), Azi)
        cands.append(([[b + t for b, t in zip(r1, r2)] for r1, r2 in zip(B0, TB)], nu))
        cands.append(([[Q({8: Fr(1)}) * (b - t) for b, t in zip(r1, r2)] for r1, r2 in zip(B0, TB)], nu))
    out = []
    for C0, nuC in cands:
        for U0, mu in out:
            co = ipm(U0, C0, dz) * inv(mu)
            C0 = [[b - co * a for a, b in zip(r1, r2)] for r1, r2 in zip(U0, C0)]
        mu = ipm(C0, C0, dz)
        nn = (max(cl(mu).real, 0) / cl(nuC).real) ** 0.5
        if nn > 1e-6 and len(out) < len(Bs):
            out.append((C0, mu))
    need(len(out) == len(Bs), "real form")
    res = []
    for U0, mu in out:
        ph = first_phase(U0)
        res.append(([[v.scale(ph) for v in row] for row in U0], mu))
    return res


def float_of(B0, nu):
    s = cl(nu).real ** 0.5
    return [[cl(v) / s for v in row] for row in B0]


def close(A, Bf, tol=1e-9):
    Bm = L.mat(Bf) if Bf and isinstance(Bf[0][0], list) else Bf
    return all(abs(a - complex(b)) < tol for ra, rb in zip(A, Bm) for a, b in zip(ra, rb))


def exact(path, verbose=False):
    t0 = time.time()
    t = L.load(path)
    E = Eng(t)
    ix = {s: i for i, s in enumerate(E.labels)}
    if verbose:
        print(f"irreps exact ({time.time() - t0:.0f} s)")
    cg = {}
    for c in t["couplings"]:
        x, y, z, m = ix[c["x"]], ix[c["y"]], ix[c["z"]], c["mult"]
        dx, dy = E.dim[x], E.dim[y]
        N = dx * dy
        unit = lambda i, j: [ONE if k == i * dy + j else ZERO for k in range(N)]
        r2 = sqrt_rat(Fr(1, 2))
        if x == y:
            cands = [((i, j, +1), [r2 * (a + b) if i != j else a for a, b in zip(unit(i, j), unit(j, i))])
                     for i in range(dx) for j in range(i, dx)]
            cands += [((i, j, -1), [r2 * (a - b) for a, b in zip(unit(i, j), unit(j, i))])
                      for i in range(dx) for j in range(i + 1, dx)]
        else:
            cands = [((i, j), unit(i, j)) for i in range(dx) for j in range(dy)]
        Bs, how = copies(E, x, y, z, cands, m)
        rf = all(E.T[v] is not None for v in (x, y, z))
        if x == y:
            need(sorted(h[2] for h in how)[::-1] == c["sym"] or not rf, "symmetry labels")
        if not rf:
            need(not c["real_form"], "real form not possible")
        elif x == y:
            syms = [h[2] for h in how]
            out = []
            for sg in (1, -1):
                part = [B for B, s in zip(Bs, syms) if s == sg]
                if part:
                    out += real_form(E, part, x, y, z)
            Bs = out
        else:
            Bs = real_form(E, Bs, x, y, z)
        for (B0, nu), Bf in zip(Bs, c["cg"]):
            need(close(float_of(B0, nu), Bf), f"coupling {c['x']} {c['y']} {c['z']}: exact value")
            # B0^H B0 = nu 1
            need(G.mm(G.adj(B0), B0) == [[nu if i == j else ZERO for j in range(E.dim[z])] for i in range(E.dim[z])],
                 "c0^H c0 = nu 1")
        cg[(x, y, z)] = Bs
    if verbose:
        print(f"couplings exact: {sum(len(v) for v in cg.values())} ({time.time() - t0:.0f} s)")
    six = []
    for s in t["six"]:
        a, b, c, d = (ix[v] for v in s["abcd"])
        left = [(ix[e], r, q) for e, r, q in s["left"]]
        right = [(ix[f], r, q) for f, r, q in s["right"]]
        Lc = [lt_col(E, cg[(a, b, e)][r][0], c, cg[(e, c, d)][q][0]) for e, r, q in left]
        Rc = [rt_col(E, a, cg[(b, c, f)][r][0], cg[(a, f, d)][q][0]) for f, r, q in right]
        lam = [cg[(a, b, e)][r][1] * cg[(e, c, d)][q][1] for e, r, q in left]
        mu = [cg[(b, c, f)][r][1] * cg[(a, f, d)][q][1] for f, r, q in right]
        F0 = [[dot(Li, Rj) for Rj in Rc] for Li in Lc]
        Ff = L.mat(s["F"]) if isinstance(s["F"][0][0], list) else s["F"]
        for i in range(len(left)):
            for j in range(len(right)):
                v = cl(F0[i][j]) / (cl(lam[i]).real * cl(mu[j]).real) ** 0.5
                need(abs(v - complex(Ff[i][j])) < 1e-9, f"six {s['abcd']}: exact value")
        six.append(dict(abcd=(a, b, c, d), left=left, right=right, F0=F0, lam=lam, mu=mu))
    if verbose:
        print(f"blocks exact: {len(six)} ({time.time() - t0:.0f} s)")
    return dict(t=t, E=E, labels=E.labels, dim=E.dim, n=E.n, mul=E.mul, rep=E.rep, cg=cg, six=six)


def lt_col(E, B1, c, B2):
    """first column of (B1 (x) 1_c) B2: entry (p, k) = sum_e B1[p, e] B2[e * c + k, 0]."""
    dc = E.dim[c]
    ne = len(B1[0])
    return [sum((B1[p][e] * B2[e * dc + k][0] for e in range(ne) if not B1[p][e].iszero()), ZERO)
            for p in range(len(B1)) for k in range(dc)]


def rt_col(E, a, B1, B2):
    """first column of (1_a (x) B1) B2: entry (i, p) = sum_f B1[p, f] B2[i * f + f', 0]."""
    da = E.dim[a]
    nf = len(B1[0])
    return [sum((B1[p][f] * B2[i * nf + f][0] for f in range(nf) if not B1[p][f].iszero()), ZERO)
            for i in range(da) for p in range(len(B1))]


if __name__ == "__main__":
    D = exact(sys.argv[1], verbose=True)
    print("ok")
