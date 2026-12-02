"""Couplings with multiplicity and the 6-Gamma of the double groups O* and I* (LeanFS stage J, `NineMult`).

For each group, with the channels and the matrices of `checks/check_ostar.py`, `checks/check_istar.py` (the Lean
bases):
  1. unitary bases: S_x with S^dag S = sum_g rho(g)^dag rho(g) / |G|; rho' = S rho S^-1 is unitary, the time
     reversal T v = A conj(v) becomes A' = S A conj(S^-1);
  2. the couplings b^(x y -> z)_r : X_z -> X_x (x) X_y, r < m(x y z) (characters), for x <= y in the order of the
     channels by the projections P^(k1) = (d_z/|G|) sum_g conj(rho'_z(g)_k1) rho'_x(g) (x) rho'_y(g); then the real
     form (fixed by B -> A'_xy conj(B) A'_z^-1, i.e. commuting with T: `D = R`) and Gram-Schmidt, so that
     b_r^dag b_s = delta_rs (orthonormal); for x > y, b^(x y) = swap o b^(y x);
  3. the 6-Gamma F(a b c -> d): F[(e r s), (f r' s')] = tr(L^dag R) / d_d, with L = (b^(ab e)_r (x) 1) b^(ec d)_s and
     R = (1 (x) b^(bc f)_r') b^(af d)_s' (all a, b, c for O*; a, b, c among E1', G', I', E2' for I*).
Writes tables/ostar_mult.json and tables/istar_mult.json (seeded, deterministic). The checks are in
checks/check_nine_mult.py. Standard library only.
"""
import cmath
import contextlib
import io
import json
import math
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, 'checks'))


# ---------------------------------------------------------------- small linear algebra
def mm(A, B):
    Bt = list(zip(*B))
    return [[sum(a * b for a, b in zip(row, col)) for col in Bt] for row in A]


def dag(A):
    return [[complex(A[j][i]).conjugate() for j in range(len(A))] for i in range(len(A[0]))]


def conjm(A):
    return [[complex(x).conjugate() for x in row] for row in A]


def ident(n):
    return [[1 if i == j else 0 for j in range(n)] for i in range(n)]


def inverse(A):
    n = len(A)
    M = [list(map(complex, row)) + [1 if i == j else 0 for j in range(n)] for i, row in enumerate(A)]
    for c in range(n):
        p = max(range(c, n), key=lambda i: abs(M[i][c]))
        M[c], M[p] = M[p], M[c]
        pv = M[c][c]
        M[c] = [x / pv for x in M[c]]
        for i in range(n):
            if i != c and M[i][c] != 0:
                f = M[i][c]
                M[i] = [x - f * y for x, y in zip(M[i], M[c])]
    return [row[n:] for row in M]


def cholesky_upper(H):
    """S upper triangular with S^dag S = H."""
    n = len(H)
    Lw = [[0j] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1):
            s = H[i][j] - sum(Lw[i][k] * Lw[j][k].conjugate() for k in range(j))
            Lw[i][j] = cmath.sqrt(s.real) if i == j else s / Lw[j][j]
    return dag(Lw)


def ltens(M, k, V):
    """(M (x) 1_k) V, column by column (row-major flat indices)."""
    q = len(M[0])
    out = []
    for col in zip(*V):
        X = [col[i * k:(i + 1) * k] for i in range(q)]
        out.append([sum(M[p][i] * X[i][j] for i in range(q)) for p in range(len(M)) for j in range(k)])
    return [list(r) for r in zip(*out)]


def rtens(k, M, V):
    """(1_k (x) M) V."""
    q = len(M[0])
    out = []
    for col in zip(*V):
        out.append([sum(M[p][j] * col[i * q + j] for j in range(q)) for i in range(k) for p in range(len(M))])
    return [list(r) for r in zip(*out)]


def swapP(d1, d2):
    """X1 (x) X2 -> X2 (x) X1."""
    P = [[0] * (d1 * d2) for _ in range(d1 * d2)]
    for i in range(d1):
        for j in range(d2):
            P[j * d1 + i][i * d2 + j] = 1
    return P


def trace(A):
    return sum(A[i][i] for i in range(len(A)))


# ---------------------------------------------------------------- the groups
def load(group):
    with contextlib.redirect_stdout(io.StringIO()):
        if group == 'ostar':
            import check_ostar as O
            G, CH, DIM = O.G, O.CH, O.DIM
            rep = {x: [O.rho(x, M) for M in G] for x in CH}
            A = {x: [list(r) for r in zip(*[O.Tx(x, [1 if i == k else 0 for i in range(DIM[x])])
                                            for k in range(DIM[x])])] for x in CH}
        else:
            import check_istar as I
            G, CH, DIM = I.G, I.CH, I.DIM
            rep = I.REP
            A = {x: I.tau(x) for x in CH}
    return G, CH, DIM, rep, A


class Group:
    def __init__(self, name, seed):
        self.name = name
        self.G, self.CH, self.DIM, rep, A = load(name)
        n = len(self.G)
        key = lambda M: tuple((round(x.real, 6), round(x.imag, 6)) for row in M for x in row)
        idx = {key(M): i for i, M in enumerate(self.G)}
        self.half = [i for i, M in enumerate(self.G) if i < idx[key([[-x for x in row] for row in M])]]
        self.S, self.rho, self.A = {}, {}, {}
        for x in self.CH:
            H = [[sum(mm(dag(R), R)[i][j] for R in rep[x]) / n for j in range(self.DIM[x])]
                 for i in range(self.DIM[x])]
            S = cholesky_upper(H)
            Si = inverse(S)
            self.S[x] = S
            self.rho[x] = [mm(mm(S, R), Si) for R in rep[x]]
            self.A[x] = mm(mm(S, A[x]), conjm(Si))
        self.chi = {x: [trace(R) for R in self.rho[x]] for x in self.CH}
        self.m = {(x, y, z): round(sum(a * b * c.conjugate() for a, b, c in
                                       zip(self.chi[x], self.chi[y], self.chi[z])).real / n)
                  for x in self.CH for y in self.CH for z in self.CH}
        self.rng = random.Random(seed)
        self.cg = {}
        for i, x in enumerate(self.CH):
            for y in self.CH[i:]:
                for z in self.CH:
                    if self.m[(x, y, z)]:
                        self.cg[(x, y, z)] = self.couple(x, y, z)
        for i, x in enumerate(self.CH):
            for y in self.CH[:i]:
                P = swapP(self.DIM[y], self.DIM[x])
                for z in self.CH:
                    if self.m[(x, y, z)]:
                        self.cg[(x, y, z)] = [mm(P, B) for B in self.cg[(y, x, z)]]

    def proj(self, x, y, z, W, ks):
        """[P^(k1) W for k in ks], W a d_x x d_y matrix, results flat."""
        dx, dy, dz = self.DIM[x], self.DIM[y], self.DIM[z]
        acc = {k: [0j] * (dx * dy) for k in ks}
        for g in self.half:
            Rx, Ry, Rz = self.rho[x][g], self.rho[y][g], self.rho[z][g]
            Y = mm(mm(Rx, W), [list(r) for r in zip(*Ry)])
            flat = [v for row in Y for v in row]
            for k in ks:
                c = complex(Rz[k][0]).conjugate()
                acc[k] = [a + c * v for a, v in zip(acc[k], flat)]
        f = 2 * dz / len(self.G)
        return {k: [f * a for a in acc[k]] for k in ks}

    def couple(self, x, y, z):
        dx, dy, dz, m = self.DIM[x], self.DIM[y], self.DIM[z], self.m[(x, y, z)]
        vs = []
        while len(vs) < m:
            W = [[complex(self.rng.gauss(0, 1), self.rng.gauss(0, 1)) for _ in range(dy)] for _ in range(dx)]
            v = self.proj(x, y, z, W, [0])[0]
            for u in vs:
                c = sum(a.conjugate() * b for a, b in zip(u, v))
                v = [b - c * a for a, b in zip(u, v)]
            nv = math.sqrt(sum(abs(a) ** 2 for a in v))
            if nv > 1e-6:
                vs.append([a / nv for a in v])
        Bs = []
        for v in vs:
            P = self.proj(x, y, z, [v[i * dy:(i + 1) * dy] for i in range(dx)], range(dz))
            Bs.append([[P[k][i] for k in range(dz)] for i in range(dx * dy)])
        Axy = [[self.A[x][i][k] * self.A[y][j][l] for k in range(dx) for l in range(dy)]
               for i in range(dx) for j in range(dy)]
        Azi = inverse(self.A[z])
        cand = []
        for B in Bs:
            tB = mm(mm(Axy, conjm(B)), Azi)
            cand.append([[b + t for b, t in zip(r1, r2)] for r1, r2 in zip(B, tB)])
            cand.append([[1j * (b - t) for b, t in zip(r1, r2)] for r1, r2 in zip(B, tB)])
        ip = lambda P, Q: sum((p.conjugate() * q).real for r1, r2 in zip(P, Q) for p, q in zip(r1, r2)) / dz
        out = []
        for C in cand:
            for U in out:
                c = ip(U, C)
                C = [[b - c * a for a, b in zip(r1, r2)] for r1, r2 in zip(U, C)]
            nc = math.sqrt(ip(C, C))
            if nc > 1e-6 and len(out) < m:
                out.append([[a / nc for a in r] for r in C])
        assert len(out) == m, (x, y, z)
        return out


# ---------------------------------------------------------------- 6-Gamma
def adj(cg):
    return {k: [dag(B) for B in Bs] for k, Bs in cg.items()}


def six(Gp, cg, ag, a, b, c, d):
    """F(a b c -> d) from couplings b (`cg`) and their duals a (`ag`): rows (e r s), columns (f r' s')."""
    D = Gp.DIM
    left, right, Ls, Rs = [], [], [], []
    for e in Gp.CH:
        for r, Br in enumerate(cg.get((a, b, e), [])):
            for s, Bs in enumerate(cg.get((e, c, d), [])):
                left.append((e, r, s))
                As, Ar = ag[(e, c, d)][s], ag[(a, b, e)][r]
                Ls.append(dag(ltens(dag(Ar), D[c], dag(As))))   # a_s (a_r (x) 1), as a d_d x (d_a d_b d_c) matrix
    for f in Gp.CH:
        for r, Br in enumerate(cg.get((b, c, f), [])):
            for s, Bs in enumerate(cg.get((a, f, d), [])):
                right.append((f, r, s))
                Rs.append(rtens(D[a], Br, Bs))
    F = [[sum(La[i][k] * R[k][i] for i in range(D[d]) for k in range(len(R))) / D[d] for R in Rs] for La in Ls]
    return left, right, F


def enc(M):
    return [[[round(v.real, 12), round(v.imag, 12)] for v in map(complex, row)] for row in M]


def main():
    sets = {'ostar': None, 'istar': ['e1', "g'", "i'", 'e2']}
    for name, seed in (('ostar', 3), ('istar', 5)):
        Gp = Group(name, seed)
        ag = adj(Gp.cg)
        sub = sets[name] or Gp.CH
        tabs = []
        for a in sub:
            for b in sub:
                for c in sub:
                    for d in Gp.CH:
                        left, right, F = six(Gp, Gp.cg, ag, a, b, c, d)
                        if left:
                            assert max(abs(v.imag) for row in F for v in map(complex, row)) < 1e-9
                            tabs.append({'abcd': [a, b, c, d], 'left': left, 'right': right,
                                         'F': [[round(complex(v).real, 12) for v in row] for row in F]})
        out = {'group': name, 'channels': Gp.CH, 'dim': Gp.DIM, 'S': {x: enc(Gp.S[x]) for x in Gp.CH},
               'cg': {'|'.join(k): [enc(B) for B in Bs] for k, Bs in Gp.cg.items()}, 'six': tabs}
        path = os.path.join(ROOT, 'tables', f'{name}_mult.json')
        with open(path, 'w', encoding='utf-8', newline='\n') as fh:
            json.dump(out, fh, separators=(',', ':'))
        mults = sorted({v for v in Gp.m.values() if v})
        print(f"{name}: |G| = {len(Gp.G)}, {len(Gp.cg)} coupling triples, multiplicities {mults}, "
              f"{len(tabs)} 6-Gamma blocks -> {os.path.relpath(path, ROOT)}")


if __name__ == '__main__':
    main()
