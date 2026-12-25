"""Fractional parentage of holes with multiplicity (relativistic stage, step 3b), against a direct computation.
Standard library only.

Claim (LeanFS `MSysO.cfp_hole`): one shell of the irrep e with N orbitals, conventions D0 (k electrons), D (k + 1),
D' (l = N - k - 1), D0' (l + 1), the coefficients of fractional parentage with the copy p of e (x) J0 -> J
  D.a_(J t) create(v (x) D0.b_(J0 r) u) = sum_p c_p(t, r) a^(e J0 -> J)_p (v (x) u),
the same c'_q for e (x) J -> J0 (copy q), the wedge products in the channels (theta the top wedge)
  theta(D.b_(J r) u ^ D'.b_(J s) w) = P_J(r, s) form_J(u (x) w),  the same P0 for D0, D0',
and kappa(p, q) from  form_J(a_p(v (x) u) (x) w) = sum_q kappa(p, q) form_J0(u (x) a'_q(v (x) w)). Then

  sum_p kappa(p, q) (c_p^T P_J)(r, s) = (-1)^k (P0_J0 c'_q)(r, s)   for every copy q, every r, s.

Everything is computed from the maps: c, c', P, P0, kappa are read off by projection and the residuals are checked
(Wigner-Eckart, `MSysO.coup_sum`; the form is unique, `MSysO.form_unique`; kappa exists, `MSysO.recouple`). The
conventions of the shells are those of the projection rule (complex phases allowed: the identity is linear). Also
checked: J occurs as often among k electrons as among N - k (`MSysO.terms_equal`), every P_J is invertible
(`MSysO.pairMat_invertible`), and the form of every channel is symmetric or antisymmetric (`MSysO.form_symm`).
Control: with the first copy p alone the identity fails in some channels with copies.
The shells: I with H (N = 5; h (x) h contains h twice) and G (N = 4), O* with G3/2 (N = 4).
Usage: python checks/check_mshell_hole.py
"""

import itertools
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import check_mshell_step as MS  # noqa: E402

FAIL = 0
TOL = 1e-9


def perm_sign(seq):
    s, seq = 1, list(seq)
    for i in range(len(seq)):
        for j in range(i + 1, len(seq)):
            if seq[i] > seq[j]:
                s = -s
    return s


def ok(name, good, info=""):
    global FAIL
    if not good:
        FAIL += 1
        print(f"  FAIL {name} {info}")
    return good


def trivial_label(tab):
    for x in tab.labels:
        if tab.dim[x] == 1 and all(abs(M[0][0] - 1) < 1e-12 for M in tab.rho[x]):
            return x
    raise ValueError("no identity irrep")


def solve_coeffs(basis, target):
    """Least squares: target = sum_p c_p basis_p (flat complex vectors); returns (c, residual)."""
    n = len(basis)
    G = [[MS.dotc(basis[i], basis[j]) for j in range(n)] for i in range(n)]
    b = [MS.dotc(basis[i], target) for i in range(n)]
    # Gauss elimination
    A = [G[i][:] + [b[i]] for i in range(n)]
    for c in range(n):
        p = max(range(c, n), key=lambda r: abs(A[r][c]))
        A[c], A[p] = A[p], A[c]
        piv = A[c][c]
        if abs(piv) < 1e-12:
            raise ValueError("dependent basis")
        for j in range(c, n + 1):
            A[c][j] /= piv
        for r in range(n):
            if r != c and abs(A[r][c]) > 0:
                f = A[r][c]
                for j in range(c, n + 1):
                    A[r][j] -= f * A[c][j]
    x = [A[i][n] for i in range(n)]
    res = [t - sum(x[p] * basis[p][i] for p in range(n)) for i, t in enumerate(target)]
    return x, max((abs(r) for r in res), default=0.0)


class HoleShell:
    def __init__(self, tab, e):
        self.tab, self.e = tab, e
        self.o = trivial_label(tab)
        self.sh = MS.Shell(tab, e, tab.dim[e])
        self.N = tab.dim[e]

    def chans(self, k):
        """{J: [V_r]} for k electrons."""
        out = {}
        for z, r, V in self.sh.dec[k]:
            out.setdefault(z, []).append(V)
        return out

    def a(self, x, y, z):
        """The copies of x (x) y -> z as maps (dz x dx*dy): B^dag."""
        return [MS.dag(B) for B in self.tab.B(x, y, z)]

    def form(self, J):
        F = self.a(J, J, self.o)
        assert len(F) == 1, "o occurs once"
        return F[0][0]  # row vector over (i, j)

    def theta_pair(self, k, x, y):
        """theta(x ^ y) for x in wedge^k, y in wedge^(N-k) (coordinate vectors)."""
        B1, B2 = self.sh.basis[k], self.sh.basis[self.N - k]
        tot = 0j
        for i, S in enumerate(B1):
            if abs(x[i]) < 1e-15:
                continue
            for j, T in enumerate(B2):
                if abs(y[j]) < 1e-15 or set(S) & set(T):
                    continue
                tot += x[i] * y[j] * perm_sign(S + T)
        return tot

    def pair_mat(self, k, Dk, Dl, J):
        """P_J(r, s): theta(V_r u ^ V'_s w) = P(r, s) form_J(u (x) w); returns (P, residual)."""
        dJ = self.tab.dim[J]
        F = self.form(J)
        P, worst = [], 0.0
        for Vr in Dk.get(J, []):
            row = []
            for Vs in Dl.get(J, []):
                vals = [self.theta_pair(k, MS.col(Vr, i), MS.col(Vs, j)) for i in range(dJ) for j in range(dJ)]
                c, res = solve_coeffs([F], vals)
                row.append(c[0])
                worst = max(worst, res)
            P.append(row)
        return P, worst

    def cfp(self, k, D0, D, J0, J):
        """c_p(t, r) for create: wedge^k (J0, D0) -> wedge^(k+1) (J, D); returns ([c_p], residual)."""
        Cr = MS.create_block(self.sh, k)
        de = self.tab.dim[self.e]
        I_e = [[1.0 if i == j else 0.0 for j in range(de)] for i in range(de)]
        cop = self.a(self.e, J0, J)
        cs = [[[0j] * len(D0[J0]) for _ in D[J]] for _ in cop]
        worst = 0.0
        flat_cop = [[x for row in A for x in row] for A in cop]
        for t, Vt in enumerate(D[J]):
            for r, Vr in enumerate(D0[J0]):
                M = MS.mm(MS.mm(MS.dag(Vt), Cr), MS.kron(I_e, Vr))
                x, res = solve_coeffs(flat_cop, [v for row in M for v in row])
                worst = max(worst, res)
                for p in range(len(cop)):
                    cs[p][t][r] = x[p]
        return cs, worst

    def kappa(self, J0, J):
        """kappa(p, q): form_J(a_p(v (x) u) (x) w) = sum_q kappa(p, q) form_J0(u (x) a'_q(v (x) w))."""
        de, d0, dJ = self.tab.dim[self.e], self.tab.dim[J0], self.tab.dim[J]
        A, Aq = self.a(self.e, J0, J), self.a(self.e, J, J0)
        FJ, F0 = self.form(J), self.form(J0)

        def lhs(p):
            return [sum(A[p][m][v * d0 + u] * FJ[m * dJ + w] for m in range(dJ))
                    for v in range(de) for u in range(d0) for w in range(dJ)]

        def rhs(q):
            return [sum(F0[u * d0 + m] * Aq[q][m][v * dJ + w] for m in range(d0))
                    for v in range(de) for u in range(d0) for w in range(dJ)]

        basis = [rhs(q) for q in range(len(Aq))]
        K, worst = [], 0.0
        for p in range(len(A)):
            x, res = solve_coeffs(basis, lhs(p))
            K.append(x)
            worst = max(worst, res)
        return K, worst


def matmul(A, B):
    return [[sum(A[i][m] * B[m][j] for m in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def transpose(A):
    return [list(r) for r in zip(*A)]


def run(tab, e):
    hs = HoleShell(tab, e)
    N = hs.N
    D = {k: hs.chans(k) for k in range(N + 1)}
    n_id, n_copies, n_ctrl, worst = 0, 0, 0, 0.0
    # terms_equal, pairMat_invertible, form_symm
    for k in range(N + 1):
        for J, Vs in D[k].items():
            ok("terms_equal", len(D[N - k].get(J, [])) == len(Vs), f"{tab.name} {e} k={k} {J}")
            P, res = hs.pair_mat(k, D[k], D[N - k], J)
            ok("pair residual", res < TOL, f"{res}")
            if len(P) == 1:
                ok("pairMat invertible", abs(P[0][0]) > 1e-9)
            else:
                M = [row[:] for row in P]
                ok("pairMat invertible", abs(MS.det(M)) > 1e-9, f"{tab.name} {e} k={k} {J}")
            if k == 0:
                pass
    for J in set().union(*[set(D[k]) for k in range(N + 1)]):
        dJ = tab.dim[J]
        F = hs.form(J)
        sym = [F[j * dJ + i] for i in range(dJ) for j in range(dJ)]
        _, rp = solve_coeffs([F], sym)
        ok("form_symm", rp < TOL and (max(abs(a - b) for a, b in zip(sym, F)) < TOL
                                     or max(abs(a + b) for a, b in zip(sym, F)) < TOL), f"{J}")
    # cfp_hole
    for k in range(0, N - 1 + 1):
        l = N - k - 1
        if k + 1 > N or l < 0:
            continue
        for J0 in D[k]:
            for J in D[k + 1]:
                cop, copq = hs.a(e, J0, J), hs.a(e, J, J0)
                if not cop:
                    continue
                if J not in D[l] or J0 not in D[l + 1]:
                    ok("terms", False, f"{J} {J0}")
                    continue
                c, r1 = hs.cfp(k, D[k], D[k + 1], J0, J)
                cq, r2 = hs.cfp(l, D[l], D[l + 1], J, J0)
                K, r3 = hs.kappa(J0, J)
                P, r4 = hs.pair_mat(k + 1, D[k + 1], D[l], J)
                P0, r5 = hs.pair_mat(k, D[k], D[l + 1], J0)
                ok("residuals", max(r1, r2, r3, r4, r5) < TOL, f"{r1} {r2} {r3} {r4} {r5}")
                for q in range(len(copq)):
                    R = matmul(P0, cq[q])
                    CP = [matmul(transpose(c[p]), P) for p in range(len(cop))]
                    L = [[sum(K[p][q] * CP[p][r][s] for p in range(len(cop))) for s in range(len(P[0]))]
                         for r in range(len(CP[0]))]
                    L1 = [[K[0][q] * CP[0][r][s] for s in range(len(P[0]))] for r in range(len(CP[0]))]
                    sg = (-1) ** k
                    diff = max(abs(L[r][s] - sg * R[r][s]) for r in range(len(R)) for s in range(len(R[0])))
                    worst = max(worst, diff)
                    n_id += 1
                    ok("cfp_hole", diff < TOL, f"{tab.name} {e} k={k} J0={J0} J={J} q={q} diff={diff:.2e}")
                    if len(cop) > 1:
                        n_copies += 1
                        d1 = max(abs(L1[r][s] - sg * R[r][s]) for r in range(len(R)) for s in range(len(R[0])))
                        if d1 > 1e-6:
                            n_ctrl += 1
    print(f"  {tab.name} {e} (N = {N}): {n_id} identities (J0, J, q), {n_copies} with copies, "
          f"{n_ctrl} where the first copy alone is wrong; largest difference {worst:.1e}")
    return n_ctrl


def main():
    print("== fractional parentage of holes with multiplicity (MSysO.cfp_hole) against a direct computation")
    Ig = MS.Table("I")
    nfirst = run(Ig, "H")
    nfirst += run(Ig, "G")
    Od = MS.Table("O_double")
    nfirst += run(Od, "G3/2")
    ok("control: the first copy alone fails somewhere", nfirst > 0)
    print(f"  control: {nfirst} identities where the first copy alone is wrong (must be > 0)")
    print(f"FAILURES {FAIL}")
    return 1 if FAIL else 0


if __name__ == "__main__":
    sys.exit(main())
