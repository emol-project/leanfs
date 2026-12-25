"""Operators with a rank: one-electron operators of rank (kappa, k), the spin-orbit operator, and the matrix elements of
operators of any rank between CSFs (docs/SHELL_ENGINE.md, section 19; hexpr's requests R8 and R22, item 2).
Standard library only.

  * `one_body_constant(G, kap, k2, ga, gd)`: the number c with
        sum_(i l sigma sigma') o(a_i, d_l)_q <sigma| s^(k)_mu |sigma'> a+_(a i sigma) a_(d l sigma')
            = c o^kappa(a, d) (a+_a a~_d)^(kappa k)_(q mu),
    o(a_i, d_l)_q = o^kappa(a, d) B^(kappa gd -> ga)[(q, l), i] the orbital integrals of a spatial tensor operator of
    rank kappa (the Wigner-Eckart form with the operator on the left), s^(0) = 1, s^(1)_mu the spherical components of
    the spin vector (s_(+1) = -(s_x + i s_y)/sqrt 2, s_0 = s_z, s_(-1) = (s_x - i s_y)/sqrt 2). Closed form:
        c = - eps(kappa; ga, gd) sqrt(2 [ga] / [kappa]) * (1 for k = 0, 1/2 for k = 1),
    eps = +-1 by  sum_(q l i) B^(kappa gd -> ga)[(q, l), i] B^(ga gd -> kappa)[(i, l), q] = eps sqrt([ga][kappa]).
  * `axial_basis(t)`: the rotations (R_x, R_y, R_z) as a sum of irreps of the group in the basis of the table:
    [(kappa, e)] with e[q] the 3-vector (x, y, z) of the component q. Convention of the contract: the polar vector
    (x, y, z) is subduced as in the table ("subduction", l = 1, the order z, x, y); the axial vector is the polar one
    times the pseudoscalar irrep P (the one-dimensional irrep (-1)^parity of the element; P = A1 without improper
    elements), its basis e^kappa_q = sum_r B^(gamma P -> kappa)[(r, 0), q] C^gamma_r.
  * `spin_V(e)`: V[q][mu] with sum_u e[q][u] s_u = sum_mu V[q][mu] s_mu (mu = +1, 0, -1).
  * The spin-orbit operator sum_u l_u s_u (l_u the one-electron spatial operators, an axial vector) is
        H_SO = sum_(kappa, e) sum_(a d) lambda^kappa(a, d) c(kappa, 1, ga, gd) sum_(q mu) V^kappa[q][mu] (a+_a a~_d)^(kappa 1)_(q mu),
    lambda^kappa(a, d) = (1/[ga]) sum_(q l i) B^(kappa gd -> ga)[(q, l), i] <a_i| l^kappa_q |d_l>,
    l^kappa_q = sum_u e^kappa_q[u] l_u. For real orbitals lambda is imaginary, and
    lambda^kappa(d, a) = - eta(kappa; gd, ga) sqrt([ga]/[gd]) lambda^kappa(a, d).
  * Two-electron operators (section 19, item 5; R29): `polar2_basis(t)` the symmetric traceless tensors of rank 2 in
    the basis of the table (the harmonics of degree 2 of "subduction" as 3 x 3 matrices, CART2); `spin_W(T)` the
    coefficients of sum_ab T_ab s_a s'_b in [s (x) s']^(2); `two_body_tensor`, `reduce_two_body` the reduced integrals
    x^(kap1 kap2)_kap(ab|cd) of a two-electron spatial operator of rank kap and the residual; `two_body_constant` the
    constant c2 = c(kap1, k1; ga, gb) c(kap2, k2; gc, gd) of ((a+_a a~_b)^(kap1 k1) (a+_c a~_d)^(kap2 k2))^(kap k).
  * `rank_chains(...)`: the chains of section 6 for an operator whose source tree has the root (kappa, k), so that
    <Psi|| T ||Phi> = sum over the chains of the product of the step factors (section 4 holds for any rank).
Usage as a library; as a script it prints the axial vector of every group of the contract.
"""
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(ROOT, "checks"))
import lftab as L  # noqa: E402
import lfshell as S  # noqa: E402

R2 = 1 / math.sqrt(2)
XYZ_FROM_ZXY = (2, 0, 1)            # the Cartesian index (x 0, y 1, z 2) of the harmonic index (z 0, x 1, y 2)


def eps_sign(G, kap, x, y):
    """eps(kappa; x, y): sum B^(kappa y -> x)[(q, l), i] B^(x y -> kappa)[(i, l), q] = eps sqrt([x][kappa])."""
    A, B = G.cgs(kap, y, x)[0], G.cgs(x, y, kap)[0]
    dk, dx, dy = G.dim(kap), G.dim(x), G.dim(y)
    s = sum(A[q * dy + l][i] * B[i * dy + l][q] for q in range(dk) for l in range(dy) for i in range(dx))
    s /= math.sqrt(dx * dk)
    assert abs(abs(s) - 1) < 1e-9, (kap, x, y, s)
    return 1 if s > 0 else -1


def one_body_constant(G, kap, k2, ga, gd):
    return -eps_sign(G, kap, ga, gd) * math.sqrt(2 * G.dim(ga) / G.dim(kap)) * (1.0 if k2 == 0 else 0.5)


def spin_matrix(k2, mu2, s2, sp2):
    """<1/2 s2/2| s^(k)_mu |1/2 sp2/2> (doubled labels), s^(1) the spherical spin vector."""
    if k2 == 0:
        return 1.0 if mu2 == 0 and s2 == sp2 else 0.0
    if mu2 == 0:
        return 0.5 * s2 if s2 == sp2 else 0.0
    if mu2 == 2:
        return -R2 if (s2, sp2) == (1, -1) else 0.0
    return R2 if (s2, sp2) == (-1, 1) else 0.0


def one_body(sp, a, d, kap, k2, o=None):
    """sum o(a_i, d_l)_q <sigma| s^(k)_mu |sigma'> a+ a as a TOp; o(i, l, q) the orbital integrals (default the
    Wigner-Eckart form with o^kappa = 1)."""
    G = sp.G
    B = G.cgs(kap, sp.gam[d], sp.gam[a])[0]
    dd = sp.d[d]
    comps = {}
    for q in range(G.dim(kap)):
        for mu in S.ms(k2):
            acc = {}
            for i in range(sp.d[a]):
                for l in range(dd):
                    b = B[q * dd + l][i] if o is None else o(i, l, q)
                    if abs(b) < 1e-14:
                        continue
                    for s2, sg in ((1, 0), (-1, 1)):
                        for sp2, sgp in ((1, 0), (-1, 1)):
                            v = spin_matrix(k2, mu, s2, sp2)
                            if v:
                                key = (("c", sp.so(a, i, sg)), ("a", sp.so(d, l, sgp)))
                                acc[key] = acc.get(key, 0.0) + b * v
            comps[(q, mu)] = S.Op(acc)
    return S.TOp(kap, k2, comps)


# ---------------------------------------------------------------- the axial vector
def elements(t):
    return [(U, p) for U, p in t["group"]["elements"]]


def pseudoscalar(t):
    """The one-dimensional irrep whose character is (-1)^parity (the unit irrep if there is no improper element)."""
    els = elements(t)
    for r in t["irreps"]:
        if r["dim"] == 1 and all(abs(complex(M[0][0]) - (-1) ** p) < 1e-9 for M, (U, p) in zip(r["matrices"], els)):
            return r["label"]
    raise ValueError("no pseudoscalar irrep")


def axial_rep(t):
    """The matrices of (R_x, R_y, R_z) in the order (x, y, z): the l = 1 harmonics without the parity."""
    out = []
    for (U, p), M in zip(elements(t), L.harmonic_rep(elements(t), 1)):
        A = [[0.0] * 3 for _ in range(3)]
        for i in range(3):
            for j in range(3):
                A[XYZ_FROM_ZXY[i]][XYZ_FROM_ZXY[j]] = (-1) ** p * complex(M[i][j]).real
        out.append(A)
    return out


def axial_basis(t):
    """[(kappa, [e_q])], e_q the 3-vector (x, y, z) of the component q of kappa inside the axial vector; an irrep can
    occur more than once (C1, Ci, Cs, C2, C2h: the copies in the order of the table's subduction)."""
    G = S.Grp(t)
    P = pseudoscalar(t)
    out = []
    for sub in t["subduction"]:
        if sub["from"] != "l=1":
            continue
        gam, C = sub["to"], sub["C"]
        kaps = G.products(gam, P)
        assert len(kaps) == 1
        kap = kaps[0]
        B = G.cgs(gam, P, kap)[0]
        e = []
        for q in range(G.dim(kap)):
            v = [0.0, 0.0, 0.0]
            for r in range(G.dim(gam)):
                b = B[r][q]
                for h in range(3):
                    v[XYZ_FROM_ZXY[h]] += b * C[h][r]
            e.append(v)
        out.append((kap, e))
    return out


def spin_V(e):
    """V[q][mu], mu in (+1, 0, -1): sum_u e[q][u] s_u = sum_mu V[q][mu] s_mu, with
    s_x = (s_(-1) - s_(+1))/sqrt 2, s_y = i (s_(-1) + s_(+1))/sqrt 2, s_z = s_0."""
    out = []
    for v in e:
        x, y, z = v
        out.append({2: -R2 * x + 1j * R2 * y, 0: z + 0j, -2: R2 * x + 1j * R2 * y})
    return out


# ---------------------------------------------------------------- polar tensors of rank 2 (R29)
_R6 = 1 / math.sqrt(6)
# The traceless symmetric 3 x 3 tensors of the real harmonics of degree 2 in the order of the tables (m = 0, 1, -1, 2,
# -2): (2zz - xx - yy)/sqrt 6, (xz + zx)/sqrt 2, (yz + zy)/sqrt 2, (xx - yy)/sqrt 2, (xy + yx)/sqrt 2; orthonormal in
# sum_ab T_ab T'_ab, and R E_h R^T = sum_h' E_h' D^(2)(R)_(h' h) with the harmonics of lftab.harmonic_rep.
CART2 = [
    [[-_R6, 0, 0], [0, -_R6, 0], [0, 0, 2 * _R6]],
    [[0, 0, R2], [0, 0, 0], [R2, 0, 0]],
    [[0, 0, 0], [0, 0, R2], [0, R2, 0]],
    [[R2, 0, 0], [0, -R2, 0], [0, 0, 0]],
    [[0, R2, 0], [R2, 0, 0], [0, 0, 0]],
]


def polar2_basis(t):
    """[(kappa, [T_q])]: the traceless symmetric tensors of rank 2 (polar, even under the inversion) in the basis of the
    table, T^kappa_q = sum_h C[h][q] E_h with the table's "subduction" of l = 2 (copies in its order); T_q a 3 x 3
    matrix over (x, y, z). The five matrices are orthonormal in sum_ab T_ab T'_ab."""
    out = []
    for sub in t["subduction"]:
        if sub["from"] != "l=2":
            continue
        C = sub["C"]
        T = []
        for q in range(len(C[0])):
            T.append([[sum(complex(C[h][q]).real * CART2[h][a][b] for h in range(5)) for b in range(3)]
                      for a in range(3)])
        out.append((sub["to"], T))
    return out


SPH = ({2: -R2, -2: R2}, {2: 1j * R2, -2: 1j * R2}, {0: 1.0})   # s_u = sum_mu SPH[u][mu] s_mu, u = x, y, z


def spin_W(T):
    """W[q][m] (m = 4, 2, 0, -2, -4, doubled): sum_ab T_q[a][b] s_a s'_b = sum_m W[q][m] [s (x) s']^(2)_m for two vector
    operators s, s' that commute (the parts of rank 0 and 1 vanish since T_q is symmetric and traceless);
    [s (x) s']^(2)_m = sum (1 mu 1 nu | 2 m) s_mu s'_nu, spherical components as in spin_V."""
    out = []
    for Tq in T:
        Mmn = {}
        for a in range(3):
            for b in range(3):
                if abs(Tq[a][b]) < 1e-15:
                    continue
                for mu, x in SPH[a].items():
                    for nu, y in SPH[b].items():
                        Mmn[(mu, nu)] = Mmn.get((mu, nu), 0) + Tq[a][b] * x * y
        W = {}
        for m in (4, 2, 0, -2, -4):
            W[m] = sum(S.cg(2, mu, 2, m - mu, 4, m) * Mmn.get((mu, m - mu), 0) for mu in (2, 0, -2) if abs(m - mu) <= 2)
        out.append(W)
    return out


# ---------------------------------------------------------------- two-electron operators with a rank (R29)
def two_body_constant(G, kap1, k1, kap2, k2, ga, gb, gc, gd):
    """c2 with
        sum_(ijkl) T^(kap1 kap2 kap)_(abcd)(i, j, k, l, q) N[ s^(k1)(a_i b_j) s^(k2)(c_k d_l) ]^(k)_mu
            = c2 ((a+_a a~_b)^(kap1 k1) (a+_c a~_d)^(kap2 k2))^(kap k)_(q mu)   (written order a+_a a+_c a~_d a~_b),
    s^(k)(p q) = sum <sigma| s^(k)_mu |sigma'> a+_(p sigma) a_(q sigma'), the spins coupled by (k1 mu1 k2 mu2 | k mu);
    the product of the one-electron constants: c2 = c(kap1, k1; ga, gb) c(kap2, k2; gc, gd)."""
    return one_body_constant(G, kap1, k1, ga, gb) * one_body_constant(G, kap2, k2, gc, gd)


def two_body_tensor(G, ga, gb, gc, gd, kap1, kap2, kap):
    """T(i, j, k, l, q) = sum_(q1 q2) B^(kap1 kap2 -> kap)[(q1, q2), q] B^(kap1 gb -> ga)[(q1, j), i]
    B^(kap2 gd -> gc)[(q2, l), k] as {(i, j, k, l, q): value}; None if a coupling is missing. Its squared norm is
    [ga][gc][kap]/([kap1][kap2])."""
    B0, B1, B2 = G.cgs(kap1, kap2, kap), G.cgs(kap1, gb, ga), G.cgs(kap2, gd, gc)
    if not (B0 and B1 and B2):
        return None
    B0, B1, B2 = B0[0], B1[0], B2[0]
    d1, d2, db, dd = G.dim(kap1), G.dim(kap2), G.dim(gb), G.dim(gd)
    out = {}
    for q in range(G.dim(kap)):
        for q1 in range(d1):
            for q2 in range(d2):
                b0 = B0[q1 * d2 + q2][q]
                if abs(b0) < 1e-15:
                    continue
                for j in range(db):
                    for i in range(G.dim(ga)):
                        b1 = B1[q1 * db + j][i]
                        if abs(b1) < 1e-15:
                            continue
                        for l in range(dd):
                            for k in range(G.dim(gc)):
                                b2 = B2[q2 * dd + l][k]
                                if abs(b2) < 1e-15:
                                    continue
                                key = (i, j, k, l, q)
                                out[key] = out.get(key, 0.0) + b0 * b1 * b2
    return out


def reduce_two_body(G, ga, gb, gc, gd, kap, X):
    """The reduced integrals of a two-electron spatial operator of rank kap: X(i, j, k, l, q) = the component q of the
    operator between the orbitals, (a_i b_j | c_k d_l) in the chemists' order (electron 1 in (a b)). Returns
    ({(kap1, kap2): x}, residual) with
        x^(kap1 kap2)(ab|cd) = ([kap1][kap2] / ([ga][gc][kap])) sum T^(kap1 kap2 kap)(i, j, k, l, q) X(i, j, k, l, q),
    and the residual the largest |X - sum x T| (zero for integrals that transform as the tables say)."""
    red = {}
    rec = {}
    for kap1 in G.products(ga, gb):
        for kap2 in G.products(gc, gd):
            T = two_body_tensor(G, ga, gb, gc, gd, kap1, kap2, kap)
            if T is None:
                continue
            nrm = G.dim(ga) * G.dim(gc) * G.dim(kap) / (G.dim(kap1) * G.dim(kap2))
            x = sum(v * X(*key) for key, v in T.items()) / nrm
            red[(kap1, kap2)] = x
            for key, v in T.items():
                rec[key] = rec.get(key, 0) + x * v
    res = 0.0
    for i in range(G.dim(ga)):
        for j in range(G.dim(gb)):
            for k in range(G.dim(gc)):
                for l in range(G.dim(gd)):
                    for q in range(G.dim(kap)):
                        res = max(res, abs(X(i, j, k, l, q) - rec.get((i, j, k, l, q), 0)))
    return red, res


# ---------------------------------------------------------------- chains of an operator with a rank
def rank_chains(sp, ops, shells, kinds, src_g, src_s):
    """The chains of the product ops (at the shells, in the written order, kinds 'c'/'a') coupled by the source trees
    (whose roots may be any (kappa, k)): [(coefficient, per-shell data for check_shell_ham.chain_reduced)]."""
    import check_shell_ham as H
    order, groups, terms = H.expand(sp, ops, shells, kinds, src_g, src_s)
    return [(c, H.chain_ops(sp, ops, kinds, shells, groups, tg, ts)) for c, tg, ts in terms]


def chain_rank_reduced(sp, group, chains, bra, ket):
    import check_shell_ham as H
    return sum(c * H.chain_reduced(sp, group, per, bra, ket) for c, per in chains)


def main():
    import json
    with open(os.path.join(ROOT, "tables", "shell_contract.json"), encoding="utf-8") as f:
        contract = json.load(f)
    for name in sorted(contract["tables"], key=lambda x: x["file"]):
        if name["kind"] != "group":
            continue
        t = S.load_group(name["file"][:-5])
        ab = axial_basis(t)
        parts = []
        for kap, e in ab:
            comps = ["(" + ", ".join(f"{v:+.4g}" if abs(v) > 1e-12 else "0" for v in q) + ")" for q in e]
            parts.append(f"{kap}: {' '.join(comps)}")
        print(f"{name['file'][:-5]:6s} P = {pseudoscalar(t):4s} R = " + "; ".join(parts))


if __name__ == "__main__":
    main()
