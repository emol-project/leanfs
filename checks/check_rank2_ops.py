"""Two-electron operators with a rank: the two-electron spin-orbit and spin-spin operators in the shell form
(docs/SHELL_ENGINE.md, section 19, item 5; tools/lfrank.py; hexpr's request R29). Standard library only.

 1. The rank-2 polar tensors: lfrank.CART2 against the harmonics of degree 2 of lftab (random rotations); for every
    group of the contract the basis of lfrank.polar2_basis has five symmetric traceless orthonormal matrices and
    R T_q R^T = sum_q' T_q' D^kappa(g)_(q' q) for every element (R the rotation of (x, y, z)).
 2. The spin coefficients: sum_ab T_ab s_a s'_b = sum_m W_m [s (x) s']^(2)_m (lfrank.spin_W) on two spins 1/2, for the
    basis of every group.
 3. The constant c2 = c(kap1, k1; ga, gb) c(kap2, k2; gc, gd) (lfrank.two_body_constant): the coupled sum of
    the spin densities = c2 ((a+_a a~_b)^(kap1 k1) (a+_c a~_d)^(kap2 k2))^(kap k), as polynomials, for all spin ranks
    (k1, k2, k) and all kap1, kap2, kap, on random quartets of irreps of every group (and on coinciding shells).
 4. H_SO2 and H_SS with random integrals that transform under the group as the axial vector, and as a symmetric
    traceless tensor, with the permutation symmetries of hexpr's integrals (g antisymmetric in (pq), symmetric in (rs);
    d symmetric in (pq), in (rs) and under (pq) <-> (rs)); C3v (a1 e e a2), D_inf_h (sigma_g+ pi_g pi_u sigma_g-),
    O (t1 for p, e t2 for d), C_inf_v (sigma pi for p, sigma pi delta for d):
      (a) hexpr's definitions as operators: sum_(i != j) g(i, j).(s_i + 2 s_j) = sum G_u N[s_u(pq) E(rs)] with
          G = g + 2 g^T, = sum_m (-1)^m G_(-m) O^(10)1_m; (1/8) sum_(i != j) s_ia s_jb d_ab = (1/16) sum_m (-1)^m
          d^(2)_(-m) O^(11)2_m (hexpr's O, docs DESIGN_2e_rankk 1.1);
      (b) the integrals have the form sum x T (residual zero), and the reduced integrals obey item 4 of R29: g imaginary,
          d real; x(ba|cd) = s1 eta(kap1; gb, ga) sqrt([ga]/[gb]) x(ab|cd), x(ab|dc) = s2 eta(kap2; gd, gc)
          sqrt([gc]/[gd]) x(ab|cd) (s1 = -1, s2 = +1 for g; +1, +1 for d); d^(kap2 kap1)(cd|ab) = zeta d^(kap1 kap2)(ab|cd);
          G^(kap1 kap2)(ab|cd) = g^(kap1 kap2)(ab|cd) + 2 zeta(kap1, kap2, kap) g^(kap2 kap1)(cd|ab);
      (c) the shell form (section 19, item 5) = the definition, as operators on all determinants of 2 and 3 electrons;
      (d) between components of CSFs, sum_kap R_kap sum_(q mu) V B <k mu S' M'|S M> with R_kap from the reduced
          elements of the shell tensors = the operator applied to the CSFs.
Controls: eps left out of c2; zeta left out of G = g + 2 zeta g^T; the sign of the xy tensor flipped in CART2.
Usage: python checks/check_rank2_ops.py
"""
import cmath
import itertools
import json
import math
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "tools"))
sys.path.insert(0, HERE)
import lftab as L  # noqa: E402
import lfshell as S  # noqa: E402
import lfrank as RK  # noqa: E402
import check_shell_rules as SR  # noqa: E402
import check_rank_ops as CR  # noqa: E402

FAIL = 0
COUNT = {}
QUIET = False
R2 = 1 / math.sqrt(2)


def check(tag, ok, msg=""):
    global FAIL
    COUNT[tag] = COUNT.get(tag, 0) + 1
    if not ok:
        FAIL += 1
        if FAIL < 20 and not QUIET:
            print("  FAIL", tag, msg)


def contract_groups():
    return CR.contract_groups()


def rotation(U):
    """The 3 x 3 rotation of (x, y, z) of an element of SU(2)."""
    D1 = L.harmonic_rep([(U, 0)], 1)[0]
    R = [[0.0] * 3 for _ in range(3)]
    for i in range(3):
        for j in range(3):
            R[RK.XYZ_FROM_ZXY[i]][RK.XYZ_FROM_ZXY[j]] = complex(D1[i][j]).real
    return R


def rot2(R, T):
    return [[sum(R[i][k] * T[k][l] * R[j][l] for k in range(3) for l in range(3)) for j in range(3)] for i in range(3)]


# ---------------------------------------------------------------- 1
def part1(basis=RK.polar2_basis, cart=None):
    cart = cart or RK.CART2
    rng = random.Random(5)
    for _ in range(4):
        a = complex(rng.gauss(0, 1), rng.gauss(0, 1))
        b = complex(rng.gauss(0, 1), rng.gauss(0, 1))
        n = math.sqrt(abs(a) ** 2 + abs(b) ** 2)
        a, b = a / n, b / n
        U = [[a, -b.conjugate()], [b, a.conjugate()]]
        R = rotation(U)
        D2 = L.harmonic_rep([(U, 0)], 2)[0]
        for h in range(5):
            lhs = rot2(R, cart[h])
            dev = max(abs(lhs[i][j] - sum(cart[hp][i][j] * complex(D2[hp][h]).real for hp in range(5)))
                      for i in range(3) for j in range(3))
            check("1 CART2 = the harmonics of degree 2", dev < 1e-12, f"{h} {dev}")
    n = 0
    for grp in contract_groups():
        t = S.load_group(grp)
        A = RK.axial_rep(t)
        pb = basis(t)
        mats = [T for _, Ts in pb for T in Ts]
        check("1 five matrices", len(mats) == 5, grp)
        check("1 orthonormal", all(abs(sum(mats[i][a][b] * mats[j][a][b] for a in range(3) for b in range(3))
                                       - (i == j)) < 1e-9 for i in range(len(mats)) for j in range(len(mats))), grp)
        check("1 symmetric and traceless", all(abs(T[a][b] - T[b][a]) < 1e-12 for T in mats for a in range(3)
                                               for b in range(3)) and all(abs(T[0][0] + T[1][1] + T[2][2]) < 1e-12
                                                                          for T in mats), grp)
        for kap, Ts in pb:
            D = t["_irrep"][kap]["matrices"]
            ok = True
            for g in range(len(A)):
                for q in range(len(Ts)):
                    lhs = rot2(A[g], Ts[q])
                    rhs = [[sum(complex(D[g][qq][q]).real * Ts[qq][a][b] for qq in range(len(Ts))) for b in range(3)]
                           for a in range(3)]
                    ok &= max(abs(lhs[a][b] - rhs[a][b]) for a in range(3) for b in range(3)) < 1e-9
            check("1 R T R^T = T D(g)", ok, f"{grp} {kap}")
            n += 1
    return n


# ---------------------------------------------------------------- 2
PAULI = [[[0, 0.5], [0.5, 0]], [[0, -0.5j], [0.5j, 0]], [[0.5, 0], [0, -0.5]]]


def kron(A, B):
    return [[A[i // 2][j // 2] * B[i % 2][j % 2] for j in range(4)] for i in range(4)]


def sph_spin(mu):
    x, y, z = PAULI
    if mu == 2:
        return [[-(x[i][j] + 1j * y[i][j]) * R2 for j in range(2)] for i in range(2)]
    if mu == -2:
        return [[(x[i][j] - 1j * y[i][j]) * R2 for j in range(2)] for i in range(2)]
    return z


def part2():
    n = 0
    for grp in contract_groups():
        t = S.load_group(grp)
        for kap, Ts in RK.polar2_basis(t):
            Ws = RK.spin_W(Ts)
            for T, W in zip(Ts, Ws):
                lhs = [[sum(T[a][b] * kron(PAULI[a], PAULI[b])[i][j] for a in range(3) for b in range(3))
                        for j in range(4)] for i in range(4)]
                rhs = [[0j] * 4 for _ in range(4)]
                for m, w in W.items():
                    for mu in (2, 0, -2):
                        nu = m - mu
                        if abs(nu) > 2:
                            continue
                        c = S.cg(2, mu, 2, nu, 4, m)
                        K = kron(sph_spin(mu), sph_spin(nu))
                        for i in range(4):
                            for j in range(4):
                                rhs[i][j] += w * c * K[i][j]
                dev = max(abs(lhs[i][j] - rhs[i][j]) for i in range(4) for j in range(4))
                check("2 sum T_ab s_a s'_b = sum W_m [s s']^(2)_m", dev < 1e-12, f"{grp} {kap} {dev}")
                n += 1
    return n


# ---------------------------------------------------------------- 3
def spin_density_pair(sp, a, b, c, d, T, k1, k2, k):
    """sum T(i, j, k, l, q) sum (k1 m1 k2 m2|k m) s^(k1)_m1(a_i b_j) s^(k2)_m2(c_k d_l), normal ordered
    (a+_a a+_c a_d a_b): {(q, m): Op}."""
    G = sp.G
    out = {}
    for (i, j, kk, l, q), v in T.items():
        for m in S.ms(k):
            for m1 in S.ms(k1):
                m2 = m - m1
                if abs(m2) > k2:
                    continue
                cgv = S.cg(k1, m1, k2, m2, k, m)
                if abs(cgv) < 1e-15:
                    continue
                acc = out.setdefault((q, m), {})
                for (s1, g1), (s1p, g1p), (s2, g2), (s2p, g2p) in itertools.product(((1, 0), (-1, 1)), repeat=4):
                    w = RK.spin_matrix(k1, m1, s1, s1p) * RK.spin_matrix(k2, m2, s2, s2p)
                    if not w:
                        continue
                    key = (("c", sp.so(a, i, g1)), ("c", sp.so(c, kk, g2)), ("a", sp.so(d, l, g2p)),
                           ("a", sp.so(b, j, g1p)))
                    acc[key] = acc.get(key, 0.0) + v * cgv * w
    return {key: S.Op(v) for key, v in out.items()}


def shell_tensor(sp, a, b, c, d, kap1, kap2, kap, k1, k2, k):
    ops = [S.create_op(sp, a), S.create_op(sp, c), S.ann_op(sp, d), S.ann_op(sp, b)]
    return S.tree_operator(sp, ((0, 3, kap1), (1, 2, kap2), kap), ((0, 3, k1), (1, 2, k2), k), ops)


SPINS = [(k1, k2, k) for k1 in (0, 2) for k2 in (0, 2) for k in S.SPIN.products(k1, k2)]


def c2_case(sp, a, b, c, d, constant):
    G = sp.G
    ga, gb, gc, gd = (sp.gam[x] for x in (a, b, c, d))
    n = 0
    for kap1 in G.products(ga, gb):
        for kap2 in G.products(gc, gd):
            for kap in G.products(kap1, kap2):
                T = RK.two_body_tensor(G, ga, gb, gc, gd, kap1, kap2, kap)
                for k1, k2, k in SPINS:
                    lhs = spin_density_pair(sp, a, b, c, d, T, k1, k2, k)
                    rhs = shell_tensor(sp, a, b, c, d, kap1, kap2, kap, k1, k2, k)
                    cc = constant(G, kap1, k1, kap2, k2, ga, gb, gc, gd)
                    ok = all(CR.same_poly(lhs.get(key, S.Op()), rhs.comps[key], cc) for key in rhs.comps)
                    check("3 c2 = c(kap1, k1; ga, gb) c(kap2, k2; gc, gd)", ok,
                          f"{ga} {gb} {gc} {gd} {kap1} {kap2} {kap} {(k1, k2, k)}")
                    n += 1
    return n


def part3(constant=RK.two_body_constant, groups=None, per_group=6, seed=3):
    rng = random.Random(seed)
    n = 0
    for grp in groups or contract_groups():
        t = S.load_group(grp)
        irr = [r["label"] for r in t["irreps"] if r["dim"] <= 3][:8]
        for _ in range(per_group):
            gams = [rng.choice(irr) for _ in range(4)]
            sp = S.Space(t, gams)
            n += c2_case(sp, 3, 2, 1, 0, constant)
        x = rng.choice(irr)
        sp = S.Space(t, [x])
        n += c2_case(sp, 0, 0, 0, 0, constant)          # one shell in all four places
        sp = S.Space(t, [rng.choice(irr), x])
        n += c2_case(sp, 1, 0, 0, 1, constant)          # coinciding shells across the pairs
    return n


# ---------------------------------------------------------------- 4: integrals
def orbs_of(sp):
    return CR.orbital_list(sp)


def rho_list(sp, t):
    """For every element the orbital matrix as {P: [(p, value)]} (rho[p][P], block diagonal)."""
    orbs = orbs_of(sp)
    mats = {x: t["_irrep"][x]["matrices"] for x in set(sp.gam)}
    pos = {o: k for k, o in enumerate(orbs)}
    out = []
    for g in range(len(t["group"]["elements"])):
        cols = {}
        for P, (s, i) in enumerate(orbs):
            cols[P] = [(pos[(s, j)], complex(mats[sp.gam[s]][g][j][i]).real) for j in range(sp.d[s])
                       if abs(complex(mats[sp.gam[s]][g][j][i])) > 1e-15]
        out.append(cols)
    return out


def transform4(X, cols, n):
    """Y[P,Q,R,S] = sum rho[p][P] rho[q][Q] rho[r][R] rho[s][S] X[p,q,r,s] (X a dict over 4-tuples)."""
    for ax in range(4):
        Y = {}
        for key in itertools.product(range(n), repeat=4):
            P = key[ax]
            acc = 0.0
            for p, r in cols[P]:
                kk = key[:ax] + (p,) + key[ax + 1:]
                acc += r * X.get(kk, 0.0)
            if abs(acc) > 1e-15:
                Y[key] = acc
        X = Y
    return X


def random_4(n, rng, sym):
    """A random real 4-index array with the permutation symmetry sym: 'g' (antisymmetric in (pq), symmetric in
    (rs)) or 'd' (symmetric in (pq), in (rs), and under (pq) <-> (rs))."""
    X = {}
    for p, q, r, s in itertools.product(range(n), repeat=4):
        X[(p, q, r, s)] = rng.uniform(-1, 1)
    Y = {}
    for (p, q, r, s), v in X.items():
        if sym == "g":
            Y[(p, q, r, s)] = (X[(p, q, r, s)] - X[(q, p, r, s)] + X[(p, q, s, r)] - X[(q, p, s, r)]) / 4
        else:
            Y[(p, q, r, s)] = (X[(p, q, r, s)] + X[(q, p, r, s)] + X[(p, q, s, r)] + X[(q, p, s, r)]
                               + X[(r, s, p, q)] + X[(s, r, p, q)] + X[(r, s, q, p)] + X[(s, r, q, p)]) / 8
    return Y


def covariant_axial(sp, t, rng):
    """g_u (u = x, y, z): i times the average over the group of random real arrays, so that the integrals move with the
    orbitals as the rotations: rho-transform of g_v summed with A(g)_(vu)."""
    n = len(orbs_of(sp))
    Xr = [random_4(n, rng, "g") for _ in range(3)]
    A = RK.axial_rep(t)
    rhos = rho_list(sp, t)
    out = [{} for _ in range(3)]
    for g, cols in enumerate(rhos):
        Ys = [transform4(Xr[v], cols, n) for v in range(3)]
        for u in range(3):
            for v in range(3):
                a = A[g][v][u]
                if abs(a) < 1e-14:
                    continue
                for key, y in Ys[v].items():
                    out[u][key] = out[u].get(key, 0.0) + a * y / len(rhos)
    return [{k: 1j * v for k, v in o.items()} for o in out]


def covariant_tensor(sp, t, rng):
    """d_ab: real, symmetric in ab, traceless, with the symmetry 'd', moving as a tensor of rank 2."""
    n = len(orbs_of(sp))
    Xr = {}
    for a in range(3):
        for b in range(a, 3):
            Xr[(a, b)] = random_4(n, rng, "d")
            Xr[(b, a)] = Xr[(a, b)]
    keys = list(Xr[(0, 0)].keys())
    tr = {k: (Xr[(0, 0)][k] + Xr[(1, 1)][k] + Xr[(2, 2)][k]) / 3 for k in keys}
    Xr = {ab: {k: v - (tr[k] if ab[0] == ab[1] else 0.0) for k, v in X.items()} for ab, X in Xr.items()}
    A = RK.axial_rep(t)
    rhos = rho_list(sp, t)
    out = {(a, b): {} for a in range(3) for b in range(3)}
    for g, cols in enumerate(rhos):
        Ys = {ab: transform4(Xr[ab], cols, n) for ab in Xr}
        for a, b in out:
            for ap in range(3):
                for bp in range(3):
                    w = A[g][ap][a] * A[g][bp][b]
                    if abs(w) < 1e-14:
                        continue
                    for key, y in Ys[(ap, bp)].items():
                        out[(a, b)][key] = out[(a, b)].get(key, 0.0) + w * y / len(rhos)
    return out


# ---------------------------------------------------------------- 4: operators
def canon(op):
    """The normal-ordered polynomial with sorted creators and annihilators (sign of the sorting), as a dict."""
    out = {}
    for s, v in op.terms.items():
        cs = [p for k, p in s if k == "c"]
        an = [p for k, p in s if k == "a"]
        assert [k for k, _ in s] == ["c"] * len(cs) + ["a"] * len(an)
        if len(set(cs)) < len(cs) or len(set(an)) < len(an):
            continue
        sign = S.perm_sign(cs) * S.perm_sign(an)
        key = (tuple(sorted(cs)), tuple(sorted(an)))
        out[key] = out.get(key, 0) + sign * v
    return {k: v for k, v in out.items() if abs(v) > 1e-12}


def same_canon(A, B):
    keys = set(A) | set(B)
    return max([abs(A.get(k, 0) - B.get(k, 0)) for k in keys] or [0.0])


SC = [[[complex(v) for v in r] for r in m] for m in PAULI]            # <sigma|s_u|sigma'>, sigma 0 = up


def two_body_op(sp, coef):
    """sum coef(p, q, r, s, s1, s1p, s2, s2p) a+_(p s1) a+_(r s2) a_(s s2p) a_(q s1p) over orbitals and spins."""
    orbs = orbs_of(sp)
    terms = {}
    for (P, Q, R, T_) in itertools.product(range(len(orbs)), repeat=4):
        for s1, s1p, s2, s2p in itertools.product((0, 1), repeat=4):
            v = coef(P, Q, R, T_, s1, s1p, s2, s2p)
            if abs(v) < 1e-14:
                continue
            p, q, r, s = orbs[P], orbs[Q], orbs[R], orbs[T_]
            key = (("c", sp.so(p[0], p[1], s1)), ("c", sp.so(r[0], r[1], s2)), ("a", sp.so(s[0], s[1], s2p)),
                   ("a", sp.so(q[0], q[1], s1p)))
            terms[key] = terms.get(key, 0) + v
    return S.Op(terms)


def hso2_definition(sp, g):
    """sum_(i != j) g(i, j).(s_i + 2 s_j) in second quantization: <pr|g_u|qs> = g_u(pq|rs)."""
    def coef(P, Q, R, T_, s1, s1p, s2, s2p):
        v = 0
        for u in range(3):
            x = g[u].get((P, Q, R, T_), 0)
            if x:
                v += x * (SC[u][s1][s1p] * (s2 == s2p) + 2 * (s1 == s1p) * SC[u][s2][s2p])
        return v
    return two_body_op(sp, coef)


def gtot(g, zeta_on=True):
    """G_u(pq|rs) = g_u(pq|rs) + 2 g_u(rs|pq)."""
    out = []
    for gu in g:
        Gu = dict(gu)
        for (p, q, r, s), v in gu.items():
            Gu[(r, s, p, q)] = Gu.get((r, s, p, q), 0) + 2 * v
        out.append(Gu)
    return out


def hso2_G(sp, G):
    """sum G_u(pq|rs) N[s_u(pq) E(rs)]."""
    def coef(P, Q, R, T_, s1, s1p, s2, s2p):
        return sum(G[u].get((P, Q, R, T_), 0) * SC[u][s1][s1p] * (s2 == s2p) for u in range(3))
    return two_body_op(sp, coef)


def hexpr_O(k1, k2, K, M, s1, s1p, s2, s2p):
    """hexpr's O^(k1 k2)K_M(ijkl) = sum (k1 m1 k2 m2|K M)(1/2 mu 1/2 nu|k1 m1)(1/2 rho 1/2 lam|k2 m2)
    a+_(i mu) a+_(k rho) a~_(l lam) a~_(j nu), as the coefficient of a+_(i s1) a+_(k s2) a_(l s2p) a_(j s1p)
    (doubled labels; a~_(j nu) = (-1)^(1/2 - nu) a_(j, -nu); spin index 0 = up = +1/2)."""
    mu, rho = 1 - 2 * s1, 1 - 2 * s2
    nu, lam = -(1 - 2 * s1p), -(1 - 2 * s2p)              # a~_nu contains a_(-nu)
    ph = (-1) ** ((1 - nu) // 2) * (-1) ** ((1 - lam) // 2)
    m1, m2 = mu + nu, rho + lam
    if m1 + m2 != M:
        return 0.0
    return (S.cg(k1, m1, k2, m2, K, M) * S.cg(1, mu, 1, nu, k1, m1) * S.cg(1, rho, 1, lam, k2, m2) * ph)


def hso2_hexpr(sp, G):
    """sum_m (-1)^m G_(-m)(pq|rs) O^(10)1_m(pqrs), G_(+-1) = -+(G_x +- i G_y)/sqrt 2, G_0 = G_z."""
    def sph(P, Q, R, T_, m):
        x, y, z = (G[u].get((P, Q, R, T_), 0) for u in range(3))
        return {2: -(x + 1j * y) * R2, 0: z, -2: (x - 1j * y) * R2}[m]

    def coef(P, Q, R, T_, s1, s1p, s2, s2p):
        return sum((-1) ** (m // 2) * sph(P, Q, R, T_, -m) * hexpr_O(2, 0, 2, m, s1, s1p, s2, s2p)
                   for m in (2, 0, -2))
    return two_body_op(sp, coef)


def hss_definition(sp, d):
    """(1/8) sum_(i != j) sum_ab s_ia s_jb d_ab(r_ij) (the factor g_e^2 alpha^2 left out)."""
    def coef(P, Q, R, T_, s1, s1p, s2, s2p):
        return sum(d[(a, b)].get((P, Q, R, T_), 0) * SC[a][s1][s1p] * SC[b][s2][s2p]
                   for a in range(3) for b in range(3)) / 8
    return two_body_op(sp, coef)


EV = {2: (-R2, -1j * R2, 0), 0: (0, 0, 1), -2: (R2, -1j * R2, 0)}     # e_(+1), e_0, e_(-1)


def hss_hexpr(sp, d):
    """(1/16) sum_m (-1)^m d^(2)_(-m)(pq|rs) O^(11)2_m(pqrs), d^(2)_m = sum (1 mu 1 nu|2 m) e_mu . d . e_nu."""
    def d2(P, Q, R, T_, m):
        v = 0
        for mu in (2, 0, -2):
            nu = m - mu
            if abs(nu) > 2:
                continue
            c = S.cg(2, mu, 2, nu, 4, m)
            v += c * sum(EV[mu][a] * d[(a, b)].get((P, Q, R, T_), 0) * EV[nu][b] for a in range(3) for b in range(3))
        return v

    def coef(P, Q, R, T_, s1, s1p, s2, s2p):
        return sum((-1) ** (m // 2) * d2(P, Q, R, T_, -m) * hexpr_O(2, 2, 4, m, s1, s1p, s2, s2p)
                   for m in (4, 2, 0, -2, -4)) / 16
    return two_body_op(sp, coef)


def comp_fn(sp, X, a, b, c, d):
    """X as a function of the components (i, j, k, l) of the shells a, b, c, d."""
    orbs = orbs_of(sp)
    pos = {o: k for k, o in enumerate(orbs)}
    return lambda i, j, k, l: X.get((pos[(a, i)], pos[(b, j)], pos[(c, k)], pos[(d, l)]), 0)


def reduced_all(sp, comps, basis, tag):
    """{(ik, a, b, c, d, kap1, kap2): x} for every copy ik of the basis [(kap, e_q)] (e_q the weights of the
    components of comps, a list over the Cartesian components); with the residual checked."""
    G = sp.G
    out = {}
    worst = 0.0
    for ik, (kap, e) in enumerate(basis):
        comb = [dict() for _ in e]
        for q, eq in enumerate(e):
            for u, w in eq:
                if abs(w) < 1e-15:
                    continue
                for key, v in comps[u].items():
                    comb[q][key] = comb[q].get(key, 0) + w * v
        for a, b, c, d in itertools.product(range(sp.N), repeat=4):
            fns = [comp_fn(sp, comb[q], a, b, c, d) for q in range(len(e))]
            red, res = RK.reduce_two_body(G, sp.gam[a], sp.gam[b], sp.gam[c], sp.gam[d], kap,
                                          lambda i, j, k, l, q: fns[q](i, j, k, l))
            worst = max(worst, res)
            for (k1, k2), x in red.items():
                out[(ik, a, b, c, d, k1, k2)] = x
    check(f"{tag} the integrals have the form sum x T (residual)", worst < 1e-9, f"{worst}")
    return out, worst


def axial_e(t):
    return [(kap, [[(u, v[u]) for u in range(3)] for v in e]) for kap, e in RK.axial_basis(t)]


def polar2_e(t):
    """The rank-2 basis with the 9 Cartesian components (a, b) numbered 3a + b."""
    return [(kap, [[(3 * a + b, T[a][b]) for a in range(3) for b in range(3)] for T in Ts])
            for kap, Ts in RK.polar2_basis(t)]


def shell_parts(sp, red, basis_spin, k1, k2, k, constant=RK.two_body_constant, pref=1.0):
    """{copy ik: the tensor operator sum over (a, b, c, d, kap1, kap2) of pref x c2 ((a+_a a~_b)^(kap1 k1)
    (a+_c a~_d)^(kap2 k2))^(kap k)} (the reduced integrals x of the copy ik of kap)."""
    G = sp.G
    parts = {}
    for (ik, a, b, c, d, kap1, kap2), x in red.items():
        if abs(x) < 1e-13:
            continue
        kap = basis_spin[ik][0]
        T = shell_tensor(sp, a, b, c, d, kap1, kap2, kap, k1, k2, k)
        cc = constant(G, kap1, k1, kap2, k2, sp.gam[a], sp.gam[b], sp.gam[c], sp.gam[d])
        P = parts.setdefault(ik, {key: S.Op() for key in T.comps})
        for key, op in T.comps.items():
            P[key] = P[key] + op * (pref * x * cc)
    return {ik: S.TOp(basis_spin[ik][0], k, comps) for ik, comps in parts.items()}


def shell_form(parts, basis_spin):
    """sum_ik sum_(q mu) V_(q mu) (or W) parts[ik]_(q mu): one Op."""
    acc = S.Op()
    for ik, T in parts.items():
        V = basis_spin[ik][1]
        for q in range(len(V)):
            for mu, vv in V[q].items():
                if abs(vv) > 1e-15:
                    acc = acc + T.comps[(q, mu)] * vv
    return acc


def reduced_by_tensor(sp, parts, bra, ket):
    """R_ik = <bra|| parts[ik] ||ket>."""
    out = {}
    for ik, T in parts.items():
        Rs, dev = S.reduced(sp, bra, T, ket)
        if not Rs:
            continue
        check("4d the shell operators have the Wigner-Eckart form between CSFs", dev < 1e-9)
        out[ik] = Rs[0]
    return out


def csf_elements(sp, R, basis_spin, k, mb, mk):
    G = sp.G
    out = {}
    for (g, M) in mb.comps:
        for (gp, Mp) in mk.comps:
            v = 0
            for ik, r in R.items():
                kap, V = basis_spin[ik]
                Bs = G.cgs(kap, mk.Gam, mb.Gam)
                if not Bs:
                    continue
                B = Bs[0]
                for q in range(len(V)):
                    b = B[q * G.dim(mk.Gam) + gp][g]
                    if abs(b) < 1e-14:
                        continue
                    for mu, vv in V[q].items():
                        if mu + Mp != M:
                            continue
                        v += r * vv * b * S.cg(k, mu, mk.S2, Mp, mb.S2, M)
            out[((g, M), (gp, Mp))] = v
    return out


def det_compare(A, B, sp, nels):
    worst = 0.0
    for n in nels:
        for v in S.all_dets(sp, n):
            x, y = A.apply(v), B.apply(v)
            for key in set(x) | set(y):
                worst = max(worst, abs(x.get(key, 0) - y.get(key, 0)))
    return worst


def symmetry_relations(sp, red, s1, s2, tag, real):
    G = sp.G
    worst = 0.0
    for (ik, a, b, c, d, k1, k2), x in red.items():
        y = red.get((ik, b, a, c, d, k1, k2))
        e1 = SR.bend_sign(G, k1, sp.gam[b], sp.gam[a])
        worst = max(worst, abs(y - s1 * e1 * math.sqrt(sp.d[a] / sp.d[b]) * x))
        y = red.get((ik, a, b, d, c, k1, k2))
        e2 = SR.bend_sign(G, k2, sp.gam[d], sp.gam[c])
        worst = max(worst, abs(y - s2 * e2 * math.sqrt(sp.d[c] / sp.d[d]) * x))
        part = complex(x).imag if real else complex(x).real
        check(f"4{tag} reduced integrals {'real' if real else 'imaginary'}", abs(part) < 1e-12)
    check(f"4{tag} x(ba|cd), x(ab|dc) from x(ab|cd) (eta)", worst < 1e-9, f"{worst}")
    return worst


def pair_swap(sp, basis, red_x, red_y, factor):
    """max |red_x(ab|cd; k1 k2) - factor(k1, k2, kap) red_y(cd|ab; k2 k1)|."""
    worst = 0.0
    for (ik, a, b, c, d, k1, k2), x in red_x.items():
        kap = basis[ik][0]
        y = red_y.get((ik, c, d, a, b, k2, k1), 0)
        worst = max(worst, abs(x - factor(k1, k2, kap) * y))
    return worst


def part4_case(group, gammas, rng, nels=(2, 3), label="", npairs=40):
    t = S.load_group(group)
    sp = S.Space(t, gammas)
    G = sp.G
    print(f"  {group} {' '.join(gammas)}{label}:", flush=True)
    # spin-orbit
    g = covariant_axial(sp, t, rng)
    Gt = gtot(g)
    Hdef = hso2_definition(sp, g)
    dG = same_canon(canon(Hdef), canon(hso2_G(sp, Gt)))
    dH = same_canon(canon(Hdef), canon(hso2_hexpr(sp, Gt)))
    check("4a sum_(i != j) g(i, j).(s_i + 2 s_j) = sum G_u N[s_u E], G = g + 2 g^T", dG < 1e-12, f"{dG}")
    check("4a = sum_m (-1)^m G_(-m) O^(10)1_m (hexpr)", dH < 1e-12, f"{dH}")
    ab = axial_e(t)
    red_g, res_g = reduced_all(sp, g, ab, "4b")
    red_G, res_G = reduced_all(sp, Gt, ab, "4b")
    symmetry_relations(sp, red_g, -1, 1, "b g", real=False)
    zeta = lambda k1, k2, kap: S.swap_sign(G, k1, k2, kap)
    w1 = max(abs(x - red_g.get(key, 0) - 2 * zeta(key[5], key[6], ab[key[0]][0])
                 * red_g.get((key[0], key[3], key[4], key[1], key[2], key[6], key[5]), 0))
             for key, x in red_G.items())
    check("4b G(ab|cd) = g(ab|cd) + 2 zeta g(cd|ab)", w1 < 1e-9, f"{w1}")
    Vs = [(kap, RK.spin_V(e)) for kap, e in RK.axial_basis(t)]
    Pso = shell_parts(sp, red_G, Vs, 2, 0, 2)
    Hsh = shell_form(Pso, Vs)
    d1 = same_canon(canon(Hdef), canon(Hsh))
    d1d = det_compare(Hdef, Hsh, sp, nels)
    check("4c H_SO2: shell form = definition (operators)", d1 < 1e-9, f"{d1}")
    check("4c H_SO2: shell form = definition (determinants)", d1d < 1e-9, f"{d1d}")
    # spin-spin
    dd = covariant_tensor(sp, t, rng)
    Sdef = hss_definition(sp, dd)
    dS = same_canon(canon(Sdef), canon(hss_hexpr(sp, dd)))
    check("4a (1/8) sum_(i != j) s_ia s_jb d_ab = (1/16) sum_m (-1)^m d^(2)_(-m) O^(11)2_m (hexpr)", dS < 1e-12,
          f"{dS}")
    pb = polar2_e(t)
    dcomp = [dd[(a, b)] for a in range(3) for b in range(3)]
    red_d, res_d = reduced_all(sp, dcomp, pb, "4b")
    symmetry_relations(sp, red_d, 1, 1, "b d", real=True)
    w2 = pair_swap(sp, pb, red_d, red_d, zeta)
    check("4b d(cd|ab; k2 k1) = zeta d(ab|cd; k1 k2)", w2 < 1e-9, f"{w2}")
    Ws = [(kap, RK.spin_W(Ts)) for kap, Ts in RK.polar2_basis(t)]
    Pss = shell_parts(sp, red_d, Ws, 2, 2, 4, pref=1 / 8)
    SSform = shell_form(Pss, Ws)
    d2 = same_canon(canon(Sdef), canon(SSform))
    d2d = det_compare(Sdef, SSform, sp, nels)
    check("4c H_SS: shell form = definition (operators)", d2 < 1e-9, f"{d2}")
    check("4c H_SS: shell form = definition (determinants)", d2d < 1e-9, f"{d2d}")
    print(f"    residuals of the integrals g {res_g:.1e}, G {res_G:.1e}, d {res_d:.1e}; "
          f"{len(red_G)} + {len(red_d)} reduced integrals; shell form against the definition: H_SO2 {d1:.1e} "
          f"(determinants {d1d:.1e}), H_SS {d2:.1e} ({d2d:.1e}); hexpr's forms {dH:.1e}, {dS:.1e}", flush=True)
    # between CSFs
    worst, ncomp, nz = 0.0, 0, 0
    for nel in nels:
        cs = CR.built_csfs(sp, nel)
        pairs = list(itertools.product(cs, repeat=2))
        for (bra, mb), (ket, mk) in rng.sample(pairs, min(npairs, len(pairs))):
            for parts, basis_spin, H, k in ((Pso, Vs, Hdef, 2), (Pss, Ws, Sdef, 4)):
                R = reduced_by_tensor(sp, parts, mb, mk)
                f = csf_elements(sp, R, basis_spin, k, mb, mk)
                for (gM, gpMp), v in f.items():
                    dv = S.dot(mb.comps[gM], H.apply(mk.comps[gpMp]))
                    worst = max(worst, abs(dv - v))
                    check("4d <Psi g M| H |Phi g' M'> from the reduced elements", abs(dv - v) < 1e-9,
                          f"{group} {gM} {gpMp} {v} {dv}")
                    ncomp += 1
                    nz += abs(dv) > 1e-9
    print(f"    between CSFs of {'/'.join(map(str, nels))} electrons: {ncomp} elements ({nz} not zero), "
          f"largest difference {worst:.1e}", flush=True)
    return Hdef, Hsh


def atom_gammas(group, l):
    t = S.load_group(group)
    return [s["to"] for s in t["subduction"] if s["from"] == f"l={l}"]


def part4(rng):
    print("== 4. H_SO2 and H_SS")
    part4_case("C3v", ["A1", "E", "E", "A2"], rng)
    part4_case("Dinfh", ["Sigmag+", "Pig", "Piu", "Sigmag-"], rng)
    for group in ("O", "Cinfv"):
        for l in (1, 2):
            part4_case(group, atom_gammas(group, l), rng, label=f" (the harmonics of l = {l})")


# ---------------------------------------------------------------- 5: the skeleton for covariant integrals
WG = [((0, 1, 2, 3), 1), ((1, 0, 2, 3), -1), ((0, 1, 3, 2), 1), ((1, 0, 3, 2), -1)]     # g: (pq) odd, (rs) even


def signed_orbits(perms, nb, W):
    """[(Q0, weight, [(Q, w, sign)])] for the orbits of G x W on ordered quartets of blocks; W a list of (permutation
    of the labels, sign) closed under composition."""
    seen, out = set(), []
    for Q0 in itertools.product(range(nb), repeat=4):
        if Q0 in seen:
            continue
        wq = {}
        for w, sg in W:
            Q = tuple(Q0[i] for i in w)
            wq.setdefault(Q, (w, sg))
        orb = {tuple(p[x] for x in Q) for p in perms for Q in wq}
        seen |= orb
        if len(orb) % len(wq):
            raise ArithmeticError("the orbit is not a union of whole W-orbits")
        out.append((Q0, len(orb) // len(wq), [(Q, w, sg) for Q, (w, sg) in wq.items()]))
    return out


def signed_skeleton(I, blocks, reps):
    """The skeleton: (p, q, r, s) -> weight * sign * the integral of the representative with the labels permuted;
    I a full 4-index dict, read only on the quartets of blocks of the representatives."""
    out = {}
    for Q0, wt, wq in reps:
        locs = list(itertools.product(*[range(len(blocks[x])) for x in Q0]))
        for Q, w, sg in wq:
            for loc in locs:
                src = tuple(blocks[Q0[i]][loc[i]] for i in range(4))
                loc2 = tuple(loc[i] for i in w)
                out[tuple(blocks[Q[i]][loc2[i]] for i in range(4))] = wt * sg * I.get(src, 0.0)
    return out


def h3_sp():
    """Three H atoms in the xz plane and its images under C3v (z the axis), an s and a p function (x, y, z) on each;
    blocks: H s, H p per atom."""
    import gaussint as GI
    import check_orbital_molecule as MO
    c = GI.contraction
    r, h = 1.8, 0.7
    basis, blocks = [], []
    for k in range(3):
        th = 2 * math.pi * k / 3
        z = (r * math.cos(th), r * math.sin(th), h)
        n0 = len(basis)
        basis += [GI.Gauss(z, MO.S0, c(0, [(0.9, 1.0)]))] + [GI.Gauss(z, m, c(1, [(0.75, 1.0)])) for m in MO.P]
        blocks += [[n0], [n0 + 1, n0 + 2, n0 + 3]]
    return basis, blocks


def ao_covariant(rhos, A, n, rng, kind):
    """Random AO integrals (dict over (p, q, r, s)) moving with the functions as the axial vector ('g', three
    components, times i) or as a symmetric traceless tensor ('d', components (a, b))."""
    if kind == "g":
        X = {(v,): random_4(n, rng, "g") for v in range(3)}
    else:
        X = {}
        for a in range(3):
            for b in range(a, 3):
                X[(a, b)] = random_4(n, rng, "d")
                X[(b, a)] = X[(a, b)]
        tr = {k: sum(X[(a, a)][k] for a in range(3)) / 3 for k in X[(0, 0)]}
        X = {ab: {k: v - (tr[k] if ab[0] == ab[1] else 0.0) for k, v in Y.items()} for ab, Y in X.items()}
    out = {key: {} for key in X}
    for g, R in enumerate(rhos):
        cols = {P: [(p, R[p][P]) for p in range(n) if abs(R[p][P]) > 1e-14] for P in range(n)}
        Ys = {key: transform4(Y, cols, n) for key, Y in X.items()}
        for key in out:
            for kp in X:
                w = 1.0
                for x, y in zip(kp, key):
                    w *= A[g][x][y]
                if abs(w) < 1e-14:
                    continue
                for k4, y in Ys[kp].items():
                    out[key][k4] = out[key].get(k4, 0.0) + w * y / len(rhos)
    if kind == "g":
        return [{k: 1j * v for k, v in out[(u,)].items()} for u in range(3)]
    return [out[(a, b)] for a in range(3) for b in range(3)]


def intertwiners(rhos, t, n, gam, rng):
    """F (n x [gam]) with rho(s) F = F D^gam(s): the group average of a random matrix."""
    D = t["_irrep"][gam]["matrices"]
    dg = len(D[0])
    M = [[rng.uniform(-1, 1) for _ in range(dg)] for _ in range(n)]
    F = [[0.0] * dg for _ in range(n)]
    for g, R in enumerate(rhos):
        RM = [[sum(R[p][r] * M[r][i] for r in range(n)) for i in range(dg)] for p in range(n)]
        for p in range(n):
            for i in range(dg):
                F[p][i] += sum(RM[p][j] * complex(D[g][i][j]).real for j in range(dg)) / len(rhos)
    return F


def to_shells(X, Fs, n):
    """The 4-index array over the orbitals of the shells (columns of the F's in order)."""
    cols = [[F[p][i] for p in range(n)] for F in Fs for i in range(len(F[0]))]
    m = len(cols)
    Y = X
    for ax in range(4):
        Z = {}
        for key, v in Y.items():
            for a in range(m):
                c = cols[a][key[ax]]
                if c:
                    k2 = key[:ax] + (a,) + key[ax + 1:]
                    Z[k2] = Z.get(k2, 0.0) + c * v
        Y = Z
    return Y


def part5(rng, wg=WG):
    print("== 5. the skeleton for integrals that move as a tensor")
    import check_intertwiner as CI
    import gaussint as GI
    t = S.load_group("C3v")
    basis, blocks = h3_sp()
    n = len(basis)
    Sm = [[GI.overlap(p, q) for q in basis] for p in basis]
    rhos = CI.matrices(basis, Sm, t["group"]["operations"])
    perms = [__import__("lforbit").block_perm(R, blocks) for R in rhos]
    A = RK.axial_rep(t)
    gams = ["A1", "E", "E", "A2"]
    Fs = [intertwiners(rhos, t, n, x, rng) for x in gams]
    sp = S.Space(t, gams)
    for kind, W, basis_e in (("g", wg, axial_e(t)),
                             ("d", [(w, 1) for w in __import__("lforbit").W4], polar2_e(t))):
        comps = ao_covariant(rhos, A, n, rng, kind)
        reps = signed_orbits(perms, len(blocks), W)
        tot = sum(wt * len(wq) for _, wt, wq in reps)
        check(f"5 {kind}: the weights add up to all quartets", tot == len(blocks) ** 4, f"{tot}")
        full = [to_shells(c, Fs, n) for c in comps]
        skel = [to_shells(signed_skeleton(c, blocks, reps), Fs, n) for c in comps]
        red_f, res_f = reduced_all(sp, full, basis_e, f"5 {kind}")
        red_s = {}
        for ik, (kap, e) in enumerate(basis_e):
            comb = [dict() for _ in e]
            for q, eq in enumerate(e):
                for u, w in eq:
                    for key, v in skel[u].items():
                        comb[q][key] = comb[q].get(key, 0) + w * v
            for a, b, c, d in itertools.product(range(sp.N), repeat=4):
                fns = [comp_fn(sp, comb[q], a, b, c, d) for q in range(len(e))]
                T_ = RK.reduce_two_body(sp.G, gams[a], gams[b], gams[c], gams[d], kap,
                                        lambda i, j, k, l, q: fns[q](i, j, k, l))[0]
                for (k1, k2), x in T_.items():
                    red_s[(ik, a, b, c, d, k1, k2)] = x
        w = max(abs(red_f[k] - red_s.get(k, 0)) for k in red_f)
        nz = sum(abs(v) > 1e-6 for v in red_f.values())
        check(f"5 {kind}: the reduced integrals from the skeleton = from all integrals", w < 1e-10, f"{w}")
        check(f"5 {kind}: not trivial", nz > 50 and len(reps) * 4 < len(blocks) ** 4, f"{nz} {len(reps)}")
        print(f"  {kind}: {len(blocks) ** 4} quartets of blocks, {len(reps)} orbits of G x W ({len(W)} label "
              f"permutations); {len(red_f)} reduced integrals ({nz} not zero), residual of all integrals "
              f"{res_f:.1e}, skeleton against all {w:.1e}", flush=True)


def main():
    global FAIL, QUIET
    rng = random.Random(29)
    print("== 1. the rank-2 polar tensors")
    print(f"  {part1()} irreps in {len(contract_groups())} groups")
    print("== 2. the spin coefficients W")
    print(f"  {part2()} components")
    print("== 3. the constant c2")
    print(f"  {part3()} cases")
    part4(rng)
    part5(rng)
    for tag in sorted(COUNT):
        print(f"  {COUNT[tag]:7d}  {tag}")
    print("== controls")
    QUIET = True
    saved = FAIL
    nosign = lambda G, k1, s1, k2, s2, ga, gb, gc, gd: abs(RK.two_body_constant(G, k1, s1, k2, s2, ga, gb, gc, gd))
    part3(nosign, groups=["C3v", "O"], per_group=2)
    bad1 = FAIL - saved
    FAIL = saved
    t = S.load_group("C3v")
    sp = S.Space(t, ["A1", "E", "E"])
    g = covariant_axial(sp, t, random.Random(1))
    ab = axial_e(t)
    red_g, _ = reduced_all(sp, g, ab, "x")
    red_G, _ = reduced_all(sp, gtot(g), ab, "x")
    w = max(abs(x - red_g.get(key, 0) - 2 * red_g.get((key[0], key[3], key[4], key[1], key[2], key[6], key[5]), 0))
            for key, x in red_G.items())
    bad2 = w > 1e-6
    FAIL = saved
    bad_cart = [row[:] for row in RK.CART2[4]]
    cart = RK.CART2[:4] + [[[-v for v in r] for r in bad_cart]]
    part1(cart=cart)
    bad3 = FAIL - saved
    FAIL = saved
    part5(random.Random(7), wg=[(w, -1 if w[0] == 1 else 1) for w in __import__("lforbit").W4])
    bad4 = FAIL - saved
    FAIL = saved
    QUIET = False
    for msg, bad in (("eps left out of c2", bad1), ("zeta left out of G = g + 2 zeta g^T", bad2),
                     ("the sign of the xy tensor flipped", bad3),
                     ("the skeleton of g with the pair exchange (pq) <-> (rs) in W", bad4)):
        print(f"  control, {msg}: {'fails, as it must' if bad else 'PASSES (wrong)'}")
        FAIL += not bad
    print(f"FAILURES {FAIL}")
    return 1 if FAIL else 0


if __name__ == "__main__":
    sys.exit(main())
