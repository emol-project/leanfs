"""Operators with a rank (docs/SHELL_ENGINE.md, section 19; tools/lfrank.py) against determinants.
Standard library only.

 1. One-electron operators of rank (kappa, k), k = 0, 1: for every group of the contract and all irreps ga, gd and
    kappa in ga (x) gd,
      sum o(a_i, d_l)_q <sigma| s^(k)_mu |sigma'> a+ a = c o^kappa(a, d) (a+_a a~_d)^(kappa k)_(q mu),
      c = - eps(kappa; ga, gd) sqrt(2 [ga]/[kappa]) (1 for k = 0, 1/2 for k = 1),
    as polynomials in the creation and annihilation operators (every component).
 2. Chains with a rank: the reduced element <Psi|| T ||Phi> of (a+_a a~_d)^(kappa k) and of the two-electron products
    ((a+_a a~_b)^(k1) (a+_c a~_d)^(k2))^(kappa k) (written order a+_a a+_c a~_d a~_b), from the chains of section 6
    with the root (kappa, k) and the step factors of section 4, = the reduced element on determinants, for random
    pairs of CSFs of C_inf_v (sigma pi delta), C3v (a1 e e), O (t2 e) and D_inf_h (sigma_g pi_u pi_g).
 3. The axial vector: for every group of the contract the basis e^kappa of lfrank.axial_basis is orthonormal, has
    three vectors, and A(g) E = E D^kappa(g) for every element (A the rotation of (x, y, z) without the parity).
 4. The spin-orbit operator H_SO = sum_u l_u s_u on determinants, l_u the spatial operators, against the formula of
    section 19 assembled from lambda^kappa(a, d), c, V and the chains, for every component (g, M) of every pair of
    CSFs of the examples:
      (a) atoms: l = 1 and l = 2 in O and C_inf_v, l_u the true angular momentum of the real harmonics (from the
          rotations of the table's harmonics); the levels of p^1 and d^1 from the assembled matrix are zeta/2 (4),
          -zeta (2) and zeta (6), -3 zeta/2 (4);
      (b) random spatial operators that transform as an axial vector (averaged over the group), C3v a1 e e a2 and
          D_inf_h sigma_g pi_g pi_u;
    also: the orbital integrals have the Wigner-Eckart form, lambda is imaginary, and
      lambda^kappa(d, a) = - eta(kappa; gd, ga) sqrt([ga]/[gd]) lambda^kappa(a, d).
Controls: the sign eps left out of c; the axial basis replaced by the polar one (without P): each must fail.
Usage: python checks/check_rank_ops.py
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
import check_shell_ham as H  # noqa: E402
import check_shell_rules as SR  # noqa: E402

FAIL = 0
COUNT = {}
QUIET = False


def check(tag, ok, msg=""):
    global FAIL
    COUNT[tag] = COUNT.get(tag, 0) + 1
    if not ok:
        FAIL += 1
        if FAIL < 20 and not QUIET:
            print("  FAIL", tag, msg)


def contract_groups():
    with open(os.path.join(ROOT, "tables", "shell_contract.json"), encoding="utf-8") as f:
        return [x["file"][:-5] for x in json.load(f)["tables"] if x["kind"] == "group"]


# ---------------------------------------------------------------- 1
def same_poly(A, B, c):
    keys = set(A.terms) | set(B.terms)
    return all(abs(A.terms.get(k, 0.0) - c * B.terms.get(k, 0.0)) < 1e-9 for k in keys)


def part1(constant=RK.one_body_constant):
    n = bad = 0
    for grp in contract_groups():
        t = S.load_group(grp)
        irr = [r["label"] for r in t["irreps"]]
        for ga in irr:
            for gd in irr:
                sp = S.Space(t, [gd, ga]) if ga != gd else S.Space(t, [ga])
                a = sp.N - 1
                d = 0
                for kap in sp.G.products(ga, gd):
                    for k2 in (0, 2):
                        F = RK.one_body(sp, a, d, kap, k2)
                        T = S.cprod(sp, S.create_op(sp, a), S.ann_op(sp, d), kap, k2)
                        c = constant(sp.G, kap, k2, ga, gd)
                        ok = all(same_poly(F.comps[key], T.comps[key], c) for key in F.comps)
                        check("1 c(kappa, k, ga, gd)", ok, f"{grp} {ga} {gd} {kap} {k2}")
                        n += 1
                        bad += not ok
    return n, bad


# ---------------------------------------------------------------- 2
def built_csfs(sp, nel):
    out = []
    for (Gam, S2), m in sorted(H.count_states(sp, nel).items()):
        if m:
            out += H.csfs(sp, nel, Gam, S2)
    return out


def fitting_pairs(sp, cs, dn, kap, k2):
    """The pairs of CSFs whose occupations differ by dn and whose couplings allow the rank (kappa, k)."""
    out = []
    for bra, mb in cs:
        for ket, mk in cs:
            if any(bra[k][0].n - ket[k][0].n != dn[k] for k in range(sp.N)):
                continue
            if mb.Gam in sp.G.products(kap, mk.Gam) and mb.S2 in S.SPIN.products(k2, mk.S2):
                out.append(((bra, mb), (ket, mk)))
    return out


def part2(rng):
    print("== 2. chains with a rank against determinants")
    for group, gammas, nels in (("Cinfv", ["Sigma+", "Pi", "Delta"], (2, 3)), ("C3v", ["A1", "E", "E"], (2, 3)),
                                ("O", ["T2", "E"], (2, 3)), ("Dinfh", ["Sigmag+", "Piu", "Pig"], (2, 3))):
        sp = S.Space(S.load_group(group), gammas)
        G = sp.G
        cs = {n: built_csfs(sp, n) for n in nels}
        worst, n1, n2, nz, nz2 = 0.0, 0, 0, 0, 0
        R = range(sp.N)
        # one-electron
        for a, d in itertools.product(R, repeat=2):
            for kap in G.products(sp.gam[a], sp.gam[d]):
                for k2 in (0, 2):
                    ops = [S.create_op(sp, a), S.ann_op(sp, d)]
                    T = S.cprod(sp, ops[0], ops[1], kap, k2)
                    ch = RK.rank_chains(sp, ops, [a, d], "ca", (0, 1, kap), (0, 1, k2))
                    dn = [(k == a) - (k == d) for k in R]
                    for nel in nels:
                        pairs = fitting_pairs(sp, cs[nel], dn, kap, k2)
                        for (bra, mb), (ket, mk) in rng.sample(pairs, min(12, len(pairs))):
                            Rs, dev = S.reduced(sp, mb, T, mk)
                            direct = Rs[0] if Rs else 0.0
                            val = RK.chain_rank_reduced(sp, group, ch, bra, ket)
                            worst = max(worst, abs(val - direct), dev)
                            check("2 one-electron chains with a rank", abs(val - direct) < 1e-9 and dev < 1e-9,
                                  f"{group} {a} {d} {kap} {k2} {val} {direct}")
                            n1 += 1
                            nz += abs(direct) > 1e-9
        # two-electron: random labels
        for _ in range(40):
            a, b, c, d = (rng.randrange(sp.N) for _ in range(4))
            k1s = G.products(sp.gam[a], sp.gam[b])
            k2s = G.products(sp.gam[c], sp.gam[d])
            kap1, kap2 = rng.choice(k1s), rng.choice(k2s)
            kap = rng.choice(G.products(kap1, kap2))
            s1, s2 = rng.choice((0, 2)), rng.choice((0, 2))
            sk = rng.choice(S.SPIN.products(s1, s2))
            ops = [S.create_op(sp, a), S.create_op(sp, c), S.ann_op(sp, d), S.ann_op(sp, b)]
            src_g, src_s = ((0, 3, kap1), (1, 2, kap2), kap), ((0, 3, s1), (1, 2, s2), sk)
            T = S.tree_operator(sp, src_g, src_s, ops)
            if T.is_zero():
                continue
            ch = RK.rank_chains(sp, ops, [a, c, d, b], "ccaa", src_g, src_s)
            nel = nels[-1]
            dn = [(k == a) + (k == c) - (k == b) - (k == d) for k in R]
            pairs = fitting_pairs(sp, cs[nel], dn, kap, sk)
            for (bra, mb), (ket, mk) in rng.sample(pairs, min(15, len(pairs))):
                Rs, dev = S.reduced(sp, mb, T, mk)
                direct = Rs[0] if Rs else 0.0
                val = RK.chain_rank_reduced(sp, group, ch, bra, ket)
                worst = max(worst, abs(val - direct), dev)
                check("2 two-electron chains with a rank", abs(val - direct) < 1e-9 and dev < 1e-9,
                      f"{group} {(a, b, c, d)} {kap1} {kap2} {kap} {(s1, s2, sk)} {val} {direct}")
                n2 += 1
                nz2 += abs(direct) > 1e-9
        print(f"  {group} {'.'.join(gammas)}: {n1} one-electron reduced elements ({nz} not zero), {n2} two-electron "
              f"({nz2} not zero), largest difference {worst:.1e}")
        check("2 enough nonzero elements", nz > 20 and nz2 > 20, group)


# ---------------------------------------------------------------- 3
def part3(basis=RK.axial_basis):
    n = 0
    for grp in contract_groups():
        t = S.load_group(grp)
        A = RK.axial_rep(t)
        ab = basis(t)
        vecs = [v for _, e in ab for v in e]
        check("3 three vectors", len(vecs) == 3, grp)
        check("3 orthonormal", all(abs(sum(x * y for x, y in zip(vecs[i], vecs[j])) - (i == j)) < 1e-9
                                   for i in range(len(vecs)) for j in range(len(vecs))), grp)
        for kap, e in ab:
            D = t["_irrep"][kap]["matrices"]
            dk = len(e)
            ok = True
            for g in range(len(A)):
                for q in range(dk):
                    lhs = [sum(A[g][u][v] * e[q][v] for v in range(3)) for u in range(3)]
                    rhs = [sum(complex(D[g][qq][q]).real * e[qq][u] for qq in range(dk)) for u in range(3)]
                    ok &= max(abs(x - y) for x, y in zip(lhs, rhs)) < 1e-9
            check("3 A(g) E = E D(g)", ok, f"{grp} {kap}")
            n += 1
    return n


# ---------------------------------------------------------------- 4
SPIN_CART = {0: [[0, 0.5], [0.5, 0]], 1: [[0, -0.5j], [0.5j, 0]], 2: [[0.5, 0], [0, -0.5]]}   # s_x, s_y, s_z


def orbital_list(sp):
    return [(s, i) for s in range(sp.N) for i in range(sp.d[s])]


def h_so(sp, ell):
    """sum_u sum_(pq) ell[u][p][q] <s|s_u|s'> a+_(p s) a_(q s'), ell over orbital_list."""
    orbs = orbital_list(sp)
    terms = {}
    for u in range(3):
        for (P, p), (Q, q) in itertools.product(enumerate(orbs), repeat=2):
            v = ell[u][P][Q]
            if abs(v) < 1e-14:
                continue
            for s1, s2 in itertools.product((0, 1), repeat=2):
                w = SPIN_CART[u][s1][s2]
                if w:
                    key = (("c", sp.so(p[0], p[1], s1)), ("a", sp.so(q[0], q[1], s2)))
                    terms[key] = terms.get(key, 0.0) + v * w
    return S.Op(terms)


def lambdas(sp, ell, ab, tag):
    """{(index of (kappa, e), a, d): lambda}, with the checks of the Wigner-Eckart form."""
    G = sp.G
    orbs = orbital_list(sp)
    pos = {o: k for k, o in enumerate(orbs)}
    out = {}
    for ik, (kap, e) in enumerate(ab):
        lk = [[[sum(e[q][u] * ell[u][P][Q] for u in range(3)) for Q in range(len(orbs))] for P in range(len(orbs))]
              for q in range(len(e))]
        for a in range(sp.N):
            for d in range(sp.N):
                Bs = G.cgs(kap, sp.gam[d], sp.gam[a])
                blk = [[[lk[q][pos[(a, i)]][pos[(d, l)]] for l in range(sp.d[d])] for i in range(sp.d[a])]
                       for q in range(len(e))]
                if not Bs:
                    check(f"4{tag} integrals outside the couplings vanish",
                          max(abs(v) for b in blk for r in b for v in r) < 1e-9)
                    continue
                B = Bs[0]
                lam = sum(B[q * sp.d[d] + l][i] * blk[q][i][l] for q in range(len(e)) for i in range(sp.d[a])
                          for l in range(sp.d[d])) / sp.d[a]
                dev = max(abs(blk[q][i][l] - lam * B[q * sp.d[d] + l][i]) for q in range(len(e))
                          for i in range(sp.d[a]) for l in range(sp.d[d]))
                check(f"4{tag} Wigner-Eckart form of the integrals", dev < 1e-8, f"{kap} {a} {d} {dev}")
                check(f"4{tag} lambda imaginary", abs(complex(lam).real) < 1e-9)
                out[(ik, a, d)] = lam
    for (ik, a, d), lam in out.items():
        kap = ab[ik][0]
        eta = SR.bend_sign(sp.G, kap, sp.gam[d], sp.gam[a])
        other = out.get((ik, d, a))
        check(f"4{tag} lambda(d, a) = - eta sqrt([ga]/[gd]) lambda(a, d)",
              other is not None and abs(other + eta * math.sqrt(sp.d[a] / sp.d[d]) * lam) < 1e-9)
    return out


def formula_elements(sp, group, lam, ab, bra, mb, ket, mk, constant=RK.one_body_constant):
    """{((g, M), (g', M')): <Psi g M| H_SO |Phi g' M'>} from section 19."""
    G = sp.G
    out = {}
    red = {}
    for (ik, a, d), lv in lam.items():
        if abs(lv) < 1e-14:
            continue
        kap = ab[ik][0]
        ops = [S.create_op(sp, a), S.ann_op(sp, d)]
        ch = RK.rank_chains(sp, ops, [a, d], "ca", (0, 1, kap), (0, 1, 2))
        r = RK.chain_rank_reduced(sp, group, ch, bra, ket)
        if r:
            red[ik] = red.get(ik, 0.0) + constant(G, kap, 2, sp.gam[a], sp.gam[d]) * lv * r
    for (g, M), _ in mb.comps.items():
        for (gp, Mp), _ in mk.comps.items():
            v = 0.0
            for ik, R in red.items():
                kap, e = ab[ik]
                Bs = G.cgs(kap, mk.Gam, mb.Gam)
                if not Bs:
                    continue
                B = Bs[0]
                V = RK.spin_V(e)
                for q in range(len(e)):
                    b = B[q * G.dim(mk.Gam) + gp][g]
                    if abs(b) < 1e-14:
                        continue
                    for mu in (2, 0, -2):
                        if mu + Mp != M:
                            continue
                        v += R * V[q][mu] * b * S.cg(2, mu, mk.S2, Mp, mb.S2, M)
            out[((g, M), (gp, Mp))] = v
    return out


def compare_so(sp, group, ell, ab, nels, tag, constant=RK.one_body_constant):
    lam = lambdas(sp, ell, ab, tag)
    Hop = h_so(sp, ell)
    worst, npair, nz = 0.0, 0, 0
    for nel in nels:
        cs = built_csfs(sp, nel)
        for (bra, mb), (ket, mk) in itertools.product(cs, repeat=2):
            f = formula_elements(sp, group, lam, ab, bra, mb, ket, mk, constant)
            for (gM, gpMp), v in f.items():
                d = S.dot(mb.comps[gM], Hop.apply(mk.comps[gpMp]))
                worst = max(worst, abs(d - v))
                check(f"4{tag} <Psi g M| H_SO |Phi g' M'>", abs(d - v) < 1e-9, f"{group} {gM} {gpMp} {v} {d}")
                nz += abs(d) > 1e-9
            npair += 1
    return lam, worst, npair, nz


def ang_mom(t, l):
    """L_u (u = x, y, z) of the real harmonics of degree l in the order of the table, from the rotations."""
    import gen_groups as GG
    th = 1e-5
    out = []
    for axis in ((1, 0, 0), (0, 1, 0), (0, 0, 1)):
        Dp = L.harmonic_rep([(GG.su2(axis, th), 0)], l)[0]
        Dm = L.harmonic_rep([(GG.su2(axis, -th), 0)], l)[0]
        n = len(Dp)
        out.append([[1j * (complex(Dp[i][j]) - complex(Dm[i][j])) / (2 * th) for j in range(n)] for i in range(n)])
    return out


def atom(group, l, zeta=1.0):
    """The shells of the harmonics of degree l (one copy each), and zeta * L_u in the orbital basis."""
    t = S.load_group(group)
    subs = [s for s in t["subduction"] if s["from"] == f"l={l}"]
    gammas = [s["to"] for s in subs]
    sp = S.Space(t, gammas)
    Lh = ang_mom(t, l)
    cols = []                    # orbital_list order: shell s, component i -> column of C
    for s, sub in enumerate(subs):
        for i in range(sp.d[s]):
            cols.append([sub["C"][h][i] for h in range(2 * l + 1)])
    n = len(cols)
    ell = [[[zeta * sum(cols[P][h] * Lh[u][h][k] * cols[Q][k] for h in range(n) for k in range(n))
             for Q in range(n)] for P in range(n)] for u in range(3)]
    # round the tiny errors of the finite difference
    ell = [[[complex(round(v.real, 9), round(v.imag, 9)) for v in r] for r in m] for m in ell]
    return sp, t, ell


def levels(sp, group, lam, ab, nel, constant=RK.one_body_constant):
    """The eigenvalues of the assembled H_SO on all components of all CSFs of nel electrons (Hermitian)."""
    cs = built_csfs(sp, nel)
    basis = [(i, gM) for i, (_, m) in enumerate(cs) for gM in m.comps]
    idx = {b: k for k, b in enumerate(basis)}
    n = len(basis)
    M = [[0j] * n for _ in range(n)]
    for i, (bra, mb) in enumerate(cs):
        for j, (ket, mk) in enumerate(cs):
            for (gM, gpMp), v in formula_elements(sp, group, lam, ab, bra, mb, ket, mk, constant).items():
                M[idx[(i, gM)]][idx[(j, gpMp)]] = v
    return sorted(round(x, 8) for x in hermitian_eigs(M))


def hermitian_eigs(M):
    """Eigenvalues of a small Hermitian matrix: the real symmetric matrix [[Re, -Im], [Im, Re]] by Jacobi; every
    eigenvalue appears twice there."""
    n = len(M)
    A = [[0.0] * (2 * n) for _ in range(2 * n)]
    for i in range(n):
        for j in range(n):
            z = complex(M[i][j])
            A[i][j] = A[i + n][j + n] = z.real
            A[i][j + n] = -z.imag
            A[i + n][j] = z.imag
    N = 2 * n
    for _ in range(100):
        off = sum(A[i][j] ** 2 for i in range(N) for j in range(N) if i != j)
        if off < 1e-22:
            break
        for p in range(N):
            for q in range(p + 1, N):
                if abs(A[p][q]) < 1e-14:
                    continue
                th = 0.5 * math.atan2(2 * A[p][q], A[q][q] - A[p][p])
                c, s = math.cos(th), math.sin(th)
                for k in range(N):
                    akp, akq = A[k][p], A[k][q]
                    A[k][p], A[k][q] = c * akp - s * akq, s * akp + c * akq
                for k in range(N):
                    apk, aqk = A[p][k], A[q][k]
                    A[p][k], A[q][k] = c * apk - s * aqk, s * apk + c * aqk
    ev = sorted(A[i][i] for i in range(N))
    return ev[::2]


def random_axial(sp, t, rng):
    """i L'_u, L' the average over the group of random real antisymmetric matrices, so that
    rho(g) L'_u rho(g)^T = sum_v A(g)_(vu) L'_v."""
    orbs = orbital_list(sp)
    n = len(orbs)
    Lr = []
    for _ in range(3):
        M = [[0.0] * n for _ in range(n)]
        for i in range(n):
            for j in range(i):
                x = rng.uniform(-1, 1)
                M[i][j], M[j][i] = x, -x
        Lr.append(M)
    A = RK.axial_rep(t)
    mats = {x: t["_irrep"][x]["matrices"] for x in set(sp.gam)}
    nG = len(A)
    out = [[[0.0] * n for _ in range(n)] for _ in range(3)]
    for g in range(nG):
        rho = [[0.0] * n for _ in range(n)]
        for P, (s, i) in enumerate(orbs):
            for Q, (s2, j) in enumerate(orbs):
                if s == s2:
                    rho[P][Q] = complex(mats[sp.gam[s]][g][i][j]).real
        for u in range(3):
            for v in range(3):
                a = A[g][v][u]
                if abs(a) < 1e-14:
                    continue
                # rho^T L_v rho
                Lv = Lr[v]
                tmp = [[sum(Lv[k][m] * rho[m][Q] for m in range(n)) for Q in range(n)] for k in range(n)]
                for P in range(n):
                    for Q in range(n):
                        out[u][P][Q] += a * sum(rho[k][P] * tmp[k][Q] for k in range(n)) / nG
    return [[[1j * v for v in r] for r in m] for m in out]


def part4(rng):
    print("== 4. the spin-orbit operator")
    expect = {1: [-1.0] * 2 + [0.5] * 4, 2: [-1.5] * 4 + [1.0] * 6}
    for group in ("O", "Cinfv"):
        for l in (1, 2):
            sp, t, ell = atom(group, l)
            ab = RK.axial_basis(t)
            lam, worst, npair, nz = compare_so(sp, group, ell, ab, (1, 2), "a")
            lv = levels(sp, group, lam, ab, 1)
            check("4a the levels of one electron", lv == sorted(expect[l]), f"{group} l={l} {lv}")
            print(f"  {group}, l = {l} ({' '.join(sp.gam)}): {npair} pairs of CSFs (1 and 2 electrons), "
                  f"{nz} nonzero elements, largest difference {worst:.1e}; one electron: {lv}")
    for group, gammas in (("C3v", ["A1", "E", "E", "A2"]), ("Dinfh", ["Sigmag+", "Pig", "Piu", "Sigmag-"])):
        t = S.load_group(group)
        sp = S.Space(t, gammas)
        ell = random_axial(sp, t, rng)
        ab = RK.axial_basis(t)
        lam, worst, npair, nz = compare_so(sp, group, ell, ab, (1, 2), "b")
        print(f"  {group} {' '.join(gammas)}, random axial integrals: {npair} pairs, {nz} nonzero elements, "
              f"largest difference {worst:.1e}")


def main():
    global FAIL, QUIET
    rng = random.Random(19)
    print("== 1. the constant c of one-electron operators")
    n, bad = part1()
    print(f"  {n} cases in {len(contract_groups())} groups")
    part2(rng)
    print("== 3. the axial vector")
    print(f"  {part3()} irreps in {len(contract_groups())} groups")
    part4(rng)
    check("2 the sums of the squares of the overlaps are 1 (check_shell_ham.expand)", H.FAIL == 0, str(H.FAIL))
    for tag in sorted(COUNT):
        print(f"  {COUNT[tag]:7d}  {tag}")
    print("== controls")
    QUIET = True
    saved = FAIL
    sp, t, ell = atom("Cinfv", 1)
    nosign = lambda G, kap, k2, ga, gd: abs(RK.one_body_constant(G, kap, k2, ga, gd))
    compare_so(sp, "Cinfv", ell, RK.axial_basis(t), (1,), "c", nosign)
    bad1 = FAIL - saved
    FAIL = saved

    def polar(t):
        out = []
        for sub in t["subduction"]:
            if sub["from"] == "l=1":
                e = [[0.0] * 3 for _ in range(len(sub["C"][0]))]
                for q in range(len(e)):
                    for h in range(3):
                        e[q][RK.XYZ_FROM_ZXY[h]] = sub["C"][h][q]
                out.append((sub["to"], e))
        return out
    part3(polar)
    bad2 = FAIL - saved
    FAIL = saved
    QUIET = False
    for msg, bad in (("the sign eps left out of c", bad1), ("the polar vector instead of the axial one", bad2)):
        print(f"  control, {msg}: {'fails, as it must' if bad else 'PASSES (wrong)'}")
        FAIL += not bad
    print(f"FAILURES {FAIL}")
    return 1 if FAIL else 0


if __name__ == "__main__":
    sys.exit(main())
