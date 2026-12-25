"""Integrals from representatives of the orbits of the group, and the shells of a basis set on the axis of a linear
molecule (docs/SHELL_ENGINE.md, section 17; tools/lforbit.py; requests R25, R26). Standard library only; the integrals
are from checks/gaussint.py.
 1. CH4 (T_d) with p functions on the hydrogens, so that the group moves blocks with l = 1 between atoms: the orbits of
    G x W on quartets of blocks (W the 8 permutations of the labels); the weights add up to all quartets, and their
    sum over the group is |G| at every quartet (`OrbSum.Weight`, the condition of the theorems). h(a, d) and
    every X^kappa(ab; cd) of the symmetry orbitals from the skeleton (the integrals of one quartet of blocks per orbit,
    times its weight, with the label permutations filled in) = the same from all integrals.
 2. The same molecule: J and K of an invariant density (random coefficients in the multiplicity spaces) from the
    skeleton, then (1/|G|) sum rho(s)^T . rho(s) = J and K from all integrals. Without the last step they are not.
 3. The counts of hexpr (R25): ordered quartets of blocks of CH4 cc-pVTZ (34 blocks) and a cube of H atoms in cc-pVTZ
    (48 blocks) under T_d and O_h, and under G x W.
 4. One atom on the axis with s, p, d, f functions (real solid harmonics, m = -l ... l, cos for m > 0, sin for m < 0):
    c = (l, +Lambda), s = (l, -Lambda) satisfy section 15, item 1: <c|D|s> = Lambda, no other element of D, sigma = +1 on
    m >= 0, -1 on m < 0.
 5. N2 (D_inf_h): the shells of one atom are C_inf_v shells; the inversion takes the shell f_A of l on A to (-1)^l f_B;
    F_p = N (f_A + p (-1)^l f_B), N = (2 (1 + p (-1)^l S_AB))^(-1/2), p = +1 for g, are D_inf_h shells; X^kappa over
    them = N^4 (1 + p_a p_b p_c p_d) sum over 8 choices of atoms with the first on A of the signs times X^kappa of the atom
    shells (the C_inf_v couplings), and zero for an odd total parity.
 6. O_h = O x C_i with the labels of O and a parity on every shell (section 11; R27): an octahedron of H atoms. The
    skeleton of O gives every X^kappa; the skeleton of the 48 elements of O_h gives those of even total parity
    p_a p_b p_c p_d, but not zero for the odd ones (the summand changes sign under the inversion: Lean
    `OrbSum.sum_eq_zero_of_odd`); these are zero by the parity and must be set to zero first.
Usage: python checks/check_orbit_reps.py
"""
import itertools
import math
import os
import random
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "tools"))
sys.path.insert(0, HERE)
import lfshell as S  # noqa: E402
import lflinear as LL  # noqa: E402
import lforbital as O  # noqa: E402
import lfintertwine as I  # noqa: E402
import lforbit as B  # noqa: E402
import gaussint as G  # noqa: E402
import check_orbital_molecule as M  # noqa: E402
import check_intertwiner as C  # noqa: E402

FAIL = 0
COUNT = {}


def check(tag, ok, msg=""):
    global FAIL
    COUNT[tag] = COUNT.get(tag, 0) + 1
    if not ok:
        FAIL += 1
        print(f"FAIL {tag}: {msg}")


def nested(d, n):
    g = [[[[0.0] * n for _ in range(n)] for _ in range(n)] for _ in range(n)]
    for (p, q, r, t), v in d.items():
        g[p][q][r][t] = v
    return g


def diff(A, B2):
    return max(abs(x - y) for r, t in zip(A, B2) for x, y in zip(r, t))


# ---------------------------------------------------------------- 1, 2: CH4 with p on H
def ch4p():
    """CH4 STO-3G with one p function (exponent 0.75) on each H; blocks: C 1s, C 2s, C 2p, then H s, H p per atom."""
    basis, nuc = C.ch4()
    hs = [z for _, z in nuc[1:]]
    c = G.contraction
    basis = basis[:5]
    blocks = [[0], [1], [2, 3, 4]]
    for z in hs:
        k = len(basis)
        basis += [G.Gauss(z, M.S0, c(0, M.H1S))] + [G.Gauss(z, m, c(1, [(0.75, 1.0)])) for m in M.P]
        blocks += [[k], [k + 1, k + 2, k + 3]]
    return basis, nuc, blocks


def part12():
    t0 = time.time()
    t = S.load_group("Td")
    ops = t["group"]["operations"]
    gens = C.generators(t)
    basis, nuc, blocks = ch4p()
    n = len(basis)
    ints = G.integrals(basis, nuc)
    Sm, h, g = ints[0], ints[1], ints[2]
    rhos = C.matrices(basis, Sm, ops)
    perms = [B.block_perm(R, blocks) for R in rhos]
    nb = len(blocks)
    reps = B.orbits(perms, nb, 4)
    tot = sum(wt * len(wq) for _, wt, wq in reps)
    check("1 the weights add up to all quartets", tot == nb ** 4, f"{tot} {nb ** 4}")
    om = {}
    for _, wt, wq in reps:
        for Q in wq:
            om[Q] = wt
    worst = max(abs(sum(om.get(tuple(p[x] for x in Q), 0) for p in perms) - len(perms))
                for Q in itertools.product(range(nb), repeat=4))
    check("1 Weight (Lean OrbSum): sum over G of the weight = |G| at every quartet", worst == 0, f"{worst}")
    reps2 = B.orbits(perms, nb, 2)
    check("1 the weights add up to all pairs", sum(wt * len(wq) for _, wt, wq in reps2) == nb ** 2)
    print(f"  1 CH4 + p on H: {n} functions, {nb} blocks, {nb ** 4} ordered quartets of blocks, {len(reps)} orbits of "
          f"G x W; {nb ** 2} pairs, {len(reps2)} orbits")
    shells = C.symmetry_orbitals("CH4+p Td", [rhos[x] for x in gens], C.point_tau(t, gens), ints,
                                 {"A1": 4, "E": 1, "T1": 1, "T2": 4})
    tab = S.Grp(t)
    hr, X, res, _, _ = C.over_shells(shells, ints, tab)
    check("1 all integrals: the residual is zero", res < 1e-10, f"{res}")

    def I4(Q0):
        return {loc: g[blocks[Q0[0]][loc[0]]][blocks[Q0[1]][loc[1]]][blocks[Q0[2]][loc[2]]][blocks[Q0[3]][loc[3]]]
                for loc in itertools.product(*[range(len(blocks[x])) for x in Q0])}

    def I2(Q0):
        return {loc: h[blocks[Q0[0]][loc[0]]][blocks[Q0[1]][loc[1]]]
                for loc in itertools.product(*[range(len(blocks[x])) for x in Q0])}
    sk = B.skeleton(I4, blocks, reps)
    sk2 = B.skeleton(I2, blocks, reps2)
    hsk = [[sk2.get((p, q), 0.0) for q in range(n)] for p in range(n)]
    cols = [(x, I.transpose(f)) for x, f in shells]
    h2, g2, off = O.transform(hsk, nested(sk, n), cols)
    hr2, X2, _ = O.reduced(h2, g2, [x for x, _ in shells], off, tab)
    w1 = max(abs(hr2[k] - v) for k, v in hr.items())
    w2 = max(abs(X2[k] - v) for k, v in X.items())
    check("1 h(a, d), X^kappa from the skeleton", w1 < 1e-10 and w2 < 1e-10 and set(X2) == set(X), f"{w1} {w2}")
    nz = sum(abs(v) > 1e-6 for v in X.values())
    check("1 not trivial", nz > 1000 and len(reps) * 4 < nb ** 4, f"{nz}")
    print(f"  1 h(a, d) and {len(X)} X^kappa(ab; cd) ({nz} not zero) from {len(reps)} quartets of blocks: "
          f"largest difference {max(w1, w2):.1e}")

    # 2: J and K
    rng = random.Random(2512)
    D = [[0.0] * n for _ in range(n)]
    for x in dict.fromkeys(x for x, _ in shells):
        idx = [a for a, (y, _) in enumerate(shells) if y == x]
        Mx = [[rng.uniform(-1, 1) for _ in idx] for _ in idx]
        for (i, a), (j, b) in itertools.product(enumerate(idx), repeat=2):
            v = (Mx[i][j] + Mx[j][i]) / 2
            Fa, Fb = shells[a][1], shells[b][1]
            for p, q in itertools.product(range(n), repeat=2):
                D[p][q] += v * sum(x1 * y1 for x1, y1 in zip(Fa[p], Fb[q]))
    for R in rhos:
        check("2 the density is invariant", diff(I.mm(R, I.mm(D, I.transpose(R))), D) < 1e-10)
    full = {(p, q, r, s): g[p][q][r][s] for p, q, r, s in itertools.product(range(n), repeat=4)}
    J, K = B.jk(full, D, n)
    Js, Ks = B.jk(sk, D, n)
    J2, K2 = B.symmetrize(Js, rhos), B.symmetrize(Ks, rhos)
    wj, wk = diff(J2, J), diff(K2, K)
    check("2 J, K from the skeleton, symmetrized", wj < 1e-10 and wk < 1e-10, f"{wj} {wk}")
    check("2 not without the symmetrization", diff(Js, J) > 1e-2 and diff(Ks, K) > 1e-2)
    print(f"  2 J and K of an invariant density: largest difference {max(wj, wk):.1e} (before the symmetrization "
          f"{max(diff(Js, J), diff(Ks, K)):.2f}); {time.time() - t0:.0f} s")


# ---------------------------------------------------------------- 3: counts
def atom_perms(t, sites):
    out = []
    for A in t["group"]["operations"]:
        img = [tuple(sum(A[i][j] * z[j] for j in range(3)) for i in range(3)) for z in sites]
        p = [min(range(len(sites)), key=lambda k: sum((a - b) ** 2 for a, b in zip(w, sites[k]))) for w in img]
        if sorted(p) != list(range(len(sites))):
            raise ValueError("not a permutation of the atoms")
        out.append(p)
    return out


def shell_perms(aperms, nshell):
    """Blocks numbered atom by atom, nshell[k] blocks on atom k."""
    first = [sum(nshell[:k]) for k in range(len(nshell))]
    return [[first[p[a]] + i for a in range(len(nshell)) for i in range(nshell[a])] for p in aperms]


def part3():
    rows = []
    t = S.load_group("Td")
    h = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]
    rows.append(("CH4 cc-pVTZ", t, [(0, 0, 0)] + h, [10, 6, 6, 6, 6], 139840))
    t = S.load_group("Oh")
    rows.append(("H8 cube cc-pVTZ", t, list(itertools.product((1, -1), repeat=3)), [6] * 8, 155520))
    for name, t, sites, nsh, want in rows:
        perms = shell_perms(atom_perms(t, sites), nsh)
        nb = sum(nsh)
        og, ogw = B.count_orbits(perms)
        check("3 the counts of hexpr", og == want, f"{name} {og} {want}")
        _, plain = B.count_orbits([list(range(nb))])
        print(f"  3 {name}: |G| = {len(perms)}, {nb} blocks, ordered quartets {nb ** 4}, orbits of G {og} "
              f"(1/{nb ** 4 / og:.1f}), of W alone {plain} (1/{nb ** 4 / plain:.1f}), of G x W {ogw} "
              f"(1/{nb ** 4 / ogw:.1f})")


# ---------------------------------------------------------------- 4: real solid harmonics on the axis
def solid(l, m):
    """The real solid harmonic of (l, m) as a polynomial {(i, j, k): coefficient}, up to a positive factor:
    Re (x + iy)^m Pi(z, r^2) for m > 0, Im (x + iy)^|m| Pi for m < 0."""
    a = abs(m)
    xy = {}
    for k in range(a + 1):                       # (x + iy)^a = sum C(a, k) x^(a-k) (iy)^k
        ph = [1, 0, -1, 0][k % 4] if m >= 0 else [0, 1, 0, -1][k % 4]
        if ph:
            xy[(a - k, k)] = xy.get((a - k, k), 0) + ph * math.comb(a, k)
    out = {}
    for k in range((l - a) // 2 + 1):
        c = (-1) ** k * math.comb(l, k) * math.comb(2 * l - 2 * k, l) * math.factorial(l - 2 * k) \
            / math.factorial(l - 2 * k - a)
        for (i, j), v in xy.items():             # times r^(2k) z^(l - 2k - a)
            for u, w in itertools.product(range(k + 1), repeat=2):
                if u + w > k:
                    continue
                e = k - u - w
                mult = math.factorial(k) // (math.factorial(u) * math.factorial(w) * math.factorial(e))
                key = (i + 2 * u, j + 2 * w, l - 2 * k - a + 2 * e)
                out[key] = out.get(key, 0) + c * v * mult
    return {k: v for k, v in out.items() if v}


def part4():
    funcs, lab = [], []
    for l in range(4):
        for m in range(-l, l + 1):
            funcs.append(G.Gauss(0.7, solid(l, m), G.contraction(l, [(0.9, 1.0)])))
            lab.append((l, m))

    def dphi(mono):
        i, j, k = mono
        out = {}
        if j:
            out[(i + 1, j - 1, k)] = float(j)
        if i:
            out[(i - 1, j + 1, k)] = -float(i)
        return out
    D = [[G.overlap(a, b.mapped(dphi)) for b in funcs] for a in funcs]
    R = [[G.overlap(a, b.mapped(lambda mono: {mono: (-1.0) ** mono[1]})) for b in funcs] for a in funcs]
    Sm = [[G.overlap(a, b) for b in funcs] for a in funcs]
    worst = 0.0
    for (p, (l1, m1)), (q, (l2, m2)) in itertools.product(enumerate(lab), repeat=2):
        ws = float(p == q) if l1 == l2 else Sm[p][q]
        wd = float(m1) if (l1 == l2 and m1 == -m2 and m1 > 0) else (-float(m2) if (l1 == l2 and m1 == -m2 and m2 > 0)
                                                                     else 0.0)
        wr = (1.0 if m1 >= 0 else -1.0) * float(p == q) if l1 == l2 else R[p][q]
        if l1 != l2:
            wd = 0.0
        worst = max(worst, abs(D[p][q] - wd), abs(R[p][q] - wr), abs(Sm[p][q] - ws))
    check("4 c = (l, +Lambda), s = (l, -Lambda): section 15, item 1", worst < 1e-10, f"{worst}")
    print(f"  4 one atom on the axis, l = 0 ... 3: <(l, L)|D|(l, -L)> = L, sigma = sign of m; largest difference "
          f"{worst:.1e}")


# ---------------------------------------------------------------- 5: N2, g and u from the atoms
def part5():
    basis, nuc = C.n2()
    n = len(basis)
    ints = G.integrals(basis, nuc)
    Sm = ints[0]
    refl, inv = [[1.0, 0, 0], [0, -1.0, 0], [0, 0, 1.0]], [[-1.0, 0, 0], [0, -1.0, 0], [0, 0, -1.0]]
    rho = [I.mm(G.inverse(Sm), ints[3])] + C.matrices(basis, Sm, [refl, inv])
    taus = C.linear_tau(3, True)

    def unitcols(idx):
        return [[float(p == q) for q in idx] for p in range(n)]
    atom = []                                    # (C_inf_v label, l, F) on A (offset 0) and B (offset 5)
    for off in (0, 5):
        atom += [("Sigma+", 0, unitcols([off])), ("Sigma+", 0, unitcols([off + 1])),
                 ("Sigma+", 1, unitcols([off + 4])), ("Pi", 1, unitcols([off + 2, off + 3]))]
    na = len(atom) // 2
    for k in range(na):
        x, l, fa = atom[k]
        fb = atom[k + na][2]
        check("5 the inversion: f_A -> (-1)^l f_B", diff(I.mm(rho[2], fa), [[(-1) ** l * v for v in r] for r in fb])
              < 1e-10, x)
    lin, lind = LL.Linear(), LL.Linear(inversion=True)
    gu, info = [], []
    for k in range(na):
        x, l, fa = atom[k]
        fb = atom[k + na][2]
        sab = I.overlap(fa, fb, Sm)
        for p in (1, -1):
            nrm = 1 / math.sqrt(2 * (1 + p * (-1) ** l * sab))
            F = [[nrm * (u + p * (-1) ** l * v) for u, v in zip(r1, r2)] for r1, r2 in zip(fa, fb)]
            kind, lam, _ = lin.parse(x)
            y = lind.name(kind, lam, "g" if p == 1 else "u")
            ok = all(diff(I.mm(R, F), I.mm(F, tau)) < 1e-10 for R, tau in zip(rho, taus[y]))
            ok = ok and abs(I.overlap(F, F, Sm) - 1) < 1e-12
            check("5 F_g, F_u are D_inf_h shells", ok, y)
            gu.append((y, F))
            info.append((k, l, p, nrm))
    hr, XD, res, _, _ = C.over_shells(gu, ints, lind)
    check("5 D_inf_h: the residual is zero", res < 1e-10, f"{res}")
    _, XC, resc, _, _ = C.over_shells([(x, f) for x, _, f in atom], ints, lin)
    check("5 the atom shells are C_inf_v shells: the residual is zero", resc < 1e-10, f"{resc}")
    worst, zeros, used = 0.0, 0, 0
    for q4 in itertools.product(range(len(gu)), repeat=4):
        a, b, c, d = q4
        labs = [lin.name(*lind.parse(gu[x][0])[:2]) for x in q4]
        par = [info[x][2] for x in q4]
        for kc in [k for k in lin.products(labs[0], labs[1]) if k in lin.products(labs[2], labs[3])]:
            val = 0.0
            if par[0] * par[1] * par[2] * par[3] == 1:
                for xs in itertools.product((0, 1), repeat=3):
                    choice = (0,) + xs
                    sign = 1.0
                    idx = []
                    for pos, x in enumerate(q4):
                        k, l, p, _ = info[x]
                        if choice[pos]:
                            sign *= p * (-1) ** l
                        idx.append(k + na * choice[pos])
                    val += sign * XC[tuple(idx) + (kc,)]
                val *= 2 * math.prod(info[x][3] for x in q4)
            kind, lam, _ = lin.parse(kc)
            kd = lind.name(kind, lam, "g" if par[0] * par[1] == 1 else "u")
            have = XD.get((a, b, c, d, kd))
            if have is None:
                check("5 odd total parity: zero", par[0] * par[1] * par[2] * par[3] == -1 and val == 0.0, str(q4))
                zeros += 1
            else:
                worst = max(worst, abs(have - val))
                used += 1
    check("5 X^kappa of g, u from those of the atoms", worst < 1e-10 and used > 1000, f"{worst} {used}")
    print(f"  5 N2: {len(gu)} shells g, u from {len(atom)} atom shells; {used} X^kappa(ab; cd) from 8 terms each, "
          f"largest difference {worst:.1e}; {zeros} zero by the total parity")

# ---------------------------------------------------------------- 6: O_h = O x C_i with the labels of O (R27)
def h6():
    """An octahedron of H atoms (1 angstrom from the centre), STO-3G."""
    d = 1.0 / 0.52917721092
    sites = [(d, 0.0, 0.0), (-d, 0.0, 0.0), (0.0, d, 0.0), (0.0, -d, 0.0), (0.0, 0.0, d), (0.0, 0.0, -d)]
    basis = [G.Gauss(z, M.S0, G.contraction(0, M.H1S)) for z in sites]
    return basis, [(1, z) for z in sites]


def part6():
    t = S.load_group("O")
    ops = t["group"]["operations"]
    gens = C.generators(t)
    basis, nuc = h6()
    n = len(basis)
    ints = G.integrals(basis, nuc)
    Sm, g = ints[0], ints[2]
    inv = [[-1.0, 0, 0], [0, -1.0, 0], [0, 0, -1.0]]
    rot = C.matrices(basis, Sm, ops)
    rhos = rot + [I.mm(C.matrices(basis, Sm, [inv])[0], R) for R in rot]
    rinv = C.matrices(basis, Sm, [inv])[0]
    taus = C.point_tau(t, gens)
    shells, par = [], []
    for x, tau in taus.items():
        for p in (1, -1):
            e = [[float(p) * (i == j) for j in range(len(tau[0]))] for i in range(len(tau[0]))]
            for f in I.intertwiners([rot[k] for k in gens] + [rinv], tau + [e], Sm):
                shells.append((x, f))
                par.append(p)
    check("6 the shells of O with a parity fill the space", sum(len(f[0]) for _, f in shells) == n)
    tab = S.Grp(t)
    _, X, res, _, _ = C.over_shells(shells, ints, tab)
    check("6 all integrals: the residual is zero", res < 1e-10, f"{res}")

    def I4(Q0):
        return {(0, 0, 0, 0): g[Q0[0]][Q0[1]][Q0[2]][Q0[3]]}
    blocks = [[k] for k in range(n)]
    cols = [(x, I.transpose(f)) for x, f in shells]
    out = {}
    for name, grp in (("O", rot), ("O_h", rhos)):
        perms = [B.block_perm(R, blocks) for R in grp]
        reps = B.orbits(perms, n, 4)
        sk = B.skeleton(I4, blocks, reps)
        h2, g2, off = O.transform(ints[1], nested(sk, n), cols)
        _, X2, _ = O.reduced(h2, g2, [x for x, _ in shells], off, tab)
        out[name] = (X2, len(reps))
    even = [k for k in X if par[k[0]] * par[k[1]] * par[k[2]] * par[k[3]] == 1]
    odd = [k for k in X if par[k[0]] * par[k[1]] * par[k[2]] * par[k[3]] == -1]
    X24, X48 = out["O"][0], out["O_h"][0]
    w24 = max(abs(X24[k] - X[k]) for k in X)
    w48e = max(abs(X48[k] - X[k]) for k in even)
    z = max(abs(X[k]) for k in odd)
    big = max(abs(X48[k]) for k in odd)
    check("6 skeleton of O (the labels' group): every X^kappa", w24 < 1e-10, f"{w24}")
    check("6 skeleton of O_h: every X^kappa of even total parity", w48e < 1e-10, f"{w48e}")
    check("6 all integrals: odd total parity gives zero", z < 1e-10, f"{z}")
    check("6 skeleton of O_h: odd total parity does NOT give zero (R27)", big > 1e-3, f"{big}")
    print(f"  6 H6 octahedron STO-3G, labels of O with parities: {len(X)} X^kappa ({len(even)} even, {len(odd)} odd); "
          f"skeleton of O ({out['O'][1]} quartets) all equal, {w24:.1e}; skeleton of O_h ({out['O_h'][1]} quartets) "
          f"even equal, {w48e:.1e}, odd up to {big:.3f} instead of zero")


# ---------------------------------------------------------------- 7: one component, one atom (R28)
def fixed_first(gg, tab, labels, d, off, a, b, c, e, k, i, i2):
    """([a]/[kappa]) sum_(jklq) B[ab](i j, q) B[cd](k l, q) (a_i2 b_j|c_k d_l)."""
    B1, B2 = tab.cgs(labels[a], labels[b], k)[0], tab.cgs(labels[c], labels[e], k)[0]
    out = 0.0
    for j, kk, l in itertools.product(range(d[b]), range(d[c]), range(d[e])):
        w = sum(x * y for x, y in zip(B1[i * d[b] + j], B2[kk * d[e] + l]))
        if w:
            out += w * gg[(off[a] + i2, off[b] + j, off[c] + kk, off[e] + l)]
    return d[a] / tab.dim(k) * out


def part7():
    """R28. The matrix A_ii' = sum_(jklq) B[ab](ij, q) B[cd](kl, q) (a_i' b_j|c_k d_l) is an intertwiner of the irrep of
    a, so lambda times the identity: X^kappa = ([a]/[kappa]) A_ii for any one i, A_ii' = 0 for i != i'. This needs the
    sum over all quartets. The skeleton of G gives a matrix that is not A (only its trace is right); the skeleton of
    the subgroup H that fixes the component i (D^a(s) e_i = e_i) does give A_ii. And the atom of the first label can
    be fixed: X^kappa = sum over the sets of equivalent atoms of (their number) times X^kappa with the first shell
    cut to one atom of the set."""
    t0 = time.time()
    t = S.load_group("Td")
    ops = t["group"]["operations"]
    gens = C.generators(t)
    basis, nuc, blocks = ch4p()
    n = len(basis)
    ints = G.integrals(basis, nuc)
    h, g = ints[1], ints[2]
    rhos = C.matrices(basis, ints[0], ops)
    perms = [B.block_perm(R, blocks) for R in rhos]
    nb = len(blocks)
    shells = C.symmetry_orbitals("CH4+p Td", [rhos[x] for x in gens], C.point_tau(t, gens), ints,
                                 {"A1": 4, "E": 1, "T1": 1, "T2": 4})
    tab = S.Grp(t)
    labels = [x for x, _ in shells]
    N = len(shells)
    d = [tab.dim(x) for x in labels]
    cols = [(x, I.transpose(f)) for x, f in shells]
    _, gall, off = O.transform(h, g, cols)
    _, X, _ = O.reduced(h, gall, labels, off, tab)

    def I4(Q0):
        return {loc: g[blocks[Q0[0]][loc[0]]][blocks[Q0[1]][loc[1]]][blocks[Q0[2]][loc[2]]][blocks[Q0[3]][loc[3]]]
                for loc in itertools.product(*[range(len(blocks[x])) for x in Q0])}

    def skel_ints(sel):
        reps = B.orbits([perms[k] for k in sel], nb, 4)
        _, gs, _ = O.transform(h, nested(B.skeleton(I4, blocks, reps), n), cols)
        return gs, len(reps)
    gG, nG = skel_ints(range(len(ops)))
    w_all = w_off = w_g = 0.0
    cnt = 0
    for (a, b, c, e, k), x in X.items():
        for i in range(d[a]):
            cnt += 1
            w_all = max(w_all, abs(fixed_first(gall, tab, labels, d, off, a, b, c, e, k, i, i) - x))
            w_g = max(w_g, abs(fixed_first(gG, tab, labels, d, off, a, b, c, e, k, i, i) - x))
            for i2 in range(d[a]):
                if i2 != i:
                    w_off = max(w_off, abs(fixed_first(gall, tab, labels, d, off, a, b, c, e, k, i, i2)))
    check("7 one component i, all integrals: X^kappa = ([a]/[kappa]) A_ii", w_all < 1e-10, f"{w_all}")
    check("7 one component, all integrals: A_ii' = 0 for i != i'", w_off < 1e-10, f"{w_off}")
    check("7 one component with the skeleton of G: NOT X^kappa", w_g > 1e-2, f"{w_g}")
    mats = {r["label"]: r["matrices"] for r in t["irreps"]}
    w_h, sizes = 0.0, {}
    for lab in sorted(set(labels)):
        if tab.dim(lab) == 1:
            continue
        sel = [s for s in range(len(ops)) if abs(mats[lab][s][0][0] - 1) < 1e-9]
        gH, nH = skel_ints(sel)
        sizes[lab] = (len(sel), nH)
        check("7 |H| [a] <= |G|", len(sel) * tab.dim(lab) <= len(ops))
        for (a, b, c, e, k), x in X.items():
            if labels[a] == lab:
                w_h = max(w_h, abs(fixed_first(gH, tab, labels, d, off, a, b, c, e, k, 0, 0) - x))
    check("7 component 0 with the skeleton of H (fixes e_0): X^kappa", w_h < 1e-10, f"{w_h}")
    # the atom of the first label
    atom = [0] * n
    for bi, bl in enumerate(blocks):
        for p in bl:
            atom[p] = 0 if bi < 3 else 1 + (bi - 3) // 2
    ext, elab, src = list(cols), list(labels), []
    for a in range(N):
        f = shells[a][1]
        for orb in ([0], [1, 2, 3, 4]):
            part = [[v if atom[p] == orb[0] else 0.0 for v in row] for p, row in enumerate(f)]
            if max(abs(v) for row in part for v in row) > 1e-14:
                ext.append((labels[a], I.transpose(part)))
                elab.append(labels[a])
                src.append((len(ext) - 1, a, len(orb)))
    _, g5, off5 = O.transform(h, g, ext)
    d5 = [tab.dim(x) for x in elab]
    Xat = {}
    for e5, a, m in src:
        for (a1, b, c, e, k) in X:
            if a1 == a:
                Xat[(a, b, c, e, k)] = Xat.get((a, b, c, e, k), 0.0) + m * sum(
                    fixed_first(g5, tab, elab, d5, off5, e5, b, c, e, k, i, i) for i in range(d5[e5])) / d5[e5]
    w_at = max(abs(Xat[kk] - v) for kk, v in X.items())
    check("7 the atom of the first label fixed, times the number of equivalent atoms", w_at < 1e-10, f"{w_at}")
    print(f"  7 CH4 + p on H, {len(X)} X^kappa, {cnt} components: one component from all integrals {w_all:.1e} "
          f"(off-diagonal {w_off:.1e}); with the skeleton of G ({nG} quartets) wrong by up to {w_g:.2f}; with the "
          f"skeleton of the subgroup fixing the component (|H|, quartets: {sizes}) {w_h:.1e}; first atom fixed "
          f"{w_at:.1e}; {time.time() - t0:.0f} s")


def main():
    print("== integrals from representatives of orbits; shells of a basis set on the axis")
    part12()
    part3()
    part4()
    part5()
    part6()
    part7()
    for tag in sorted(COUNT):
        print(f"  {tag}: {COUNT[tag]}")
    print(f"FAILURES {FAIL}")
    return 1 if FAIL else 0


if __name__ == "__main__":
    sys.exit(main())
