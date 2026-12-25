"""Shells of orbitals as intertwiners (docs/SHELL_ENGINE.md, section 16; tools/lfintertwine.py; LeanFS/OrbShell.lean;
request R24). Standard library only; the integrals are from checks/gaussint.py.
 1. Generators: two elements generate T_d and O; with them alone only the scalars commute with every irrep of the table
    (real type), and nothing intertwines two different ones. The same for d/dphi and one reflection, Lambda <= 5, and
    with the inversion.
 2. Symmetry orbitals from the generators alone: CH4 (T_d, STO-3G), OH, N2 (d/dphi, reflection, inversion). The shells
    fill the space, are orthonormal, satisfy the condition for all 24 elements of T_d. Overlap, core Hamiltonian:
    h(a, d) delta_il, zero between different irreps. The only freedom: solutions in the space of one shell are +- the shell.
 3. X^kappa(ab; cd) from the integrals over the functions: the residual is zero. The molecular orbitals are found in the
    multiplicity space (eigenvectors of h(a, d)); their X from those of the symmetry orbitals by `change_two` = the X
    computed from the integrals over the molecular orbitals.
 4. CH4 with two electrons: all levels over the determinants of the functions (81 with M_S = 0) = the levels of the CSF
    matrices, each dim Gamma times.
 5. The orbitals of a program without symmetry (eigenvectors of the core Hamiltonian, every degenerate set turned by a
    random matrix): the condition solved in the space of the orbitals gives the shells. One orbital spoiled: the leak of
    the space is not zero, and the shell is not found.
 6. The nearest shells: the distance, zero for shells; no other orthonormal combination is nearer.
 7. The energy in the multiplicity space. (a) For the diagonal elements of csfme_Cinfv_Sigma+_Pi_Sigma+_Pi.json: `fock`
    against numerical derivatives under rotations of the two sigma and the two pi shells. (b) sigma^2 pi^1: the
    mean of the energies with pi_x and pi_y has no derivative in any direction that breaks the symmetry, and equal ones
    for the two components of a shell; the energy with pi_x alone has one (sigma with delta).
Usage: python checks/check_intertwiner.py
"""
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
import lfshell as S  # noqa: E402
import lflinear as LL  # noqa: E402
import lforbital as O  # noqa: E402
import lfintertwine as I  # noqa: E402
import gaussint as G  # noqa: E402
import check_shell_ham as H  # noqa: E402
import check_orbital_frame as F  # noqa: E402
import check_orbital_molecule as M  # noqa: E402

FAIL = 0
COUNT = {}


def check(tag, ok, msg=""):
    global FAIL
    COUNT[tag] = COUNT.get(tag, 0) + 1
    if not ok:
        FAIL += 1
        if FAIL < 20:
            print("  FAIL", tag, msg)


def real(A):
    return [[complex(x).real for x in r] for r in A]


def unit(n):
    return [[float(i == j) for j in range(n)] for i in range(n)]


def diff(A, B):
    return max(abs(x - y) for r, t in zip(A, B) for x, y in zip(r, t))


def generators(t):
    """The first pair of elements that generates the group of the table."""
    mul, n = t["_mul"], len(t["_mul"])
    for a, b in itertools.combinations(range(n), 2):
        have, new = {a, b}, [a, b]
        while new:
            x = new.pop()
            for y in (mul[x][a], mul[x][b]):
                if y not in have:
                    have.add(y)
                    new.append(y)
        if len(have) == n:
            return a, b
    raise ValueError("no pair generates the group")


def point_tau(t, gens):
    return {r["label"]: [real(r["matrices"][g]) for g in gens] for r in t["irreps"]}


def linear_tau(top, inversion=False):
    """{label: [d/dphi, reflection (, inversion)]} in the basis cos, sin."""
    lin = LL.Linear(inversion=inversion)
    out = {}
    for p in ("g", "u") if inversion else (None,):
        e = [[[1.0 if p == "g" else -1.0]]] if p else []
        e2 = [[[x[0][0], 0.0], [0.0, x[0][0]]] for x in e]
        out[lin.name("+", 0, p)] = [[[0.0]], [[1.0]]] + e
        out[lin.name("-", 0, p)] = [[[0.0]], [[-1.0]]] + e
        for m in range(1, top + 1):
            out[lin.name("E", m, p)] = [[[0.0, float(m)], [-float(m), 0.0]], [[1.0, 0.0], [0.0, -1.0]]] + e2
    return out


def part1():
    sets = []
    for group in ("Td", "O"):
        t = S.load_group(group)
        sets.append((group, point_tau(t, generators(t))))
    sets += [("Cinfv", linear_tau(5)), ("Dinfh", linear_tau(5, True))]
    for name, taus in sets:
        for x, y in itertools.product(taus, repeat=2):
            sol = I.intertwiners(taus[x], taus[y], unit(len(taus[x][0])))
            check("1 the generators: only scalars, nothing between different irreps", len(sol) == (x == y),
                  f"{name} {x} {y} {len(sol)}")


def image(f, A):
    """The function r -> f(A^T r) for an orthogonal 3 x 3 matrix A."""
    def mono(m):
        out = {(0, 0, 0): 1.0}
        for a in range(3):
            for _ in range(m[a]):
                new = {}
                for k, c in out.items():
                    for b in range(3):
                        if A[b][a]:
                            k2 = tuple(x + (i == b) for i, x in enumerate(k))
                            new[k2] = new.get(k2, 0.0) + c * A[b][a]
                out = new
        return out
    return f.mapped(mono, [sum(A[i][j] * f.z[j] for j in range(3)) for i in range(3)])


def matrices(basis, Sm, ops):
    """rho(s) on the functions, column q the image of chi_q, and a test that the space is closed."""
    Si = G.inverse(Sm)
    out = []
    for A in ops:
        im = [image(f, A) for f in basis]
        R = I.mm(Si, [[G.overlap(p, q) for q in im] for p in basis])
        check("2 the space of the functions is closed", diff(I.mm(I.transpose(R), I.mm(Sm, R)), Sm) < 1e-10)
        out.append(R)
    return out


def ch4():
    c = G.contraction
    d = 1.083 / 0.52917721092 / math.sqrt(3)
    C1S = [(71.6168370, 0.15432897), (13.0450960, 0.53532814), (3.5305122, 0.44463454)]
    CE = (2.9412494, 0.6834831, 0.2222899)
    hs = [(d, d, d), (d, -d, -d), (-d, d, -d), (-d, -d, d)]
    basis = ([G.Gauss(0.0, M.S0, c(0, C1S)), G.Gauss(0.0, M.S0, c(0, list(zip(CE, M.O2S))))]
             + [G.Gauss(0.0, m, c(1, list(zip(CE, M.O2P)))) for m in M.P] + [G.Gauss(z, M.S0, c(0, M.H1S)) for z in hs])
    return basis, [(6, 0.0)] + [(1, z) for z in hs]


def n2():
    c = G.contraction
    z = 1.098 / 0.52917721092 / 2
    N1S = [(99.1061690, 0.15432897), (18.0523120, 0.53532814), (4.8856602, 0.44463454)]
    NE = (3.7804559, 0.8784966, 0.2857144)
    basis = []
    for x in (z, -z):
        basis += [G.Gauss(x, M.S0, c(0, N1S)), G.Gauss(x, M.S0, c(0, list(zip(NE, M.O2S))))]
        basis += [G.Gauss(x, m, c(1, list(zip(NE, M.O2P)))) for m in M.P]
    return basis, [(7, z), (7, -z)]


def symmetry_orbitals(name, rho, taus, ints, want):
    """The shells of all irreps: [(label, F)], with the tests of part 2."""
    Sm, h = ints[0], ints[1]
    shells = []
    for x, tau in taus.items():
        shells += [(x, f) for f in I.intertwiners(rho, tau, Sm)]
    count = {}
    for x, _ in shells:
        count[x] = count.get(x, 0) + 1
    check("2 the shells", count == want, f"{name} {count}")
    check("2 they fill the space", sum(len(f[0]) for _, f in shells) == len(Sm), name)
    for (a, (x, f)), (b, (y, g)) in itertools.product(enumerate(shells), repeat=2):
        for A, v in ((Sm, float(a == b)), (h, I.reduce_one(f, g, h) if x == y else 0.0)):
            B = I.mm(I.transpose(f), I.mm(A, g))
            E = [[v * (i == j and x == y) for j in range(len(g[0]))] for i in range(len(f[0]))]
            check("2 overlap and h: h(a, d) delta_il, zero between irreps", diff(B, E) < 1e-9, f"{name} {x} {y}")
    for x, f in shells:                    # the condition solved in the space of one shell
        P = I.mm(I.transpose(f), Sm)
        sol = I.intertwiners([I.mm(P, I.mm(R, f)) for R in rho], taus[x], unit(len(f[0])))
        check("2 one shell: the freedom is a sign", len(sol) == 1 and
              min(diff(sol[0], [[s * v for v in r] for r in unit(len(f[0]))]) for s in (1, -1)) < 1e-9, f"{name} {x}")
    print(f"  2 {name}: " + ", ".join(f"{k} {x}" for x, k in count.items()))
    return shells


def over_shells(shells, ints, tab):
    """(h, X, residual) from the integrals over the functions."""
    cols = [(x, I.transpose(f)) for x, f in shells]
    h, g, off = O.transform(ints[1], ints[2], cols)
    labels = [x for x, _ in shells]
    hr, X, res = O.reduced(h, g, labels, off, tab)
    return hr, X, res, h, g


def part3(name, shells, ints, tab, rng):
    """Molecular orbitals in the multiplicity space; returns (h, X) over them and the shells."""
    hr, X, res, _, _ = over_shells(shells, ints, tab)
    check("3 symmetry orbitals: the residual is zero", res < 1e-10, f"{name} {res}")
    C, new = {}, []
    for x in dict.fromkeys(x for x, _ in shells):
        idx = [a for a, (y, _) in enumerate(shells) if y == x]
        w, V = G.jacobi([[hr[(a, b)] for b in idx] for a in idx])
        order = sorted(range(len(w)), key=lambda k: w[k])
        Cx = [[V[k][m] for k in order] for m in range(len(idx))]
        for a, f in enumerate(I.combine([shells[m][1] for m in idx], Cx)):
            for m, r in zip(idx, Cx):
                C[(m, len(new))] = r[a]
            new.append((x, f))
    h2, X2 = I.change_one(hr, C), I.change_two(X, C)
    h3, X3, res, hm, gm = over_shells(new, ints, tab)
    check("3 molecular orbitals: the residual is zero", res < 1e-10, f"{name} {res}")
    w1 = max(abs(h2.get(k, 0.0) - v) for k, v in h3.items())
    w2 = max(abs(X2.get(k, 0.0) - v) for k, v in X3.items())
    check("3 h(a, d), X^kappa by the change of shells alone", w1 < 1e-9 and w2 < 1e-9, f"{name} {w1} {w2}")
    check("3 not trivial", sum(abs(v) > 1e-3 for v in X3.values()) > 20 and len(C) > len(new))
    print(f"  3 {name}: {len(X3)} X^kappa(ab; cd) of the molecular orbitals from those of the symmetry orbitals, "
          f"largest difference {max(w1, w2):.1e}")
    return new, h3, X3, hm, gm


def part4(new, hr, X, hm, gm):
    nel = 2
    lev = F.ci_levels(hm, gm, nel)
    sp = S.Space(S.load_group("Td"), [x for x, _ in new])
    terms = H.hamiltonian_terms(sp, hr, X)
    have, sectors = [], []
    for Gam in sp.G.labels:
        for S2 in (0, 2):
            cs = [c for c, _ in H.csfs(sp, nel, Gam, S2)]
            if cs:
                A = [[sum(c * H.chain_reduced(sp, "Td", per, b, k) for c, per in terms) for k in cs] for b in cs]
                e = G.jacobi(A)[0]
                have += [v for v in e for _ in range(sp.G.dim(Gam))]
                sectors.append(f"{len(cs)} {S2 + 1}{Gam}")
    have.sort()
    w = max(abs(a - b) for a, b in zip(have, lev)) if len(have) == len(lev) else 1.0
    check("4 CH4, two electrons: all levels", w < 1e-9, f"{len(have)} {len(lev)} {w}")
    print(f"  4 CH4, 2 electrons: {len(lev)} levels, CSFs " + ", ".join(sectors) + f"; largest difference {w:.1e}")


def random_orthogonal(n, rng):
    Q = []
    while len(Q) < n:
        v = [rng.gauss(0, 1) for _ in range(n)]
        for _ in range(2):
            for q in Q:
                c = sum(a * b for a, b in zip(q, v))
                v = [a - c * b for a, b in zip(v, q)]
        nrm = math.sqrt(sum(a * a for a in v))
        Q.append([a / nrm for a in v])
    return Q


def part5(name, rho, taus, ints, want, rng):
    Sm, h = ints[0], ints[1]
    C = M.orbitals(Sm, h)                                         # rows
    e = [M.sandwich([c], h)[0][0] for c in C]
    k = 0
    turned = 0
    big = None
    while k < len(C):
        j = k
        while j < len(C) and abs(e[j] - e[k]) < 1e-8:
            j += 1
        if j - k > 1:
            C[k:j] = I.mm(random_orthogonal(j - k, rng), C[k:j])
            turned += 1
            big = (k, j)
        k = j
    check("5 there are degenerate sets", turned > 0, name)

    def inside(C):
        """The matrices of the generators between the orbitals, and the leak."""
        out, leak = [], 0.0
        for R in rho:
            RC = I.mm(R, I.transpose(C))                          # columns: images
            A = I.mm(I.mm(C, Sm), RC)
            full = I.mm(I.transpose(RC), I.mm(Sm, RC))
            leak = max(leak, max(abs(full[p][p] - sum(A[q][p] ** 2 for q in range(len(C)))) for p in range(len(C))))
            out.append(A)
        return out, math.sqrt(leak)
    A, leak = inside(C)
    count, hmax = {}, 0.0
    hm = M.sandwich(C, h)
    for x, tau in taus.items():
        sol = I.intertwiners(A, tau, unit(len(C)))
        if sol:
            count[x] = len(sol)
        for f in sol:
            v = I.reduce_one(f, f, hm)
            hmax = max(hmax, diff(I.mm(I.transpose(f), I.mm(hm, f)),
                                  [[v * (i == j) for j in range(len(tau[0]))] for i in range(len(tau[0]))]))
    check("5 the shells in the space of the program's orbitals", count == want and hmax < 1e-9 and leak < 1e-6,
          f"{name} {count} {hmax} {leak}")
    # the degenerate set alone, one orbital mixed with a foreign one
    k, j = big
    far = next(p for p in range(len(C)) if not k <= p < j)
    a = 0.05
    part = C[k:j]
    A, leak = inside(part)
    good = sum(len(I.intertwiners(A, t, unit(j - k))) for t in taus.values())
    part = [[math.cos(a) * x + math.sin(a) * y for x, y in zip(C[k], C[far])]] + C[k + 1:j]
    A, leak2 = inside(part)
    bad = sum(len(I.intertwiners(A, t, unit(j - k))) for t in taus.values() if len(t[0]) == j - k)
    check("5 one degenerate set: closed; spoiled: the leak shows it and no shell is found",
          good == 1 and leak < 1e-6 and leak2 > 1e-2 and bad == 0, f"{name} {good} {leak} {leak2} {bad}")
    print(f"  5 {name}: {turned} degenerate sets turned, shells found; one orbital spoiled by {a}: leak {leak2:.1e}")


def part6(shells, Sm, rng):
    for x in dict.fromkeys(x for x, _ in shells):
        Fs = [f for y, f in shells if y == x]
        if len(Fs) < 2:
            continue
        n, d = len(Sm), len(Fs[0][0])
        C, dist = I.shell_part(Fs, Fs[0], Sm)
        check("6 the distance of a shell is zero", dist < 1e-7 and abs(C[0] - 1) < 1e-10)
        m = len(Fs) - 1                                            # m sets near the first m shells
        f0s = [[[v + 0.05 * rng.gauss(0, 1) for v in r] for r in f] for f in Fs[:m]]
        C, dist = I.nearest_shells(Fs, f0s, Sm)
        one = I.mm(I.transpose(C), C)
        check("6 the nearest shells are orthonormal", diff(one, unit(m)) < 1e-12)
        check("6 the distance is not zero", min(dist) > 1e-3)

        def total(C):
            s = 0.0
            for f, g in zip(f0s, I.combine(Fs, C)):
                r = [[a - b for a, b in zip(u, v)] for u, v in zip(f, g)]
                s += I.overlap(r, r, Sm)
            return s
        best = total(C)
        for _ in range(40):
            eps = rng.choice((1e-3, 0.1, 1.0))
            Q = [list(r) for r in C]
            for a, b in itertools.combinations(range(len(Fs)), 2):
                t = eps * rng.gauss(0, 1)
                Q[a], Q[b] = ([math.cos(t) * u - math.sin(t) * v for u, v in zip(Q[a], Q[b])],
                              [math.sin(t) * u + math.cos(t) * v for u, v in zip(Q[a], Q[b])])
            check("6 no other orthonormal combination is nearer", total(Q) >= best - 1e-12)


def part7a():
    t = json.load(open(os.path.join(ROOT, "tables", "lf", "csfme_Cinfv_Sigma+_Pi_Sigma+_Pi.json"), encoding="utf-8"))
    lab = {k: s["gamma"] for k, s in enumerate(t["shells"])}
    grp = S.Grp(S.load_group("Cinfv"))
    h, X = {}, {}
    for a, d, v in t["integrals"]["h"]:
        h[(a, d)] = h[(d, a)] = v
    for a, b, c, d, k, v in t["integrals"]["X"]:
        s1, s2 = S.swap_sign(grp, lab[a], lab[b], k), S.swap_sign(grp, lab[c], lab[d], k)
        for (p, q, x), (r, s, y) in itertools.product([(a, b, 1), (b, a, s1)], [(c, d, 1), (d, c, s2)]):
            X[(p, q, r, s, k)] = X[(r, s, p, q, k)] = x * y * v
    worst = 0.0
    for sec in t["sectors"]:
        for pr in sec["pairs"]:
            if pr["bra"] != pr["ket"]:
                continue
            gh = {(a, d): v for a, d, v, _ in pr["h"]}
            gX = {(a, b, c, d, k): v for a, b, c, d, k, v, _ in pr["X"]}
            check("7a the energy = H of the table", abs(I.energy(gh, gX, h, X) - pr["H"]) < 1e-9)
            f = I.fock(gh, gX, h, X, lab)
            for a, b in ((0, 2), (1, 3)):
                def e(th):
                    C = {(k, k): 1.0 for k in lab}
                    C[(a, a)] = C[(b, b)] = math.cos(th)
                    C[(b, a)], C[(a, b)] = math.sin(th), -math.sin(th)
                    return I.energy(gh, gX, I.change_one(h, C), I.change_two(X, C))
                num = (8 * (e(1e-3) - e(-1e-3)) - (e(2e-3) - e(-2e-3))) / 12e-3
                worst = max(worst, abs(num - (f[(b, a)] - f[(a, b)])))
                check("7a dE/dtheta = F(b, a) - F(a, b)", abs(num - (f[(b, a)] - f[(a, b)])) < 1e-8, f"{num}")
    print(f"  7a dE/dtheta = F(b, a) - F(a, b): largest difference {worst:.1e}")


def part7b():
    ints = G.integrals(M.spd_basis(), [(4, 0.0), (1, 1.7)])
    C = M.orbitals(ints[0], ints[1])
    sh, labels, _, _, _, (h, g, _, _, _) = M.apply_rule(C, ints)
    h, g, off = O.transform(h, g, sh)
    n = len(h)
    comp = [(a, i) for a, (_, cols) in enumerate(sh) for i in range(len(cols))]
    s0, p0 = labels.index("Sigma+"), labels.index("Pi")

    def det(U, i):
        """The energy of sigma^2 pi_i, orbitals = the columns of U."""
        up = [[row[off[s0]] for row in U], [row[off[p0] + i] for row in U]]
        occ = [(up[0], 0), (up[1], 0), (up[0], 1)]
        nz = [[p for p in range(n) if v[p]] for v, _ in occ]
        e = sum(v[p] * v[q] * h[p][q] for (v, _), z in zip(occ, nz) for p in z for q in z)
        for (v, s), z in zip(occ, nz):
            for (w, t), y in zip(occ, nz):
                for p, q, r, u in itertools.product(z, z, y, y):
                    x = g[(p, q, r, u)] - (g[(p, u, r, q)] if s == t else 0.0)
                    e += 0.5 * v[p] * v[q] * w[r] * w[u] * x
        return e

    def slope(p, q, i):
        out = []
        for th in (1e-3, -1e-3, 2e-3, -2e-3):
            U = unit(n)
            U[p][p] = U[q][q] = math.cos(th)
            U[q][p], U[p][q] = math.sin(th), -math.sin(th)
            out.append(det(U, i))
        return (8 * (out[0] - out[1]) - (out[2] - out[3])) / 12e-3
    breaks, single, sym = 0.0, 0.0, {}
    for p, q in itertools.combinations(range(n), 2):
        x, y = slope(p, q, 0), slope(p, q, 1)
        (a, i), (b, j) = comp[p], comp[q]
        if labels[a] == labels[b] and i == j and a != b:
            sym.setdefault((a, b), []).append((x + y) / 2)
        else:
            breaks = max(breaks, abs(x + y) / 2)
            if {labels[a], labels[b]} == {"Sigma+", "Delta"}:
                single = max(single, abs(x))
    check("7b the mean energy: no derivative that breaks the symmetry", breaks < 1e-8, f"{breaks}")
    check("7b the mean energy: equal derivatives for the components", all(max(v) - min(v) < 1e-8 for v in sym.values()))
    check("7b the mean energy: the symmetric derivatives are not all zero", max(abs(v[0]) for v in sym.values()) > 1e-3)
    check("7b control: pi_x alone has a derivative sigma to delta", single > 1e-3, f"{single}")
    print(f"  7b sigma^2 pi^1: derivatives that break the symmetry: mean energy {breaks:.1e}, with pi_x alone "
          f"{single:.1e}")


def main():
    rng = random.Random(2412)
    print("== shells of orbitals as intertwiners")
    part1()
    t = S.load_group("Td")
    gens = generators(t)
    taus = point_tau(t, gens)
    basis, nuc = ch4()
    ints = G.integrals(basis, nuc)
    ops = t["group"]["operations"]
    rho = matrices(basis, ints[0], [ops[g] for g in gens])
    want = {"A1": 3, "T2": 2}
    sh = symmetry_orbitals("CH4 Td", rho, taus, ints, want)
    allr = matrices(basis, ints[0], ops)
    for x, f in sh:
        for g, R in enumerate(allr):
            tau = real(t["_irrep"][x]["matrices"][g])
            check("2 the condition for all elements", diff(I.mm(R, f), I.mm(f, tau)) < 1e-9, f"{x} {g}")
    new, hr, X, hm, gm = part3("CH4", sh, ints, S.Grp(t), rng)
    part4(new, hr, X, hm, gm)
    part5("CH4", rho, taus, ints, want, rng)
    part6(sh, ints[0], rng)

    refl, inv = [[1.0, 0, 0], [0, -1.0, 0], [0, 0, 1.0]], [[-1.0, 0, 0], [0, -1.0, 0], [0, 0, -1.0]]
    for name, (basis, nuc), taus, ops, want, tab in (
            ("OH", (M.oh_basis(), [(8, 0.0), (1, M.R_OH)]), linear_tau(3), [refl], {"Sigma+": 4, "Pi": 1}, LL.Linear()),
            ("N2", n2(), linear_tau(3, True), [refl, inv], {"Sigmag+": 3, "Sigmau+": 3, "Pig": 1, "Piu": 1},
             LL.Linear(inversion=True))):
        ints = G.integrals(basis, nuc)
        rho = [I.mm(G.inverse(ints[0]), ints[3])] + matrices(basis, ints[0], ops)
        sh = symmetry_orbitals(name, rho, taus, ints, want)
        part3(name, sh, ints, tab, rng)
        part5(name, rho, taus, ints, want, rng)
        part6(sh, ints[0], rng)
    part7a()
    part7b()
    for tag in sorted(COUNT):
        print(f"  {tag}: {COUNT[tag]}")
    print(f"FAILURES {FAIL}")
    return 1 if FAIL else 0


if __name__ == "__main__":
    sys.exit(main())
