"""The orbitals of an integral program in the basis of the tables, for linear molecules (docs/SHELL_ENGINE.md,
section 15; tools/lforbital.py; request R22, item 1). Standard library only.

The orbitals are functions f_k(rho, z) cos(Lambda phi), f_k sin(Lambda phi). The integrals over phi are done on a
grid (exact for trigonometric polynomials), the integrals over rho, z are random numbers with the symmetries of an
axially symmetric interaction 1/r12 = sum_m K_m(rho1, z1, rho2, z2) cos m(phi1 - phi2). No coupling coefficient enters
the integrals.
 1. The functions (cos, sin) are the basis of the tables: a rotation and the reflections act on them by the matrices of
    Cinfv.json (`lflinear.rep`), D = d/dphi as in the rule; the products of the functions are the couplings.
 2. The integrals over the functions are given by h(a, d), X^kappa(ab; cd) (residual zero).
 3. Orbitals as a program may give them (any order, any signs, the odd orbitals of one Lambda mixed among themselves):
    `linear_shells` finds the shells; the residual is zero and h(a, d), X are the original ones up to one sign for each
    shell; also with D -> -D, and with the reflection in another plane (the same for all shells). Sets with a missing or
    a spoiled component are refused; a missing s only if <-D^2> of the full basis is given: without it the c is taken
    for a sigma orbital.
 4. What goes wrong without the rule: the sign of one s changed. With the shells sigma, pi, delta the residual shows it.
    With pi and delta alone it does NOT: every integral still has the right symmetry, but X^Pi and X^Phi of (pi delta|
    pi delta) are exchanged, so the states get wrong labels.
 5. The whole path: tr H, tr H^2, tr H^3 over the determinants of the program's own orbitals with M_S = 1/2 = the sum
    of dim Gamma tr(..) over the CSF matrices of all (Gamma, S), computed with the formulas of sections 4 to 6 from the
    reduced integrals of the rule.
 6. C_inf_v -> C2v, D_inf_h -> D2h: the irrep of c and of s (the table of section 15) from the characters.
 7. Integrals that have not exactly the symmetry (a perturbation of size eps added). The integrals rebuilt from h(a, d),
    X^kappa are their average over the group (24 rotations and the reflection, acting by the matrices of the tables).
    With dh, dg the differences: every level moves by at most N |dh| + N (N - 1)/2 |dg| (Frobenius norms); the lowest
    level of the averaged H is not below that of H; the centre of the two levels of a multiplet with Lambda > 0, and a
    Sigma level, move only in the second order in eps; the two levels of a multiplet split in the first order.
Usage: python checks/check_orbital_frame.py
"""
import itertools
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
import check_shell_ham as H  # noqa: E402
from gaussint import jacobi  # noqa: E402

FAIL = 0
COUNT = {}


def check(tag, ok, msg=""):
    global FAIL
    COUNT[tag] = COUNT.get(tag, 0) + 1
    if not ok:
        FAIL += 1
        if FAIL < 20:
            print("  FAIL", tag, msg)


NG = 48                                       # grid in phi, exact up to harmonics of order NG - 1
PHI = [2 * math.pi * k / NG for k in range(NG)]
W = 2 * math.pi / NG


def functions(lams):
    """[(shell, component, Lambda, function of phi)], normalized in phi."""
    out = []
    for k, lam in enumerate(lams):
        if lam == 0:
            out.append((k, 0, 0, lambda p: 1 / math.sqrt(2 * math.pi)))
        else:
            out.append((k, 0, lam, lambda p, m=lam: math.cos(m * p) / math.sqrt(math.pi)))
            out.append((k, 1, lam, lambda p, m=lam: math.sin(m * p) / math.sqrt(math.pi)))
    return out


def model(lams, pars, rng):
    """(h, g, D, refl, parity) over the functions, the orbitals orthonormal (f_k orthonormal for equal Lambda, parity).
    pars: 'g'/'u' for each shell or None."""
    fs = functions(lams)
    n, N = len(fs), len(lams)
    val = [[f(p) for p in PHI] for _, _, _, f in fs]
    top = 2 * max(lams)
    odd = [0 if pars is None or p == "g" else 1 for p in (pars or ["g"] * N)]
    R = {}

    def radial(m, a, b, c, d):
        if (odd[a] + odd[b] + odd[c] + odd[d]) % 2:
            return 0.0                        # an odd integrand under the inversion
        ab, cd = tuple(sorted((a, b))), tuple(sorted((c, d)))
        key = (m,) + tuple(sorted((ab, cd)))
        if key not in R:
            R[key] = rng.uniform(-1, 1)
        return R[key]
    four = {}
    for p in range(n):
        for q in range(n):
            pr = [x * y for x, y in zip(val[p], val[q])]
            four[(p, q)] = [(W * sum(v * math.cos(m * t) for v, t in zip(pr, PHI)),
                             W * sum(v * math.sin(m * t) for v, t in zip(pr, PHI))) for m in range(top + 1)]
    g = [[[[sum(radial(m, fs[p][0], fs[q][0], fs[r][0], fs[s][0])
                * (four[(p, q)][m][0] * four[(r, s)][m][0] + four[(p, q)][m][1] * four[(r, s)][m][1])
                for m in range(top + 1)) for s in range(n)] for r in range(n)] for q in range(n)] for p in range(n)]
    e = {}
    for a in range(N):
        for b in range(a + 1):
            e[(a, b)] = e[(b, a)] = rng.uniform(-1, 1)
    same = [[abs(W * sum(x * y for x, y in zip(val[p], val[q]))) > 0.5 and odd[fs[p][0]] == odd[fs[q][0]]
             for q in range(n)] for p in range(n)]
    h = [[e[(fs[p][0], fs[q][0])] if same[p][q] else 0.0 for q in range(n)] for p in range(n)]
    # D = d/dphi between orbitals of the same f
    der = []
    for k, c, lam, f in fs:
        if lam == 0:
            der.append([0.0] * NG)
        elif c == 0:
            der.append([-lam * math.sin(lam * t) / math.sqrt(math.pi) for t in PHI])
        else:
            der.append([lam * math.cos(lam * t) / math.sqrt(math.pi) for t in PHI])
    D = [[W * sum(x * y for x, y in zip(val[p], der[q])) if fs[p][0] == fs[q][0] else 0.0 for q in range(n)]
         for p in range(n)]
    refl = [1 if c == 0 else -1 for _, c, _, _ in fs]
    parity = None if pars is None else [pars[k] for k, _, _, _ in fs]
    return h, g, D, refl, parity


def change(T, h, g, D):
    """The matrices in the orbitals sum_p T[a][p] (orbital p)."""
    n, m = len(h), len(T)
    nz = [[p for p in range(n) if abs(T[a][p]) > 1e-15] for a in range(m)]

    def two(M):
        return [[sum(T[a][p] * M[p][q] * T[b][q] for p in nz[a] for q in nz[b]) for b in range(m)] for a in range(m)]
    g2 = [[[[sum(T[a][p] * T[b][q] * T[c][r] * T[d][s] * g[p][q][r][s]
                 for p in nz[a] for q in nz[b] for r in nz[c] for s in nz[d])
             for d in range(m)] for c in range(m)] for b in range(m)] for a in range(m)]
    return two(h), g2, two(D)


def part1():
    lin = LL.Linear()
    for lam in range(1, 7):
        x = lin.name("E", lam)
        f = [lambda p: math.cos(lam * p), lambda p: math.sin(lam * p)]
        for k in range(5):
            al = 0.3 + 0.7 * k
            for refl in (False, True):
                M = lin.rep(x, al, refl)              # columns: the images of c, s; the rotation first
                for p in PHI[:7]:
                    q = (-p if refl else p) - al
                    for j in range(2):
                        check("1 rotations and reflections of the functions",
                              abs(f[j](q) - sum(f[i](p) * M[i][j] for i in range(2))) < 1e-12)
    t = S.Grp(S.load_group("Cinfv"))
    nm = [(0, "Sigma+")] + [(i, lin.name("E", i)) for i in range(1, 5)]
    for (a, x), (b, y) in itertools.product(nm, repeat=2):
        for z in t.products(x, y):
            c = lin.lam(z)
            B = t.cgs(x, y, z)[0]
            fx = [lambda p: math.cos(a * p), lambda p: math.sin(a * p)][:t.dim(x)]
            fy = [lambda p: math.cos(b * p), lambda p: math.sin(b * p)][:t.dim(y)]
            fz = [lambda p: math.cos(c * p), lambda p: math.sin(c * p)][:t.dim(z)]
            for k in range(t.dim(z)):
                vals = [sum(B[i * len(fy) + j][k] * fx[i](p) * fy[j](p) for i in range(len(fx)) for j in range(len(fy)))
                        for p in PHI]
                if z == "Sigma-":
                    check("1 the product of the functions coupled to Sigma- is zero", max(map(abs, vals)) < 1e-12)
                    continue
                want = 1.0 if 0 in (a, b) else math.sqrt(0.5)
                check("1 the products of the functions are the couplings",
                      max(abs(v - want * fz[k](p)) for v, p in zip(vals, PHI)) < 1e-12, f"{x} {y} {z}")


def scramble(refl, lams_of, par, rng, mix=True):
    """The orbitals of a "program": the odd orbitals of one (Lambda, parity) mixed by a rotation, then any order and
    any signs. (rows: new orbitals in the old ones)."""
    n = len(refl)
    T = [[1.0 if p == q else 0.0 for q in range(n)] for p in range(n)]
    if mix:
        groups = {}
        for p in range(n):
            if refl[p] < 0:
                groups.setdefault((lams_of[p], par[p] if par else None), []).append(p)
        for ps in groups.values():
            for p, q in itertools.combinations(ps, 2):
                a = rng.uniform(0, 6)
                for k in range(n):
                    x, y = T[p][k], T[q][k]
                    T[p][k], T[q][k] = math.cos(a) * x - math.sin(a) * y, math.sin(a) * x + math.cos(a) * y
    order = list(range(n))
    rng.shuffle(order)
    signs = [rng.choice((-1.0, 1.0)) for _ in order]
    return [[v * s for v in T[p]] for p, s in zip(order, signs)], order


SETS = [("sigma pi delta", [0, 1, 2], None), ("pi delta", [1, 2], None), ("sigma pi pi' phi", [0, 1, 1, 3], None),
        ("sigma_g pi_u pi_g", [0, 1, 1], ["g", "u", "g"]),
        ("sigma_g sigma_u pi_u delta_g", [0, 0, 1, 2], ["g", "u", "u", "g"])]


def parts23(rng):
    for name, lams, pars in SETS:
        h, g, D, refl, par = model(lams, pars, rng)
        lin = LL.Linear(inversion=pars is not None)
        labels = [lin.name("+" if m == 0 else "E", m, pars[k] if pars else None) for k, m in enumerate(lams)]
        sh0 = O.linear_shells(D, refl, par)
        check("2 the shells of the functions", [x for x, _ in sh0] == labels, name)
        h0, g0, off = O.transform(h, g, sh0)
        hred, X, res = O.reduced(h0, g0, labels, off, lin)
        check("2 h(a, d), X^kappa(ab; cd) give all integrals", res < 1e-12, f"{name} {res}")
        check("2 they are not trivial", sum(abs(v) > 1e-3 for v in X.values()) > 10)
        lam_of = [m for m in lams for _ in range(1 if m == 0 else 2)]
        for trial in range(6):
            T, order = scramble(refl, lam_of, par, rng, mix=trial != 0)
            h1, g1, D1 = change(T, h, g, D)
            r1 = [refl[p] for p in order]
            p1 = [par[p] for p in order] if par else None
            if trial == 2:                                   # the sign of D does not matter
                D1 = [[-v for v in row] for row in D1]
            sh = O.linear_shells(D1, r1, p1)
            lab1 = [x for x, _ in sh]
            check("3 the shells found", sorted(lab1) == sorted(labels), f"{name} {lab1}")
            h2, g2, o2 = O.transform(h1, g1, sh)
            hr, X1, res = O.reduced(h2, g2, lab1, o2, lin)
            check("3 the residual is zero", res < 1e-11, f"{name} {res}")
            # which original shell each one is, and its sign: from the even orbital
            which = []
            for _, cols in sh:
                p = next(i for i, v in enumerate(cols[0]) if v)
                q = next(k for k in range(len(refl)) if abs(T[p][k]) > 0.5)
                k = next(k for k in range(len(lams)) if off[k] == q)
                which.append((k, T[p][q]))
            ok = all(abs(v - which[a][1] * which[d][1] * hred[(which[a][0], which[d][0])]) < 1e-11
                     for (a, d), v in hr.items())
            check("3 h(a, d) up to one sign for each shell", ok, name)
            for (a, b, c, d, k), v in X1.items():
                sg = math.prod(which[i][1] for i in (a, b, c, d))
                w = X[(which[a][0], which[b][0], which[c][0], which[d][0], k)]
                check("3 X^kappa(ab; cd) up to one sign for each shell", abs(v - sg * w) < 1e-11, f"{name} {v} {w}")
        # the reflection in the plane phi = pi/2 (yz): the roles of the orbitals are then other ones, for all shells
        r2 = [s * (-1) ** m for s, m in zip(refl, lam_of)]
        sh = O.linear_shells(D, r2, par)
        h2, g2, o2 = O.transform(h, g, sh)
        lab2 = [x for x, _ in sh]
        _, X2, res = O.reduced(h2, g2, lab2, o2, lin)
        check("3 another plane for all shells: the residual is zero", res < 1e-11, name)
        if lab2 == labels:
            check("3 another plane for all shells: |X| the same",
                  all(abs(abs(v) - abs(X[k])) < 1e-11 for k, v in X2.items()), name)
        # refused: one component missing
        n = len(refl)
        l2 = [float(m * m) for m in lam_of]
        check("3 with <-D^2> the same shells", O.linear_shells(D, refl, par, l2) == sh0, name)

        def refused(keep, with_l2):
            try:
                O.linear_shells([[D[p][q] for q in keep] for p in keep], [refl[p] for p in keep],
                                [par[p] for p in keep] if par else None, [l2[p] for p in keep] if with_l2 else None)
                return False
            except O.NotClosed:
                return True
        no_s = [p for p in range(n) if p != next(q for q in range(n) if refl[q] < 0)]
        no_c = [p for p in range(n) if p != next(q for q in range(n) if refl[q] > 0 and lam_of[q])]
        check("3 a missing c is refused", refused(no_c, False) and refused(no_c, True), name)
        check("3 a missing s is refused with <-D^2>, not without",
              refused(no_s, True) and not refused(no_s, False), name)
    # a spoiled s: pi and pi', of the odd orbitals one combination kept (two components of different f)
    _, _, D, refl, _ = model([1, 1], None, rng)
    a = 0.4
    D1 = change([[1.0, 0.0, 0.0, 0.0], [0.0, math.cos(a), 0.0, math.sin(a)]], [[0.0] * 4] * 4,
                [[[[0.0] * 4] * 4] * 4] * 4, D)[2]
    try:
        O.linear_shells(D1, [1, -1])
        check("3 components of different f are refused", False)
    except O.NotClosed:
        check("3 components of different f are refused", True)


def part4(rng):
    lin = LL.Linear()
    for name, lams, seen in (("sigma pi delta", [0, 1, 2], True), ("pi delta", [1, 2], False)):
        h, g, D, refl, _ = model(lams, None, rng)
        labels = [lin.name("+" if m == 0 else "E", m) for m in lams]
        sh = O.linear_shells(D, refl)
        h0, g0, off = O.transform(h, g, sh)
        _, X, _ = O.reduced(h0, g0, labels, off, lin)
        bad = [(x, [c if i == 0 or x != "Delta" else [-v for v in c] for i, c in enumerate(cols)]) for x, cols in sh]
        h1, g1, off = O.transform(h, g, bad)
        _, X1, res = O.reduced(h1, g1, labels, off, lin)
        check("4 control: the wrong sign of one s", (res > 1e-2) == seen, f"{name} {res}")
        print(f"  4 {name}: the sign of s of the delta shell changed: residual {res:.1e}")
        if not seen:
            a, b = X[(0, 1, 0, 1, "Pi")], X[(0, 1, 0, 1, "Phi")]
            a1, b1 = X1[(0, 1, 0, 1, "Pi")], X1[(0, 1, 0, 1, "Phi")]
            check("4 pi delta alone: X^Pi and X^Phi exchanged, not seen in the residual",
                  res < 1e-12 and abs(a - b1) < 1e-12 and abs(b - a1) < 1e-12 and abs(a - b) > 1e-2,
                  f"{a} {b} {a1} {b1}")


def matmul(A, B):
    return [[sum(x * y for x, y in zip(r, c)) for c in zip(*B)] for r in A]


def traces(M):
    M2 = matmul(M, M)
    return [sum(M[i][i] for i in range(len(M))), sum(M2[i][i] for i in range(len(M))),
            sum(M2[i][j] * M[j][i] for i in range(len(M)) for j in range(len(M)))]


def part5(rng):
    lams, nel = [0, 1, 2], 3
    h, g, D, refl, _ = model(lams, None, rng)
    T, order = scramble(refl, [0, 1, 1, 2, 2], None, rng)
    h, g, D = change(T, h, g, D)
    refl = [refl[p] for p in order]
    n = len(refl)
    # determinants of the program's orbitals: spin-orbital 2 p + sigma
    terms = {}
    for p, q in itertools.product(range(n), repeat=2):
        for s in (0, 1):
            terms[(("c", 2 * p + s), ("a", 2 * q + s))] = h[p][q]
    for p, q, r, t in itertools.product(range(n), repeat=4):
        for s, u in itertools.product((0, 1), repeat=2):
            terms[(("c", 2 * p + s), ("c", 2 * r + u), ("a", 2 * t + u), ("a", 2 * q + s))] = 0.5 * g[p][q][r][t]
    op = S.Op(terms)
    dets = [sum(1 << x for x in c) for c in itertools.combinations(range(2 * n), nel)
            if sum(1 - 2 * (x % 2) for x in c) == 1]
    cols = [op.apply({m: 1.0}) for m in dets]
    want = traces([[c.get(m, 0.0) for c in cols] for m in dets])

    def csf_side(shells):
        labels = [x for x, _ in shells]
        h2, g2, off = O.transform(h, g, shells)
        hred, X, _ = O.reduced(h2, g2, labels, off, LL.Linear())
        sp = S.Space(S.load_group("Cinfv"), labels)
        hterms = H.hamiltonian_terms(sp, hred, X)
        tot, dim = [0.0] * 3, 0
        for Gam in sp.G.labels:
            for S2 in (1, 3):
                cs = [c for c, _ in H.csfs(sp, nel, Gam, S2)]
                if not cs:
                    continue
                M = [[sum(c * H.chain_reduced(sp, "Cinfv", per, b, k) for c, per in hterms) for k in cs] for b in cs]
                d = sp.G.dim(Gam)
                dim += d * len(cs)
                tot = [x + d * y for x, y in zip(tot, traces(M))]
        return tot, dim
    sh = O.linear_shells(D, refl)
    got, dim = csf_side(sh)
    check("5 the CSFs of all (Gamma, S) fill the determinants", dim == len(dets), f"{dim} {len(dets)}")
    w = max(abs(x - y) / (1 + abs(y)) for x, y in zip(got, want))
    check("5 tr H, tr H^2, tr H^3 from the rule = determinants of the program's orbitals", w < 1e-10, f"{got} {want}")
    bad = [(x, [cols[0], [-v for v in cols[1]]] if x == "Delta" else cols) for x, cols in sh]
    b, _ = csf_side(bad)
    wb = max(abs(x - y) / (1 + abs(y)) for x, y in zip(b, want))
    check("5 control: the sign of one s changed", wb > 1e-4, f"{wb}")
    print(f"  5 sigma pi delta, 3 electrons, {len(dets)} determinants: relative difference {w:.1e}; "
          f"with the sign of one s changed {wb:.1e}")


# the table of section 15: (parity of Lambda, component) -> irrep
C2V = {(0, "c"): "A1", (0, "s"): "A2", (1, "c"): "B1", (1, "s"): "B2"}
D2H = {(0, "c", "g"): "Ag", (0, "s", "g"): "B1g", (1, "c", "g"): "B2g", (1, "s", "g"): "B3g",
       (0, "c", "u"): "B1u", (0, "s", "u"): "Au", (1, "c", "u"): "B3u", (1, "s", "u"): "B2u"}


def part6():
    def named(group):
        """{label: {operation: character}} with the operations named by their 3 x 3 matrices diag(x, y, z)."""
        t = S.load_group(group)
        ops = [tuple(round(M[i][i]) for i in range(3)) for M in t["group"]["operations"]]
        return {r["label"]: {o: round(complex(M[0][0]).real) for o, M in zip(ops, r["matrices"])} for r in t["irreps"]}
    c2v, d2h = named("C2v"), named("D2h")
    for lam in range(0, 7):
        for comp in ("c", "s") if lam else ("c",):
            refl = 1 if comp == "c" else -1
            rot = (-1) ** lam                           # phi -> phi + pi
            chi = {(1, 1, 1): 1, (-1, -1, 1): rot, (1, -1, 1): refl, (-1, 1, 1): rot * refl}
            hit = [x for x, c in c2v.items() if c == chi]
            check("6 C2v irrep of c and s", hit == [C2V[(lam % 2, comp)]], f"{lam} {comp} {hit}")
            for par in "gu":
                i = 1 if par == "g" else -1
                full = dict(chi)
                full.update({tuple(-v for v in o): i * c for o, c in chi.items()})
                hit = [x for x, c in d2h.items() if c == full]
                check("6 D2h irrep of c and s", hit == [D2H[(lam % 2, comp, par)]], f"{lam} {comp} {par} {hit}")


def ci_levels(h, g, nel):
    """The levels of H over the determinants with M_S = 0 or 1/2; h[p][q], g[(p, q, r, s)]."""
    n = len(h)
    terms = {}
    for p, q in itertools.product(range(n), repeat=2):
        for s in (0, 1):
            terms[(("c", 2 * p + s), ("a", 2 * q + s))] = h[p][q]
    for (p, q, r, t), v in g.items():
        for s, u in itertools.product((0, 1), repeat=2):
            terms[(("c", 2 * p + s), ("c", 2 * r + u), ("a", 2 * t + u), ("a", 2 * q + s))] = 0.5 * v
    op = S.Op(terms)
    dets = [sum(1 << x for x in c) for c in itertools.combinations(range(2 * n), nel)
            if sum(1 - 2 * (x % 2) for x in c) == nel % 2]
    cols = [op.apply({m: 1.0}) for m in dets]
    return sorted(jacobi([[c.get(m, 0.0) for c in cols] for m in dets])[0])


def part7(rng):
    lin = LL.Linear()
    lams, nel = [0, 1, 2], 3
    labels = [lin.name("+" if m == 0 else "E", m) for m in lams]
    h0, g0, _, _, _ = model(lams, None, rng)
    n, off = len(h0), [0, 1, 3]
    idx = list(itertools.product(range(n), repeat=4))
    ph = [[0.0] * n for _ in range(n)]
    for p in range(n):
        for q in range(p + 1):
            ph[p][q] = ph[q][p] = rng.uniform(-1, 1)
    key = {k: tuple(sorted((tuple(sorted(k[:2])), tuple(sorted(k[2:]))))) for k in idx}
    val = {k: rng.uniform(-1, 1) for k in sorted(set(key.values()))}
    centre, split = {}, {}
    for eps in (1e-2, 1e-3):
        h = [[h0[p][q] + eps * ph[p][q] for q in range(n)] for p in range(n)]
        g = {k: g0[k[0]][k[1]][k[2]][k[3]] + eps * val[key[k]] for k in idx}
        hred, X, res = O.reduced(h, g, labels, off, lin)
        check("7 the residual shows the perturbation", 0.1 * eps < res < 3 * eps, f"{res}")
        hb, gb = O.rebuild(hred, X, labels, off, lin)
        if eps == 1e-2:                                        # the average over the group, one element at a time
            ha, ga = [[0.0] * n for _ in range(n)], {k: 0.0 for k in idx}
            for j, refl in itertools.product(range(24), (False, True)):
                U = [[0.0] * n for _ in range(n)]
                for a, x in enumerate(labels):
                    M = lin.rep(x, 2 * math.pi * j / 24, refl)
                    for p, q in itertools.product(range(len(M)), repeat=2):
                        U[off[a] + p][off[a] + q] = M[p][q]
                T = [list(c) for c in zip(*U)]
                h1 = matmul(matmul(T, h), U)
                cur = g
                for ax in range(4):
                    cur = {k: sum(T[k[ax]][p] * cur[k[:ax] + (p,) + k[ax + 1:]] for p in range(n) if T[k[ax]][p])
                           for k in idx}
                for p, q in itertools.product(range(n), repeat=2):
                    ha[p][q] += h1[p][q] / 48
                for k in idx:
                    ga[k] += cur[k] / 48
            w = max(max(abs(ha[p][q] - hb[p][q]) for p in range(n) for q in range(n)),
                    max(abs(ga[k] - gb[k]) for k in idx))
            check("7 rebuilt from h(a, d), X = the average over the group", w < 1e-12, f"{w}")
        e, eb = ci_levels(h, g, nel), ci_levels(hb, gb, nel)
        nh = math.sqrt(sum((h[p][q] - hb[p][q]) ** 2 for p in range(n) for q in range(n)))
        ng = math.sqrt(sum((g[k] - gb[k]) ** 2 for k in idx))
        bound = nel * nh + nel * (nel - 1) / 2 * ng
        shift = max(abs(a - b) for a, b in zip(e, eb))
        check("7 every level moves by at most N |dh| + N (N - 1)/2 |dg|", shift <= bound, f"{shift} {bound}")
        check("7 the lowest level of the average is not below", eb[0] >= e[0] - 1e-12, f"{eb[0]} {e[0]}")
        groups = []
        for k, v in enumerate(eb):
            if groups and v - eb[groups[-1][-1]] < 1e-9:
                groups[-1].append(k)
            else:
                groups.append([k])
        check("7 the levels of the average are single or double", max(map(len, groups)) == 2)
        centre[eps] = math.sqrt(sum((sum(e[k] - eb[k] for k in x) / len(x)) ** 2 for x in groups))
        split[eps] = max(e[x[-1]] - e[x[0]] for x in groups)
        print(f"  7 perturbation {eps:.0e}: residual {res:.1e}, largest shift of a level {shift:.1e} (bound "
              f"{bound:.1e}), of the centres (norm) {centre[eps]:.1e}, splitting {split[eps]:.1e}")
    check("7 the centres move in the second order", 50 < centre[1e-2] / centre[1e-3] < 200, f"{centre}")
    check("7 the splitting is of the first order", 5 < split[1e-2] / split[1e-3] < 20, f"{split}")


def main():
    rng = random.Random(20261211)
    print("== the orbitals of an integral program in the basis of the tables (linear molecules)")
    part1()
    parts23(rng)
    part4(rng)
    part5(rng)
    part6()
    part7(rng)
    for tag in sorted(COUNT):
        print(f"  {tag}: {COUNT[tag]}")
    print(f"FAILURES {FAIL}")
    return 1 if FAIL else 0


if __name__ == "__main__":
    sys.exit(main())
