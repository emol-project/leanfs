"""The rule for the orbitals of linear molecules (docs/SHELL_ENGINE.md, section 15) on real molecules. Standard library
only; the integrals are from checks/gaussint.py.
 1. The integrals: OH, STO-3G, 0.97 Angstrom: invariants of the one- and two-electron integrals against the values from
    PySCF (computed on 2026-12-11 by the C1 example of the shell engine).
 2. OH, all electrons, all orbitals (4 sigma + 1 pi). The orbitals are eigenvectors of the core Hamiltonian, the pi pair
    rotated by some angle, the order and the signs random. The rule gives the shells; the residual is zero; tr H,
    tr H^2, tr H^3 over the 90 determinants with M_S = 1/2 equal those from the CSF matrices of all (Gamma, S); lowest
    levels equal those of the C1 example (all levels of which are those of the full CI of PySCF). Option --print:
    h(a, d), X^kappa(ab; cd) and the lowest level of each (Gamma, S), as a reference.
 3. A basis with s, p, d on one atom and s, p on the other (sigma, pi, delta shells): the rule and the residual, for
    orbitals with and without definite reflection. The real solid harmonics x, y; xz, yz; x^2 - y^2, 2 xy with the same
    coefficients are the pairs c, s.
 4. An open shell. The orbitals are eigenvectors of an operator with the field of one electron in pi_x. So pi_x and pi_y
    are different functions, and sigma and delta are mixed (the field has a part cos 2 phi). In the whole space the rule
    loses nothing: the shells are complete, the residual is zero, and the integrals are those of the same space (sum
    rules). An active space taken from the orbitals of the program before the rule is refused, and the leak is not zero;
    taken from the shells after the rule it is closed.
Usage: python checks/check_orbital_molecule.py [--print]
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
import gaussint as G  # noqa: E402
import check_shell_ham as H  # noqa: E402
import check_orbital_frame as F  # noqa: E402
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


S0 = {(0, 0, 0): 1.0}
P = [{(1, 0, 0): 1.0}, {(0, 1, 0): 1.0}, {(0, 0, 1): 1.0}]                                # x, y, z
DD = [{(1, 0, 1): 1.0}, {(0, 1, 1): 1.0}, {(2, 0, 0): 1.0, (0, 2, 0): -1.0}, {(1, 1, 0): 2.0},
      {(0, 0, 2): 2.0, (2, 0, 0): -1.0, (0, 2, 0): -1.0}]                                # xz, yz, x2-y2, 2xy, z2
H1S = [(3.42525091, 0.15432897), (0.62391373, 0.53532814), (0.16885540, 0.44463454)]
O1S = [(130.70932, 0.15432897), (23.808861, 0.53532814), (6.4436083, 0.44463454)]
OE = (5.0331513, 1.1695961, 0.3803890)
O2S, O2P = (-0.09996723, 0.39951283, 0.70011547), (0.15591627, 0.60768372, 0.39195739)
R_OH = 0.97 / 0.52917721092
# PySCF: tr h, tr h^2, sum (pp|qq), sum (pq|pq) over orthonormal orbitals
LEVELS = {("Pi", 2): -78.75153287536, ("Sigma+", 2): -78.527960560006, ("Sigma-", 4): -78.358076052902,
          ("Sigma-", 2): -78.288949158164, ("Delta", 2): -78.237348420150, ("Pi", 4): -78.233771428495}
PYSCF = (-64.62150227661014, 1253.9788451292811, 32.42140216179171, 10.810035283289073)


def mm(A, B):
    return [[sum(x * y for x, y in zip(r, c)) for c in zip(*B)] for r in A]


def sandwich(C, M):
    """C M C^T (the orbitals are the rows of C)."""
    return mm(mm(C, M), [list(r) for r in zip(*C)])


def orbitals(Sm, A):
    """Orthonormal eigenvectors of the operator with the matrix A (rows: coefficients over the basis functions)."""
    w, V = jacobi(Sm)
    n = len(Sm)
    X = [[V[k][i] / math.sqrt(w[k]) for i in range(n)] for k in range(n)]
    e, U = jacobi(sandwich(X, A))
    return [r for _, r in sorted(zip(e, mm(U, X)))]


def two(C, g):
    """(pq|rs) over the orbitals."""
    n = len(C[0])
    m = len(C)
    cur = {k: g[k[0]][k[1]][k[2]][k[3]] for k in itertools.product(range(n), repeat=4)}
    size = [n] * 4
    for ax in range(4):
        size[ax] = m
        new = {}
        for k in itertools.product(*[range(x) for x in size]):
            new[k] = sum(v * cur[k[:ax] + (p,) + k[ax + 1:]] for p, v in enumerate(C[k[ax]]) if v)
        cur = new
    return [[[[cur[(p, q, r, s)] for s in range(m)] for r in range(m)] for q in range(m)] for p in range(m)]


def lambda2(C, Sm, D):
    """<p| -D^2 |p> from the full basis: |D p|^2."""
    Si = G.inverse(Sm)
    out = []
    for c in C:
        d = [sum(x * y for x, y in zip(r, c)) for r in D]
        out.append(sum(d[p] * Si[p][q] * d[q] for p in range(len(d)) for q in range(len(d))))
    return out


def in_orbitals(C, ints):
    Sm, h, g, D, R = ints
    return sandwich(C, h), two(C, g), sandwich(C, D), sandwich(C, R), lambda2(C, Sm, D)


def scramble(C, ints, rng, rotate):
    """Random signs and order; degenerate pairs (equal <h>) rotated."""
    C = [r[:] for r in C]
    if rotate:
        e = [sandwich([c], ints[1])[0][0] for c in C]
        for p, q in itertools.combinations(range(len(C)), 2):
            if abs(e[p] - e[q]) < 1e-9:
                a = rng.uniform(0.2, 1.3)
                C[p], C[q] = ([math.cos(a) * x + math.sin(a) * y for x, y in zip(C[p], C[q])],
                              [-math.sin(a) * x + math.cos(a) * y for x, y in zip(C[p], C[q])])
    C = [[v * s for v in r] for r, s in ((r, rng.choice((-1.0, 1.0))) for r in C)]
    rng.shuffle(C)
    return C


def apply_rule(C, ints):
    """(shells, labels, h, X, residual)"""
    h, g, D, R, l2 = in_orbitals(C, ints)
    sh = O.linear_shells(D, R, lam2=l2, tol=1e-7)
    labels = [x for x, _ in sh]
    h2, g2, off = O.transform(h, g, sh)
    hred, X, res = O.reduced(h2, g2, labels, off, LL.Linear())
    return sh, labels, hred, X, res, (h, g, D, R, l2)


def oh_basis():
    c = G.contraction
    return ([G.Gauss(0.0, S0, c(0, O1S)), G.Gauss(0.0, S0, c(0, list(zip(OE, O2S))))]
            + [G.Gauss(0.0, m, c(1, list(zip(OE, O2P)))) for m in P] + [G.Gauss(R_OH, S0, c(0, H1S))])


def part12(rng, show):
    ints = G.integrals(oh_basis(), [(8, 0.0), (1, R_OH)])
    Sm, h, g, D, R = ints
    C = orbitals(Sm, h)
    ho, go, _, _, _ = in_orbitals(C, ints)
    n = len(C)
    got = (sum(ho[i][i] for i in range(n)), sum(x * x for r in ho for x in r),
           sum(go[p][p][q][q] for p in range(n) for q in range(n)),
           sum(go[p][q][p][q] for p in range(n) for q in range(n)))
    check("1 the integrals of OH against PySCF", all(abs(a - b) < 1e-9 * abs(b) for a, b in zip(got, PYSCF)), f"{got}")
    C = scramble(C, ints, rng, True)
    sh, labels, hred, X, res, (ho, go, Do, Ro, l2) = apply_rule(C, ints)
    check("2 OH: the pair is rotated", any(abs(abs(Ro[p][p]) - 1) > 0.1 for p in range(n)))
    check("2 OH: four sigma, one pi", sorted(labels) == ["Pi"] + ["Sigma+"] * 4, f"{labels}")
    check("2 OH: the residual is zero", res < 1e-11, f"{res}")
    nel = 9
    terms = {}
    for p, q in itertools.product(range(n), repeat=2):
        for s in (0, 1):
            terms[(("c", 2 * p + s), ("a", 2 * q + s))] = ho[p][q]
    for p, q, r, t in itertools.product(range(n), repeat=4):
        for s, u in itertools.product((0, 1), repeat=2):
            terms[(("c", 2 * p + s), ("c", 2 * r + u), ("a", 2 * t + u), ("a", 2 * q + s))] = 0.5 * go[p][q][r][t]
    dets = [sum(1 << x for x in c) for c in itertools.combinations(range(2 * n), nel)
            if sum(1 - 2 * (x % 2) for x in c) == 1]
    op = S.Op(terms)
    cols = [op.apply({m: 1.0}) for m in dets]
    want = F.traces([[c.get(m, 0.0) for c in cols] for m in dets])
    sp = S.Space(S.load_group("Cinfv"), labels)
    hterms = H.hamiltonian_terms(sp, hred, X)
    tot, dim, low = [0.0] * 3, 0, []
    for Gam in sp.G.labels:
        for S2 in range(1, nel + 1, 2):
            cs = [c for c, _ in H.csfs(sp, nel, Gam, S2)]
            if not cs:
                continue
            M = [[sum(c * H.chain_reduced(sp, "Cinfv", per, b, k) for c, per in hterms) for k in cs] for b in cs]
            d = sp.G.dim(Gam)
            dim += d * len(cs)
            tot = [x + d * y for x, y in zip(tot, F.traces(M))]
            low.append((min(jacobi(M)[0]), Gam, S2 + 1, len(cs)))
    check("2 OH: the CSFs fill the determinants", dim == len(dets), f"{dim} {len(dets)}")
    w = max(abs(x - y) / abs(y) for x, y in zip(tot, want))
    check("2 OH: tr H, tr H^2, tr H^3 of CSFs and determinants", w < 1e-10, f"{tot} {want}")
    have = {(x, m): e for e, x, m, _ in low}
    for k, e in LEVELS.items():
        check("2 OH: the lowest levels = those of the C1 calculation", abs(have[k] - e) < 1e-10, f"{k} {have[k]} {e}")
    enuc = 8 / R_OH
    low.sort()
    print(f"  2 OH STO-3G, {nel} electrons in {n} orbitals, {len(dets)} determinants: residual {res:.1e}, traces "
          f"{w:.1e}; lowest level ^{low[0][2]}{low[0][1]} {low[0][0]:.10f} (+ E_nuc = {low[0][0] + enuc:.10f})")
    if show:
        order = sorted(range(len(labels)), key=lambda a: (labels[a] != "Sigma+", hred[(a, a)]))
        name = {a: f"{k + 1}:{labels[a]}" for k, a in enumerate(order)}
        print("  shells in the order of h(a, a); the signs of the shells are arbitrary")
        for (a, d), v in hred.items():
            if order.index(a) >= order.index(d):
                print(f"  h({name[a]}, {name[d]}) = {v:.12f}")
        for (a, b, c, d, k), v in X.items():
            q = [order.index(x) for x in (a, b, c, d)]
            if q[0] >= q[1] and q[2] >= q[3] and q[:2] >= q[2:] and abs(v) > 1e-12:
                print(f"  X^{k}({name[a]} {name[b]}; {name[c]} {name[d]}) = {v:.12f}")
        for e, Gam, m, k in low:
            print(f"  ^{m}{Gam}: {k} CSFs, lowest level {e:.12f}")
    return low


def spd_basis():
    one = G.contraction
    return ([G.Gauss(0.0, S0, one(0, [(1.1, 1.0)]))] + [G.Gauss(0.0, m, one(1, [(0.9, 1.0)])) for m in P]
            + [G.Gauss(0.0, m, one(2, [(0.8, 1.0)])) for m in DD] + [G.Gauss(1.7, S0, one(0, [(0.7, 1.0)]))]
            + [G.Gauss(1.7, m, one(1, [(0.6, 1.0)])) for m in P])


def part34(rng):
    basis = spd_basis()
    ints = G.integrals(basis, [(4, 0.0), (1, 1.7)])
    Sm, h, g, D, R = ints
    for c, s, lam in ((1, 2, 1), (4, 5, 1), (6, 7, 2), (10, 11, 1)):
        ok = all(abs(D[p][c] + lam * Sm[p][s]) < 1e-12 and abs(D[p][s] - lam * Sm[p][c]) < 1e-12
                 for p in range(len(basis)))
        check("3 x, y; xz, yz; x^2 - y^2, 2 xy are pairs c, s", ok, f"{c} {s}")
    C0 = orbitals(Sm, h)
    for rot in (False, True, True):
        sh, labels, hred, X, res, _ = apply_rule(scramble(C0, ints, rng, rot), ints)
        check("3 s p d: the shells", sorted(labels) == ["Delta"] + ["Pi"] * 3 + ["Sigma+"] * 5, f"{labels}")
        check("3 s p d: the residual is zero", res < 1e-10, f"{res}")
        check("3 s p d: integrals with delta that are not zero",
              any(abs(v) > 1e-3 for (a, b, _, _, k), v in X.items() if k == "Phi"))
    print(f"  3 5 sigma + 3 pi + delta, {len(basis)} orbitals: residual {res:.1e}")
    # 4: the field of one electron in the lowest pi_x
    px = next(c for c in C0 if abs(lambda2([c], Sm, D)[0] - 1) < 1e-6 and sandwich([c], R)[0][0] > 0.999)
    n = len(basis)
    J = [[sum(px[r] * px[s] * (g[p][q][r][s] - 0.5 * g[p][r][q][s]) for r in range(n) for s in range(n))
          for q in range(n)] for p in range(n)]
    C1 = orbitals(Sm, [[h[p][q] + 2 * J[p][q] for q in range(n)] for p in range(n)])
    _, _, D1, R1, l1 = in_orbitals(C1, ints)
    check("4 open shell: the leaks of the whole space are zero", all(max(x) < 1e-6 for x in O.leaks(D1, R1, l1)))
    mixed = max(abs(round(x) - x) for x in l1)
    check("4 open shell: Lambda is mixed", mixed > 1e-6, f"{mixed}")
    sh, labels, hred, X, res, (h1, g1, _, _, _) = apply_rule(C1, ints)
    check("4 open shell, whole space: complete shells, the residual is zero",
          sorted(labels) == ["Delta"] + ["Pi"] * 3 + ["Sigma+"] * 5 and res < 1e-10, f"{labels} {res}")
    dim = {x: 1 if x == "Sigma+" else 2 for x in labels}
    trh = sum(dim[x] * hred[(a, a)] for a, x in enumerate(labels))
    check("4 open shell, whole space: tr h", abs(trh - sum(h1[p][p] for p in range(n))) < 1e-10)
    cou = sum(math.sqrt(dim[x] * dim[y]) * X[(a, a, b, b, "Sigma+")] for a, x in enumerate(labels)
              for b, y in enumerate(labels))
    check("4 open shell, whole space: sum (pp|qq)",
          abs(cou - sum(g1[p][p][q][q] for p in range(n) for q in range(n))) < 1e-9, f"{cou}")
    pis = [p for p in range(n) if abs(l1[p] - 1) < 0.05]
    c, s = next(p for p in pis if R1[p][p] > 0), next(p for p in pis if R1[p][p] < 0)
    sig = [p for p in range(n) if abs(l1[p]) < 0.05][:2]
    h4, g4, D4, R4, l4 = in_orbitals([C1[p] for p in sig + [c, s]], ints)
    lk = max(x for x, _ in O.leaks(D4, R4, l4))
    check("4 active space before the rule: the leak shows it", lk > 1e-3, f"{lk}")
    try:
        O.linear_shells(D4, R4, lam2=l4)
        check("4 active space before the rule: refused", False)
    except O.NotClosed:
        check("4 active space before the rule: refused", True)
    _, _, bad = O.reduced(h4, {(p, q, r, t): g4[p][q][r][t] for p, q, r, t in itertools.product(range(4), repeat=4)},
                          ["Sigma+", "Sigma+", "Pi"], [0, 1, 2], LL.Linear())
    keep = [k for k, x in enumerate(labels) if x == "Sigma+"][:2] + [labels.index("Pi")]
    act = mm([v for k in keep for v in sh[k][1]], C1)
    _, _, D5, R5, l5 = in_orbitals(act, ints)
    _, lab5, _, _, res5, _ = apply_rule(act, ints)
    check("4 active space after the rule: closed, the residual is zero",
          sorted(lab5) == ["Pi", "Sigma+", "Sigma+"] and res5 < 1e-10 and max(map(max, O.leaks(D5, R5, l5))) < 1e-6,
          f"{lab5} {res5}")
    print(f"  4 open shell: whole space {res:.1e}; active space of 4 orbitals before the rule: leak {lk:.1e}, residual "
          f"{bad:.1e}; after the rule {res5:.1e}")


def main():
    rng = random.Random(1211)
    print("== the orbitals of linear molecules: real integrals")
    part12(rng, "--print" in sys.argv)
    part34(rng)
    for tag in sorted(COUNT):
        print(f"  {tag}: {COUNT[tag]}")
    print(f"FAILURES {FAIL}")
    return 1 if FAIL else 0


if __name__ == "__main__":
    sys.exit(main())
