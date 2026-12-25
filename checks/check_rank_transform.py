"""The reduced integrals of operators with a rank change with the shells on the labels only (hexpr R30;
docs/SHELL_ENGINE.md section 16, item 5 and section 19, item 6). Checked; the linearity is proved (OrbShell.reduced_sum).

Shells mu of symmetry orbitals (two copies of A1 and of E and one A2 in C3v, random covariant integrals), and molecular
shells a = sum_mu C_(mu a) mu with real C between shells of the same irrep, the same for every component. Then

  1. one electron, the spin-orbit kind (rank (kappa, 1), the axial vector):
       lambda'^kappa(a, d) = sum C_(mu a) C_(nu d) lambda^kappa(mu, nu)                  (same kappa, same copy);
  2. two electrons, H_SO2 (axial, 'g') and H_SS (rank 2, 'd'):
       x'^(kappa1 kappa2)_kappa(ab|cd) = sum C_(mu a) C_(nu b) C_(rho c) C_(sigma d) x(mu nu|rho sigma)
     (same kappa1, kappa2, kappa and copy), against the reduction of the transformed orbital integrals;
  3. the relations of the stored integrals (eta of x(ba|cd), x(ab|dc), and the exchange of the pairs) hold for x' as
     for x, and an odd product vanishes for x' when it does for x (C keeps the irreps with their parity);
  4. the reduced form exists for the molecular shells (residual zero), so the rules of storage that depend on the
     irreps only (SE 19.5 (f)) apply on either side.
Control: with coefficients that depend on the component (C (1 + 0.3 i)) the molecular orbitals are not shells: the
integrals have no reduced form (residual) and the formula fails.
"""
import itertools
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "tools"))
sys.path.insert(0, HERE)
import lfshell as S  # noqa: E402
import lfrank as RK  # noqa: E402
import check_rank_ops as CR  # noqa: E402
import check_rank2_ops as C2  # noqa: E402

FAIL = 0
TOL = 1e-9


def check(tag, ok, msg=""):
    global FAIL
    if not ok:
        FAIL += 1
        print("FAIL", tag, msg)


def mixing(sp, rng, comp_dep=0.0):
    """C[a] = [(mu, C_mu a)] over shells of the same irrep, and the orbital columns {P': [(P, w)]}."""
    orbs = CR.orbital_list(sp)
    pos = {o: k for k, o in enumerate(orbs)}
    C = {}
    for a in range(sp.N):
        C[a] = [(mu, rng.uniform(-1, 1) + (1.5 if mu == a else 0.0)) for mu in range(sp.N) if sp.gam[mu] == sp.gam[a]]
    cols = {}
    for Pp, (a, i) in enumerate(orbs):
        cols[Pp] = [(pos[(mu, i)], c * (1 + comp_dep * i)) for mu, c in C[a]]
    return C, cols


def transform2(M, cols, n):
    return [[sum(r * s * M[p][q] for p, r in cols[P] for q, s in cols[Q]) for Q in range(n)] for P in range(n)]


def reduce_one(sp, ell, ab):
    """{(ik, a, d): lambda} and the largest residual of the Wigner-Eckart form."""
    G = sp.G
    orbs = CR.orbital_list(sp)
    pos = {o: k for k, o in enumerate(orbs)}
    out, res = {}, 0.0
    for ik, (kap, e) in enumerate(ab):
        lk = [[[sum(e[q][u] * ell[u][P][Q] for u in range(3)) for Q in range(len(orbs))] for P in range(len(orbs))]
              for q in range(len(e))]
        for a in range(sp.N):
            for d in range(sp.N):
                Bs = G.cgs(kap, sp.gam[d], sp.gam[a])
                blk = [[[lk[q][pos[(a, i)]][pos[(d, l)]] for l in range(sp.d[d])] for i in range(sp.d[a])]
                       for q in range(len(e))]
                if not Bs:
                    res = max(res, max(abs(v) for b in blk for r in b for v in r))
                    continue
                B = Bs[0]
                lam = sum(B[q * sp.d[d] + l][i] * blk[q][i][l] for q in range(len(e)) for i in range(sp.d[a])
                          for l in range(sp.d[d])) / sp.d[a]
                res = max(res, max(abs(blk[q][i][l] - lam * B[q * sp.d[d] + l][i]) for q in range(len(e))
                                   for i in range(sp.d[a]) for l in range(sp.d[d])))
                out[(ik, a, d)] = lam
    return out, res


def reduce_two(sp, comps, basis):
    """C2.reduced_all without its checks: ({key: x}, residual)."""
    G = sp.G
    out, worst = {}, 0.0
    for ik, (kap, e) in enumerate(basis):
        comb = [dict() for _ in e]
        for q, eq in enumerate(e):
            for u, w in eq:
                if abs(w) < 1e-15:
                    continue
                for key, v in comps[u].items():
                    comb[q][key] = comb[q].get(key, 0) + w * v
        for a, b, c, d in itertools.product(range(sp.N), repeat=4):
            fns = [C2.comp_fn(sp, comb[q], a, b, c, d) for q in range(len(e))]
            red, res = RK.reduce_two_body(G, sp.gam[a], sp.gam[b], sp.gam[c], sp.gam[d], kap,
                                          lambda i, j, k, l, q: fns[q](i, j, k, l))
            worst = max(worst, res)
            for (k1, k2), x in red.items():
                out[(ik, a, b, c, d, k1, k2)] = x
    return out, worst


def labels_one(lam, C):
    out = {}
    for (ik, a, d) in lam:
        out[(ik, a, d)] = sum(ca * cd * lam.get((ik, mu, nu), 0) for mu, ca in C[a] for nu, cd in C[d])
    return out


def labels_two(red, C):
    out = {}
    for (ik, a, b, c, d, k1, k2) in red:
        out[(ik, a, b, c, d, k1, k2)] = sum(
            C1 * C2_ * C3 * C4 * red.get((ik, m, n, r, s, k1, k2), 0)
            for (m, C1), (n, C2_), (r, C3), (s, C4) in itertools.product(C[a], C[b], C[c], C[d]))
    return out


def worst_diff(A, B):
    return max([abs(A.get(k, 0) - B.get(k, 0)) for k in set(A) | set(B)] or [0.0])


def main():
    rng = random.Random(30)
    t = S.load_group("C3v")
    sp = S.Space(t, ["A1", "E", "A1", "E", "A2"])
    n = len(CR.orbital_list(sp))
    ab = RK.axial_basis(t)
    print(f"== C3v, shells {' '.join(sp.gam)} ({n} orbitals)")
    # 1. one electron
    ell = CR.random_axial(sp, t, rng)
    lam, r0 = reduce_one(sp, ell, ab)
    C, cols = mixing(sp, rng)
    ell2 = [transform2(M, cols, n) for M in ell]
    lam2, r1 = reduce_one(sp, ell2, ab)
    d1 = worst_diff(labels_one(lam, C), lam2)
    check("1 residuals", r0 < TOL and r1 < TOL, f"{r0:.1e} {r1:.1e}")
    check("1 lambda' = sum C C lambda", d1 < TOL, f"{d1:.1e}")
    print(f"  1. one electron (axial, {len(lam)} reduced integrals): residuals {r0:.1e} {r1:.1e}, "
          f"labels vs direct {d1:.1e}")
    # 2, 3. two electrons
    for name, comps, basis, s1, s2, real in (
            ("H_SO2 (axial, g)", C2.covariant_axial(sp, t, rng), C2.axial_e(t), -1, 1, False),
            ("H_SS (rank 2, d)", None, C2.polar2_e(t), 1, 1, True)):
        if comps is None:
            dd = C2.covariant_tensor(sp, t, rng)
            comps = [dd[(a, b)] for a in range(3) for b in range(3)]
        red, q0 = reduce_two(sp, comps, basis)
        comps2 = [C2.transform4(X, cols, n) for X in comps]
        red2, q1 = reduce_two(sp, comps2, basis)
        lab = labels_two(red, C)
        d2 = worst_diff(lab, red2)
        check(f"2 {name} residuals", q0 < TOL and q1 < TOL, f"{q0:.1e} {q1:.1e}")
        check(f"2 {name} x' = sum C C C C x", d2 < TOL, f"{d2:.1e}")
        # 3. the relations
        rel = C2.symmetry_relations(sp, lab, s1, s2, "R30", real)
        check(f"3 {name} relations of x'", rel < TOL, f"{rel:.1e}")
        zeros = sum(1 for k, x in red.items() if abs(x) < 1e-12)
        zeros2 = sum(1 for k, x in lab.items() if abs(x) < 1e-12 and abs(red[k]) < 1e-12)
        check(f"3 {name} the zeros of x stay zeros of x'", zeros == zeros2, f"{zeros} {zeros2}")
        print(f"  2. {name}: {len(red)} reduced integrals ({zeros} zero by the irreps), residuals {q0:.1e} {q1:.1e}, "
              f"labels vs direct {d2:.1e}; relations {rel:.1e}")
    # control
    Cc, colsc = mixing(sp, rng, comp_dep=0.3)
    ellc = [transform2(M, colsc, n) for M in ell]
    lamc, rc = reduce_one(sp, ellc, ab)
    dc = worst_diff(labels_one(lam, Cc), lamc)
    check("control: coefficients that depend on the component", rc > 1e-3 and dc > 1e-3, f"{rc:.1e} {dc:.1e}")
    print(f"  control (C depends on the component): residual {rc:.2f}, labels vs direct {dc:.2f}")
    print("all ok" if not FAIL and not C2.FAIL else "FAILURES", FAIL + C2.FAIL)
    return FAIL + C2.FAIL


if __name__ == "__main__":
    sys.exit(1 if main() else 0)
