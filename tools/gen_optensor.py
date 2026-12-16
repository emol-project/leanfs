"""Unit double tensors of the molecular shells (format `leanfs-table/1`, kind "optensor"): the reduced elements of
the one-electron operators W^(kappa k) inside a shell gamma^n (tools/gen_shells.py), kappa an irrep in gamma x gamma
(spatial), k = 0, 1 (spin). Standard library only.

  W^(kappa k)_(q mu) = sum_(i j sigma tau) B^(gamma gamma -> kappa)[(i, j), q] <1/2 sigma 1/2 tau | k mu> a+_(i sigma) a~_(j tau)
with B the couplings of the group table (the orbitals are real, so a_j transforms like a+_j), and the time-reversed
spin annihilator a~_(+1/2) = a_(-1/2), a~_(-1/2) = -a_(+1/2) (a~_m = (-1)^(1/2 - m) a_(-m)). Any one-electron operator
inside the shell that is a tensor of type (kappa, k) is a multiple of W^(kappa k) (spin-orbit: kappa = the rotations,
k = 1; a crystal or ligand field: k = 0). The reduced elements, between the states of tables/lf/shell_*.json:
  <n a S M Gamma g| W_(q mu) |n a' S' M' Gamma' g'> = <S' M' k mu | S M> sum_r B^(Gamma' kappa -> Gamma)_r[(g', q), g] W_r
(Condon-Shortley spin coupling; B the couplings of the group table). The kappa copies (for kappa in gamma x gamma more
than once) are labelled c. Checked here: the reconstruction (Wigner-Eckart) at M = S and M = S - 1.
Usage: python tools/gen_optensor.py [group:irrep ...]   (writes tables/lf/optensor_<group>_<irrep>.json)
"""
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import lftab as L  # noqa: E402
import gen_shells as GS  # noqa: E402

SHELLS = [s for s in GS.SHELLS if s != "I:H"]
re_ = GS.re_                              # replaced by hpshell.py


def cg_half(sigma, tau, k, mu):
    """<1/2 sigma 1/2 tau | k mu>, spins as 0 = +1/2, 1 = -1/2."""
    s, t = (0.5 if sigma == 0 else -0.5), (0.5 if tau == 0 else -0.5)
    if abs(s + t - mu) > 1e-9:
        return 0.0
    if k == 1:
        return 1.0 if abs(mu) == 1 else 1 / math.sqrt(2)
    return 1 / math.sqrt(2) if s > 0 else -1 / math.sqrt(2)


def cg_spin(j1, m1, j2, m2, j, m):
    """Condon-Shortley <j1 m1 j2 m2 | j m> (Racah's formula), half-integers allowed."""
    if abs(m1 + m2 - m) > 1e-9 or j < abs(j1 - j2) - 1e-9 or j > j1 + j2 + 1e-9:
        return 0.0
    f = math.factorial

    def I(x):
        return int(round(x))
    pre = math.sqrt((2 * j + 1) * f(I(j1 + j2 - j)) * f(I(j1 - j2 + j)) * f(I(-j1 + j2 + j)) / f(I(j1 + j2 + j + 1)))
    pre *= math.sqrt(f(I(j1 + m1)) * f(I(j1 - m1)) * f(I(j2 + m2)) * f(I(j2 - m2)) * f(I(j + m)) * f(I(j - m)))
    s = 0.0
    for z in range(0, I(j1 + j2 + j) + 2):
        ds = [z, I(j1 + j2 - j - z), I(j1 - m1 - z), I(j2 + m2 - z), I(j - j2 + m1 + z), I(j - j1 - m2 + z)]
        if min(ds) < 0:
            continue
        s += (-1) ** z / math.prod(f(x) for x in ds)
    return pre * s


def lower(vec, d, S2, M2):
    """S- on a vector of spin S, projection M (doubled), normalized: S-|S M> = sqrt((S+M)(S-M+1)) |S M-1>."""
    Sm = [(1.0, [("c", i, 1), ("a", i, 0)]) for i in range(d)]
    out = GS.apply_op(Sm, vec)
    S, M = S2 / 2, M2 / 2
    c = math.sqrt((S + M) * (S - M + 1))
    return {k: v / c for k, v in out.items()}


def build(group, gamma):
    t_sh, sh, states = GS.build(group, gamma, with_states=True)
    d = sh.d
    tab = sh.t
    cg = tab["_cg"]
    dims = {r["label"]: r["dim"] for r in tab["irreps"]}
    kappas = [(z, c) for z in [r["label"] for r in tab["irreps"]] for c in range(len(cg.get((gamma, gamma, z), [])))]
    # the operator W^(kappa k)_(q mu) as a list of (coef, ops)
    def W(kap, c, q, k, mu):
        B = cg[(gamma, gamma, kap)][c]
        terms = []
        for i in range(d):
            for j in range(d):
                b = re_(B[i * d + j][q])
                if abs(b) < 1e-15:
                    continue
                for sg in (0, 1):
                    for ta in (0, 1):
                        cs = cg_half(sg, ta, k, mu)
                        if cs == 0:
                            continue
                        # a~_(j tau): tau = +1/2 -> a_(j, -1/2); tau = -1/2 -> -a_(j, +1/2)
                        if ta == 0:
                            terms.append((b * cs, [("c", i, sg), ("a", j, 1)]))
                        else:
                            terms.append((-b * cs, [("c", i, sg), ("a", j, 0)]))
        return terms

    ops = []
    ssq = (lambda R: None) if f"{group}:{gamma}" in GS.HP_SHELLS else L.ssq
    worst = 0.0
    for n in range(1, 2 * d):
        st = states[n]
        # kets at M' = S' and M' = S' - 1, bras at M = S and S - 1
        lowered = {}
        for lab, comps, _ in st:
            S2 = lab[1]
            lowered[lab] = {S2: comps}
            if S2 >= 2:
                lowered[lab][S2 - 2] = {g: lower(v, d, S2, S2) for g, v in comps.items()}
        for kap, c in kappas:
            dk = dims[kap]
            for k in (0, 1):
                for blab, bcomps, _ in st:
                    S2 = blab[1]
                    Gam = blab[2]
                    dG = dims[Gam]
                    for klab, kcomps, _ in st:
                        S2p = klab[1]
                        if abs(S2 - S2p) > 2 * k:
                            continue
                        Gp = klab[2]
                        Bs = cg.get((Gp, kap, Gam), [])
                        if not Bs:
                            continue
                        # M = S, M' = S' if S <= S' else S' (then mu = (S - S')), for k = 1 and S = S' use mu = 0
                        M2 = S2
                        Mp2 = min(S2p, S2)
                        if (S2 - Mp2) // 2 > k:
                            continue
                        mu = (M2 - Mp2) // 2
                        if Mp2 not in lowered[klab]:
                            continue
                        csp = cg_spin(S2p / 2, Mp2 / 2, k, mu, S2 / 2, M2 / 2)
                        if abs(csp) < 1e-12:
                            continue
                        me = {}
                        for q in range(dk):
                            Wq = W(kap, c, q, k, mu)
                            for gp in range(dims[Gp]):
                                img = GS.apply_op(Wq, lowered[klab][Mp2][gp])
                                for g in range(dG):
                                    me[(g, gp, q)] = GS.dot(bcomps[g], img)
                        Rs = []
                        for B in Bs:
                            s = sum(re_(B[gp * dk + q][g]) * me[(g, gp, q)]
                                    for g in range(dG) for gp in range(dims[Gp]) for q in range(dk))
                            Rs.append(s / (dG * csp))
                        for (g, gp, q), val in me.items():
                            rec = csp * sum(re_(B[gp * dk + q][g]) * R for B, R in zip(Bs, Rs))
                            worst = max(worst, abs(rec - val))
                        # a second check at M = S - 1 (spin Wigner-Eckart), when possible
                        if S2 >= 2 and (Mp2 - 2) in lowered[klab] and abs(((S2 - 2) - (Mp2 - 2)) // 2) <= k:
                            Mb, Mk = S2 - 2, Mp2 - 2
                            csp2 = cg_spin(S2p / 2, Mk / 2, k, mu, S2 / 2, Mb / 2)
                            for q in range(dk):
                                Wq = W(kap, c, q, k, mu)
                                for gp in range(dims[Gp]):
                                    img = GS.apply_op(Wq, lowered[klab][Mk][gp])
                                    for g in range(dG):
                                        val = GS.dot(lowered[blab][Mb][g], img)
                                        rec = csp2 * sum(re_(B[gp * dk + q][g]) * R for B, R in zip(Bs, Rs))
                                        worst = max(worst, abs(rec - val))
                        for r, R in enumerate(Rs):
                            if abs(R) > 1e-12:
                                ops.append({"kappa": kap, "c": c, "k": k, "n": n, "bra": list(blab), "ket": list(klab),
                                            "r": r, "value": round(R, 13), "value_ssq": ssq(R)})
    assert worst < 1e-9, (group, gamma, worst)
    t = {"format": L.FORMAT, "kind": "optensor", "name": f"{group} {gamma} unit double tensors",
         "description": f"reduced elements of W^(kappa k) inside the shell {gamma}^n of {group} "
                        f"(states of shell_{group}_{gamma}.json)",
         "convention": __doc__.split("Usage:")[0].strip(),
         "generator": "tools/gen_optensor.py",
         "lean": ["TensorOp", "TensorSys", "OneLabel", "QuasiSpinOps (one-body operators as quasi-spin tensors)",
                  "SpinOrbit"],
         "shell": t_sh["shell"], "kappas": [[z, c] for z, c in kappas], "operators": ops,
         "checks": {"reconstruction_max_error": worst}}
    return t


def main(args):
    for s in args or SHELLS:
        g, x = s.split(":", 1)
        t = build(g, x)
        if s in GS.HP_SHELLS:
            import hpshell
            hpshell.fill(t)
        fn = x.replace("'", "p").replace('"', "pp")
        path = os.path.join(ROOT, "tables", "lf", f"optensor_{g}_{fn}.json")
        L.dump(t, path)
        print(f"{g} {x}: {len(t['operators'])} reduced elements, kappas {t['kappas']}, reconstruction error "
              f"{t['checks']['reconstruction_max_error']:.1e} -> {os.path.relpath(path, ROOT)}")


if __name__ == "__main__":
    main(sys.argv[1:])
