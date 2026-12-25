"""The factor of one step of the recursion over shells (docs/SHELL_ENGINE.md, section 3; request R1), against
determinants. Standard library only.

Claim (LeanFS `orb_step`, `orb_step_real`, `nine_outer`, `tower_red`, in the convention of tables/lf, see
tools/lfshell.py): with the new shell on the left, Phi_k = (f_k Phi_(k-1)), Psi_k = (g_k Psi_(k-1)),
Theta_k = (h_k Theta_(k-1))^(theta_k),

  <Psi_k || Theta_k || Phi_k> = (-1)^(p(Theta_(k-1)) n(f_k)) * N_space * N_spin * <g_k || h_k || f_k>
                                 * <Psi_(k-1) || Theta_(k-1) || Phi_(k-1)>,

  N_space = the entry [(theta_k, Phi_k), (g_k, Psi_(k-1))] of the 9-Gamma of
            ((h_k Theta_(k-1)) theta_k (f_k Phi_(k-1)) Phi_k) Psi_k  against  ((h_k f_k) g_k (Theta_(k-1) Phi_(k-1)) Psi_(k-1)) Psi_k,
  N_spin  = the same for the spins with the Condon-Shortley couplings
          = sqrt([theta][S_Phi_k][S_g][S_Psi_(k-1)]) {9j},
p = the number of creation and annihilation operators (mod 2), n(f_k) = the number of electrons of the ket's state of
the shell k. Every reduced element is read off the determinants (tools/lfshell.py `reduced`).
Usage: python checks/check_shell_step.py [--full]
"""
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "tools"))
import lfshell as S  # noqa: E402

FAIL = 0
NCHK = 0


def shell_ops(sp, s, upto=2):
    """Operators of the shell s: I, a+, a~ and all coupled pairs (upto = 2)."""
    C, A = S.create_op(sp, s), S.ann_op(sp, s)
    ops = [S.unit_op(sp), C, A]
    if upto >= 2:
        for X, Y in ((C, A), (C, C), (A, A)):
            for kap in sp.G.products(X.kap, Y.kap):
                for k2 in (0, 2):
                    T = S.cprod(sp, X, Y, kap, k2)
                    if T is not None and not T.is_zero():
                        ops.append(T)
    return ops


def all_states(sp, s):
    return [m for n, lst in sorted(S.shell_states(sp, s).items()) for m in lst]


def step_check(sp, s, lowers, rng, nsample, tag):
    """lowers: list of (Psi, Theta, Phi, R) on the shells below s (R the reduced element, nonzero).
    Returns the list for the shells up to s and checks the claim on a sample."""
    global FAIL, NCHK
    G = sp.G
    ops = shell_ops(sp, s)
    sts = all_states(sp, s)
    red_shell = {}
    out = []
    todo = [(h, g, f, low) for h in ops for g in sts for f in sts for low in lowers]
    rng.shuffle(todo)
    done = 0
    worst = 0.0
    for h, g, f, (Psi, Th, Phi, R) in todo:
        if done >= nsample:
            break
        key = (id(h), id(g), id(f))
        if key not in red_shell:
            rs, w = S.reduced(sp, g, h, f)
            assert w < 1e-9, w
            red_shell[key] = rs[0] if rs else 0.0
        r = red_shell[key]
        if abs(r) < 1e-12:
            continue
        thetas = [(kap, k2) for kap in G.products(h.kap, Th.kap) for k2 in S.SPIN.products(h.k2, Th.k2)]
        kets = [(x, s2) for x in G.products(f.Gam, Phi.Gam) for s2 in S.SPIN.products(f.S2, Phi.S2)]
        bras = [(x, s2) for x in G.products(g.Gam, Psi.Gam) for s2 in S.SPIN.products(g.S2, Psi.S2)]
        (kap, k2), (gk, sk), (gb, sb) = rng.choice(thetas), rng.choice(kets), rng.choice(bras)
        Theta = S.cprod(sp, h, Th, kap, k2)
        Phik = S.couple(sp, f, Phi, gk, sk)
        Psik = S.couple(sp, g, Psi, gb, sb)
        rs, w = S.reduced(sp, Psik, Theta, Phik)
        NCHK += 1
        done += 1
        if w > 1e-9:
            FAIL += 1
            print("  FAIL (Wigner-Eckart)", tag, w)
        direct = rs[0] if rs else 0.0
        if not rs:
            # no coupling: the block must vanish, and so does the 9-Gamma
            if S.nonzero_outside(sp, Psik, Theta, Phik) > 1e-9:
                FAIL += 1
                print("  FAIL (forbidden block not zero)", tag)
            continue
        nsp = S.nine_entry(G, h.kap, Th.kap, f.Gam, Phi.Gam, gb, kap, gk, g.Gam, Psi.Gam)
        nss = S.nine_entry(S.SPIN, h.k2, Th.k2, f.S2, Phi.S2, sb, k2, sk, g.S2, Psi.S2)
        sign = -1 if (Th.p * f.n) % 2 else 1
        pred = sign * nsp * nss * r * R
        worst = max(worst, abs(pred - direct))
        if abs(pred - direct) > 1e-9:
            FAIL += 1
            print("  FAIL", tag, h.label, g.label, f.label, (kap, k2), (gk, sk), (gb, sb), pred, direct)
        if abs(direct) > 1e-9 and len(out) < 40:
            out.append((Psik, Theta, Phik, direct))
    print(f"  {tag}: {done} steps, largest difference {worst:.1e}")
    return out


def run(group, gammas, rng, nsample):
    t = S.load_group(group)
    sp = S.Space(t, gammas)
    # the lowest shell: Theta_1 = h_1, Phi_1 = f_1
    lowers = []
    ops, sts = shell_ops(sp, 0), all_states(sp, 0)
    for h in ops:
        for g in sts:
            for f in sts:
                rs, w = S.reduced(sp, g, h, f)
                assert w < 1e-9
                if rs and abs(rs[0]) > 1e-12:
                    lowers.append((g, h, f, rs[0]))
    rng.shuffle(lowers)
    lowers = lowers[:60]
    for s in range(1, sp.N):
        lowers = step_check(sp, s, lowers, rng, nsample, f"{group} {'.'.join(gammas[:s + 1])}, shell {s + 1}")
        if not lowers:
            break


def example():
    """The worked example of docs/SHELL_ENGINE.md: C_inf_v, shells sigma (1, the lower) and pi (2);
    <sigma pi^3 3Pi || Theta || sigma^2 pi^2 3Sigma-> for a one-electron and a two-electron chain, as the product of
    the two step factors with the numbers of tables/lf/shellops_*.json, and from the determinants."""
    global FAIL
    import json
    sp = S.Space(S.load_group("Cinfv"), ["Sigma+", "Pi"])
    G = sp.G

    def table(gamma):
        t = json.load(open(os.path.join(os.path.dirname(HERE), "tables", "lf", f"shellops_Cinfv_{gamma}.json"),
                           encoding="utf-8"))
        return {(t["ops"][e["o"]]["op"], tuple(map(tuple, t["ops"][e["o"]]["inner"])), t["ops"][e["o"]]["kappa"],
                 t["ops"][e["o"]]["2k"], tuple(e["bra"]), tuple(e["ket"])): e["value"] for e in t["elements"]}
    tab = {"Sigma+": table("Sigma+"), "Pi": table("Pi")}
    st = lambda s, lab: [m for m in S.shell_states(sp, s)[lab[0]] if m.label == lab][0]
    g1, f1 = st(0, (1, 1, 1, "Sigma+", 0)), st(0, (2, 0, 0, "Sigma+", 0))        # sigma^1, sigma^2
    g2, f2 = st(1, (3, 1, 1, "Pi", 0)), st(1, (2, 2, 2, "Sigma-", 0))            # pi^3 2Pi, pi^2 3Sigma-
    bra, ket = S.couple(sp, g2, g1, "Pi", 2), S.couple(sp, f2, f1, "Sigma-", 2)  # 3Pi, 3Sigma-
    C2, A2, A1 = S.create_op(sp, 1), S.ann_op(sp, 1), S.ann_op(sp, 0)
    cca = S.cprod(sp, S.cprod(sp, C2, C2, "Delta", 0), A2, "Pi", 1)
    print("  example: <sigma pi^3 3Pi || Theta || sigma^2 pi^2 3Sigma->, C_inf_v")
    for name, h2, key2, Theta in (("(a+_pi a~_sigma)^(Pi 0)", C2, ("C", (), "Pi", 1), S.cprod(sp, C2, A1, "Pi", 0)),
                                  ("(((a+a+)^(Delta 0) a~)_pi^(Pi 1/2) a~_sigma)^(Pi 0)", cca,
                                   ("CCA", (("Delta", 0),), "Pi", 1), S.cprod(sp, cca, A1, "Pi", 0))):
        r1 = tab["Sigma+"][("A", (), "Sigma+", 1, g1.label, f1.label)]           # the lowest shell: L_1 = r_1
        r2 = tab["Pi"].get(key2 + (g2.label, f2.label), 0.0)
        nsp = S.nine_entry(G, h2.kap, "Sigma+", "Sigma-", "Sigma+", "Pi", "Pi", "Sigma-", "Pi", "Sigma+")
        nss = S.nine_entry(S.SPIN, 1, 1, 2, 0, 2, 0, 2, 1, 1)
        sign = (-1) ** (1 * f2.n)                                                # p(a~_sigma) n(pi^2)
        pred = sign * nsp * nss * r2 * r1
        rs, w = S.reduced(sp, bra, Theta, ket)
        print(f"    {name}: sign {sign:+d}, 9-Gamma space {nsp:+.6f}, spin {nss:+.6f}, <pi^3||h_2||pi^2> {r2:+.6f}, "
              f"<sigma||a~||sigma^2> {r1:+.6f}; product {pred:+.10f}, determinants {rs[0]:+.10f}")
        if abs(pred - rs[0]) > 1e-10 or w > 1e-10 or abs(pred) < 1e-6:
            FAIL += 1
            print("  FAIL example")


def main(argv):
    rng = random.Random(20261211)
    n = 400 if "--full" in argv else 120
    print("== one step of the recursion over shells against determinants")
    run("C1", ["A", "A", "A"], rng, n)
    run("Cinfv", ["Sigma+", "Pi"], rng, n)
    run("Cinfv", ["Pi", "Sigma+"], rng, n)
    run("Cinfv", ["Pi", "Pi"], rng, n)
    run("Cinfv", ["Sigma+", "Pi", "Sigma+"], rng, n // 2)
    run("Cinfv", ["Pi", "Delta"], rng, n // 2)
    run("C3v", ["E", "A1", "E"], rng, n // 2)
    if "--full" in argv:
        run("O", ["T2", "E"], rng, n // 2)
        run("Dinfh", ["Sigmag+", "Piu", "Pig"], rng, n // 2)
    example()
    print(f"{NCHK} steps checked")
    print(f"FAILURES {FAIL}")
    return 1 if FAIL else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
