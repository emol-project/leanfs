"""Time reversal on the CSFs of the shells and on the operators (hexpr R33; docs/SHELL_ENGINE.md section 20).
Checked, not proved. Standard library only.

Time reversal Theta on the Fock space of real spatial orbitals: antilinear, Theta |0> = |0>,
  Theta a+_(i, up) Theta^-1 = a+_(i, down),   Theta a+_(i, down) Theta^-1 = -a+_(i, up),
that is Theta a+_(i m) Theta^-1 = (-1)^(1/2 - m) a+_(i, -m); on a determinant a+_(p1) ... a+_(pn) |0> (the order of
tools/lfshell.py) every factor is replaced in place, and the coefficients are conjugated.

  1. every multiplet of every shell (tools/gen_shells.py, lowered by S-) and every CSF (check_shell_ham.csfs) obeys
     Theta |Gamma g, S M> = (-1)^(S - M) |Gamma g, S -M>, with no other phase;
  2. Theta^2 = (-1)^N on random vectors of N electrons;
  3. Theta O = eps O Theta on all determinants: eps = +1 for H_SO (one- and two-electron), H_SS, a real one-electron
     operator and a real two-electron operator; eps = -1 for the hyperfine operators fc (real, spin rank 1),
     sd (real tensor, spin rank 1), pso (i times real antisymmetric, spin rank 0), for S_z and L_z, J_z;
  4. on the linear molecule (C_inf_v, l = 1 and 2): Theta J_z = -J_z Theta and Theta H = H Theta with
     H = h + H_SO; so Theta maps the levels of J_z = W to those of -W with the same energy.
Controls: without (-1)^(S - M) item 1 fails; with a real (not imaginary) antisymmetric l item 3 fails for H_SO.
"""
import cmath
import itertools
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "tools"))
sys.path.insert(0, HERE)
import lfshell as S  # noqa: E402
import check_shell_ham as H  # noqa: E402
import check_rank_ops as CR  # noqa: E402
import check_rank2_ops as C2  # noqa: E402

FAIL = 0
TOL = 1e-10


def check(tag, ok, msg=""):
    global FAIL
    if not ok:
        FAIL += 1
        print("FAIL", tag, msg)


def theta(sp, vec):
    """Theta on a vector {mask: coef} of the space sp."""
    out = {}
    for mask, c in vec.items():
        ps = [p for p in range(sp.nso) if mask >> p & 1]
        sign, s = 1, []
        for p in ps:
            sh, i, sig = sp.where(p)
            s.append(("c", sp.so(sh, i, 1 - sig)))
            if sig == 1:
                sign = -sign
        for k, v in S.Op({tuple(s): float(sign)}).apply({0: 1.0}).items():
            out[k] = out.get(k, 0) + complex(c).conjugate() * v
    return {k: v for k, v in out.items() if abs(v) > 1e-13}


def diff(a, b, fa=1.0, fb=1.0):
    keys = set(a) | set(b)
    return max([abs(fa * a.get(k, 0) - fb * b.get(k, 0)) for k in keys] or [0.0])


def multiplet_ok(sp, m, sign_on=True):
    """max over (g, M) of |Theta |g M> - (-1)^(S-M) |g -M>|."""
    worst = 0.0
    for (g, m2), v in m.comps.items():
        ph = (-1) ** ((m.S2 - m2) // 2) if sign_on else 1
        worst = max(worst, diff(theta(sp, v), m.comps[(g, -m2)], 1.0, ph))
    return worst


SPACES = [("C3v", ["A1", "E"]), ("C3v", ["E", "A2"]), ("C4v", ["B1", "E"]), ("Cinfv", ["Sigma+", "Pi"]),
          ("Cinfv", ["Pi", "Delta"]), ("O", ["T1"]), ("Td", ["T2"]), ("D2d", ["E", "A1"])]


def part1():
    print("== 1. Theta on the multiplets of the shells and on the CSFs")
    nshell = ncsf = 0
    worst = ctrl = 0.0
    for group, gam in SPACES:
        t = S.load_group(group)
        sp = S.Space(t, gam)
        for s in range(sp.N):
            for n, lst in S.shell_states(sp, s).items():
                for m in lst:
                    worst = max(worst, multiplet_ok(sp, m))
                    if m.S2 > 0:
                        ctrl = max(ctrl, multiplet_ok(sp, m, sign_on=False))
                    nshell += 1
        nmax = 3 if sum(sp.d) <= 3 else 2
        for nel in range(1, nmax + 1):
            for (Gam, S2), cnt in sorted(H.count_states(sp, nel).items()):
                if not cnt:
                    continue
                for chain, m in H.csfs(sp, nel, Gam, S2):
                    worst = max(worst, multiplet_ok(sp, m))
                    ncsf += 1
    check("1 Theta |g M> = (-1)^(S-M) |g -M>", worst < TOL, f"{worst:.1e}")
    check("1 control without (-1)^(S-M)", ctrl > 0.5, f"{ctrl:.1e}")
    print(f"  {len(SPACES)} spaces: {nshell} multiplets of shells, {ncsf} CSFs; largest difference {worst:.1e}; "
          f"control without the sign {ctrl:.1f}")
    return nshell, ncsf


def part2(rng):
    print("== 2. Theta^2 = (-1)^N")
    worst = 0.0
    for group, gam in SPACES[:4]:
        sp = S.Space(S.load_group(group), gam)
        for n in range(0, 5):
            dets = S.all_dets(sp, n)
            if not dets:
                continue
            v = {}
            for d in dets:
                for k in d:
                    v[k] = complex(rng.uniform(-1, 1), rng.uniform(-1, 1))
            worst = max(worst, diff(theta(sp, theta(sp, v)), v, 1.0, (-1) ** n))
    check("2 Theta^2 = (-1)^N", worst < TOL, f"{worst:.1e}")
    print(f"  largest difference {worst:.1e}")


def one_body(sp, mats, spin):
    """sum_(PQ) sum_u mats[u][P][Q] <s|spin[u]|s'> a+_(P s) a_(Q s'); spin[u] a 2 x 2 matrix."""
    orbs = CR.orbital_list(sp)
    terms = {}
    for u, M in enumerate(mats):
        for (P, p), (Q, q) in itertools.product(enumerate(orbs), repeat=2):
            v = M[P][Q]
            if abs(v) < 1e-14:
                continue
            for s1, s2 in itertools.product((0, 1), repeat=2):
                w = spin[u][s1][s2]
                if w:
                    key = (("c", sp.so(p[0], p[1], s1)), ("a", sp.so(q[0], q[1], s2)))
                    terms[key] = terms.get(key, 0) + v * w
    return S.Op(terms)


ID2 = [[1, 0], [0, 1]]


def rand_mat(n, rng, kind):
    M = [[0j] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            x = rng.uniform(-1, 1)
            if kind == "real":
                M[i][j] = x
            elif kind == "imag_anti":
                if i < j:
                    M[i][j], M[j][i] = 1j * x, -1j * x
            elif kind == "real_anti":
                if i < j:
                    M[i][j], M[j][i] = x, -x
    return M


def rand_two(n, rng, kind):
    out = {}
    for key in itertools.product(range(n), repeat=4):
        x = rng.uniform(-1, 1)
        out[key] = 1j * x if kind == "imag" else x
    return out


def eps_of(sp, op, nels=(1, 2, 3)):
    """(max |Theta O v - O Theta v|, max |Theta O v + O Theta v|) over all determinants."""
    plus = minus = 0.0
    for n in nels:
        for v in S.all_dets(sp, n):
            a, b = theta(sp, op.apply(v)), op.apply(theta(sp, v))
            plus = max(plus, diff(a, b))
            minus = max(minus, diff(a, b, 1.0, -1.0))
    return plus, minus


def part3(rng):
    print("== 3. Theta O Theta^-1 = eps O")
    sc = C2.SC
    results = []
    for group, gam in (("C3v", ["A1", "E"]), ("Cinfv", ["Sigma+", "Pi"])):
        sp = S.Space(S.load_group(group), gam)
        n = sum(sp.d)
        cases = [
            ("H_SO (i l, s)", +1, one_body(sp, [rand_mat(n, rng, "imag_anti") for _ in range(3)], sc)),
            ("real one-electron h", +1, one_body(sp, [rand_mat(n, rng, "real")], [ID2])),
            ("H_SO2 (i g, s)", +1, C2.hso2_definition(sp, [rand_two(n, rng, "imag") for _ in range(3)])),
            ("H_SS (real d, s s)", +1, C2.hss_definition(sp, {(a, b): rand_two(n, rng, "real")
                                                             for a in range(3) for b in range(3)})),
            ("real two-electron g", +1, C2.two_body_op(sp, (lambda G: lambda P, Q, R, T_, s1, s1p, s2, s2p:
                                                            G[(P, Q, R, T_)] * (s1 == s1p) * (s2 == s2p))(
                rand_two(n, rng, "real")))),
            ("hfs fc (real, s)", -1, one_body(sp, [rand_mat(n, rng, "real") for _ in range(3)], sc)),
            ("hfs sd (real tensor, s)", -1, one_body(sp, [rand_mat(n, rng, "real") for _ in range(3)], sc)),
            ("hfs pso (i l, no spin)", -1, one_body(sp, [rand_mat(n, rng, "imag_anti")], [ID2])),
            ("S_z", -1, one_body(sp, [[[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]], [sc[2]])),
        ]
        for name, eps, op in cases:
            plus, minus = eps_of(sp, op, (1, 2) if "2" in name or "SS" in name or "two" in name else (1, 2, 3))
            err = plus if eps > 0 else minus
            other = minus if eps > 0 else plus
            check("3 " + name, err < TOL and other > 1e-3, f"{group} {err:.1e} {other:.1e}")
            results.append((group, name, eps, err))
        ctrl, _ = eps_of(sp, one_body(sp, [rand_mat(n, rng, "real_anti") for _ in range(3)], sc), (1, 2))
        check("3 control: real antisymmetric l in H_SO", ctrl > 1e-3, f"{ctrl:.1e}")
    for group, name, eps, err in results:
        print(f"  {group:6s} {name:26s} eps = {eps:+d}  largest difference {err:.1e}")
    print("  control: H_SO with a real antisymmetric l is not even")


def part4(rng):
    print("== 4. the linear molecule: Theta J_z = -J_z Theta, Theta H = H Theta")
    for l in (1, 2):
        sp, t, ell = CR.atom("Cinfv", l)
        n = sum(sp.d)
        Lz = one_body(sp, [ell[2]], [ID2])
        Sz = one_body(sp, [[[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]], [C2.SC[2]])
        Jz = Lz + Sz
        hso = CR.h_so(sp, ell)
        energies = [rng.uniform(-1, 1) for _ in range(sp.N)]
        orbs = CR.orbital_list(sp)
        h = one_body(sp, [[[energies[orbs[i][0]] if i == j else 0.0 for j in range(n)] for i in range(n)]], [ID2])
        Hm = h + hso
        pj, mj = eps_of(sp, Jz, (1, 2))
        ph, _ = eps_of(sp, Hm, (1, 2))
        # J_z commutes with H (so its eigenvalues W label the levels)
        comm = 0.0
        for nel in (1, 2):
            for v in S.all_dets(sp, nel):
                comm = max(comm, diff(Jz.apply(Hm.apply(v)), Hm.apply(Jz.apply(v))))
        check(f"4 l={l} Theta J_z = -J_z Theta", mj < TOL, f"{mj:.1e}")
        check(f"4 l={l} Theta H = H Theta", ph < TOL, f"{ph:.1e}")
        check(f"4 l={l} [J_z, H] = 0", comm < 1e-9, f"{comm:.1e}")
        print(f"  l = {l} ({' '.join(sp.gam)}): |Theta J_z + J_z Theta| {mj:.1e}, |[Theta, H]| {ph:.1e}, "
              f"|[J_z, H]| {comm:.1e}")


def main():
    rng = random.Random(33)
    part1()
    part2(rng)
    part3(rng)
    part4(rng)
    print("all ok" if not FAIL else "FAILURES", FAIL)
    return FAIL


if __name__ == "__main__":
    sys.exit(1 if main() else 0)
