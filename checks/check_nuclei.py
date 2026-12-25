"""Hyperfine operators of equivalent nuclei as tensors of the group (hexpr R34; docs/SHELL_ENGINE.md section 21).
Checked, not proved. Standard library only.

For orbits of nuclei in C2v (NH2), C3v (NH3, and a general point), D3h, Td (CH4), Oh (H6+, octahedron) and D6h (the
ring of benzene), and the kinds fc, pso, sd (tools/lfnuclei.py):
  1. the combinations c^(kappa r q) move with the table: M(g) c^q = sum_q' rho_kappa(g)_(q' q) c^q'; they are
     orthonormal and complete (n x nh of them);
  2. the number of copies of the unit irrep is the dimension of the components fixed by the stabilizer of A_1
     (Frobenius reciprocity);
  3. a level of a one-dimensional irrep: with P F^(A_1)_h P = T_(h w) P S_w P (T fixed by the stabilizer) and
     T^(i) = D(g_i) T (A_i = g_i A_1, any such g_i), the combinations t^(kappa r q)_w = sum c T^(i) vanish unless kappa
     is the unit irrep, and T_(h w) = sum_r c^(A1 r)_(1 h) t^(A1 r)_w (the representative from the unit irreps alone);
  4. the integrals of another nucleus from those of the representative: for fc and s functions on a symmetric set of
     centres, <p| delta(r - A_i) |q> = <g_i^-1 p| delta(r - A_1) |g_i^-1 q> (the functions moved by the group).
Control: the permutation of the nuclei taken the other way (g^-1 for g) breaks item 1 for a non-abelian group.
"""
import math
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "tools"))
import lfshell as S  # noqa: E402
import lfnuclei as N  # noqa: E402

FAIL = 0
TOL = 1e-9


def check(tag, ok, msg=""):
    global FAIL
    if not ok:
        FAIL += 1
        print("FAIL", tag, msg)


CASES = [("C2v", (0.0, 0.8, -0.6), "NH2"), ("C3v", (0.9, 0.0, -0.4), "NH3"), ("C3v", (0.7, 0.3, -0.2), "general"),
         ("D3h", (1.0, 0.0, 0.0), "BF3"), ("Td", (0.6, 0.6, 0.6), "CH4"), ("Oh", (0.0, 0.0, 1.0), "H6+"),
         ("D6h", (1.0, 0.0, 0.0), "C6H6 H")]


def law(t, cs, A1, kind, perm=None):
    pos, pm = N.orbit(t, A1)
    Ms = N.big_rep(perm or pm, N.kind_rep(t, kind))
    rho = {r["label"]: [[[N.re_(x) for x in row] for row in M] for M in r["matrices"]] for r in t["irreps"]}
    worst = 0.0
    for kap, r, c in cs:
        for g, M in enumerate(Ms):
            for q in range(len(c)):
                lhs = N.matvec(M, c[q])
                rhs = [sum(rho[kap][g][qq][q] * c[qq][a] for qq in range(len(c))) for a in range(len(lhs))]
                worst = max(worst, max(abs(x - y) for x, y in zip(lhs, rhs)))
    return worst


def main():
    rng = random.Random(34)
    total = 0
    for group, A1, name in CASES:
        t = S.load_group(group)
        pos, perm = N.orbit(t, A1)
        n = len(pos)
        unit = t["irreps"][0]["label"]
        stab = N.stabilizer(perm)
        line = []
        for kind in N.KINDS:
            cs = N.orbit_tensors(t, A1, kind)
            D = N.kind_rep(t, kind)
            nh = len(D[0])
            vecs = [v for _, _, c in cs for v in c]
            # 1
            e1 = law(t, cs, A1, kind)
            eo = max(abs(sum(x * y for x, y in zip(u, v)) - (1.0 if i == j else 0.0))
                     for i, u in enumerate(vecs) for j, v in enumerate(vecs))
            check(f"1 {group} {name} {kind} law", e1 < TOL, f"{e1:.1e}")
            check(f"1 {group} {name} {kind} orthonormal, complete", eo < TOL and len(vecs) == n * nh,
                  f"{eo:.1e} {len(vecs)} {n * nh}")
            # 2 Frobenius
            fixed = sum(sum(D[g][h][h] for h in range(nh)) for g in stab) / len(stab)
            nunit = sum(1 for k, _, _ in cs if k == unit)
            check(f"2 {group} {name} {kind} copies of the unit irrep", abs(fixed - nunit) < 1e-9, f"{fixed} {nunit}")
            # 3 one-dimensional level
            T = [[rng.uniform(-1, 1) for _ in range(3)] for _ in range(nh)]
            T = [[sum(D[s][hp][h] * T[hp][w] for s in stab for hp in range(nh)) / len(stab) for w in range(3)]
                 for h in range(nh)]                 # T = mean of D(s)^T T over the stabilizer
            gi = {}
            for g, row in enumerate(perm):
                gi.setdefault(row[0], g)
            Ti = {}
            for i in range(n):
                g = gi[i]
                Ti[i] = [[sum(D[g][h][hp] * T[hp][w] for hp in range(nh)) for w in range(3)] for h in range(nh)]
            # any other g with g A_1 = A_i gives the same T^(i)
            alt = 0.0
            for g, row in enumerate(perm):
                i = row[0]
                Tg = [[sum(D[g][h][hp] * T[hp][w] for hp in range(nh)) for w in range(3)] for h in range(nh)]
                alt = max(alt, max(abs(Tg[h][w] - Ti[i][h][w]) for h in range(nh) for w in range(3)))
            tk = []
            for kap, r, c in cs:
                for q in range(len(c)):
                    tk.append((kap, r, q, c[q], [sum(c[q][i * nh + h] * Ti[i][h][w] for i in range(n) for h in range(nh))
                                                 for w in range(3)]))
            nonunit = max([max(abs(x) for x in v) for k, _, _, _, v in tk if k != unit] or [0.0])
            back = [[sum(c[h] * v[w] for k, _, _, c, v in tk if k == unit) for w in range(3)] for h in range(nh)]
            eb = max(abs(back[h][w] - T[h][w]) for h in range(nh) for w in range(3))
            check(f"3 {group} {name} {kind} T^(i) well defined", alt < TOL, f"{alt:.1e}")
            check(f"3 {group} {name} {kind} only the unit irrep", nonunit < TOL, f"{nonunit:.1e}")
            check(f"3 {group} {name} {kind} T from the unit irrep", eb < TOL, f"{eb:.1e}")
            total += len(vecs)
            line.append(f"{kind} {len(vecs)} ({nunit} x {unit})")
        print(f"  {group:4s} {name:8s} {n} nuclei, stabilizer {len(stab)}: " + ", ".join(line))
    # 4. fc integrals of another nucleus from the representative
    worst4 = 0.0
    for group, A1, name in CASES[:5]:
        t = S.load_group(group)
        pos, perm = N.orbit(t, A1)
        cpos, cperm = N.orbit(t, (0.3, -0.5, 0.7))            # the centres of s functions: a general orbit
        centres = [[0.0, 0.0, 0.0]] + cpos
        alpha = [0.8] + [1.3] * len(cpos)

        def phi(p, r):
            return math.exp(-alpha[p] * sum((r[a] - centres[p][a]) ** 2 for a in range(3)))

        def fperm(g):                                        # g moves the function p to the function fperm[p]
            return [0] + [1 + j for j in cperm[g]]
        nf = len(centres)
        I1 = [[phi(p, pos[0]) * phi(q, pos[0]) for q in range(nf)] for p in range(nf)]
        for g, row in enumerate(perm):
            i = row[0]
            f = fperm(g)
            inv = [0] * nf
            for p in range(nf):
                inv[f[p]] = p
            for p in range(nf):
                for q in range(nf):
                    direct = phi(p, pos[i]) * phi(q, pos[i])
                    worst4 = max(worst4, abs(direct - I1[inv[p]][inv[q]]))
    check("4 fc integrals of A_i from A_1", worst4 < 1e-12, f"{worst4:.1e}")
    print(f"  4. fc integrals of the other nuclei from the representative: largest difference {worst4:.1e}")
    # control
    t = S.load_group("C3v")
    pos, perm = N.orbit(t, CASES[2][1])
    nG = len(perm)
    inv = []
    Rs = N.ops(t)
    for g in range(nG):
        for h in range(nG):
            P = [[sum(Rs[g][a][k] * Rs[h][k][b] for k in range(3)) for b in range(3)] for a in range(3)]
            if max(abs(P[a][b] - (1.0 if a == b else 0.0)) for a in range(3) for b in range(3)) < 1e-9:
                inv.append(h)
    wrong = [perm[inv[g]] for g in range(nG)]
    cs = N.orbit_tensors(t, CASES[2][1], "pso")
    ec = law(t, cs, CASES[2][1], "pso", perm=wrong)
    check("control: the permutation the other way", ec > 1e-3, f"{ec:.1e}")
    print(f"  {total} combinations; control (g^-1 in place of g): {ec:.2f}")
    print("all ok" if not FAIL else "FAILURES", FAIL)
    return FAIL


if __name__ == "__main__":
    sys.exit(1 if main() else 0)
