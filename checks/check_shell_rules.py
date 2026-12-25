"""Rules around the recursion over shells (docs/SHELL_ENGINE.md, sections 3, 5, 7-10; requests R1 (5), R11 (3, 5),
R13, R15, R16, R17, R18), against determinants. Standard library only.

 1. Special cases of the 9-Gamma of a step (unit = the trivial irrep / spin 0; s = `lfshell.swap_sign`):
      Theta_(k-1) = 1:  N[(h, Phi_k), (g, Phi_(k-1))] = F(h, f, Phi_(k-1); Psi_k)[g, Phi_k]          (one 6-Gamma)
      h_k = 1:          N[(Theta, Phi_k), (f, Psi_(k-1))] = s(f, Phi_(k-1), Phi_k) s(f, Psi_(k-1), Psi_k)
                                                            F(Theta, Phi_(k-1), f; Psi_k)[Psi_(k-1), Phi_k]
      both 1:           delta
    and for the spins N = sqrt([e][f][h][k]) {9j} (the 9j from Racah's 6j), and with the 6-Gamma as a 6j symbol,
    F(a, b, c; d)[e, f] = (-1)^(a+b+c+d) sqrt([e][f]) {a b e; c d f}:
      Theta_(k-1) = 1:  N = (-1)^(h + f + Phi_(k-1) + Psi_k) sqrt([g][Phi_k]) {h f g; Phi_(k-1) Psi_k Phi_k},
      h_k = 1:          N = (-1)^(Theta + f + Phi_k + Psi_(k-1)) sqrt([Psi_(k-1)][Phi_k])
                            {Theta Phi_(k-1) Psi_(k-1); f Psi_k Phi_k}.
 2. Empty and closed shells: a CSF with a closed shell is (the closed shell's creation operators) (the CSF of the
    other shells with the same couplings); no sign.
 3. Two neighbouring shells in the other order:
      (a (b Phi)X)Y = (-1)^(n_a n_b) sum_X' u_space u_spin (b (a Phi)X')Y,
      u = s(b, Phi, X) s(b, X', Y) F(a, Phi, b; Y)[X', X].
 4. Zero rules for the Hamiltonian (`certainly_zero`): never wrong; how many zero pairs they find.
 5. Closed shells c of both CSFs: <Psi|H|Phi> = delta E_core + <Psi'|H_eff|Phi'> with the closed shells dropped,
      h_eff(a, b) = h(a, b) + sum_c [ 2 sqrt([c]/[a]) X^A1(ab; cc) - sum_k s(a, c, k) ([k]/[a]) X^k(ac; cb) ],
      E_core = sum_c [ 2 [c] h(c, c) + 2 [c] X^A1(cc; cc) - sum_k sym(k) [k] X^k(cc; cc) ]
               + sum_(c < c') [ 4 sqrt([c][c']) X^A1(cc; c'c') - 2 sum_k s(c, c', k) [k] X^k(cc'; c'c) ].
 6. Adjoints: with T~_(q mu) = (-1)^(k - mu) (T_(q, -mu))^dagger (so a~ is the adjoint of a+),
      <Phi || T~ || Psi> = eta(kappa; Gamma_Phi, Gamma_Psi) sqrt([Gamma_Psi]/[Gamma_Phi])
                           (-1)^(2k) (-1)^(k + S_Psi - S_Phi) sqrt([S_Psi]/[S_Phi]) <Psi || T || Phi>,
      B^(kappa y -> x)[(q, g), g'] = eta(kappa; x, y) sqrt([x]/[y]) B^(kappa x -> y)[(q, g'), g],
      (A B)^(kappa k)~ = s(kA, kB, kappa) (-1)^(kA + kB - k) (B~ A~)^(kappa k).
 7. Real and complex orbitals of a linear molecule, e_(+-) = (c +- i s)/sqrt 2: the couplings become
    e_m (x) e_m' -> e_(m+m') with the coefficient 1 (Sigma+ = (e+ e- + e- e+)/sqrt 2, Sigma- = i (e+ e- - e- e+)/sqrt 2,
    Sigma- (x) e_(+-) = -+ i e_(+-)); the integrals (e_m1 e_m2 | e_m3 e_m4) vanish unless m1 + m2 + m3 + m4 = 0 and
    are X^|m1+m2|(ab; cd), for m1 + m2 = 0: (X^Sigma+ -+ X^Sigma-)/2 (with sigma orbitals: X^Sigma+, or
    X^Sigma+ / sqrt 2 if only one of the two pairs is sigma sigma); the components (c +- i s)/sqrt 2 of a CSF are
    eigenvectors of L_z with +-Lambda.
Usage: python checks/check_shell_rules.py [--full]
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
import gen_shellops as GO  # noqa: E402
import check_shell_ham as H  # noqa: E402

FAIL = 0
COUNT = {}


def check(tag, ok, msg=""):
    global FAIL
    COUNT[tag] = COUNT.get(tag, 0) + 1
    if not ok:
        FAIL += 1
        print("  FAIL", tag, msg)


# ---------------------------------------------------------------- SU(2) 6j, 9j (doubled arguments)
def tri(a, b, c):
    f = math.factorial
    if (a + b + c) % 2 or c < abs(a - b) or c > a + b:
        return None
    return f((a + b - c) // 2) * f((a - b + c) // 2) * f((-a + b + c) // 2) / f((a + b + c) // 2 + 1)


def sixj(a, b, c, d, e, f):
    ts = [tri(a, b, c), tri(a, e, f), tri(d, b, f), tri(d, e, c)]
    if None in ts:
        return 0.0
    fa = math.factorial
    lo = max(a + b + c, a + e + f, d + b + f, d + e + c) // 2
    hi = min(a + b + d + e, a + c + d + f, b + c + e + f) // 2
    s = 0.0
    for t in range(lo, hi + 1):
        s += (-1) ** t * fa(t + 1) / (fa(t - (a + b + c) // 2) * fa(t - (a + e + f) // 2) * fa(t - (d + b + f) // 2)
                                     * fa(t - (d + e + c) // 2) * fa((a + b + d + e) // 2 - t)
                                     * fa((a + c + d + f) // 2 - t) * fa((b + c + e + f) // 2 - t))
    return math.sqrt(math.prod(ts)) * s


def ninej(j1, j2, j3, j4, j5, j6, j7, j8, j9):
    s = 0.0
    for x in range(0, 40):
        v = sixj(j1, j4, j7, j8, j9, x) * sixj(j2, j5, j8, j4, x, j6) * sixj(j3, j6, j9, x, j1, j2)
        if v:
            s += (-1) ** x * (x + 1) * v
    return s


def bend_sign(tab, kap, x, y):
    """eta(kappa; x, y): B^(kappa y -> x)[(q, g), g'] = eta sqrt([x]/[y]) B^(kappa x -> y)[(q, g'), g]."""
    A, B = tab.cgs(kap, y, x)[0], tab.cgs(kap, x, y)[0]
    dk, dx, dy = tab.dim(kap), tab.dim(x), tab.dim(y)
    s = sum(A[q * dy + g][gp] * B[q * dx + gp][g] for q in range(dk) for g in range(dy) for gp in range(dx))
    s /= math.sqrt(dx * dy)
    assert abs(abs(s) - 1) < 1e-9, (kap, x, y, s)
    return 1 if s > 0 else -1


# ---------------------------------------------------------------- 1
def part1(rng):
    S.SPIN.unit = 0
    tabs = [("C_inf_v (closed form)", LL.Linear(), ["Sigma+", "Sigma-"] + [LL.Linear().name("E", n) for n in range(1, 8)]),
            ("O", S.Grp(S.load_group("O")), None), ("D3h", S.Grp(S.load_group("D3h")), None),
            ("SU(2)", S.SPIN, list(range(0, 6)))]
    for name, tab, labels in tabs:
        labels = labels or tab.labels
        u = tab.unit
        for _ in range(400):
            h, f, Phi = (rng.choice(labels) for _ in range(3))
            g = rng.choice(tab.products(h, f))
            Phik = rng.choice(tab.products(f, Phi))
            cand = [x for x in tab.products(h, Phik) if x in tab.products(g, Phi)]
            if cand:
                Psik = rng.choice(cand)
                n = S.nine_entry(tab, h, u, f, Phi, Psik, h, Phik, g, Phi)
                check("1 Theta = 1: one 6-Gamma", abs(n - S.six_entry(tab, h, f, Phi, Psik, g, Phik)) < 1e-10, name)
                if tab is S.SPIN:
                    v = (-1) ** ((h + f + Phi + Psik) // 2) * math.sqrt((g + 1) * (Phik + 1))
                    check("1 spin, Theta = 1: 6j", (h + f + Phi + Psik) % 2 == 0 and
                          abs(n - v * sixj(h, f, g, Phi, Psik, Phik)) < 1e-10, f"{(h, f, g, Phi, Psik, Phik)}")
            Th = h
            Psi1 = rng.choice(tab.products(Th, Phi))
            cand = [x for x in tab.products(Th, Phik) if x in tab.products(f, Psi1)]
            if cand:
                Psik = rng.choice(cand)
                n = S.nine_entry(tab, u, Th, f, Phi, Psik, Th, Phik, f, Psi1)
                v = (S.swap_sign(tab, f, Phi, Phik) * S.swap_sign(tab, f, Psi1, Psik)
                     * S.six_entry(tab, Th, Phi, f, Psik, Psi1, Phik))
                check("1 h = 1: one 6-Gamma and two exchange signs", abs(n - v) < 1e-10, name)
                if tab is S.SPIN:
                    v = (-1) ** ((Th + f + Phik + Psi1) // 2) * math.sqrt((Psi1 + 1) * (Phik + 1))
                    check("1 spin, h = 1: 6j", (Th + f + Phik + Psi1) % 2 == 0 and
                          abs(n - v * sixj(Th, Phi, Psi1, f, Psik, Phik)) < 1e-10, f"{(Th, f, Phi, Psi1, Psik, Phik)}")
            for Psi1 in labels[:4]:
                for Psik in tab.products(f, Psi1):
                    n = S.nine_entry(tab, u, u, f, Phi, Psik, u, Phik, f, Psi1)
                    check("1 both 1: delta", abs(n - (1.0 if (Psi1, Psik) == (Phi, Phik) else 0.0)) < 1e-10, name)
    for _ in range(300):
        a, b, c, d = (rng.randrange(0, 5) for _ in range(4))
        e, f = rng.choice(S.SPIN.products(a, b)), rng.choice(S.SPIN.products(c, d))
        h, k = rng.choice(S.SPIN.products(a, c)), rng.choice(S.SPIN.products(b, d))
        cand = [x for x in S.SPIN.products(e, f) if x in S.SPIN.products(h, k)]
        if cand:
            g = rng.choice(cand)
            n = S.nine_entry(S.SPIN, a, b, c, d, g, e, f, h, k)
            v = math.sqrt((e + 1) * (f + 1) * (h + 1) * (k + 1)) * ninej(a, b, e, c, d, f, h, k, g)
            check("1 spin 9-Gamma = sqrt([e][f][h][k]) 9j", abs(n - v) < 1e-10)


# ---------------------------------------------------------------- 2, 3
def part23(rng):
    for group, gammas in (("Cinfv", ["Sigma+", "Pi", "Pi"]), ("C3v", ["E", "E", "A1"]), ("O", ["E", "T2", "A1"])):
        sp = S.Space(S.load_group(group), gammas)
        sts = [S.shell_states(sp, s) for s in range(sp.N)]
        flat = [[m for n in sorted(x) for m in x[n]] for x in sts]
        A1 = sp.G.unit
        for s_ in range(sp.N):             # the closed shell against the determinant of the fermion order
            top = flat[s_][-1].comps[(0, 0)]
            dd = sp.d[s_]
            check("2 closed shell = (-1)^(d(d-1)/2) times the determinant",
                  len(top) == 1 and abs(list(top.values())[0] - (-1) ** (dd * (dd - 1) // 2)) < 1e-12, group)
        # 2: the middle shell closed (or empty)
        for mid in (flat[1][-1], flat[1][0]):
            assert (mid.Gam, mid.S2) == (A1, 0)
            for lo in flat[0]:
                for hi in flat[2]:
                    for g in sp.G.products(hi.Gam, lo.Gam):
                        for s2 in S.SPIN.products(hi.S2, lo.S2):
                            full = S.couple(sp, hi, S.couple(sp, mid, lo, lo.Gam, lo.S2), g, s2)
                            rest = S.couple(sp, hi, lo, g, s2)
                            op = S.vec_op(mid.comps[(0, 0)])
                            w = 0.0
                            for key, v in rest.comps.items():
                                x, y = op.apply(v), full.comps[key]
                                w = max(w, max((abs(x.get(k, 0.0) - y.get(k, 0.0)) for k in set(x) | set(y)),
                                               default=0.0))
                            check("2 closed or empty shell drops out of the chain", w < 1e-10, group)
        # 3: the two upper shells in the other order
        for _ in range(60):
            a, b, Phi = rng.choice(flat[2]), rng.choice(flat[1]), rng.choice(flat[0])
            Xs = [(x, s) for x in sp.G.products(b.Gam, Phi.Gam) for s in S.SPIN.products(b.S2, Phi.S2)]
            X = rng.choice(Xs)
            Ys = [(y, s) for y in sp.G.products(a.Gam, X[0]) for s in S.SPIN.products(a.S2, X[1])]
            Y = rng.choice(Ys)
            one = S.couple(sp, a, S.couple(sp, b, Phi, *X), *Y)
            for xg in sp.G.products(a.Gam, Phi.Gam):
                for xs in S.SPIN.products(a.S2, Phi.S2):
                    if Y[0] not in sp.G.products(b.Gam, xg) or Y[1] not in S.SPIN.products(b.S2, xs):
                        continue
                    two = S.couple(sp, b, S.couple(sp, a, Phi, xg, xs), *Y)
                    ov = S.dot(two.comps[(0, Y[1])], one.comps[(0, Y[1])])
                    u = (-1) ** (a.n * b.n)
                    for tab, la, lb, lp, lx, lxp, ly in ((sp.G, a.Gam, b.Gam, Phi.Gam, X[0], xg, Y[0]),
                                                         (S.SPIN, a.S2, b.S2, Phi.S2, X[1], xs, Y[1])):
                        u *= (S.swap_sign(tab, lb, lp, lx) * S.swap_sign(tab, lb, lxp, ly)
                              * S.six_entry(tab, la, lp, lb, ly, lxp, lx))
                    check("3 two shells in the other order", abs(ov - u) < 1e-10, f"{group} {ov} {u}")


# ---------------------------------------------------------------- 4
def certainly_zero(bra, ket):
    """True if <bra|H|ket> vanishes by the occupations, shell states and couplings alone (H one- and two-body,
    scalar). bra, ket: [(shell state Mult, Gamma_k, 2S_k)] for the shells 1..N."""
    N = len(bra)
    if (bra[-1][1], bra[-1][2]) != (ket[-1][1], ket[-1][2]):
        return True
    dn = [bra[k][0].n - ket[k][0].n for k in range(N)]
    if any(abs(x) > 2 for x in dn) or sum(abs(x) for x in dn) > 4:
        return True
    base = {k for k in range(N) if dn[k] or bra[k][0].label != ket[k][0].label}
    J = [j for j in range(N - 1) if (bra[j][1], bra[j][2]) != (ket[j][1], ket[j][2])]
    slots = lambda T: sum(abs(dn[k]) if dn[k] else 2 for k in T)
    if slots(base) > 4:
        return True
    if not J:
        return False
    lo, hi = min(J), max(J)             # a chain must touch a shell <= lo and a shell > hi
    for extra in [()] + [(k,) for k in range(N)] + list(itertools.combinations(range(N), 2)):
        T = base | set(extra)
        if T and slots(T) <= 4 and min(T) <= lo and max(T) > hi:
            return False
    return True


def part4(full):
    rng = random.Random(5)
    for group, gammas, secs in (("Cinfv", ["Sigma+", "Pi", "Sigma+", "Pi", "Sigma+"], [(4, "Sigma+", 0), (5, "Pi", 1)]),
                                ("C1", ["A"] * 6, [(4, "A", 0), (5, "A", 1)]),
                                ("C3v", ["E", "A1", "E", "A1"], [(5, "E", 1)])):
        sp = S.Space(S.load_group(group), gammas)
        h, g, pos = H.random_integrals(sp, rng)
        Hd = H.direct_H(sp, h, g, pos)
        for nel, Gam, S2 in secs[:None if full else 1]:
            cs = H.csfs(sp, nel, Gam, S2)
            img = [Hd.apply(m.comps[(0, S2)]) for _, m in cs]
            nz = z = found = 0
            for i, (bra, mb) in enumerate(cs):
                for j, (ket, mk) in enumerate(cs):
                    v = S.dot(mb.comps[(0, S2)], img[j])
                    cz = certainly_zero(bra, ket)
                    if abs(v) > 1e-9:
                        nz += 1
                        check("4 a pair the rules call zero is zero", not cz, f"{group} {i} {j} {v}")
                    else:
                        z += 1
                        found += cz
            print(f"  4 {group} {'.'.join(gammas)} {(nel, Gam, S2)}: {len(cs)} CSFs, {nz} nonzero pairs, "
                  f"{z} zero pairs of which the rules find {found}")


# ---------------------------------------------------------------- 5
def part5(rng):
    for group, gammas, closed, secs in (
            ("Cinfv", ["Sigma+", "Pi", "Sigma+", "Pi"], [1], [(7, "Pi", 1), (6, "Sigma+", 0), (6, "Sigma-", 2)]),
            ("Cinfv", ["Sigma+", "Pi", "Sigma+", "Pi"], [0, 3], [(8, "Pi", 1), (8, "Sigma+", 0)]),
            ("C3v", ["E", "A1", "E"], [0], [(6, "E", 1), (7, "A1", 1)]),
            ("O", ["T2", "E", "A1"], [0, 2], [(10, "E", 0), (9, "E", 1)])):
        sp = S.Space(S.load_group(group), gammas)
        G = sp.G
        h, g, pos = H.random_integrals(sp, rng)
        hred, X = H.reduced_integrals(sp, h, g, pos)
        Hd = H.direct_H(sp, h, g, pos)
        A1 = G.unit
        d = sp.d
        ecore = 0.0
        for c in closed:
            ecore += 2 * d[c] * hred[(c, c)] + 2 * d[c] * X[(c, c, c, c, A1)]
            for kap in G.products(gammas[c], gammas[c]):
                ecore -= S.swap_sign(G, gammas[c], gammas[c], kap) * G.dim(kap) * X[(c, c, c, c, kap)]
        for c, c2 in itertools.combinations(closed, 2):
            ecore += 4 * math.sqrt(d[c] * d[c2]) * X[(c, c, c2, c2, A1)]
            for kap in G.products(gammas[c], gammas[c2]):
                ecore -= 2 * S.swap_sign(G, gammas[c], gammas[c2], kap) * G.dim(kap) * X[(c, c2, c2, c, kap)]
        keep = [s for s in range(sp.N) if s not in closed]
        sp2 = S.Space(sp.t, [gammas[s] for s in keep])
        orbs2 = H.orbitals(sp2)
        pos2 = {o: k for k, o in enumerate(orbs2)}
        n2 = len(orbs2)
        big = lambda o: pos[(keep[o[0]], o[1])]
        h2 = [[0.0] * n2 for _ in range(n2)]
        for (a, i) in orbs2:
            for (b, j) in orbs2:
                if i != j or sp2.gam[a] != sp2.gam[b]:
                    continue
                A, B = keep[a], keep[b]
                v = hred[(A, B)]
                for c in closed:
                    v += 2 * math.sqrt(d[c] / d[A]) * X[(A, B, c, c, A1)]
                    for kap in G.products(gammas[A], gammas[c]):
                        v -= S.swap_sign(G, gammas[A], gammas[c], kap) * G.dim(kap) / d[A] * X[(A, c, c, B, kap)]
                h2[pos2[(a, i)]][pos2[(b, j)]] = v
        g2 = {(pos2[p], pos2[q], pos2[r], pos2[s]): g[(big(p), big(q), big(r), big(s))]
              for p, q, r, s in itertools.product(orbs2, repeat=4)}
        Hs = H.direct_H(sp2, h2, g2, pos2)
        nclosed = sum(2 * d[c] for c in closed)
        for nel, Gam, S2 in secs:
            cs = [(ch, m) for ch, m in H.csfs(sp, nel, Gam, S2) if all(ch[c][0].n == 2 * d[c] for c in closed)]
            small = {tuple((st.label, x, s) for st, x, s in ch): m for ch, m in H.csfs(sp2, nel - nclosed, Gam, S2)}
            check("5 the CSFs with the closed shells dropped are the CSFs of the other shells", len(cs) == len(small),
                  f"{group} {len(cs)} {len(small)}")
            ms = [small[tuple((ch[s][0].label, ch[s][1], ch[s][2]) for s in keep)] for ch, _ in cs]
            for i, (_, mb) in enumerate(cs):
                for j, (_, mk) in enumerate(cs):
                    v = S.dot(mb.comps[(0, S2)], Hd.apply(mk.comps[(0, S2)]))
                    w = S.dot(ms[i].comps[(0, S2)], Hs.apply(ms[j].comps[(0, S2)])) + (ecore if i == j else 0.0)
                    check("5 closed shells: E_core + H_eff", abs(v - w) < 1e-8, f"{group} {closed} {v} {w}")


# ---------------------------------------------------------------- 6
def adjoint(T):
    comps = {}
    for (q, mu), _ in T.comps.items():
        comps[(q, mu)] = T.comps[(q, -mu)].dagger() * ((-1) ** ((T.k2 - mu) // 2))
    return S.TOp(T.kap, T.k2, comps)


def part6():
    for group, gamma in (("C1", "A"), ("Cinfv", "Pi"), ("Cinfv", "Sigma-"), ("C3v", "E"), ("O", "T2"), ("Td", "E")):
        sp = S.Space(S.load_group(group), [gamma])
        states = [m for n, lst in sorted(S.shell_states(sp, 0).items()) for m in lst]
        dets = [v for n in range(0, 2 * sp.d[0] + 1) for v in S.all_dets(sp, n)]
        C, A = S.create_op(sp, 0), S.ann_op(sp, 0)
        check("6 a~ is the adjoint of a+", S.same_op(adjoint(C), A, dets) < 1e-12)
        ops = GO.operators(sp)
        for desc, T in ops:
            Tb = adjoint(T)
            for Psi in states:
                for Phi in states:
                    if Psi.n - Phi.n != desc["dn"]:
                        continue
                    rs, _ = S.reduced(sp, Psi, T, Phi)
                    rb, w = S.reduced(sp, Phi, Tb, Psi)
                    if not rs:
                        continue
                    lam = (bend_sign(sp.G, T.kap, Phi.Gam, Psi.Gam) * math.sqrt(sp.G.dim(Psi.Gam) / sp.G.dim(Phi.Gam))
                           * (-1) ** T.k2 * (-1) ** ((T.k2 + Psi.S2 - Phi.S2) // 2)
                           * math.sqrt((Psi.S2 + 1) / (Phi.S2 + 1)))
                    check("6 reduced element of the adjoint", w < 1e-9 and abs(rb[0] - lam * rs[0]) < 1e-9,
                          f"{group} {gamma} {desc}")
        # adjoint of a coupled product
        pairs = [T for desc, T in ops if desc["op"] in ("C", "A", "CA", "CC", "AA")]
        for X in pairs[:8]:
            for Y in pairs[:8]:
                for kap in sp.G.products(X.kap, Y.kap):
                    for k2 in S.SPIN.products(X.k2, Y.k2):
                        P = S.cprod(sp, X, Y, kap, k2)
                        Q = S.cprod(sp, adjoint(Y), adjoint(X), kap, k2)
                        sg = S.swap_sign(sp.G, X.kap, Y.kap, kap) * (-1) ** ((X.k2 + Y.k2 - k2) // 2)
                        Q = S.TOp(Q.kap, Q.k2, {key: o * float(sg) for key, o in Q.comps.items()})
                        check("6 adjoint of a coupled product", S.same_op(adjoint(P), Q, dets) < 1e-10,
                              f"{group} {gamma}")


# ---------------------------------------------------------------- 7
def part7(rng):
    Lin = LL.Linear()
    r = LL.R2
    U = {1: [[1.0]], 2: [[r, r], [1j * r, -1j * r]]}        # columns e+, e- in (c, s)
    names = ["Sigma+", "Sigma-"] + [Lin.name("E", n) for n in range(1, 10)]

    def m_of(x, i):
        return 0 if Lin.dim(x) == 1 else (Lin.lam(x) if i == 0 else -Lin.lam(x))
    for x in names:
        for y in names:
            for z in Lin.products(x, y):
                B = Lin.cgs(x, y, z)[0]
                Ux, Uy, Uz = U[Lin.dim(x)], U[Lin.dim(y)], U[Lin.dim(z)]
                dx, dy, dz = len(Ux), len(Uy), len(Uz)
                for i in range(dx):
                    for j in range(dy):
                        for k in range(dz):
                            v = sum(Ux[p][i].conjugate() * Uy[q][j].conjugate() * B[p * dy + q][s] * Uz[s][k]
                                    for p in range(dx) for q in range(dy) for s in range(dz)
                                    ) if dx * dy * dz > 1 else B[0][0]
                            mi, mj, mk = m_of(x, i), m_of(y, j), m_of(z, k)
                            kx, ky, kz = Lin.parse(x)[0], Lin.parse(y)[0], Lin.parse(z)[0]
                            if mi + mj != mk:
                                want = 0
                            elif kz == "+" and dx == 2:
                                want = r
                            elif kz == "-" and dx == 2:
                                want = 1j * r if i == 0 else -1j * r
                            elif "-" in (kx, ky) and dz == 2:
                                want = -1j if mk > 0 else 1j
                            else:
                                want = 1
                            check("7 couplings in the complex basis", abs(v - want) < 1e-12, f"{x} {y} {z} {i}{j}{k}")
    # integrals
    gammas = ["Sigma+", "Pi", "Delta", "Pi"]
    sp = S.Space(S.load_group("Cinfv"), gammas)
    h, g, pos = H.random_integrals(sp, rng)
    hred, X = H.reduced_integrals(sp, h, g, pos)
    for a, b, c, d in itertools.product(range(sp.N), repeat=4):
        sh = (a, b, c, d)
        Us = [U[sp.d[s]] for s in sh]
        for idx in itertools.product(*[range(sp.d[s]) for s in sh]):
            v = sum(math.prod(Us[t][p[t]][idx[t]] for t in range(4))
                    * g[tuple(pos[(sh[t], p[t])] for t in range(4))]
                    for p in itertools.product(*[range(sp.d[s]) for s in sh]))
            m = [m_of(gammas[sh[t]], idx[t]) for t in range(4)]
            if sum(m):
                want = 0.0
            elif m[0] + m[1]:
                want = X.get((a, b, c, d, Lin.name("E", abs(m[0] + m[1]))), 0.0)
            elif m[0] == 0 or m[2] == 0:       # a pair of sigma orbitals: Sigma+ with the coefficient 1
                want = X.get((a, b, c, d, "Sigma+"), 0.0) * (1 if m[0] == 0 and m[2] == 0 else r)
            else:
                xp, xm = X.get((a, b, c, d, "Sigma+"), 0.0), X.get((a, b, c, d, "Sigma-"), 0.0)
                want = (xp - xm) / 2 if m[0] == m[2] else (xp + xm) / 2
            check("7 integrals over complex orbitals", abs(v - want) < 1e-10, f"{sh} {idx} {v} {want}")
    # L_z on the components of CSFs
    Lz = S.Op()
    for s in range(sp.N):
        lam = Lin.lam(gammas[s])
        if sp.d[s] == 2:
            for sg in (0, 1):
                Lz = Lz + (S.Op.c(sp.so(s, 1, sg)) * S.Op.a(sp.so(s, 0, sg))
                           - S.Op.c(sp.so(s, 0, sg)) * S.Op.a(sp.so(s, 1, sg))) * (1j * lam)
    for nel, Gam, S2 in ((3, "Phi", 1), (4, "Delta", 0), (4, "Sigma-", 2), (3, "Pi", 3), (4, "Gamma", 0)):
        for _, m in H.csfs(sp, nel, Gam, S2):
            if sp.G.dim(Gam) == 1:
                w = max((abs(v) for v in Lz.apply(m.comps[(0, S2)]).values()), default=0.0)
            else:
                vec = S.axpy(m.comps[(0, S2)], 1j, m.comps[(1, S2)])
                out = Lz.apply(vec)
                lam = Lin.lam(Gam)
                w = max(abs(out.get(k, 0.0) - lam * vec.get(k, 0.0)) for k in set(out) | set(vec))
            check("7 (c + i s)/sqrt 2 of a CSF has L_z = +Lambda", w < 1e-10, f"{(nel, Gam, S2)} {w}")


def main(argv):
    full = "--full" in argv
    rng = random.Random(20261211)
    print("== rules around the recursion over shells")
    part1(rng)
    part23(rng)
    part4(full)
    part5(rng)
    part6()
    part7(rng)
    for tag in sorted(COUNT):
        print(f"  {tag}: {COUNT[tag]}")
    print(f"FAILURES {FAIL}")
    return 1 if FAIL else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
