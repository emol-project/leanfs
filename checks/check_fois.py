"""The first-order interacting space (docs/SHELL_ENGINE.md, section 18; tools/lffois.py) against determinants.
Standard library only.

For every example of tools/lffois.py (references Phi_i, a sector of target CSFs):
 1. the coefficient <Psi| O_I |Phi_i> of every target and every representative I, from the formulas (sections 4 to 6),
    equals the matrix element on determinants of the Hamiltonian whose only nonzero reduced integral is I (with its
    images under the symmetries of section 5, as in checks/check_csfme.py); so the CSFs that interact are those of
    the determinants;
 2. the dimension of the first-order interacting space for every occupation of the shells: the rank of the formula's
    coefficients = the rank of the vectors P_nu Q O_I Psi_0 on determinants (Q removes the references, P_nu keeps the
    determinants with the occupations nu); also for the whole reference space; the basis of lffois.Fois.basis is
    orthonormal and spans the same space;
 3. the test on labels `may_interact` is never wrong: on the references of 1 and on every pair of CSFs of the test
    numbers tables/lf/csfme_*.json (whose zeros check_csfme.py proves on determinants); how many zero pairs it finds,
    and how many section 7's `certainly_zero` finds;
 4. one external electron (section 18, item 4): for the targets Psi = (alpha_e X)^(Gamma_0 S_0) with one electron in a
    shell e that is empty in the references and above all their occupied shells, Psi interacts if and only if the
    multiplet X of the shells below has a nonzero overlap with a vector a_(e i sigma) O_I Phi_0 (determinants);
    and the step factor of the shell e is N_space N_spin with
      |N_space| = sqrt([Gamma_X] / ([gamma_e] [Gamma_0])),  N_spin = (-1)^(S_0 - S_X + 1/2) sqrt([S_X] / (2 [S_0]))
    for every coupling of the group tables C3v, O, Cinfv, D3h, D4h and spins up to 6;
 5. the order of the shells: with C1 and the reference i^2 j^2 k (doublet) the number of interacting CSFs depends on
    which shell is the open one; the dimension of the space does not.
Controls: Q left out; the test on labels with a spin rank smaller by one: each must fail.
Usage: python checks/check_fois.py
"""
import glob
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "tools"))
sys.path.insert(0, HERE)
import lftab as L  # noqa: E402
import lfshell as S  # noqa: E402
import lffois as F  # noqa: E402
import check_csfme as CM  # noqa: E402
import check_shell_rules as R  # noqa: E402

TOL = 1e-9
FAIL = 0
COUNT = {}
QUIET = False


def check(tag, ok, msg=""):
    global FAIL
    COUNT[tag] = COUNT.get(tag, 0) + 1
    if not ok:
        FAIL += 1
        if FAIL < 20 and not QUIET:
            print("  FAIL", tag, msg)


def occ_of_mask(sp, mask):
    occ = [0] * sp.N
    p = 0
    while mask >> p:
        if mask >> p & 1:
            occ[sp.where(p)[0]] += 1
        p += 1
    return tuple(occ)


def restrict(sp, vec, occ):
    return {m: v for m, v in vec.items() if occ_of_mask(sp, m) == occ}


def example(name, group, gammas, sector, refs, signs=True, use_q=True):
    """Parts 1, 2 and 4 for one example; returns the number of failures it caused."""
    before = FAIL
    n, Gam, S2 = sector
    fo = F.Fois(group, gammas)
    sp = fo.sp
    built = fo.csfs(n, Gam, S2, build=True)
    mult = {fo.key(c): m for c, m in built}
    R_ = [F.find(fo, n, Gam, S2, r) for r in refs]
    res = fo.analyse(R_, n, Gam, S2)
    targets = res["targets"]
    reps = sorted({rep for rep, _, _ in fo.terms()}, key=lambda r: (len(r), r))
    ops = {rep: CM.operator(sp, {rep: 1.0}, signs) for rep in reps}
    comp = (0, S2)
    phis = [mult[fo.key(r)].comps[comp] for r in R_]
    img = {(i, rep): op.apply(phis[i]) for i in range(len(R_)) for rep, op in ops.items()}
    # 1
    worst = 0.0
    for c, vec in targets:
        psi = mult[fo.key(c)].comps[comp]
        for (i, rep), w in img.items():
            v = S.dot(psi, w)
            worst = max(worst, abs(v - vec.get((i, rep), 0.0)))
            check("1 coefficients", abs(v - vec.get((i, rep), 0.0)) < TOL, f"{name} {rep} {v} {vec.get((i, rep))}")
    # 2
    weights = [1.0 / math.sqrt(len(R_))] * len(R_)

    def q(v):
        if not use_q:
            return v
        for ph in phis:
            v = S.axpy(v, -S.dot(ph, v), ph)
        return v
    qimg = {k: q(v) for k, v in img.items()}
    for occ, (nt, ni, r0, rr) in res["by_occ"].items():
        rows0 = []
        for rep in reps:
            acc = {}
            for i in range(len(R_)):
                acc = S.axpy(acc, weights[i], restrict(sp, qimg[(i, rep)], occ))
            rows0.append(acc)
        rows = [restrict(sp, v, occ) for v in qimg.values()]
        check("2 dimension for Psi_0", F.rank(rows0) == r0, f"{name} {occ} {F.rank(rows0)} {r0}")
        check("2 dimension for the space", F.rank(rows) == rr, f"{name} {occ} {F.rank(rows)} {rr}")
        bas = fo.basis(targets, occ, weights)
        check("2 the basis: its size", len(bas) == r0, f"{name} {occ}")
        vecs = []
        for b in bas:
            v = {}
            for j, x in b.items():
                v = S.axpy(v, x, mult[fo.key(targets[j][0])].comps[comp])
            vecs.append(v)
        check("2 the basis: orthonormal", all(abs(S.dot(vecs[a], vecs[b]) - (a == b)) < 1e-8
                                              for a in range(len(vecs)) for b in range(len(vecs))), f"{name} {occ}")
        check("2 the basis: the same space", F.rank(rows0 + vecs) == r0, f"{name} {occ}")
    # the occupations without targets have no space either
    occs = set(res["by_occ"])
    for v in qimg.values():
        for m in v:
            o = occ_of_mask(sp, m)
            check("2 no space outside the sector's occupations", o in occs or sum(o) != n or
                  o in [F.occupation(r) for r in R_], f"{name} {o}")
    # 4: one external electron
    occupied = {k for r in R_ for k in range(sp.N) if r[k][0].n}
    top = max(occupied)
    ext = [k for k in range(top + 1, sp.N)]
    n4 = 0
    for c, vec in targets:
        ne = [k for k in ext if c[k][0].n]
        if len(ne) != 1 or c[ne[0]][0].n != 1:
            continue
        e = ne[0]
        Xm = CM.build_csf(sp, [[list(st.label), g, s2] for st, g, s2 in c[:top + 1]])
        Gx, Sx = c[top][1], c[top][2]
        for i, ph in enumerate(phis):
            hit = False
            for rep in reps:
                w = img[(i, rep)]
                for a in range(sp.d[e]):
                    for sg in (0, 1):
                        u = S.Op.a(sp.so(e, a, sg)).apply(w)
                        if u and any(abs(S.dot(xv, u)) > TOL for xv in Xm.comps.values()):
                            hit = True
            mine = any(v for (j, _), v in vec.items() if j == i)
            check("4 one external electron: interacts iff X meets a_e O_I Phi_0", hit == mine, f"{name} {i} {c}")
        n4 += 1
        Gr, Sr = R_[0][-1][1], R_[0][-1][2]
        ns = S.nine_entry(sp.G, sp.gam[e], sp.gam[e], sp.G.unit, Gr, Gr, sp.G.unit, Gr, sp.gam[e], Gx)
        check("4 |N_space| on the example", abs(abs(ns) - math.sqrt(sp.G.dim(Gx) / (sp.d[e] * sp.G.dim(Gr)))) < 1e-9)
    print(f"  {name}: {len(targets)} targets, {len(res['interacting'])} interact, "
          f"dimension {sum(x[2] for x in res['by_occ'].values())}; {len(reps)} integrals; "
          f"largest difference {worst:.1e}; {n4} targets with one external electron")
    return FAIL - before


def part3():
    print("== 3. the test on labels on the pairs of the test numbers")
    for p in sorted(glob.glob(os.path.join(ROOT, "tables", "lf", "csfme_*.json"))):
        t = L.load(p)
        fo = F.Fois(t["group"], [x["gamma"] for x in t["shells"]])
        sp = fo.sp
        sts = [{m.label: m for lst in S.shell_states(sp, k).values() for m in lst} for k in range(sp.N)]
        zero = found = found7 = 0
        for sec in t["sectors"]:
            cs = [[(sts[k][tuple(lab)], g, s2) for k, (lab, g, s2) in enumerate(c)] for c in sec["csfs"]]
            nz = {(q["bra"], q["ket"]) for q in sec["pairs"]}
            for i, bra in enumerate(cs):
                for j, ket in enumerate(cs):
                    mi = fo.may_interact(bra, ket)
                    cz = R.certainly_zero(bra, ket)
                    if (i, j) in nz:
                        check("3 a nonzero pair passes the test", mi, f"{p} {i} {j}")
                        check("3 a nonzero pair passes section 7", not cz, f"{p} {i} {j}")
                    else:
                        zero += 1
                        found += not mi
                        found7 += cz
                    check("3 the test is at least as strong as section 7", not (cz and mi), f"{p} {i} {j}")
        print(f"  {os.path.basename(p)}: {zero} zero pairs, the test finds {found}, section 7 finds {found7}")


def part4_formula():
    print("== 4. the step factor of one external electron")
    nsp = 0
    for grp in ("C3v", "O", "Cinfv", "D3h", "D4h"):
        t = S.load_group(grp)
        G = S.Grp(t)
        for r in t["irreps"]:
            ge = r["label"]
            for r0 in t["irreps"]:
                G0 = r0["label"]
                for Gx in G.products(ge, G0):
                    ns = S.nine_entry(G, ge, ge, G.unit, G0, G0, G.unit, G0, ge, Gx)
                    check("4 |N_space|", abs(abs(ns) - math.sqrt(G.dim(Gx) / (G.dim(ge) * G.dim(G0)))) < 1e-9,
                          f"{grp} {ge} {G0} {Gx} {ns}")
                    nsp += 1
    for s0 in range(0, 13):
        for sx in (s0 - 1, s0 + 1):
            if sx < 0:
                continue
            v = S.nine_entry(S.SPIN, 1, 1, 0, s0, s0, 0, s0, 1, sx)
            sign = -1 if (s0 - sx + 1) // 2 % 2 else 1
            check("4 N_spin", abs(v - sign * math.sqrt((sx + 1) / (2 * (s0 + 1)))) < 1e-12, f"{s0} {sx} {v}")
    print(f"  {nsp} couplings in space, spins 0 to 6")


def part5():
    print("== 5. the order of the shells (C1, five orbitals, i^2 j^2 k doublet, two external)")
    fo = F.Fois("C1", ["A"] * 5)
    dims, counts = set(), []
    for occ in ((2, 2, 1, 0, 0), (1, 2, 2, 0, 0), (2, 2, 0, 1, 0), (0, 0, 1, 2, 2)):
        ref = [c for c in fo.csfs(5, "A", 1) if F.occupation(c) == occ]
        res = fo.analyse(ref, 5, "A", 1)
        dims.add(sum(x[2] for x in res["by_occ"].values()))
        counts.append(len(res["interacting"]))
        print(f"  reference occupations {occ}: {len(res['targets'])} targets, {len(res['interacting'])} interact, "
              f"dimension {sum(x[2] for x in res['by_occ'].values())}")
    check("5 the dimension does not depend on the order", len(dims) == 1)
    check("5 the number of interacting CSFs does", len(set(counts)) > 1)


def main():
    print("== 1, 2, 4. the examples of tools/lffois.py against determinants")
    for ex in F.EXAMPLES:
        example(*ex)
    part3()
    part4_formula()
    part5()
    import check_shell_ham as H
    check("the sums of the squares of the overlaps are 1 (check_shell_ham.expand)", H.FAIL == 0, str(H.FAIL))
    for tag in sorted(COUNT):
        print(f"  {COUNT[tag]:7d}  {tag}")
    print("== controls")
    global FAIL, QUIET
    QUIET = True
    ex_q = F.EXAMPLES[0][:4] + (F.EXAMPLES[0][4][:1],)   # one coupling as the reference, the other a target
    saved = FAIL
    bad = example("control: Q left out", *ex_q[1:], use_q=False)
    FAIL = saved
    print(f"  control, Q left out: {'fails, as it must' if bad else 'PASSES (wrong)'}")
    FAIL += not bad
    t = L.load(os.path.join(ROOT, "tables", "lf", "csfme_Cinfv_Sigma+_Pi_Sigma+_Pi.json"))
    fo = F.Fois(t["group"], [x["gamma"] for x in t["shells"]])
    sts = [{m.label: m for lst in S.shell_states(fo.sp, k).values() for m in lst} for k in range(fo.sp.N)]
    wrong = 0
    for sec in t["sectors"]:
        cs = [[(sts[k][tuple(lab)], g, s2) for k, (lab, g, s2) in enumerate(c)] for c in sec["csfs"]]
        wrong += sum(not fo.may_interact(cs[q["bra"]], cs[q["ket"]], _cut=1) for q in sec["pairs"])
    print(f"  control, the test with the spin rank one less: {'fails, as it must' if wrong else 'PASSES (wrong)'}"
          f" ({wrong} nonzero pairs called zero)")
    FAIL += not wrong
    print(f"FAILURES {FAIL}")
    return 1 if FAIL else 0


if __name__ == "__main__":
    sys.exit(main())
