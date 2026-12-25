# The Lean kernel certificate of the spin recoupling numbers of tables/lf/chain_patterns.json (LeanFS/TabChain.lean,
# and TabChainSpin.lean written by tools/gen_lean_chain.py; hexpr R19 (b)), standard library only.
#  1. For every case of the table, the overlaps of all trees of its shape with root spin 0 with the source tree,
#     computed here from Racah's formula (gen_lean_ops.cg_sq, as RacahGeneral.cg in Lean) on the 2^n leaf states, not
#     from lfshell: the trees with a nonzero overlap and their signed squares are exactly the "spin" entries of the
#     table, and the others are 0.
#  2. The trees of every case of TabChainSpin.lean are TabChain.rootLabs of its shape, with these numbers.
#  3. LeanFS/TabChainSpin.lean is exactly what the generator writes now, imported by LeanFSOps.lean, and its `main`
#     is in checks/AxiomsOps.lean.
#  4. Controls: a Clebsch-Gordan coefficient with its sign changed fails, a source tree coupled to the triplet fails,
#     and a number of the table with its sign changed fails.
# Usage: python3 check_lean_chain.py
import json
import math
import os
import sys
import tempfile
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
LEAN = os.path.join(ROOT, "LeanFS")
sys.path.insert(0, os.path.join(ROOT, "tools"))
import gen_lean_ops as O  # noqa: E402
import gen_lean_chain as C  # noqa: E402

FAIL = []


def report(label, ok, detail=""):
    print(("ok   " if ok else "FAIL ") + label + (": " + detail if detail else ""), flush=True)
    if not ok:
        FAIL.append(label)


def cg(n1, n2, p, a, b, q):
    """RacahGeneral.cg: the signed root of Racah's signed square."""
    if a + b != p + q:
        return 0.0
    v = O.cg_sq(n1, n2, p, a, b, q)
    return math.copysign(math.sqrt(abs(float(v))), float(v))


def ten(t, w, q, cgf):
    """ST.ten."""
    if isinstance(t, int):
        return 1.0 if q == (w >> t & 1) else 0.0
    l, r, k = t
    sl, sr = C.spn(l), C.spn(r)
    return sum(cgf(sl, sr, (sl + sr - k) // 2, a, b, q) * ten(l, w, a, cgf) * ten(r, w, b, cgf)
               for a in range(sl + 1) for b in range(sr + 1))


def ov(t, s, n, cgf=cg):
    return sum(ten(t, w, 0, cgf) * ten(s, w, 0, cgf) for w in range(2 ** n))


def ssq_of(x):
    """The signed square as a rational with a small denominator."""
    return Fr(x * abs(x)).limit_denominator(64) if abs(x) > 1e-12 else Fr(0)


def compare(tab, cgf=cg, src2=C.SRC2, src1=C.SRC1):
    """Part 1: the number of cases that disagree with the table, the number of trees, of nonzero ones."""
    bad = nt = nz = 0
    for key, src, n in (("two_electron", src2, 4), ("one_electron", src1, 2)):
        for c in tab[key]:
            sh = C.shape_tuple(c["shape"])
            mine = []
            for t in C.root_labs(sh):
                x = ov(t, src, n, cgf)
                q = ssq_of(x)
                nt += 1
                if q != 0:
                    nz += 1
                    mine.append((json.dumps(C.tolist(t)), q))
                    if abs(x * abs(x) - float(q)) > 1e-12:
                        bad += 1
            listed = sorted((json.dumps(s["tree"]), Fr(s["value_ssq"])) for s in c["spin"])
            if sorted(mine) != listed:
                bad += 1
    return bad, nt, nz


def main():
    print("== the kernel certificate of the spin recoupling numbers of chain_patterns.json (TabChainSpin)")
    tab = json.load(open(os.path.join(ROOT, "tables", "lf", "chain_patterns.json"), encoding="utf-8"))
    bad, nt, nz = compare(tab)
    report("1 the overlaps from Racah's formula are the spin entries of the table, the others 0", bad == 0,
           f"{len(tab['two_electron'])} + {len(tab['one_electron'])} cases, {nt} trees, {nz} nonzero")
    D, cases = C.build()
    bad = 0
    for c in cases:
        if [e[0] for e in c["es"]] != C.root_labs(c["sh"]):
            bad += 1
        for t, m, cc, q in c["es"]:
            x = ov(t, c["src"], c["n"])
            M = C.nn(t) + C.nn(c["src"])
            if abs(cc * math.sqrt(rad(m)) - x * D ** M) > 1e-6 * D ** M:
                bad += 1
            if Fr(cc * abs(cc) * rad(m)) != q * Fr(D) ** (2 * M):
                bad += 1
    report("2 the cases of the certificate: the trees are rootLabs of the shape, with these numbers", bad == 0,
           f"{len(cases)} cases, D = {D}")
    with tempfile.TemporaryDirectory() as tmp:
        fn, _, _, _ = C.emit(D, cases, tmp)
        same = open(os.path.join(tmp, fn), encoding="utf-8").read() == open(
            os.path.join(LEAN, fn), encoding="utf-8").read()
    report("3 TabChainSpin.lean is what the generator writes now", same)
    imp = open(os.path.join(ROOT, "LeanFSOps.lean"), encoding="utf-8").read()
    report("3 LeanFSOps.lean imports TabChainSpin", "import LeanFS.TabChainSpin\n" in imp)
    ax = open(os.path.join(HERE, "AxiomsOps.lean"), encoding="utf-8").read()
    report("3 AxiomsOps.lean prints the axioms of TabChainSpin.main and TabChain.case_sound",
           "#print axioms TabChainSpin.main" in ax and "#print axioms TabChain.case_sound" in ax)

    def cg_spoiled(n1, n2, p, a, b, q):
        v = cg(n1, n2, p, a, b, q)
        return -v if (n1, n2, p, a, b) == (1, 1, 0, 0, 1) else v
    report("4 control: a Clebsch-Gordan coefficient with its sign changed fails", compare(tab, cgf=cg_spoiled)[0] > 0)
    report("4 control: the source tree with (0 3) coupled to the triplet fails",
           compare(tab, src2=((0, 3, 2), (1, 2, 2), 0))[0] > 0)
    spoiled = json.loads(json.dumps(tab))
    s0 = spoiled["two_electron"][0]["spin"][0]
    s0["value_ssq"] = str(-Fr(s0["value_ssq"]))
    report("4 control: a number of the table with its sign changed fails", compare(spoiled)[0] > 0)
    print(f"FAILURES {len(FAIL)}")
    return 1 if FAIL else 0


def rad(m):
    """TabOps.rad."""
    return (2 if m & 1 else 1) * (3 if m & 2 else 1) * (5 if m & 4 else 1)


if __name__ == "__main__":
    sys.exit(main())
