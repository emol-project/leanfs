# The tables in the format leanfs-table/1 (tables/lf/*.json, tools/lftab.py), standard library only.
#  1. every table passes tools/lftab.py verify: irreps unitary homomorphisms with the stated Frobenius-Schur
#     indicators and time reversal, characters orthonormal, couplings isometric intertwiners in the number given by
#     the characters (exchange signs for x = y), exact values, the stored 6-Gamma equal to the ones recomputed from
#     the couplings and unitary, the pentagon on samples, the subductions of the real harmonics intertwining and
#     complete, parity products G x C_i through their base table (ParNine);
#  2. gauge-invariant cross-checks between tables made by different code (tools/gen_groups.py from the harmonics,
#     tools/gen_mult_cg.py from the Lean channels):
#     - O against the single-valued part of O* (ostar_lean): |F| of every multiplicity-free 6-Gamma block agree
#       (labels a1, a2, e, t1, t2 = A1, A2, E, T1, T2);
#     - Td against O (isomorphic, PullSys: the 6-Gamma carry over along g -> g on T, g -> -g off T): |F| agree with
#       the same labels;
#     - the linear group: the table (C_25v) against a separate computation in C_31v, |F| agree for L <= 3, and the
#       values |F| are among 0, 1/2, 1/sqrt 2, 1;
#     - the double groups (tools/gen_double.py, spinor irreps from |j m>): O* and I* against the Lean-channel
#       tables by the 6-Gamma block norms (sum over the copies of |F|^2 for each pair of intermediate labels,
#       invariant under unitary changes of the couplings), Td* against O*, E1/2 = |1/2 +-1/2>, the single-valued
#       irreps equal to those of the single group, the branching Gamma x 1/2 in O* (F6); for the abelian double
#       groups C1* ... C3h* the single-valued irreps are the single group's and the spinor ones are -1 at -E;
#  3. control: a table with one 6-Gamma entry changed, or one coupling changed, fails the verification; I* with
#     T1, T2 exchanged fails the block norms.
# Usage: python3 check_lftab.py   (about six minutes, most of it for I* and the double groups)
import copy
import glob
import math
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "tools"))
import lftab as L  # noqa: E402
import gen_groups as GG  # noqa: E402

FAIL = []


def report(label, ok, detail=""):
    print(("ok   " if ok else "FAIL ") + label + (": " + detail if detail else ""))
    if not ok:
        FAIL.append(label)


TAB = os.path.join(ROOT, "tables", "lf")

# ---------------------------------------------------------------- 1. verification
files = sorted(glob.glob(os.path.join(TAB, "*.json")))
bad = []
for p in files:
    R = L.verify(p)
    if R.fails:
        bad.append(R.line())
report(f"all {len(files)} tables verify", not bad and len(files) >= 31 + 23, "; ".join(bad[:3]))


# ---------------------------------------------------------------- 2. cross-checks
def absF(t, mapping=None):
    """{(a, b, c, d): {(e, f): |F|}} for the multiplicity-free blocks."""
    mp = mapping or {}
    out = {}
    for s in t["six"]:
        if any(r or q for _, r, q in s["left"]) or any(r or q for _, r, q in s["right"]):
            continue
        key = tuple(mp.get(x, x) for x in s["abcd"])
        out[key] = {(mp.get(e[0], e[0]), mp.get(f[0], f[0])): abs(s["F"][i][j])
                    for i, e in enumerate(s["left"]) for j, f in enumerate(s["right"])}
    return out


def compare(A, B, keys=None):
    keys = keys if keys is not None else set(A) & set(B)
    worst, n = 0.0, 0
    for k in keys:
        if k not in A or k not in B or set(A[k]) != set(B[k]):
            return False, k, 0
        for ef in A[k]:
            worst = max(worst, abs(A[k][ef] - B[k][ef]))
            n += 1
    return worst < 1e-9, worst, n


O = L.load(os.path.join(TAB, "O.json"))
Ost = L.load(os.path.join(TAB, "ostar_lean.json"))
Td = L.load(os.path.join(TAB, "Td.json"))
mp = {"a1": "A1", "a2": "A2", "e": "E", "t1": "T1", "t2": "T2"}
single = set(mp)
FO = absF(O)
FOs = {k: v for k, v in absF(Ost, mp).items() if all(x in mp.values() for x in k)
       and all(e in mp.values() and f in mp.values() for e, f in v)}
ok, worst, n = compare(FO, FOs)
report("O against the single-valued part of O*: |6-Gamma| agree", ok and len(FOs) == len(FO) == 321,
       f"{len(FO)} blocks, {n} entries, max diff {worst}")
ok, worst, n = compare(FO, absF(Td))
report("Td against O (isomorphic): |6-Gamma| agree", ok and n > 0, f"{n} entries")

# the linear group in C_31v
N2 = 31


def keep31(E, chi):
    d = round(chi[0].real)
    if d == 1:
        return True
    Cn = E.find(GG.rot3(GG.Z, 2 * math.pi / N2))
    lam = round(math.acos(max(-1, min(1, chi[Cn].real / 2))) * N2 / (2 * math.pi))
    return lam <= 6


E = GG.Engine("C31v", [GG.rot(GG.Z, N2), GG.sigma(GG.Y)], 2 * N2, keep=keep31)
E.build(6, target=8)
GG.label_all(E, "linear")
cps = GG.couplings(E)
cgd = {(c["x"], c["y"], c["z"]): [L.mat(B) for B in c["cg"]] for c in cps}
labels = [r["label"] for r in E.irreps]
dim = {r["label"]: r["dim"] for r in E.irreps}
sub3 = [r["label"] for r in E.irreps if r["lam"] <= 3]
six31 = GG.six_all(E, cgd, labels, dim, sub3)
F31 = absF({"six": [{**s, "F": L.mat(s["F"])} for s in six31]})
Lin = L.load(os.path.join(TAB, "Cinfv.json"))
FL = absF(Lin)
ok, worst, n = compare(FL, F31, set(F31))
report("the linear group: C_25v against C_31v, |6-Gamma| agree for L <= 3", ok and n > 0,
       f"{len(F31)} blocks, {n} entries")
vals = {round(v, 9) for blk in FL.values() for v in blk.values()}
allowed = {0.0, 0.5, round(1 / math.sqrt(2), 9), 1.0}
report("the linear group: |6-Gamma| in {0, 1/2, 1/sqrt 2, 1}", vals <= allowed, str(sorted(vals)))

# ---------------------------------------------------------------- the double groups (hexpr (b), tools/gen_double.py)
def block_norms(t, mp=None):
    """{(a, b, c, d): {(e, f): sum over the copies of |F|^2}}: invariant under unitary changes of the couplings."""
    mp = mp or {}
    out = {}
    for s in t["six"]:
        acc = {}
        for i, (e, r, q) in enumerate(s["left"]):
            for j, (f, r2, q2) in enumerate(s["right"]):
                k = (mp.get(e, e), mp.get(f, f))
                acc[k] = acc.get(k, 0) + abs(s["F"][i][j]) ** 2
        out[tuple(mp.get(x, x) for x in s["abcd"])] = acc
    return out


def compare_norms(A, B):
    worst, miss = 0.0, 0
    for k in B:
        if k not in A:
            miss += 1
            continue
        for ef in set(A[k]) | set(B[k]):
            worst = max(worst, abs(A[k].get(ef, 0) - B[k].get(ef, 0)))
    return worst, miss


Od = L.load(os.path.join(TAB, "O_double.json"))
mpO = {"a1": "A1", "a2": "A2", "e": "E", "t1": "T1", "t2": "T2", "e1": "E1/2", "e2": "E5/2", "u": "G3/2"}
w, miss = compare_norms(block_norms(Od), block_norms(Ost, mpO))
report("O* (from |j m>) against O* in the Lean channels: 6-Gamma block norms", w < 1e-9 and miss == 0
       and len(Od["six"]) == 1408, f"1408 blocks, max diff {w:.1e}")
Id = L.load(os.path.join(TAB, "I_double.json"))
Ist = L.load(os.path.join(TAB, "istar_lean.json"))
mpI = {"a": "A", "e1": "E1/2", "t1": "T1", "g'": "G3/2", "h": "H", "i'": "I5/2", "t2": "T2", "g": "G", "e2": "E7/2"}
w, miss = compare_norms(block_norms(Id), block_norms(Ist, mpI))
report("I* against I* in the Lean channels: 6-Gamma block norms (the Lean subset)", w < 1e-9 and miss == 0,
       f"{len(Ist['six'])} blocks, max diff {w:.1e}")
mpI2 = dict(mpI, t1="T2", t2="T1")
w2, _ = compare_norms(block_norms(Id), block_norms(Ist, mpI2))
report("control: I* with T1 and T2 exchanged (not an automorphism with E1/2 fixed) fails", w2 > 1e-3)
Tdd = L.load(os.path.join(TAB, "Td_double.json"))
w, miss = compare_norms(block_norms(Od), block_norms(Tdd))
report("Td* against O* (isomorphic): 6-Gamma block norms", w < 1e-9 and miss == 0, f"max diff {w:.1e}")
# E1/2 is |1/2 1/2>, |1/2 -1/2>, and the single-valued irreps are those of the single group
ok_e, ok_s = True, True
for name in ["Cinfv", "C2v", "D2", "C3v", "D3", "D3h", "C4v", "D4", "D2d", "C6v", "D6", "T", "Td", "O", "I"]:
    td = L.load(os.path.join(TAB, f"{name}_double.json"))
    ts = L.load(os.path.join(TAB, f"{name}.json"))
    e = td["_irrep"]["E1/2"]
    ok_e &= all(L.maxdiff(M, L.wigner(1, U)) < 1e-9 for M, (U, p) in zip(e["matrices"], td["group"]["elements"])
                if p == 0)
    idx = {L.ukey(U, p, True): i for i, (U, p) in enumerate(ts["group"]["elements"])}
    for r in ts["irreps"]:
        rd = td["_irrep"][r["label"]]
        ok_s &= all(L.maxdiff(M, r["matrices"][idx[L.ukey(U, p, True)]]) < 1e-12
                    for M, (U, p) in zip(rd["matrices"], td["group"]["elements"]))
report("double groups: E1/2 = |1/2 +-1/2> (the proper elements act by D^(1/2)), single-valued irreps = the single "
       "group's", ok_e and ok_s)
# the abelian double groups (no 2-dimensional spinor irrep): the single-valued irreps are the single group's, and
# the spinor irreps take -1 at the rotation by 2 pi
ok_a, nab = True, 0
for name in ["C1", "C2", "Cs", "C3", "C4", "C6", "S4", "C3h"]:
    td = L.load(os.path.join(TAB, f"{name}_double.json"))
    ts = L.load(os.path.join(TAB, f"{name}.json"))
    idx = {L.ukey(U, p, True): i for i, (U, p) in enumerate(ts["group"]["elements"])}
    for r in ts["irreps"]:
        rd = td["_irrep"][r["label"]]
        ok_a &= all(L.maxdiff(M, r["matrices"][idx[L.ukey(U, p, True)]]) < 1e-12
                    for M, (U, p) in zip(rd["matrices"], td["group"]["elements"]))
    mE = next(i for i, (U, p) in enumerate(td["group"]["elements"])
              if p == 0 and L.maxdiff(U, [[-1, 0], [0, -1]]) < 1e-12)
    for r in td["irreps"]:
        if r["spinor"]:
            ok_a &= L.maxdiff(r["matrices"][mE], [[-1]]) < 1e-12
            nab += 1
report("abelian double groups C1* ... C3h*: single-valued irreps = the single group's, spinor irreps -1 at -E",
       ok_a and nab > 0, f"{nab} spinor irreps")
# the conversion (a) -> (b): Gamma x E1/2 -> spinor irreps, e.g. T2 x 1/2 = E5/2 + G3/2 in O*
conv = {(c["x"], c["z"]) for c in Od["couplings"] if c["y"] == "E1/2"}
report("O*: T1 x 1/2 = E1/2 + G3/2, T2 x 1/2 = E5/2 + G3/2, E x 1/2 = G3/2, A2 x 1/2 = E5/2 (F6)",
       {("T1", "E1/2"), ("T1", "G3/2"), ("T2", "E5/2"), ("T2", "G3/2"), ("E", "G3/2"), ("A2", "E5/2")} <= conv
       and ("E", "E1/2") not in conv)

# ---------------------------------------------------------------- 3. controls
t = copy.deepcopy(O)
for s in t["six"]:
    if len(s["left"]) >= 2:
        s["F"][0][0] = -s["F"][0][0]
        break
R = L.verify_group(t, "control six", random.Random(1))
report("control: a changed 6-Gamma entry fails", bool(R.fails))
t = copy.deepcopy(O)
t["couplings"][5]["cg"][0][0][0] += 1e-3
t["_cg"] = {(c["x"], c["y"], c["z"]): c["cg"] for c in t["couplings"]}
R = L.verify_group(t, "control cg", random.Random(1))
report("control: a changed coupling fails", bool(R.fails))

print("FAIL" if FAIL else "all checks passed")
assert not FAIL
