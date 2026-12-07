# The unit double tensors of the molecular shells (tables/lf/optensor_*.json, tools/gen_optensor.py), standard
# library only.
#  1. the reconstruction error stored by the generator (Wigner-Eckart in space and spin, at M = S and M = S - 1);
#  2. W^(A 0) (A the trivial irrep) is a multiple of the number operator: diagonal, |value| = n / sqrt(2d), the same
#     sign for all states; W^(A 1) is a multiple of the total spin: diagonal, |value| = sqrt(2/d) sqrt(S(S+1));
#  3. quasi-spin (LeanFS `QuasiSpinOps`, stage 160: one-electron operators split into quasi-spin ranks 0 and 1):
#     W^(kappa k) is a quasi-spin scalar when (kappa in the antisymmetric part of gamma x gamma and k = 0) or
#     (symmetric part and k = 1), else (its M_Q = 0 component) a quasi-spin vector. Scalars: no element between
#     different seniorities, and the element between two states of seniority v does not depend on n. Vectors, between
#     the same seniority: the element is proportional to M_Q = (n - d)/2 (so it vanishes at half filling and changes
#     sign from n to 2d - n: the spin-orbit constant of pi^3 is that of pi^1 with the opposite sign);
#  4. control: a value changed breaks the n-independence of the scalars.
# Usage: python3 check_optensor.py
import copy
import glob
import json
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
TAB = os.path.join(ROOT, "tables", "lf")
FAIL = []


def report(label, ok, detail=""):
    print(("ok   " if ok else "FAIL ") + label + (": " + detail if detail else ""))
    if not ok:
        FAIL.append(label)


def load(p):
    with open(p, encoding="utf-8") as fh:
        return json.load(fh)


def analyse(t):
    """(messages, counts) for one optensor table."""
    g = load(os.path.join(TAB, t["shell"]["table"]))
    gam, d = t["shell"]["orbital"], t["shell"]["dim"]
    triv = g["irreps"][0]["label"]
    sym = {}
    for c in g["couplings"]:
        if c["x"] == gam and c["y"] == gam:
            for i, s in enumerate(c["sym"]):
                sym[(c["z"], i)] = s
    msgs = []
    cnt = {"number": 0, "spin": 0, "scalar": 0, "vector": 0}
    if t["checks"]["reconstruction_max_error"] > 1e-9:
        msgs.append("reconstruction")
    vals = {}
    for o in t["operators"]:
        vals[(o["kappa"], o["c"], o["k"], o["n"], tuple(o["bra"]), tuple(o["ket"]), o["r"])] = o["value"]
    signs = set()
    for (kap, c, k, n, bra, ket, r), v in vals.items():
        if kap == triv:
            if bra != ket:
                msgs.append(f"{kap} {k} off-diagonal")
                continue
            if k == 0:
                signs.add(math.copysign(1, v))
                if abs(abs(v) - n / math.sqrt(2 * d)) > 1e-9:
                    msgs.append(f"number {n} {bra} {v}")
                cnt["number"] += 1
            else:
                S = bra[1] / 2
                if abs(abs(v) - math.sqrt(2 / d) * math.sqrt(S * (S + 1))) > 1e-9:
                    msgs.append(f"spin {n} {bra} {v}")
                cnt["spin"] += 1
    if len(signs) > 1:
        msgs.append("number operator sign")
    # quasi-spin
    for (kap, c, k, n, bra, ket, r), v in vals.items():
        if kap == triv:
            continue
        scalar = (sym[(kap, c)] == -1 and k == 0) or (sym[(kap, c)] == 1 and k == 1)
        if scalar:
            if bra[0] != ket[0]:
                msgs.append(f"scalar between seniorities {kap} {k} {n} {bra} {ket}")
                continue
            vmin = bra[0]
            ref = vals.get((kap, c, k, max(vmin, 1), bra, ket, r))
            if ref is None or abs(ref - v) > 1e-9:
                msgs.append(f"scalar n-dependence {kap} {k} {n} {bra} {ket}: {v} vs {ref}")
            cnt["scalar"] += 1
        elif bra[0] == ket[0]:
            mq = (n - d) / 2
            vmin = bra[0]
            # the reference: the smallest n with the label (n = v, or v + 2 if v = 0)
            n0 = vmin if vmin > 0 else 2
            ref = vals.get((kap, c, k, n0, bra, ket, r))
            mq0 = (n0 - d) / 2
            if abs(mq) < 1e-12:
                msgs.append(f"vector nonzero at half filling {kap} {k} {n} {bra}")
            elif ref is None or abs(v / mq - ref / mq0) > 1e-9:
                msgs.append(f"vector n-dependence {kap} {k} {n} {bra} {ket}: {v} vs {ref}")
            cnt["vector"] += 1
    return msgs, cnt


files = sorted(glob.glob(os.path.join(TAB, "optensor_*.json")))
tot = {"number": 0, "spin": 0, "scalar": 0, "vector": 0}
bad = []
for p in files:
    m, c = analyse(load(p))
    for k in tot:
        tot[k] += c[k]
    if m:
        bad.append(os.path.basename(p) + ": " + "; ".join(m[:3]))
report(f"all {len(files)} tables: reconstruction, number and spin operators, quasi-spin scalars and vectors",
       not bad and len(files) >= 18, "; ".join(bad[:3]) or str(tot))

# the spin-orbit sign of pi^1 and pi^3 (W^(Sigma- 1), the rotation R_z times the spin)
t = load(os.path.join(TAB, "optensor_Cinfv_Pi.json"))
so = {o["n"]: o["value"] for o in t["operators"] if o["kappa"] == "Sigma-" and o["k"] == 1
      and o["bra"] == o["ket"] and o["bra"][2] == "Pi"}
report("spin-orbit in pi^n: the element of pi^3 is minus that of pi^1", 1 in so and 3 in so and
       abs(so[1] + so[3]) < 1e-12 and abs(so[1]) > 0.1, str(so))

# control
t = load(os.path.join(TAB, "optensor_O_T2.json"))
t2 = copy.deepcopy(t)
for o in t2["operators"]:
    if o["kappa"] == "T1" and o["k"] == 1 and o["n"] == 4 and o["bra"] == o["ket"]:
        o["value"] *= 1.1
        break
m, _ = analyse(t2)
report("control: a changed element breaks the quasi-spin structure", bool(m))

print("FAIL" if FAIL else "all checks passed")
assert not FAIL
