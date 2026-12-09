# The worked example of docs/GUIDE_PHYSICS.md: reading the tables of tables/lf/ with tools/lftab.py, standard
# library only, no Lean needed. What it prints is what the guide shows; the asserts make it a check.
#  1. the double group O*: the p orbitals with spin, T1 x E1/2, split into E1/2 + G3/2 (j = 1/2 and 3/2 in the
#     octahedral field); the two coupling matrices are isometries and together a unitary change of basis;
#  2. the 6-Gamma block of O* for four G3/2 with total G3/2 (the case with multiplicity): real and orthogonal;
#  3. the shell t2^n of O (shell_O_T2.json, the t2 orbitals xz, yz, xy with spin): the cfp of t2^3 with their exact
#     values (signed squares), and for every child of every n the normalization sum over parents of R^2 = n;
#  4. spin-orbit inside t2^n: the reduced element of the unit double tensor W^(T1 1) in t2^1 (optensor_O_T2.json);
#  5. control: one cfp changed breaks the normalization.
# Usage: python3 check_example.py
import json
import os
import sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "tools"))
import lftab  # noqa: E402

FAIL = []


def table(name):
    return os.path.join(ROOT, "tables", "lf", name)


def ok(cond, what):
    print(("ok   " if cond else "FAIL ") + what)
    if not cond:
        FAIL.append(what)


# 1. O*: T1 x E1/2 = E1/2 + G3/2
o = lftab.load(table("O_double.json"))
dims = {r["label"]: r["dim"] for r in o["irreps"]}
print("O* irreps:", ", ".join("%s (%d)" % (r["label"], r["dim"]) for r in o["irreps"]))
blocks = []
for z in ("E1/2", "G3/2"):
    for B in o["_cg"][("T1", "E1/2", z)]:      # (3*2) x dim z isometry X_z -> X_T1 (x) X_E1/2
        ok(lftab.maxdiff(lftab.mm(lftab.dag(B), B), lftab.ident(dims[z])) < 1e-12,
           "T1 x E1/2 -> %s: B^H B = 1" % z)
        blocks.append(B)
U = [[x for B in blocks for x in B[i]] for i in range(6)]   # the 6 x 6 matrix [B_E1/2 | B_G3/2]
ok(lftab.maxdiff(lftab.mm(lftab.dag(U), U), lftab.ident(6)) < 1e-12, "[B_E1/2 | B_G3/2] is unitary (6 x 6)")

# 2. the 6-Gamma block (G3/2 G3/2 G3/2)G3/2 of O*
six = [s for s in o["six"] if s["abcd"] == ["G3/2", "G3/2", "G3/2", "G3/2"]][0]
F = six["F"]
n = len(F)
print("6-Gamma block G3/2^3 -> G3/2: %d x %d, left trees %s" % (n, n, [tuple(x) for x in six["left"]][:4]) + " ...")
ok(max(abs(complex(x).imag) for row in F for x in row) < 1e-12, "the block is real")
ok(lftab.maxdiff(lftab.mm(lftab.dag(F), F), lftab.ident(n)) < 1e-12, "the block is orthogonal")

# 3. the shell t2^n of O
with open(table("shell_O_T2.json"), encoding="utf-8") as fh:
    sh = json.load(fh)
print("t2^3 states [v, 2S, Gamma, tau]:", sh["states"]["3"])
for c in sh["cfp"]:
    if c["n"] == 3:
        print("  cfp  %-18s <- %-18s  R = %+.6f  (signed square %s)"
              % (c["child"], c["parent"], c["value"], c["value_ssq"]))


def norms(cfp):
    tot = {}
    for c in cfp:
        f = Fraction(c["value_ssq"].lstrip("-"))
        key = (c["n"], tuple(c["child"]))
        tot[key] = tot.get(key, 0) + f
    return tot


tot = norms(sh["cfp"])
ok(all(v == k[0] for k, v in tot.items()), "sum over parents of R^2 = n for all %d children (exact)" % len(tot))

# 4. spin-orbit: W^(T1 1) in t2^1
with open(table("optensor_O_T2.json"), encoding="utf-8") as fh:
    op = json.load(fh)
w = [x for x in op["operators"] if x["kappa"] == "T1" and x["k"] == 1 and x["n"] == 1][0]
print("W^(T1 1) in t2^1: <%s|W|%s> = %+.6f (signed square %s)" % (w["bra"], w["ket"], w["value"], w["value_ssq"]))
ok(w["value_ssq"] == "-3/2", "the reduced element of W^(T1 1) in t2^1 is -sqrt(3/2)")

# 5. control
bad = [dict(c) for c in sh["cfp"]]
bad[0]["value_ssq"] = "1/2"
ok(not all(v == k[0] for k, v in norms(bad).items()), "control: one cfp changed breaks the normalization")

print("FAILURES:", len(FAIL))
sys.exit(1 if FAIL else 0)
