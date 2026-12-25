#!/usr/bin/env python3
"""The kernel certificates of the branching tables (LeanFS/TabBranch.lean, LeanFS/TabBr*.lean written by
tools/gen_lean_branch.py), standard library only.

 1. the numbers of the 52 tables branch_<G>_<H> of tools/gen_lean_branch.py `PAIRS` are exact in Q(sqrt2, sqrt3, sqrt5, i)
    (the generator recognizes them and forms every factor exactly from the couplings of the two group tables; the factor
    of the table must agree);
 2. the Lean modules are exactly what the generator writes now, all imported by LeanFSTables.lean, no stale module;
 3. the tables without a certificate are the ones named in the generator: icosahedral, linear, the sphere, and the double
    groups with turned axes;
 4. controls: a factor or a branch matrix with its sign changed is not accepted by the generator.
Last line: FAILURES n.
"""
import glob
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "tools"))
import gen_lean_branch as B  # noqa: E402

FAIL = []


def report(label, ok, detail=""):
    print(("ok   " if ok else "FAIL ") + label + (": " + detail if detail else ""))
    if not ok:
        FAIL.append(label)


mods = B.all_modules()
report("every number exact, every factor recomputed", len(mods) == len(B.PAIRS) == 52, f"{len(mods)} tables")
with open(os.path.join(ROOT, "LeanFSTables.lean"), encoding="utf-8") as fh:
    imported = set(fh.read().split("\n"))
stale = []
for m, text in mods:
    p = os.path.join(B.LEAN, m + ".lean")
    if not os.path.exists(p) or open(p, encoding="utf-8").read() != text or f"import LeanFS.{m}" not in imported:
        stale.append(m)
here = {os.path.basename(p)[:-5] for p in glob.glob(os.path.join(B.LEAN, "TabBr*.lean"))} - {"TabBranch"}
report("the Lean modules are those of the generator", not stale and here == {m for m, _ in mods}, str(stale[:3]))

left = []
for p in glob.glob(os.path.join(B.TAB, "branch_*.json")):
    k = os.path.basename(p)[7:-5]
    if k in B.PAIRS:
        continue
    t = B.L.load(p)
    g = k.split("_")[0]
    if not ("parity_product_of" in t or g in ("I", "Cinfv", "Dinfh", "SU2") or (t["double"] and not t["same_axes"])):
        left.append(k)
report("the tables without a certificate are the named kinds", not left, " ".join(left))


def spoiled(what):
    load = B.L.load

    def bad(path):
        t = load(path)
        if t["kind"] == "branching":
            if what == "factor":
                q = next(q for f in t["factors"] if f["x"] == "T1" and f["y"] == "T1" for q in f["f"])
                q[4] = -q[4] if not isinstance(q[4], list) else [-v for v in q[4]]
            elif what == "branch":
                e = next(e for e in t["branches"] if e["from"] == "T1")
                i = next(i for i in range(3) if abs(B.L.num(e["C"][i][0])) > 0.1)
                e["C"][i][0] = -B.L.num(e["C"][i][0]).real
        return t
    B.L.load = bad
    try:
        B.emit("O_D3", "X")
        return False
    except B.G.Fail:
        return True
    finally:
        B.L.load = load


report("control: unchanged passes, a factor or a branch with its sign changed fails",
       not spoiled("") and spoiled("factor") and spoiled("branch"))
print("FAILURES", len(FAIL))
sys.exit(1 if FAIL else 0)
