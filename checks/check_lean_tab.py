# The Lean kernel certificate of a coupling table (stage B1: LeanFS/TabCert.lean, TabD4StarData.lean,
# TabD4Star.lean, written by tools/gen_lean_tab.py), standard library only.
#  1. the table tables/lf/D4_double.json is exact in Q(sqrt2, i): irreps unitary homomorphisms, characters
#     orthonormal, couplings intertwining, isometric and complete, every 6-Gamma block an exact recoupling, unitary,
#     with orthonormal right trees, and the pentagon for every quintuple of irreps (exact arithmetic);
#  2. the Lean modules in LeanFS/ are what the generator writes from the table now (so the theorems the kernel
#     checked are about the numbers of the table);
#  3. control: a table with one 6-Gamma entry changed in sign fails.
# Usage: python3 check_lean_tab.py
import json
import os
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "tools"))
import gen_lean_tab as G  # noqa: E402

FAIL = []


def report(label, ok, detail=""):
    print(("ok   " if ok else "FAIL ") + label + (": " + detail if detail else ""))
    if not ok:
        FAIL.append(label)


SRC = os.path.join(ROOT, "tables", "lf", "D4_double.json")

# 1.
try:
    D = G.build(SRC)
    D["src"] = os.path.basename(SRC)
    report("D4* exact in Q(sqrt2, i)", True,
           f"{len(D['labels'])} irreps, {len(D['cg'])} couplings, {len(D['six'])} blocks, "
           f"{D['npent']} pentagon identities, scale {G.scale_of(D)}")
    report("pentagon identities checked", D["npent"] > 0, str(D["npent"]))
except G.Fail as e:
    report("D4* exact in Q(sqrt2, i)", False, str(e))
    D = None

# 2.
if D is not None:
    with tempfile.TemporaryDirectory() as tmp:
        G.emit(D, "D4Star", tmp)
        for f in ("TabD4StarData.lean", "TabD4Star.lean"):
            with open(os.path.join(tmp, f), encoding="utf-8") as fh:
                new = fh.read()
            p = os.path.join(ROOT, "LeanFS", f)
            old = open(p, encoding="utf-8").read() if os.path.exists(p) else None
            report(f"LeanFS/{f} is the generator's output", new == old)

# 3. control
with open(SRC, encoding="utf-8") as fh:
    t = json.load(fh)
blk = next(s for s in t["six"] if any(abs(v if not isinstance(v, list) else v[0]) > 0.4 for v in s["F"][0]))
j = next(i for i, v in enumerate(blk["F"][0]) if abs(v if not isinstance(v, list) else v[0]) > 0.4)
v = blk["F"][0][j]
blk["F"][0][j] = [-v[0], -v[1]] if isinstance(v, list) else -v
with tempfile.TemporaryDirectory() as tmp:
    p = os.path.join(tmp, "D4_double.json")
    with open(p, "w", encoding="utf-8") as fh:
        json.dump(t, fh)
    try:
        G.build(p)
        report("control: a sign flipped in one 6-Gamma block fails", False, "accepted")
    except G.Fail as e:
        report("control: a sign flipped in one 6-Gamma block fails", True, str(e))

print("FAILURES:", len(FAIL))
sys.exit(1 if FAIL else 0)
