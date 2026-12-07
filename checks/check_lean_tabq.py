# The Lean kernel certificates of the O* and T* coupling tables (stage B2: LeanFS/TabCertQ.lean and the
# modules LeanFS/TabOStar*.lean, TabTStar*.lean written by tools/gen_lean_tabq.py), standard library only.
#  1. each table (tables/lf/O_double.json, T_double.json) is exact in Q(sqrt2, sqrt3, sqrt5, i): irreps unitary
#     homomorphisms, characters orthonormal, couplings intertwining, isometric and complete, every 6-Gamma block
#     an exact recoupling (right tree j = sum_i F[i][j] left tree i), unitary, with orthonormal left and right
#     trees, and the pentagon for every quintuple of irreps;
#  2. the Lean modules LeanFS/Tab<Name>*.lean are exactly what the generator writes from the table now (so the
#     theorems the kernel checked are about the numbers of the table), and LeanFSTables.lean imports each of them;
#  3. the number class: sqrt products and i multiply as they should;
#  4. control: a table with one 6-Gamma entry changed in sign fails.
# Usage: python3 check_lean_tabq.py
import json
import os
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "tools"))
import gen_lean_tabq as G  # noqa: E402

FAIL = []


def report(label, ok, detail=""):
    print(("ok   " if ok else "FAIL ") + label + (": " + detail if detail else ""))
    if not ok:
        FAIL.append(label)


SRC = os.path.join(ROOT, "tables", "lf", "O_double.json")

# 3. arithmetic
s2, s3, s5, i = G.Q({1: 1}), G.Q({2: 1}), G.Q({4: 1}), G.Q({8: 1})
report("sqrt2 sqrt3 = sqrt6, sqrt6 sqrt6 = 6", s2 * s3 == G.Q({3: 1}) and (s2 * s3) * (s2 * s3) == G.Q.of(6))
report("sqrt5 sqrt5 = 5, i i = -1, conj i = -i", s5 * s5 == G.Q.of(5) and i * i == G.Q.of(-1) and i.conj() == -i)
report("(sqrt3 i)(sqrt15 i) = -3 sqrt5", (s3 * i) * (G.Q({6: 1}) * i) == G.Q({4: -3}))

# 1. and 2.
imports = open(os.path.join(ROOT, "LeanFSTables.lean"), encoding="utf-8").read().split("\n")
for src, name in (("O_double.json", "OStar"), ("T_double.json", "TStar")):
    path = os.path.join(ROOT, "tables", "lf", src)
    try:
        D = G.build(path)
        D["src"] = src
        report(f"{name} exact in Q(sqrt2, sqrt3, sqrt5, i)", True,
               f"{len(D['labels'])} irreps, {len(D['cg'])} couplings, {len(D['six'])} blocks "
               f"({sum(not s['real'] for s in D['six'])} complex), {D['npent']} pentagon identities, "
               f"scale {G.scale_of(D)}")
        report(f"{name} pentagon identities checked", D["npent"] > 0, str(D["npent"]))
    except G.Fail as e:
        report(f"{name} exact in Q(sqrt2, sqrt3, sqrt5, i)", False, str(e))
        continue
    with tempfile.TemporaryDirectory() as tmp:
        names = [fn for fn, _ in G.emit(D, name, tmp)]
        for f in names:
            new = open(os.path.join(tmp, f), encoding="utf-8").read()
            p = os.path.join(ROOT, "LeanFS", f)
            old = open(p, encoding="utf-8").read() if os.path.exists(p) else None
            report(f"LeanFS/{f} is the generator's output", new == old)
        mods = sorted(f[:-5] for f in names)
        report(f"LeanFSTables.lean imports every generated {name} module",
               all(f"import LeanFS.{m}" in imports for m in mods), f"{len(mods)} modules")
        extra = sorted(f for f in os.listdir(os.path.join(ROOT, "LeanFS"))
                       if f.startswith(f"Tab{name}") and f not in names)
        report(f"no stale Tab{name} module", not extra, ", ".join(extra))

# 4. control
with open(SRC, encoding="utf-8") as fh:
    t = json.load(fh)


def big(v):
    return abs(v[0] if isinstance(v, list) else v) > 0.4


blk = next(s for s in t["six"] if any(big(v) for v in s["F"][0]))
j = next(k for k, v in enumerate(blk["F"][0]) if big(v))
v = blk["F"][0][j]
blk["F"][0][j] = [-v[0], -v[1]] if isinstance(v, list) else -v
with tempfile.TemporaryDirectory() as tmp:
    p = os.path.join(tmp, "O_double.json")
    with open(p, "w", encoding="utf-8") as fh:
        json.dump(t, fh)
    try:
        G.build(p, pentagon_check=False)
        report("control: a sign flipped in one 6-Gamma block fails", False, "accepted")
    except G.Fail as e:
        report("control: a sign flipped in one 6-Gamma block fails", True, str(e))

print("FAILURES:", len(FAIL))
sys.exit(1 if FAIL else 0)
