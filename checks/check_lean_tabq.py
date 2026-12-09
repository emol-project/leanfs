# The Lean kernel certificates of the coupling tables of O*, T* (stage B2) and of the dihedral and axial double
# groups C2v*, D2*, C3v*, D3*, C4v*, D2d*, D3h*, C6v*, D6*, Td* (LeanFS/TabCertQ.lean and the modules
# LeanFS/Tab<Name>*.lean written by tools/gen_lean_tabq.py), standard library only.
#  1. each table (tables/lf/<G>_double.json) is exact in Q(sqrt2, sqrt3, sqrt5, i): irreps unitary
#     homomorphisms, characters orthonormal, couplings intertwining, isometric and complete, every 6-Gamma block
#     an exact recoupling (right tree j = sum_i F[i][j] left tree i), unitary, with orthonormal left and right
#     trees, and the pentagon for every quintuple of irreps;
#  2. the Lean modules LeanFS/Tab<Name>*.lean are exactly what the generator writes from the table now (so the
#     theorems the kernel checked are about the numbers of the table), and LeanFSTables.lean imports each of them;
#  3. the number class: sqrt products and i multiply as they should;
#  4. control: a table with one 6-Gamma entry changed in sign fails.
# The pentagon modules LeanFS/Tab<Name>Pent*.lean (tools/gen_lean_pent.py, stage B4) are checked as in 2.; for
# O* and Td* the first-column modules LeanFS/Tab<Name>Col*.lean (tools/gen_lean_col.py) take their place.
# D4* (certified over Q(sqrt2, i) by tools/gen_lean_tab.py) is read here too, for its pentagon only: the data
# module LeanFS/TabD4StarQData.lean (gen_lean_tabq.py --data-only) and LeanFS/TabD4StarQPent*.lean.
# Usage: python3 check_lean_tabq.py
import json
import os
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "tools"))
import gen_lean_tabq as G  # noqa: E402
import gen_lean_pent as P  # noqa: E402
import gen_lean_col as C  # noqa: E402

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
# (table, name, module the data module imports to chain the build); the dihedral ones follow T* in one line
GROUPS = [("O_double.json", "OStar", None), ("Td_double.json", "TdStar", "TabOStarSix7"),
          ("T_double.json", "TStar", None)]
_prev = "TabTStarSix6"
for _g in ("C2v", "D2", "C3v", "D3", "C4v", "D2d", "D3h", "C6v", "D6"):
    GROUPS.append((f"{_g}_double.json", f"{_g}Star", _prev))
    _prev = None  # filled in below from the files the generator writes
TABLES = []
for src, name, after in GROUPS:
    if after is None and name not in ("OStar", "TStar"):
        after = last_mod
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
        names = [fn for fn, _ in G.emit(D, name, tmp, after)]
        last_mod = names[-1][:-5]
        for f in names:
            new = open(os.path.join(tmp, f), encoding="utf-8").read()
            p = os.path.join(ROOT, "LeanFS", f)
            old = open(p, encoding="utf-8").read() if os.path.exists(p) else None
            report(f"LeanFS/{f} is the generator's output", new == old)
        mods = sorted(f[:-5] for f in names)
        report(f"LeanFSTables.lean imports every generated {name} module",
               all(f"import LeanFS.{m}" in imports for m in mods), f"{len(mods)} modules")
        extra = sorted(f for f in os.listdir(os.path.join(ROOT, "LeanFS"))
                       if f.startswith(f"Tab{name}") and not f.startswith((f"Tab{name}Pent", f"Tab{name}Col"))
                       and f not in names)
        report(f"no stale Tab{name} module", not extra, ", ".join(extra))
    TABLES.append((name, D))

# 2'. the pentagon modules (tools/gen_lean_pent.py; tools/gen_lean_col.py for O* and Td*), in one line after the
# last 6-Gamma module of the second line
COL = ("OStar", "TdStar")
prev = last_mod
for name, D in TABLES:
    kind = "Col" if name in COL else "Pent"
    with tempfile.TemporaryDirectory() as tmp:
        if kind == "Col":
            names = [fn for fn, _ in C.emit_col(C.prepare_norm(D), name, tmp, prev)]
        else:
            names = [fn for fn, _ in P.emit_pent(D, name, tmp, prev)]
        prev = names[-1][:-5]
        same = [f for f in names if open(os.path.join(tmp, f), encoding="utf-8").read() == (
            open(os.path.join(ROOT, "LeanFS", f), encoding="utf-8").read()
            if os.path.exists(os.path.join(ROOT, "LeanFS", f)) else None)]
        report(f"LeanFS/Tab{name}{kind}*.lean are the generator's output", len(same) == len(names),
               f"{len(names)} modules" + ("" if len(same) == len(names) else
                                          ", differ: " + ", ".join(sorted(set(names) - set(same)))))
        report(f"LeanFSTables.lean imports every Tab{name}{kind} module",
               all(f"import LeanFS.{f[:-5]}" in imports for f in names))
        extra = sorted(f for f in os.listdir(os.path.join(ROOT, "LeanFS"))
                       if f.startswith((f"Tab{name}Pent", f"Tab{name}Col")) and f not in names)
        report(f"no stale Tab{name}Pent or Tab{name}Col module", not extra, ", ".join(extra))

# 2''. D4*: the table exact in K, the data module (data only) and the pentagon modules, after the last of 2'
path = os.path.join(ROOT, "tables", "lf", "D4_double.json")
try:
    D = G.build(path)
    D["src"] = "D4_double.json"
    report("D4StarQ exact in Q(sqrt2, sqrt3, sqrt5, i)", True,
           f"{len(D['labels'])} irreps, {len(D['cg'])} couplings, {len(D['six'])} blocks, "
           f"{D['npent']} pentagon identities, scale {G.scale_of(D)}")
    with tempfile.TemporaryDirectory() as tmp:
        names = [fn for fn, _ in G.emit(D, "D4StarQ", tmp, prev, data_only=True)]
        names += [fn for fn, _ in P.emit_pent(D, "D4StarQ", tmp)]
        same = [f for f in names if open(os.path.join(tmp, f), encoding="utf-8").read() == (
            open(os.path.join(ROOT, "LeanFS", f), encoding="utf-8").read()
            if os.path.exists(os.path.join(ROOT, "LeanFS", f)) else None)]
        report("LeanFS/TabD4StarQ*.lean are the generator's output", len(same) == len(names),
               f"{len(names)} modules" + ("" if len(same) == len(names) else
                                          ", differ: " + ", ".join(sorted(set(names) - set(same)))))
        report("LeanFSTables.lean imports every TabD4StarQ module",
               all(f"import LeanFS.{f[:-5]}" in imports for f in names))
        extra = sorted(f for f in os.listdir(os.path.join(ROOT, "LeanFS"))
                       if f.startswith("TabD4StarQ") and f not in names)
        report("no stale TabD4StarQ module", not extra, ", ".join(extra))
except G.Fail as e:
    report("D4StarQ exact in Q(sqrt2, sqrt3, sqrt5, i)", False, str(e))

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
