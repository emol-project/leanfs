# The Lean kernel certificates of the single-group tables, the abelian double groups and the products G x C_i
# (51 tables; with check_lean_tab.py and check_lean_tabq.py all 32 crystallographic point groups and their
# double groups, 64 tables; LeanFS/TabCertQ.lean,
# LeanFS/TabFaith.lean and the modules LeanFS/Tab<Name>*.lean written by tools/gen_lean_tabq.py and
# tools/gen_lean_pent.py), standard library only.
#  1. each single-group table C1, C2, Cs, C2v, D2, C3v, D3, C4v, D4, D2d, D3h, C6v, D6, T, Td, O, C3, C4, C6,
#     S4, C3h (tables/lf/<G>.json) and each abelian double group C1*, C2*, Cs*, C3*, C4*, C6*, S4*, C3h*
#     (tables/lf/<G>_double.json) is exact in Q(sqrt2, sqrt3, sqrt5, i): irreps unitary homomorphisms, characters
#     orthonormal, couplings intertwining, isometric and complete, every 6-Gamma block an exact recoupling,
#     unitary, with orthonormal trees, and the pentagon for every quintuple of irreps;
#  2. each product G x C_i (Ci, C2h, D2h, D3d, D4h, D6h, Th, Oh, S6, C4h, C6h and the double groups Ci*, C2h*,
#     D2h*, D3d*, D4h*, D6h*, Th*, Oh*, S6*, C4h*, C6h*; "parity_product_of") is exact in the same way on its
#     irreps (read from the table) and on its couplings, which are those of G (lftab.expand_parity); its 6-Gamma
#     blocks and pentagon are those of G;
#  3. the Lean modules are exactly what the generators write from the tables now (so the theorems the kernel
#     checked are about the numbers of the tables), in lines after TabD4StarQPent, all imported by
#     LeanFSTables.lean, and no stale module of these names is left; the coupling of a product is defined as
#     the coupling of its base table (same scale);
#  4. controls: a single-group table with one 6-Gamma entry changed in sign fails; a product whose irrep has
#     one matrix entry changed in sign fails.
# I and Ih are not here: the numbers of the single table I leave Q(sqrt2, sqrt3, sqrt5, i) (as those of I*,
# checks/check_exact_istar.py). Usage: python3 check_lean_tabq2.py
import json
import os
import re
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
LEAN = os.path.join(ROOT, "LeanFS")
sys.path.insert(0, os.path.join(ROOT, "tools"))
import gen_lean_tabq as G  # noqa: E402
import gen_lean_pent as P  # noqa: E402

FAIL = []


def report(label, ok, detail=""):
    print(("ok   " if ok else "FAIL ") + label + (": " + detail if detail else ""))
    if not ok:
        FAIL.append(label)


# the generated modules in three lines (each after the module named first): (table, Lean name, base or None)
CHAINS = [
    ("TabD4StarQPent", [(g, g, None) for g in ["C1", "C2", "Cs", "C2v", "D2", "C3v", "D3", "C4v", "D4", "D2d", "D3h",
                                                 "C6v", "D6", "T", "Td", "O"]]),
    ("TabOPent", [("Ci", "Ci", "C1"), ("C2h", "C2h", "C2"), ("D2h", "D2h", "D2"), ("D3d", "D3d", "D3"),
                  ("D4h", "D4h", "D4"), ("D6h", "D6h", "D6"), ("Th", "Th", "T"), ("Oh", "Oh", "O"),
                  ("D2h_double", "D2hStar", "D2Star"), ("D3d_double", "D3dStar", "D3Star"),
                  ("D4h_double", "D4hStar", "D4StarQ"), ("D6h_double", "D6hStar", "D6Star"),
                  ("Th_double", "ThStar", "TStar"), ("Oh_double", "OhStar", "OStar")]),
    # the cyclic crystallographic groups and the abelian double groups, then their products with C_i
    ("TabOhStarRep", [(g, g, None) for g in ["C3", "C4", "C6", "S4", "C3h"]]
     + [(g + "_double", g + "Star", None) for g in ["C1", "C2", "Cs", "C3", "C4", "C6", "S4", "C3h"]]
     + [("S6", "S6", "C3"), ("C4h", "C4h", "C4"), ("C6h", "C6h", "C6"), ("Ci_double", "CiStar", "C1Star"),
        ("C2h_double", "C2hStar", "C2Star"), ("S6_double", "S6Star", "C3Star"), ("C4h_double", "C4hStar", "C4Star"),
        ("C6h_double", "C6hStar", "C6Star")]),
]
imports = open(os.path.join(ROOT, "LeanFSTables.lean"), encoding="utf-8").read().split("\n")
report("LeanFSTables.lean imports TabFaith", "import LeanFS.TabFaith" in imports)


def compare(names, tmp, label):
    same = [f for f in names if open(os.path.join(tmp, f), encoding="utf-8").read() == (
        open(os.path.join(LEAN, f), encoding="utf-8").read() if os.path.exists(os.path.join(LEAN, f)) else None)]
    report(f"{label}: the modules are the generators' output", len(same) == len(names),
           f"{len(names)} modules" + ("" if len(same) == len(names) else
                                      ", differ: " + ", ".join(sorted(set(names) - set(same)))))
    report(f"{label}: LeanFSTables.lean imports every module",
           all(f"import LeanFS.{f[:-5]}" in imports for f in names))


def stale(name, names, pent):
    pat = re.compile(rf"^Tab{name}(Data|Rep|Six[0-9a-z]*" + (r"|Pent(Data|[0-9]*)?" if pent else "") + r")\.lean$")
    extra = sorted(f for f in os.listdir(LEAN) if pat.match(f) and f not in names)
    report(f"{name}: no stale module", not extra, ", ".join(extra))


def plain(src, g, prev):
    path = os.path.join(ROOT, "tables", "lf", src + ".json")
    try:
        D = G.build(path)
    except G.Fail as e:
        report(f"{g} exact in Q(sqrt2, sqrt3, sqrt5, i)", False, str(e))
        return prev
    D["src"] = src + ".json"
    report(f"{g} exact in Q(sqrt2, sqrt3, sqrt5, i)", D["npent"] > 0,
           f"{len(D['labels'])} irreps, {len(D['cg'])} couplings, {len(D['six'])} blocks, "
           f"{D['npent']} pentagon identities, scale {G.scale_of(D)}")
    with tempfile.TemporaryDirectory() as tmp:
        names = [fn for fn, _ in G.emit(D, g, tmp, prev)]
        names += [fn for fn, _ in P.emit_pent(D, g, tmp, names[-1][:-5])]
        compare(names, tmp, g)
        stale(g, names, True)
    return names[-1][:-5]


def product(src, name, base, prev):
    path = os.path.join(ROOT, "tables", "lf", src + ".json")
    try:
        D = G.build(path)
        D["src"] = src + ".json"
        G.attach_base(D, base, LEAN, path)
    except G.Fail as e:
        report(f"{name} exact in Q(sqrt2, sqrt3, sqrt5, i)", False, str(e))
        return prev
    report(f"{name} = {D['base']['src'][:-5]} x Ci exact in Q(sqrt2, sqrt3, sqrt5, i)", not D["six"],
           f"{len(D['labels'])} irreps, {len(D['cg'])} couplings of {base}, scale {D['S']}")
    with tempfile.TemporaryDirectory() as tmp:
        names = [fn for fn, _ in G.emit(D, name, tmp, prev)]
        compare(names, tmp, name)
        stale(name, names, False)
        data = open(os.path.join(tmp, f"Tab{name}Data.lean"), encoding="utf-8").read()
        refs = re.findall(r"^def c\S+ : MV .* := (\S+)$", data, re.M)
        report(f"{name}: every coupling is a coupling of TabCertQ.{base}",
               len(refs) == sum(len(v) for v in D["cg"].values()) and
               all(r.startswith(f"TabCertQ.{base}.c") for r in refs), f"{len(refs)} couplings")
    return names[-1][:-5]


ntab = 0
for prev, entries in CHAINS:
    for src, name, base in entries:
        prev = plain(src, name, prev) if base is None else product(src, name, base, prev)
        ntab += 1
report("tables certified here", ntab == 51, str(ntab))

# 4. controls
t = json.load(open(os.path.join(ROOT, "tables", "lf", "O.json"), encoding="utf-8"))


def big(v):
    return abs(v[0] if isinstance(v, list) else v) > 0.4


blk = next(s for s in t["six"] if any(big(v) for v in s["F"][0]))
j = next(k for k, v in enumerate(blk["F"][0]) if big(v))
v = blk["F"][0][j]
blk["F"][0][j] = [-v[0], -v[1]] if isinstance(v, list) else -v
with tempfile.TemporaryDirectory() as tmp:
    p = os.path.join(tmp, "O.json")
    with open(p, "w", encoding="utf-8") as fh:
        json.dump(t, fh)
    try:
        G.build(p, pentagon_check=False)
        report("control: a sign flipped in one 6-Gamma block of O fails", False, "accepted")
    except G.Fail as e:
        report("control: a sign flipped in one 6-Gamma block of O fails", True, str(e))

t = json.load(open(os.path.join(ROOT, "tables", "lf", "Oh.json"), encoding="utf-8"))
r = next(r for r in t["irreps"] if r["label"] == "T1u")
M = r["matrices"][1]
k = next(k for k, v in enumerate(M[0]) if big(v))
M[0][k] = [-M[0][k][0], -M[0][k][1]] if isinstance(M[0][k], list) else -M[0][k]
with tempfile.TemporaryDirectory() as tmp:
    with open(os.path.join(tmp, "O.json"), "w", encoding="utf-8") as fh,             open(os.path.join(ROOT, "tables", "lf", "O.json"), encoding="utf-8") as src:
        fh.write(src.read())
    p = os.path.join(tmp, "Oh.json")
    with open(p, "w", encoding="utf-8") as fh:
        json.dump(t, fh)
    try:
        G.build(p, pentagon_check=False)
        report("control: a sign flipped in one matrix of T1u of Oh fails", False, "accepted")
    except G.Fail as e:
        report("control: a sign flipped in one matrix of T1u of Oh fails", True, str(e))

print("FAILURES:", len(FAIL))
sys.exit(1 if FAIL else 0)
