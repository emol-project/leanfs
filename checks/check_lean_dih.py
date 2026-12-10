# The Lean kernel certificates of the dihedral and cyclic groups beyond the crystallographic ones, in the weight basis
# (LeanFS/TabDih.lean, TabCyc.lean, and the modules written by tools/gen_lean_dih.py, gen_lean_cyc.py), standard library
# only. A few minutes.
#  1. the dihedral tables: the matrices of every element are T std(g) T^H with g = a^k or x a^k in the dihedral double
#     group (1e-9); exactly, without any cosine: the weights add up modulo 2 n in the couplings, these commute with x, are
#     isometries and complete; every 6-Gamma block recouples; the pentagon;
#  2. the cyclic tables: the matrices are exp(2 pi i w k/N), all couplings and 6-Gamma are 1, the weights add up;
#  3. the products with the inversion: their matrices are those of the group times the sign of the parity (1e-9);
#  4. the Lean modules are exactly what the generators write now, all imported by LeanFSTables.lean, no stale module;
#  5. controls: a coupling with one sign changed fails, so does a block, and so do two weights exchanged in a cyclic
#     table.
# Usage: python3 check_lean_dih.py
import copy
import json
import os
import re
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
LEAN = os.path.join(ROOT, "LeanFS")
LF = os.path.join(ROOT, "tables", "lf")
sys.path.insert(0, os.path.join(ROOT, "tools"))
import gen_lean_tabq as G  # noqa: E402
import gen_lean_dih as C  # noqa: E402
import gen_lean_cyc as Z  # noqa: E402

# the modules are in two lines after the last shell, each in this order: these and the seven-fold ones
AFTER = "TabShTdStarG32"
CYCLIC = ["C5", "C5h", "S8", "C5_double", "C5h_double", "S8_double"]
DIHEDRAL = ["D8", "C8v", "D6d", "D8_double", "C8v_double", "D6d_double"]
SEVEN = ["C7v", "D7", "D7h", "C7v_double", "D7_double", "D7h_double"]
PRODUCTS = [("D8h", "D8"), ("D8h_double", "D8_double"), ("D7d", "D7"), ("D7d_double", "D7_double")]
FAIL = []


def lean(src):
    return src.replace("_double", "Star")


def report(label, ok, detail=""):
    print(("ok   " if ok else "FAIL ") + label + (": " + detail if detail else ""), flush=True)
    if not ok:
        FAIL.append(label)


def read(d, f):
    p = os.path.join(d, f)
    return open(p, encoding="utf-8").read() if os.path.exists(p) else None


def modules(src, emit, after):
    """Compare the modules of a table with the generator's output; the last module."""
    name = lean(src)
    with tempfile.TemporaryDirectory() as tmp:
        names = [f for f, _ in emit(name, tmp, after)]
        bad = sorted(f for f in names if read(tmp, f) != read(LEAN, f))
    report(f"{name}: the modules are the generator's output, all imported", not bad and all(
        f"import LeanFS.{f[:-5]}" in imports for f in names), f"{len(names)} modules" + (
            ", differ: " + ", ".join(bad) if bad else ""))
    pat = re.compile(rf"^Tab{name}(|Data|Rep|Six\d+[a-z]?|Pent\d*|PentData)\.lean$")
    extra = sorted(f for f in os.listdir(LEAN) if pat.match(f) and f not in names)
    report(f"{name}: no stale module", not extra, ", ".join(extra))
    return names[-1][:-5]


def product_error(D, path):
    """The irreps of the product with the inversion: the largest distance, and the (irrep, parity) seen."""
    with open(path, encoding="utf-8") as fh:
        t = json.load(fh)
    base, n = D["t"], D["group_n"]
    _, _, els, diag = C.positions(base)
    f = D["x"]
    pos = C.locate(n, els, diag, f)
    mod = 2 * n if D["double"] else n        # in a single group U is known up to its sign
    par = {(xa, k % mod): els[i][1] for i, (xa, k) in enumerate(pos)}
    els2 = [(C.fmat(U), p) for U, p in t["group"]["elements"]]
    pos2 = C.locate(n, [els[f]] + els2, [False] + [abs(U[0][1]) < 1e-9 for U, _ in els2], 0)[1:]
    err, seen = 0.0, []
    for r in t["irreps"]:
        lab = re.sub(r"[gu]((\(\d\))?)$", r"\1", r["label"])
        x = D["labels"].index(lab)
        seen.append((x, r["parity"]))
        ws, J, T = D["irr"][x]
        Tf, Jf = [[v.cplx() for v in row] for row in T], [[v.cplx() for v in row] for row in J]
        for (xa, k), (_, p), M in zip(pos2, els2, r["matrices"]):
            inv = p != par[(xa, k % mod)]
            D1 = [[C.cmath.exp(1j * C.math.pi * w * k / n) if i == j else 0 for j in range(len(ws))]
                  for i, w in enumerate(ws)]
            R = C.fmm(C.fmm(Tf, C.fmm(Jf, D1) if xa else D1), C.fadj(Tf))
            s = -1 if inv and r["parity"] == "u" else 1
            err = max([err] + [abs(s * a - C.num(b)) for u, v in zip(R, M) for a, b in zip(u, v)])
    G.need(not t["couplings"] and not t["six"], "the product table has couplings of its own")
    return err, seen


def fails(t, build):
    """Does the generator refuse the table t?"""
    with tempfile.TemporaryDirectory() as tmp:
        p = os.path.join(tmp, "t.json")
        with open(p, "w", encoding="utf-8") as fh:
            json.dump(t, fh)
        try:
            build(p)
        except G.Fail as e:
            return str(e)
    return None


imports = open(os.path.join(ROOT, "LeanFSTables.lean"), encoding="utf-8").read().split("\n")
prev = AFTER
for src in CYCLIC:
    E = Z.build(os.path.join(LF, src + ".json"))
    report(f"{src}.json: cyclic, the weights add up, all couplings and 6-Gamma are 1", True,
           f"Z_{E['N']}, {E['nsix']} blocks, distance {E['err']:.1e}")
    prev = modules(src, lambda name, tmp, after: Z.emit(E, name, tmp, after), prev)
built = {}
for src in DIHEDRAL + SEVEN:
    if src == SEVEN[0]:
        prev = AFTER
    D = built[src] = C.build(os.path.join(LF, src + ".json"))
    report(f"{src}.json: irreps, couplings, 6-Gamma and pentagon, exact in the weight basis", D["npent"] > 0,
           f"n = {D['group_n']}, {len(D['labels'])} irreps, {sum(map(len, D['cg'].values()))} couplings, "
           f"{len(D['six'])} blocks, {D['npent']} pentagon equations; distance to the matrices {D['err']:.1e}")
    prev = modules(src, lambda name, tmp, after: C.emit(D, name, tmp, after), prev)
for prod, src in PRODUCTS:
    D = built[src]
    err, seen = product_error(D, os.path.join(LF, prod + ".json"))
    report(f"{prod}.json: the irreps of {src}.json times the parity",
           err < 1e-9 and sorted(seen) == [(x, p) for x in range(len(D["labels"])) for p in "gu"],
           f"{len(seen)} irreps, distance {err:.1e}")

t = built[DIHEDRAL[0]]["t"]
u = copy.deepcopy(t)
c = next(c for c in u["couplings"] if (c["x"], c["y"], c["z"]) == ("E1", "E2", "E3"))
i, j = next((i, j) for i, r in enumerate(c["cg"][0]) for j, v in enumerate(r) if abs(C.num(v)) > 1e-9)
v = C.num(c["cg"][0][i][j])
c["cg"][0][i][j] = [-v.real, -v.imag]
e = fails(u, C.build)
report("control: a sign changed in one coupling fails", e is not None, str(e))
u = copy.deepcopy(t)
s = next(s for s in u["six"] if len(s["F"]) > 1)
s["F"][0][0] = [-C.num(s["F"][0][0]).real - 0.5, 0]
e = fails(u, C.build)
report("control: a changed entry of one block fails", e is not None, str(e))
with open(os.path.join(LF, "C5.json"), encoding="utf-8") as fh:
    u = json.load(fh)
u["irreps"][1]["matrices"], u["irreps"][3]["matrices"] = u["irreps"][3]["matrices"], u["irreps"][1]["matrices"]
# the single-group table keeps the name of the file it is loaded from
e = fails(u, Z.build)
report("control: two irreps exchanged in C5 fail", e is not None, str(e))

print("FAILURES", len(FAIL))
sys.exit(1 if FAIL else 0)
