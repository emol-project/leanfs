# The Lean kernel certificates of the linear groups (LeanFS/TabLin.lean, PentPart.lean, TabPentPart.lean, and
# TabCinfv*.lean, TabCinfvStar*.lean written by tools/gen_lean_lin.py), standard library only. Seconds.
#  1. tables/lf/Cinfv.json, Cinfv_double.json: the matrices of every element are T std(g) T^H, std(g) the entries of g
#     to the power 2 Lambda or 2 Omega (1e-9); the couplings, read exactly, respect the weights as integers (not only
#     modulo 25) and commute with (0, -1; 1, 0); the 6-Gamma blocks recouple (the exact checks of the generator);
#  2. the pentagon equations within the range of the blocks (TabPent.PentIn), all of them, exactly;
#  3. tables/lf/Dinfh.json, Dinfh_double.json: the matrices are those of C_inf_v times the sign of the parity under the
#     inversion (TabLin.Irr.par), 1e-9, every irrep of C_inf_v twice, and no couplings of their own;
#  4. the Lean modules are exactly what the generator writes now, all imported by LeanFSTables.lean, no stale module;
#  5. controls: a coupling with one sign changed fails, so does a block, and so does an irrep read with the wrong power.
# Usage: python3 check_lean_lin.py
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
import gen_lean_lin as C  # noqa: E402

FAIL = []


def report(label, ok, detail=""):
    print(("ok   " if ok else "FAIL ") + label + (": " + detail if detail else ""), flush=True)
    if not ok:
        FAIL.append(label)


def read(d, f):
    p = os.path.join(d, f)
    return open(p, encoding="utf-8").read() if os.path.exists(p) else None


def product_error(D, path):
    """The irreps of the product with the inversion: (largest distance, labels of C_inf_v with the parity)."""
    with open(path, encoding="utf-8") as fh:
        t = json.load(fh)
    err, seen = 0.0, []
    for r in t["irreps"]:
        lab = re.sub(r"^(Sigma|[A-Z][A-Za-z]*?|E\d+/2)([gu])([+-]?)$", r"\1\3", r["label"])
        x = D["labels"].index(lab)
        seen.append((lab, r["parity"]))
        Tf, Ta = C.fmat(D["T"][x]), C.fmat(G.adj(D["T"][x]))
        for (U, p), M in zip(t["group"]["elements"], r["matrices"]):
            U = [[C.num(v) for v in row] for row in U]
            refl = abs(U[0][0]) < 1e-9           # in C_inf_v the elements (0, -b^-1; b, 0) are the reflections, p = 1
            s = -1 if r["parity"] == "u" and (p == 1) != refl else 1
            R = C.fmm(C.fmm(Tf, C.std(D["ch"][x], U)), Ta)
            err = max(err, max(abs(s * a - C.num(b)) for u, v in zip(R, M) for a, b in zip(u, v)))
    G.need(not t["couplings"] and not t["six"], "the product table has couplings of its own")
    return err, seen


def fails(t):
    """Does the generator refuse the table t?"""
    with tempfile.TemporaryDirectory() as tmp:
        p = os.path.join(tmp, "t.json")
        with open(p, "w", encoding="utf-8") as fh:
            json.dump(t, fh)
        try:
            C.build(p)
        except G.Fail as e:
            return str(e)
    return None


imports = open(os.path.join(ROOT, "LeanFSTables.lean"), encoding="utf-8").read().split("\n")
built, names = {}, {}
with tempfile.TemporaryDirectory() as tmp:
    for src, name, after in (("Cinfv", "Cinfv", "TabIhStarCg17"), ("Cinfv_double", "CinfvStar", "TabCinfvPent")):
        D = built[src] = C.build(os.path.join(LF, src + ".json"))
        report(f"{src}.json: irreps of the linear group, couplings, 6-Gamma, exact", True,
               f"{len(D['labels'])} irreps, {len(D['cg'])} couplings, {len(D['complete'])} complete products, "
               f"{len(D['six'])} blocks; distance to the table {C.table_error(D):.1e}")
        report(f"{src}.json: the pentagon within the range of the blocks", True, f"{C.pent_count(D)} equations")
        names[name] = [f for f, _ in C.emit(D, name, tmp, after) + C.emit_pent(D, name, tmp)]
        bad = sorted(f for f in names[name] if read(tmp, f) != read(LEAN, f))
        report(f"{name}: the modules are the generator's output", not bad,
               f"{len(names[name])} modules" + (", differ: " + ", ".join(bad) if bad else ""))
        report(f"{name}: LeanFSTables.lean imports every module",
               all(f"import LeanFS.{f[:-5]}" in imports for f in names[name]))
    pat = re.compile(r"^Tab(Cinfv|CinfvStar)(Rep|Six\d+|Pent|Pent\d+|PentData|PentOrth)\.lean$")
    extra = sorted(f for f in os.listdir(LEAN) if pat.match(f) and f not in names["Cinfv"] + names["CinfvStar"])
    report("no stale module", not extra, ", ".join(extra))

for src, prod in (("Cinfv", "Dinfh"), ("Cinfv_double", "Dinfh_double")):
    D = built[src]
    err, seen = product_error(D, os.path.join(LF, prod + ".json"))
    report(f"{prod}.json: the irreps of {src}.json times the parity",
           err < 1e-9 and sorted(seen) == sorted((x, p) for x in D["labels"] for p in "gu"),
           f"{len(seen)} irreps, distance {err:.1e}")

t = built["Cinfv_double"]["t"]
u = copy.deepcopy(t)
c = next(c for c in u["couplings"] if (c["x"], c["y"], c["z"]) == ("E1/2", "E3/2", "Pi"))
i, j = next((i, j) for i, r in enumerate(c["cg"][0]) for j, v in enumerate(r) if abs(C.num(v)) > 1e-9)
v = C.num(c["cg"][0][i][j])
c["cg"][0][i][j] = [-v.real, -v.imag]
e = fails(u)
report("control: a sign changed in one coupling fails", e is not None, str(e))
u = copy.deepcopy(t)
s = next(s for s in u["six"] if len(s["F"]) > 1)
s["F"][0][0] = [-C.num(s["F"][0][0]).real, -C.num(s["F"][0][0]).imag]
e = fails(u)
report("control: a sign changed in one block fails", e is not None, str(e))
D = dict(built["Cinfv_double"], ch=[("e", v[1] + 2) if v[0] == "e" else v for v in built["Cinfv_double"]["ch"]])
report("control: the irreps with the power m + 2 are not those of the table", C.table_error(D) > 1e-3)

print("FAILURES", len(FAIL))
sys.exit(1 if FAIL else 0)
