# The Lean kernel certificates of the double icosahedral groups I* and I_h* = I* x C_i (LeanFS/TabIStar*.lean,
# TabIhStar*.lean, written by tools/gen_lean_col.py --exact --mod; LeanFS/TabMod.lean, TabModW.lean), standard
# library only. The tables I, I_h are in check_lean_tabi.py. About 6 minutes (the exact rebuild of I*).
#  1. tools/exact_double.py rebuilds tables/lf/I_double.json exactly (couplings c0 / sqrt(nu), blocks
#     F0 / sqrt(lambda mu), equal to the table to 1e-9); the irreps of Ih_double.json are those of I* times the
#     parity, equal to the table to 1e-9;
#  2. the Lean modules are exactly what tools/gen_lean_col.py writes now, one line after TabIhCg4, all imported by
#     LeanFSTables.lean, no stale module;
#  3. the constants of the residue checks, read back from the data modules: the roots of 2, 3, 5, -1 modulo M, and
#     H^16 < M (the kernel checks the same, `okP`); every identity on the entries is checked by residues, none on
#     the trees;
#  4. controls: a sign flipped in one matrix of an irrep of I_h* fails; a root of 2 changed by one is no root.
# Usage: python3 check_lean_tabis.py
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
import gen_lean_col as C  # noqa: E402
import exact_double as XD  # noqa: E402

FAIL = []


def report(label, ok, detail=""):
    print(("ok   " if ok else "FAIL ") + label + (": " + detail if detail else ""), flush=True)
    if not ok:
        FAIL.append(label)


# the exact rebuild of I* once: the product and its control use the same
real_exact, done = XD.exact, {}


def exact(path, verbose=False):
    with open(path, "rb") as fh:
        key = fh.read()
    if key not in done:
        done[key] = real_exact(path, verbose)
    return dict(done[key])


XD.exact = exact
LF = os.path.join(ROOT, "tables", "lf")
imports = open(os.path.join(ROOT, "LeanFSTables.lean"), encoding="utf-8").read().split("\n")


def read(d, f):
    p = os.path.join(d, f)
    return open(p, encoding="utf-8").read() if os.path.exists(p) else None


def compare(names, tmp, label):
    bad = sorted(f for f in names if read(tmp, f) != read(LEAN, f))
    report(f"{label}: the modules are the generator's output", not bad,
           f"{len(names)} modules" + (", differ: " + ", ".join(bad) if bad else ""))
    report(f"{label}: LeanFSTables.lean imports every module",
           all(f"import LeanFS.{f[:-5]}" in imports for f in names))
    pat = re.compile(rf"^Tab{label}(Data|Rep|Rows[0-9]+|ColSix[0-9]*|ColData|Col[0-9]*|Cg[0-9]+)\.lean$")
    extra = sorted(f for f in os.listdir(LEAN) if pat.match(f) and f not in names)
    report(f"{label}: no stale module", not extra, ", ".join(extra))


def constants(label):
    txt = read(LEAN, f"Tab{label}Data.lean")
    m = re.search(r"def P : TabMod\.Res := ⟨([\d,\s]+)⟩\n\n.*\ndef H : ℕ := (\d+)", txt)
    M, *R = [int(v) for v in m.group(1).split(",")]
    H = int(m.group(2))
    ok = len(R) == 4 and all((r * r - a) % M == 0 for r, a in zip(R, (2, 3, 5, -1)))
    report(f"{label}: roots of 2, 3, 5, -1 modulo M, and H^16 < M", ok and H ** 16 < M, f"M has {M.bit_length()} bits")
    report(f"control: {label}: the root of 2 plus one is no root", ((R[0] + 1) ** 2 - 2) % M != 0)
    left = []
    for f in sorted(os.listdir(LEAN)):
        if f.startswith(f"Tab{label}"):
            for ln in read(LEAN, f).split("\n"):
                if re.search(r"(tabc\.(genX|genKY|orthX|cycX|colABC|colD)|repGenRow|chiRow|intGenCheck) .*:= by decide", ln):
                    left.append(f)
    report(f"{label}: no dense check on the trees", not left, ", ".join(sorted(set(left))))


# 1., 2., 3.
with tempfile.TemporaryDirectory() as tmp:
    try:
        written, X, Pd = C.emit_mod(os.path.join(LF, "I_double.json"), "IStar", tmp, "TabIhCg4")
        report("I_double.json rebuilt exactly (tools/exact_double.py)", True,
               f"{len(X['labels'])} irreps, {sum(len(v) for v in X['cg'].values())} couplings, {len(X['six'])} "
               f"blocks; irreps times {Pd['S']}, blocks and partners times s = {Pd['s']}")
        compare([fn for fn, _ in written], tmp, "IStar")
    except G.Fail as e:
        report("I_double.json rebuilt exactly (tools/exact_double.py)", False, str(e))
    try:
        written = C.emit_mod_product(os.path.join(LF, "Ih_double.json"), "IhStar", "IStar", tmp, "TabIStarCol")
        refs = re.findall(r"^(?:noncomputable )?def c\S+ : MV .* := (\S+)$", read(tmp, "TabIhStarData.lean"), re.M)
        report("IhStar = IStar x Ci: every coupling is a coupling of TabCertQ.IStar",
               bool(refs) and all(r.startswith("TabCertQ.IStar.c") for r in refs), f"{len(refs)} couplings")
        compare([fn for fn, _ in written], tmp, "IhStar")
    except G.Fail as e:
        report("IhStar = IStar x Ci", False, str(e))
constants("IStar")
constants("IhStar")


# 4. control
def big(v):
    return abs(v[0] if isinstance(v, list) else v) > 0.4


t = json.load(open(os.path.join(LF, "Ih_double.json"), encoding="utf-8"))
r = next(r for r in t["irreps"] if r["label"] == "G3/2u")
g, i, j = next((g, i, j) for g in range(1, 240) for i in range(4) for j in range(4) if big(r["matrices"][g][i][j]))
v = r["matrices"][g][i][j]
r["matrices"][g][i][j] = [-v[0], -v[1]] if isinstance(v, list) else -v
with tempfile.TemporaryDirectory() as tmp:
    with open(os.path.join(tmp, "I_double.json"), "wb") as fh, open(os.path.join(LF, "I_double.json"), "rb") as src:
        fh.write(src.read())
    p = os.path.join(tmp, "Ih_double.json")
    with open(p, "w", encoding="utf-8") as fh:
        json.dump(t, fh)
    try:
        C.emit_mod_product(p, "IhStar", "IStar", tmp)
        report("control: a sign flipped in one matrix of G3/2u of IhStar fails", False, "accepted")
    except G.Fail as e:
        report("control: a sign flipped in one matrix of G3/2u of IhStar fails", True, str(e)[:100])

print("FAILURES:", len(FAIL))
sys.exit(1 if FAIL else 0)
