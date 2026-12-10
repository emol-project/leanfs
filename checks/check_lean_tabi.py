# The Lean kernel certificates of the icosahedral group I and of I_h = I x C_i (LeanFS/TabI*.lean, TabIh*.lean,
# written by tools/gen_lean_col.py --exact; LeanFS/TabCol.lean), standard library only.
#  1. the couplings of tables/lf/I.json leave Q(sqrt2, sqrt3, sqrt5, i) (their norms: sqrt(nu) with nu = 4/3,
#     43/32, 2 + 2 sqrt5 / 3, ...), so tools/gen_lean_tabq.py cannot read the table; tools/exact_double.py
#     rebuilds it exactly: every coupling c0 / sqrt(nu) with c0 exact, c0^H c0 = nu 1, and every 6-Gamma block
#     F0 / sqrt(lambda mu), equal to the table to 1e-9;
#  2. the Lean modules are exactly what tools/gen_lean_col.py writes now: for I the irreps, the couplings c0
#     (intertwining), their partners c0 / nu (orthogonal), the blocks G0 = F0 / mu as recouplings of the
#     unnormalized trees at the first column, and the pentagon (`TabCertQ.I.pentagon`); for I_h its irreps
#     (read from tables/lf/Ih.json and checked) with the couplings of I (`TabCertQ.I.c...`), checked to intertwine;
#     one line after TabD4dStarPent, all imported by LeanFSTables.lean, no stale module;
#  3. controls: a sign flipped in one 6-Gamma block of I fails the exact rebuild; a sign flipped in one matrix of
#     an irrep of I_h fails.
# Usage: python3 check_lean_tabi.py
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
    print(("ok   " if ok else "FAIL ") + label + (": " + detail if detail else ""))
    if not ok:
        FAIL.append(label)


LF = os.path.join(ROOT, "tables", "lf")
imports = open(os.path.join(ROOT, "LeanFSTables.lean"), encoding="utf-8").read().split("\n")


def compare(names, tmp, label):
    same = [f for f in names if open(os.path.join(tmp, f), encoding="utf-8").read() == (
        open(os.path.join(LEAN, f), encoding="utf-8").read() if os.path.exists(os.path.join(LEAN, f)) else None)]
    report(f"{label}: the modules are the generator's output", len(same) == len(names),
           f"{len(names)} modules" + ("" if len(same) == len(names) else
                                      ", differ: " + ", ".join(sorted(set(names) - set(same)))))
    report(f"{label}: LeanFSTables.lean imports every module",
           all(f"import LeanFS.{f[:-5]}" in imports for f in names))
    pat = re.compile(rf"^Tab{label}(Data|Rep|ColSix[0-9]*|ColData|Col[0-9]*|Cg[0-9]+)\.lean$")
    extra = sorted(f for f in os.listdir(LEAN) if pat.match(f) and f not in names)
    report(f"{label}: no stale module", not extra, ", ".join(extra))


# 1.
try:
    G.build(os.path.join(LF, "I.json"), pentagon_check=False)
    report("tools/gen_lean_tabq.py cannot read I.json", False, "gen_lean_tabq.build read it")
except (G.Fail, ValueError) as e:
    report("tools/gen_lean_tabq.py cannot read I.json", True, str(e)[:80])

# 1., 2.
with tempfile.TemporaryDirectory() as tmp:
    try:
        written, X, Pd = C.emit_exact(os.path.join(LF, "I.json"), "I", tmp, "TabD4dStarPent")
        report("I.json rebuilt exactly (tools/exact_double.py)", True,
               f"{len(X['labels'])} irreps, {sum(len(v) for v in X['cg'].values())} couplings, {len(X['six'])} "
               f"blocks; irreps times {Pd['S']}, blocks and partners times s = {Pd['s']}")
        compare([fn for fn, _ in written], tmp, "I")
    except G.Fail as e:
        report("I.json rebuilt exactly (tools/exact_double.py)", False, str(e))
    try:
        written = C.emit_exact_product(os.path.join(LF, "Ih.json"), "Ih", "I", tmp, "TabICol")
        data = open(os.path.join(tmp, "TabIhData.lean"), encoding="utf-8").read()
        refs = re.findall(r"^def c\S+ : MV .* := (\S+)$", data, re.M)
        report("Ih = I x Ci: irreps exact, the couplings of I intertwine them", True,
               f"{len(refs)} couplings, all of TabCertQ.I: {all(r.startswith('TabCertQ.I.c') for r in refs)}")
        report("Ih: every coupling is a coupling of TabCertQ.I", refs and all(r.startswith("TabCertQ.I.c") for r in refs))
        compare([fn for fn, _ in written], tmp, "Ih")
    except G.Fail as e:
        report("Ih = I x Ci: irreps exact, the couplings of I intertwine them", False, str(e))


# 3. controls
def big(v):
    return abs(v[0] if isinstance(v, list) else v) > 0.4


t = json.load(open(os.path.join(LF, "I.json"), encoding="utf-8"))
blk = next(s for s in t["six"] if len(s["F"]) > 1 and any(big(v) for v in s["F"][0]))
j = next(k for k, v in enumerate(blk["F"][0]) if big(v))
v = blk["F"][0][j]
blk["F"][0][j] = [-v[0], -v[1]] if isinstance(v, list) else -v
with tempfile.TemporaryDirectory() as tmp:
    p = os.path.join(tmp, "I.json")
    with open(p, "w", encoding="utf-8") as fh:
        json.dump(t, fh)
    try:
        XD.exact(p)
        report("control: a sign flipped in one 6-Gamma block of I fails", False, "accepted")
    except G.Fail as e:
        report("control: a sign flipped in one 6-Gamma block of I fails", True, str(e)[:100])

t = json.load(open(os.path.join(LF, "Ih.json"), encoding="utf-8"))
r = next(r for r in t["irreps"] if r["label"] == "Hu")
M = r["matrices"][1]
k = next(k for k, v in enumerate(M[0]) if big(v))
M[0][k] = [-M[0][k][0], -M[0][k][1]] if isinstance(M[0][k], list) else -M[0][k]
with tempfile.TemporaryDirectory() as tmp:
    with open(os.path.join(tmp, "I.json"), "w", encoding="utf-8") as fh, \
            open(os.path.join(LF, "I.json"), encoding="utf-8") as src:
        fh.write(src.read())
    p = os.path.join(tmp, "Ih.json")
    with open(p, "w", encoding="utf-8") as fh:
        json.dump(t, fh)
    try:
        C.emit_exact_product(p, "Ih", "I", tmp)
        report("control: a sign flipped in one matrix of Hu of Ih fails", False, "accepted")
    except G.Fail as e:
        report("control: a sign flipped in one matrix of Hu of Ih fails", True, str(e)[:100])

print("FAILURES:", len(FAIL))
sys.exit(1 if FAIL else 0)
