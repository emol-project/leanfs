# The exact rebuild of the I* coupling table (tools/exact_double.py), standard library only.
# The numbers of tables/lf/I_double.json leave K = Q(sqrt2, sqrt3, sqrt5, i) (coupling norms such as 3/7), so
# tools/gen_lean_tabq.py cannot read it; tools/exact_double.py rebuilds it in K up to square roots of norms.
#  1. tools/gen_lean_tabq.py cannot read I_double.json, and tools/exact_double.py rebuilds it exactly: every
#     coupling is c0 / sqrt(nu) with c0 in K, c0^H c0 = nu 1, equal to the table to 1e-9, and every 6-Gamma block
#     is F0[i][j] / sqrt(lambda_i mu_j) to 1e-9;
#  2. tools/gen_lean_col.py --exact writes the Lean modules of the first-column certificate from it (into a
#     temporary directory: the kernel check of I* is not part of the library, its dense arithmetic in K is too
#     slow for the kernel), and no TabIStar module is in LeanFS;
#  3. control: tools/exact_double.py rejects a table with one 6-Gamma entry changed in sign (T*, for speed).
# Usage: python3 check_exact_istar.py   (about five minutes)
import json
import os
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "tools"))
import gen_lean_tabq as G  # noqa: E402
import gen_lean_col as C  # noqa: E402
import exact_double as XD  # noqa: E402

FAIL = []


def report(label, ok, detail=""):
    print(("ok   " if ok else "FAIL ") + label + (": " + detail if detail else ""))
    if not ok:
        FAIL.append(label)


SRC = os.path.join(ROOT, "tables", "lf", "I_double.json")

# 1.
try:
    G.build(SRC, pentagon_check=False)
    report("tools/gen_lean_tabq.py cannot read I_double.json", False, "gen_lean_tabq.build read it")
except (G.Fail, ValueError) as e:
    report("tools/gen_lean_tabq.py cannot read I_double.json", True, str(e)[:80])

# 1. and 2.
with tempfile.TemporaryDirectory() as tmp:
    try:
        written, X, Pd = C.emit_exact(SRC, "IStar", tmp)
        report("I_double.json rebuilt exactly (tools/exact_double.py)", True,
               f"{len(X['labels'])} irreps, {sum(len(v) for v in X['cg'].values())} couplings, {len(X['six'])} "
               f"blocks; irreps times {Pd['S']}, blocks and partners times s = {Pd['s']}")
        report("tools/gen_lean_col.py --exact writes the modules", len(written) > 0, f"{len(written)} modules")
    except G.Fail as e:
        report("I_double.json rebuilt exactly (tools/exact_double.py)", False, str(e))
extra = sorted(f for f in os.listdir(os.path.join(ROOT, "LeanFS")) if f.startswith("TabIStar"))
report("no TabIStar module in LeanFS", not extra, ", ".join(extra[:5]))

# 3. control
with open(os.path.join(ROOT, "tables", "lf", "T_double.json"), encoding="utf-8") as fh:
    t = json.load(fh)


def big(v):
    return abs(v[0] if isinstance(v, list) else v) > 0.4


blk = next(s for s in t["six"] if any(big(v) for v in s["F"][0]))
j = next(k for k, v in enumerate(blk["F"][0]) if big(v))
v = blk["F"][0][j]
blk["F"][0][j] = [-v[0], -v[1]] if isinstance(v, list) else -v
with tempfile.TemporaryDirectory() as tmp:
    p = os.path.join(tmp, "T_double.json")
    with open(p, "w", encoding="utf-8") as fh:
        json.dump(t, fh)
    try:
        XD.exact(p)
        report("control: a sign flipped in one 6-Gamma block fails", False, "accepted")
    except G.Fail as e:
        report("control: a sign flipped in one 6-Gamma block fails", True, str(e))

print("FAILURES:", len(FAIL))
sys.exit(1 if FAIL else 0)
