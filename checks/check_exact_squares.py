# The exact strings "value_ssq" of the shells of I whose squares may be irrational (tables/lf/shell_I_G.json,
# shell_I_H.json, optensor_I_G.json; tools/hpshell.py), standard library only. Up to v1.12.0 130 of them were fractions
# guessed from decimals, where the square is (a + b sqrt5)/c.
#  1. the tables are computed again with about 70 digits: a string is there exactly where the square R^2 is a fraction
#     to 1e-50, and it is that fraction with the right sign; the decimals agree to 1e-12;
#  2. without that computation, in exact fractions: the quasi-spin factors between n and n + 2 (ShellQS.cre_same,
#     cre_down) are rational, so along a quasi-spin multiplet all strings are null or all are there, in the exact ratio;
#  3. no other table has a null string. A null means that a square is no small fraction, so that lftab.ssq, which
#     guesses from a float, is not safe for that table: its generator must then use tools/hpshell.py or exact numbers;
#  4. controls: old wrong strings put back fail item 1 (one of them has only small primes in its denominator, and one is
#     within 3e-13 of the decimal), and so do a wrong sign and a right string removed; item 2 fails with the factor k.
# Usage: python3 check_exact_squares.py   (about three minutes)
import copy
import glob
import json
import os
import sys
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
TAB = os.path.join(ROOT, "tables", "lf")
sys.path.insert(0, os.path.join(ROOT, "tools"))
import gen_shells as GS  # noqa: E402
import hpshell as H  # noqa: E402

FAIL = []


def report(label, ok, detail=""):
    print(("ok   " if ok else "FAIL ") + label + (": " + detail if detail else ""), flush=True)
    if not ok:
        FAIL.append(label)


def load(name):
    with open(os.path.join(TAB, name), encoding="utf-8") as fh:
        return json.load(fh)


def rows(t):
    return t["cfp" if t["kind"] == "cfp" else "operators"]


def wrong(t, new):
    """The rows of t that differ from the high-precision ones."""
    old = rows(t)
    if len(old) != len(new):
        return ["number of rows"]
    return [a for a, b in zip(old, new) if not H.same_row(a, b) or a["value_ssq"] != b["value_ssq"]]


def ratios(t, down=lambda k: k + 1):
    """(cases, bad): R^2 at seniority m of the parent and n - 1 = m + 2k against k = 0, as fractions."""
    N = 2 * t["shell"]["dim"]
    val = {(c["n"], tuple(c["child"]), tuple(c["parent"]), c["r"]): c["value_ssq"] for c in t["cfp"]}
    cases = bad = 0
    for (n, ch, pa, r), s in val.items():
        m = pa[0]
        k = (n - 1 - m) // 2
        if k == 0:
            continue
        s0 = val[(m + 1, ch, pa, r)]
        f = Fr(N - 2 * m - 2 * k, N - 2 * m) if ch[0] == m + 1 else down(k)
        cases += 1
        bad += (s is None) != (s0 is None) or (s is not None and Fr(s) != f * Fr(s0))
    return cases, bad


# ---------------------------------------------------------------- 1, 2 and the controls
OLD = {"shell_I_G.json": ["966/26597"], "shell_I_H.json": ["33397/68450", "-66791/86895"],
       "optensor_I_G.json": ["1449/53194"]}
names = []
for s in GS.HP_SHELLS:
    g, x = s.split(":")
    names += [f"{k}_{g}_{x}.json" for k in ("shell", "optensor") if os.path.exists(os.path.join(TAB, f"{k}_{g}_{x}.json"))]
report("the tables", sorted(names) == sorted(OLD), ", ".join(names))
for name in names:
    t = load(name)
    new = H.rows(t["kind"], t["shell"]["group"], t["shell"]["orbital"])
    bad = wrong(t, new)
    strings = sum(r["value_ssq"] is not None for r in rows(t))
    report(f"{name}: exact strings against 70 digits", not bad, f"{strings} strings, {len(rows(t)) - strings} null"
           + (f"; {len(bad)} wrong, first {bad[0]}" if bad else ""))
    if t["kind"] == "cfp":
        a, b = ratios(t)
        report(f"{name}: quasi-spin ratios in fractions", b == 0 and a > 50, f"{a} cases")
        a, b = ratios(t, down=lambda k: k)
        report(f"control: {name}, the factor k for k + 1 fails", b > 0, f"{b} cases")

    def control(label, i, v):
        t2 = copy.deepcopy(t)
        rows(t2)[i]["value_ssq"] = v
        report(f"control: {name}, {label} fails", len(wrong(t2, new)) == len(bad) + 1)
    for v in OLD[name]:
        # the row it stood in: the one with a null string whose decimal is nearest
        x = (-1 if v[0] == "-" else 1) * float(abs(Fr(v))) ** 0.5
        i = min((i for i, r in enumerate(rows(t)) if r["value_ssq"] is None or r["value_ssq"] == v),
                key=lambda i: abs(rows(t)[i]["value"] - x))
        d = abs(rows(t)[i]["value"] - x)
        control(f"the old {v} ({d:.1e} from the decimal)", i, v)
    i = next(i for i, r in enumerate(rows(t)) if r["value_ssq"] is not None)
    v = rows(t)[i]["value_ssq"]
    control("a wrong sign", i, v[1:] if v[0] == "-" else "-" + v)
    control("a string removed", i, None)


# ---------------------------------------------------------------- 3
def nulls(o):
    if isinstance(o, dict):
        return sum((k.endswith("_ssq") and v is None) + nulls(v) for k, v in o.items())
    return sum(map(nulls, o)) if isinstance(o, list) else 0


files = sorted(os.path.basename(p) for p in glob.glob(os.path.join(TAB, "*.json")))
have = [f for f in files if nulls(load(f))]
report("null strings only in these tables", sorted(have) == sorted(names), f"{len(files)} files")

print("FAIL" if FAIL else "all checks passed")
assert not FAIL
