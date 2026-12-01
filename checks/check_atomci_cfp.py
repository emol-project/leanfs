# Optional: the cfp table of ATOMCI2 (d^n, n <= 7) against the table generated here (tables/cfp_d.json).
# The ATOMCI2 table is not distributed with this library; give its path (JSON with "states" {n: [{code, tq, ts,
# tL}]} and "xcfp" [{n, im, km, v}], seniority v = 5 - tq, ts = 2S, tL = 2L) as argument or in ATOMCI2_CFP.
# Checks: same nonzero entries, equal up to one sign per state (the gauge of a multiplicity-free basis), and the
# hole relation of Lean (LS.ln_normalized) holds on the ATOMCI2 table too.
# Usage: python3 checks/check_atomci_cfp.py [path]. Standard library only.
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from check_cfp_d import hole_relation, load  # noqa: E402

path = sys.argv[1] if len(sys.argv) > 1 else os.environ.get("ATOMCI2_CFP")
if not path or not os.path.exists(path):
    print("no ATOMCI2 table given (argument or ATOMCI2_CFP); skipped")
    sys.exit(0)
d = json.load(open(path, encoding="utf-8"))
st = {int(n): {s["code"]: s for s in v} for n, v in d["states"].items()}


def lab(n, code):
    s = st[n][code]
    return (n, 5 - s["tq"], s["ts"], s["tL"])


atab = {(lab(x["n"], x["im"]), lab(x["n"] - 1, x["km"])): x["v"] for x in d["xcfp"]}
_, ours, _ = load(os.path.join(HERE, "..", "tables", "cfp_d.json"))
anz = {k for k, v in atab.items() if abs(v) > 1e-12}
print("ATOMCI2 entries", len(atab), "nonzero", len(anz), "; ours", len(ours))
print("nonzero in one table only:", len(anz ^ set(ours)))
bad = sum(abs(abs(atab[k]) - abs(ours[k])) > 1e-9 for k in anz & set(ours))
print("|value| mismatches", bad)
# sign gauge: s(state) with v_ATOMCI2 = s(child) s(parent) v_ours
sgn, adj = {}, {}
for k in anz & set(ours):
    r = 1 if atab[k] * ours[k] > 0 else -1
    ch, pa = k
    adj.setdefault(ch, []).append((pa, r))
    adj.setdefault(pa, []).append((ch, r))
inc = 0
for s0 in adj:
    if s0 in sgn:
        continue
    sgn[s0] = 1
    stack = [s0]
    while stack:
        u = stack.pop()
        for w, r in adj[u]:
            if w not in sgn:
                sgn[w] = sgn[u] * r
                stack.append(w)
            elif sgn[w] != sgn[u] * r:
                inc += 1
print("sign gauge: states", len(sgn), "inconsistent edges", inc // 2,
      "; states with the opposite sign", sum(s < 0 for s in sgn.values()))
eqs, magbad, nvar, hinc = hole_relation(atab)
print("hole relation on ATOMCI2: equations", eqs, "|value| mismatches", magbad, "sign variables", nvar,
      "inconsistent", hinc)
ok = not (anz ^ set(ours)) and bad == 0 and inc == 0 and magbad == 0 and hinc == 0
print("all checks passed:", ok)
sys.exit(0 if ok else 1)
