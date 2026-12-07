# The cfp tables of the spinor shells of the double groups (tables/lf/spinorshell_*.json, tools/gen_spinor_shells.py),
# standard library only.
#  1. every table: the states fill the Fock space (sum of dim Gamma over the states of gamma^n = C(d, n)); the
#     seniorities are those of quasi-spin (v <= min(n, d - n), v = n mod 2, the same multiplets at n and d - n);
#     for every child the sum over the parents and the copies of |R|^2 is n; the values are real (states and
#     couplings in real form under the time reversal, LeanFS `D = R`);
#  2. quasi-spin (ShellQS.cre_same, cre_down, with N = d spin-orbitals): seniority up, R(k) = sqrt((N - 2m - 2k)/
#     (N - 2m)) R(0); seniority down, R(k) = sqrt(k + 1) R(0), sign included;
#  3. the U shell of O* (G3/2, the Gamma_8 quartet): U^2 = A1 + E + T2 (LeanFS `OStarWedge`), U^3 = U (one hole);
#  4. control: the down factor sqrt(k) fails.
# Usage: python3 check_spinor_shells.py
import glob
import json
import math
import os

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
TAB = os.path.join(ROOT, "tables", "lf")
FAIL = []


def report(label, ok, detail=""):
    print(("ok   " if ok else "FAIL ") + label + (": " + detail if detail else ""))
    if not ok:
        FAIL.append(label)


def load(p):
    with open(p, encoding="utf-8") as fh:
        return json.load(fh)


def num(v):
    return complex(v[0], v[1]) if isinstance(v, list) else complex(v)


def basic(t):
    g = load(os.path.join(TAB, t["shell"]["table"]))
    dim = {r["label"]: r["dim"] for r in g["irreps"]}
    d = t["shell"]["dim"]
    msgs = []
    for n in range(d + 1):
        st = t["states"][str(n)]
        if sum(dim[G] for v, G, tau in st) != math.comb(d, n):
            msgs.append(f"dimension n={n}")
        for v, G, tau in st:
            if v > min(n, d - n) or (n - v) % 2:
                msgs.append(f"seniority n={n}")
        if sorted(map(tuple, st)) != sorted(map(tuple, t["states"][str(d - n)])):
            msgs.append(f"n={n} and {d - n} differ")
    sums = {}
    for c in t["cfp"]:
        R = num(c["value"])
        if abs(R.imag) > 1e-12:
            msgs.append("imaginary value")
        key = (c["n"], tuple(c["child"]))
        sums[key] = sums.get(key, 0.0) + abs(R) ** 2
    for n in range(1, d + 1):
        for ch in t["states"][str(n)]:
            if abs(sums.get((n, tuple(ch)), 0.0) - n) > 1e-8:
                msgs.append(f"normalization n={n} {ch}")
    return msgs


def quasi_spin(t, down=lambda k: math.sqrt(k + 1)):
    N = t["shell"]["dim"]
    val = {(c["n"], tuple(c["child"]), tuple(c["parent"]), c["r"]): num(c["value"]).real for c in t["cfp"]}
    ok, bad = 0, 0
    for (n, ch, pa, r), R in val.items():
        m = pa[0]
        k = (n - 1 - m) // 2
        if k == 0:
            continue
        ref = val.get((m + 1, ch, pa, r))
        fac = math.sqrt((N - 2 * m - 2 * k) / (N - 2 * m)) if ch[0] == m + 1 else down(k)
        if ref is None or abs(R - fac * ref) > 1e-9:
            bad += 1
        else:
            ok += 1
    return ok, bad


files = sorted(glob.glob(os.path.join(TAB, "spinorshell_*.json")))
bad = [os.path.basename(p) + ": " + "; ".join(m[:3]) for p in files for m in [basic(load(p))] if m]
report(f"all {len(files)} spinor shells: dimensions, seniorities, normalization, real values",
       not bad and len(files) >= 24, "; ".join(bad[:3]))
qa = qb = 0
for p in files:
    a, b = quasi_spin(load(p))
    qa, qb = qa + a, qb + b
report("quasi-spin (ShellQS.cre_same, cre_down), sign included", qb == 0 and qa > 0, f"{qa} cases")
U = load(os.path.join(TAB, "spinorshell_O_G3_2.json"))
report("O* U shell: U^2 = A1 + E + T2, U^3 = U",
       sorted(G for v, G, tau in U["states"]["2"]) == ["A1", "E", "T2"] and
       [G for v, G, tau in U["states"]["3"]] == ["G3/2"])
a, b = quasi_spin(load(os.path.join(TAB, "spinorshell_I_I5_2.json")), down=lambda k: math.sqrt(k))
report("control: the down factor sqrt(k) fails", b > 0, f"{b} cases fail")
print("FAIL" if FAIL else "all checks passed")
assert not FAIL
