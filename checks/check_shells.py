# The cfp tables of the molecular shells (tables/lf/shell_*.json, tools/gen_shells.py), standard library only.
#  1. every shell table: the states of gamma^n fill the Fock space (sum of (2S+1) dim Gamma = C(2d, n)); for every
#     child, the sum over the parents and the copies r of R^2 is n (the reduced elements of a+ in the convention of the
#     group table, `GramMult`: the normalization of cfp); the exact values agree with the floats; the seniorities are
#     those of quasi-spin (v <= min(n, 2d - n), v = n mod 2, the same multiplets (v, S, Gamma, tau) at n and 2d - n);
#  2. a gauge-invariant comparison with the atomic d shell (tables/cfp_d.json, tools/gen_cfp_d.py, Slater determinants
#     and SO(3) states): the d orbitals stay irreducible under the icosahedral group (H of I), so the shell H^n of I
#     and d^n carry the same seniority and spin, with the same pair operator up to an orthogonal change of the orbitals.
#     For every (n, v, S): the number of states (sum of dim Gamma over the I states = sum of 2L+1 over the atomic
#     terms), and for every (n, v, S; v0, S0) the invariant X = sum over the children (all components, M = S) and the
#     parents of |<child| a+ |parent>|^2 summed over the orbital and spin: from the I table
#     X = sum dim Gamma R^2, from the atomic table X = sum value^2 / (2S+1);
#  3. control: one cfp of the I table changed fails the normalization, and the atomic comparison with the seniorities
#     of two terms swapped fails.
# Usage: python3 check_shells.py
import copy
import glob
import json
import math
import os
import sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "tools"))
import lftab as L  # noqa: E402

FAIL = []


def report(label, ok, detail=""):
    print(("ok   " if ok else "FAIL ") + label + (": " + detail if detail else ""))
    if not ok:
        FAIL.append(label)


TAB = os.path.join(ROOT, "tables", "lf")


def load(p):
    with open(p, encoding="utf-8") as fh:
        return json.load(fh)


def shell_ok(t):
    group = load(os.path.join(TAB, t["shell"]["table"]))
    dim = {r["label"]: r["dim"] for r in group["irreps"]}
    d = t["shell"]["dim"]
    msgs = []
    for n in range(2 * d + 1):
        st = t["states"][str(n)]
        tot = sum((S2 + 1) * dim[G] for v, S2, G, tau in st)
        if tot != math.comb(2 * d, n):
            msgs.append(f"n={n} dimension {tot}")
        for v, S2, G, tau in st:
            if v > min(n, 2 * d - n) or (n - v) % 2:
                msgs.append(f"n={n} seniority {v}")
        if sorted(map(tuple, st)) != sorted(map(tuple, t["states"][str(2 * d - n)])):
            msgs.append(f"n={n} and {2 * d - n} differ")
    sums = {}
    for c in t["cfp"]:
        key = (c["n"], tuple(c["child"]))
        sums[key] = sums.get(key, 0.0) + c["value"] ** 2
        if c.get("value_ssq") is not None and abs(L.ssq_value(c["value_ssq"]) - c["value"]) > 1e-9:
            msgs.append(f"exact {c}")
    for n in range(1, 2 * d + 1):
        for ch in t["states"][str(n)]:
            s = sums.get((n, tuple(ch)), 0.0)
            if abs(s - n) > 1e-8:
                msgs.append(f"normalization n={n} {ch}: {s}")
    return msgs


files = sorted(glob.glob(os.path.join(TAB, "shell_*.json")))
bad = []
for p in files:
    m = shell_ok(load(p))
    if m:
        bad.append(os.path.basename(p) + ": " + "; ".join(m[:3]))
report(f"all {len(files)} shell tables: dimensions, seniorities, normalization, exact values",
       not bad and len(files) >= 19, "; ".join(bad[:3]))


# ---------------------------------------------------------------- quasi-spin (ShellQS.cre_same, cre_down)
def quasi_spin(t, down_factor=lambda k: math.sqrt(k + 1)):
    """The dependence on n of the reduced elements: parent (m, k) = seniority m with n - 1 = m + 2k electrons;
    seniority up, child (m + 1, k): R = sqrt((A - 2k)/A) R(k = 0), A = 2d - 2m (cre_same);
    seniority down, child (m - 1, k + 1): R = sqrt(k + 1) R(k = 0) (cre_down). Returns (cases, bad)."""
    N = 2 * t["shell"]["dim"]
    val = {(c["n"], tuple(c["child"]), tuple(c["parent"]), c["r"]): c["value"] for c in t["cfp"]}
    n_ok, n_bad = 0, 0
    for (n, ch, pa, r), R in val.items():
        m = pa[0]
        k = (n - 1 - m) // 2
        if k == 0:
            continue
        ref = val.get((m + 1, ch, pa, r))
        fac = math.sqrt((N - 2 * m - 2 * k) / (N - 2 * m)) if ch[0] == m + 1 else down_factor(k)
        if ref is None or abs(R - fac * ref) > 1e-9:
            n_bad += 1
        else:
            n_ok += 1
    return n_ok, n_bad


tot_ok = tot_bad = 0
for p in files:
    a, b = quasi_spin(load(p))
    tot_ok, tot_bad = tot_ok + a, tot_bad + b
report("quasi-spin Wigner-Eckart (ShellQS.cre_same, cre_down): the n-dependence of every cfp, sign included",
       tot_bad == 0 and tot_ok > 900, f"{tot_ok} cases")
a, b = quasi_spin(load(os.path.join(TAB, "shell_I_H.json")), down_factor=lambda k: math.sqrt(k))
report("control: the down factor sqrt(k) instead of sqrt(k + 1) fails", b > 0, f"{b} cases fail")


# ---------------------------------------------------------------- the atomic d shell against H of I
def invariants_I(t):
    group = load(os.path.join(TAB, t["shell"]["table"]))
    dim = {r["label"]: r["dim"] for r in group["irreps"]}
    count, X = {}, {}
    for n, st in t["states"].items():
        for v, S2, G, tau in st:
            count[(int(n), v, S2)] = count.get((int(n), v, S2), 0) + dim[G]
    for c in t["cfp"]:
        v, S2, G, tau = c["child"]
        v0, S02 = c["parent"][:2]
        key = (c["n"], v, S2, v0, S02)
        X[key] = X.get(key, 0.0) + dim[G] * c["value"] ** 2
    return count, X


def invariants_atomic(a):
    count, X = {}, {}
    for n, st in a["states"].items():
        for v, S2, L2 in st:
            count[(int(n), v, S2)] = count.get((int(n), v, S2), 0) + L2 + 1
    for c in a["cfp"]:
        v, S2, L2 = c["child"]
        v0, S02 = c["parent"][:2]
        key = (c["n"], v, S2, v0, S02)
        X[key] = X.get(key, 0.0) + c["value"] ** 2 / (S2 + 1)
    return count, X


def compare(ci, xi, ca, xa, nmax):
    ci = {k: v for k, v in ci.items() if k[0] <= nmax}
    xi = {k: v for k, v in xi.items() if k[0] <= nmax and abs(v) > 1e-10}
    xa = {k: v for k, v in xa.items() if abs(v) > 1e-10}
    ok_c = ci == ca
    worst = max([abs(xi.get(k, 0) - xa.get(k, 0)) for k in set(xi) | set(xa)] or [0])
    return ok_c, worst, len(set(xi) | set(xa))


tI = load(os.path.join(TAB, "shell_I_H.json"))
atom = load(os.path.join(ROOT, "tables", "cfp_d.json"))
nmax = max(int(n) for n in atom["states"])
ci, xi = invariants_I(tI)
ca, xa = invariants_atomic(atom)
ok_c, worst, nk = compare(ci, xi, ca, xa, nmax)
report(f"H^n of I against d^n (n <= {nmax}): states per (n, v, S)", ok_c)
report(f"H^n of I against d^n: the invariants X(n, v, S; v0, S0)", worst < 1e-8, f"{nk} blocks, max diff {worst:.1e}")

# ---------------------------------------------------------------- controls
t2 = copy.deepcopy(tI)
t2["cfp"][7]["value"] *= 1.01
t2["cfp"][7]["value_ssq"] = None
report("control: a changed cfp fails the normalization", bool(shell_ok(t2)))
a2 = copy.deepcopy(atom)
# swap the seniority label of the first two children with different seniority but the same (n, S)
done = False
for c in a2["cfp"]:
    if c["n"] == 4 and c["child"][0] == 2 and c["child"][1] == 0:
        c["child"] = [4] + c["child"][1:]
        done = True
        break
ca2, xa2 = invariants_atomic(a2)
ok_c2, worst2, _ = compare(ci, xi, ca2, xa2, nmax)
report("control: a cfp moved to another seniority fails the invariants", done and worst2 > 1e-6)

print("FAIL" if FAIL else "all checks passed")
assert not FAIL
