"""Check the fields "axial" and "tensor2" of the group tables (hexpr R31; SE 19.3, 19.5 (b)). Checked, not proved.

For every table tables/lf/<G>.json that has them:
  1. they agree with tools/lfrank.py (axial_basis, polar2_basis), which the shell engine uses (to 1e-12);
  2. they are the basis of the table: for every element, with R its operation in space,
     axial  det(R) R e^kappa_q = sum_q' e^kappa_q' rho_kappa(g)_(q' q),
     tensor R T^kappa_q R^T     = sum_q' T^kappa_q' rho_kappa(g)_(q' q);
  3. the three axial components and the five tensors are orthonormal (sum_a e_a e'_a, sum_ab T_ab T'_ab), the
     tensors are symmetric and traceless;
  4. every single group with real irreps has them, and the 11 groups of hexpr's .hxax/.hxt2 are among them.
Controls: with the unit irrep in place of the pseudoscalar (a group with improper elements) check 2 fails, and with a
sign flipped in one tensor check 2 fails.
"""
import json
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "tools"))
import lfrank as LR  # noqa: E402
import lfshell as LS  # noqa: E402

HEXPR = ["C1", "Cinfv", "C2v", "D2", "C3v", "C4v", "D2d", "C6v", "D3h", "Td", "O"]
TOL = 1e-9


def re_(v):
    return complex(*v).real if isinstance(v, list) else float(v)


def det3(R):
    return (R[0][0] * (R[1][1] * R[2][2] - R[1][2] * R[2][1]) - R[0][1] * (R[1][0] * R[2][2] - R[1][2] * R[2][0])
            + R[0][2] * (R[1][0] * R[2][1] - R[1][1] * R[2][0]))


def act_ok(t, ax_comp, t2, rho):
    """Check 2 with the fields given (so the controls can pass altered ones). Returns the largest error."""
    err = 0.0
    for gi, R in enumerate(t["group"]["operations"]):
        d = det3(R)
        for c in ax_comp:
            e, M = c["e"], rho[c["irrep"]][gi]
            for q in range(len(e)):
                lhs = [d * sum(R[a][b] * e[q][b] for b in range(3)) for a in range(3)]
                rhs = [sum(e[p][a] * M[p][q] for p in range(len(e))) for a in range(3)]
                err = max(err, max(abs(x - y) for x, y in zip(lhs, rhs)))
        for c in t2:
            T, M = c["T"], rho[c["irrep"]][gi]
            for q in range(len(T)):
                for a in range(3):
                    for b in range(3):
                        lhs = sum(R[a][i] * T[q][i][j] * R[b][j] for i in range(3) for j in range(3))
                        rhs = sum(T[p][a][b] * M[p][q] for p in range(len(T)))
                        err = max(err, abs(lhs - rhs))
    return err


def main():
    lf = os.path.join(ROOT, "tables", "lf")
    fails = 0
    have = []
    nax = nt2 = 0
    for f in sorted(os.listdir(lf)):
        if not f.endswith(".json") or "_" in f:
            continue
        t = json.load(open(os.path.join(lf, f), encoding="utf-8"))
        if t.get("kind") != "group":
            continue
        g = t["name"]
        single = not t["group"]["double"] and t.get("parity_product_of") is None
        real = all(r["real"] for r in t["irreps"])
        if "axial" not in t:
            if single and real and t["couplings"]:
                print("FAIL %s: a single group with real irreps without the fields" % g)
                fails += 1
            continue
        have.append(g)
        rho = {r["label"]: [[[re_(x) for x in row] for row in M] for M in r["matrices"]] for r in t["irreps"]}
        ax, t2 = t["axial"]["components"], t["tensor2"]
        # 1. lfrank
        tl = LS.load_group(g)
        ref = LR.axial_basis(tl)
        e1 = max(abs(x - y) for (k, e), c in zip(ref, ax) for u, v in zip(e, c["e"]) for x, y in zip(u, v))
        ok1 = [k for k, _ in ref] == [c["irrep"] for c in ax] and LR.pseudoscalar(tl) == t["axial"]["pseudoscalar"]
        ref2 = LR.polar2_basis(tl)
        e2 = max(abs(x - y) for (k, T), c in zip(ref2, t2) for A, B in zip(T, c["T"]) for ra, rb in zip(A, B)
                 for x, y in zip(ra, rb))
        ok1 = ok1 and [k for k, _ in ref2] == [c["irrep"] for c in t2] and e1 < 1e-12 and e2 < 1e-12
        # 2. the action
        ea = act_ok(t, ax, t2, rho)
        # 3. orthonormality, symmetric and traceless
        es = [v for c in ax for v in c["e"]]
        eo = max(abs(sum(u[a] * v[a] for a in range(3)) - (1.0 if i == j else 0.0))
                 for i, u in enumerate(es) for j, v in enumerate(es))
        Ts = [T for c in t2 for T in c["T"]]
        eo2 = max(abs(sum(A[a][b] * B[a][b] for a in range(3) for b in range(3)) - (1.0 if i == j else 0.0))
                  for i, A in enumerate(Ts) for j, B in enumerate(Ts))
        est = max(max(abs(T[a][b] - T[b][a]) for a in range(3) for b in range(3)) + abs(T[0][0] + T[1][1] + T[2][2])
                  for T in Ts)
        ok = ok1 and ea < TOL and len(es) == 3 and eo < TOL and len(Ts) == 5 and eo2 < TOL and est < TOL
        nax += len(ax)
        nt2 += len(t2)
        if not ok:
            print("FAIL %s: lfrank %s (%.1e %.1e), action %.1e, orthonormal %.1e %.1e, sym/trace %.1e"
                  % (g, ok1, e1, e2, ea, eo, eo2, est))
            fails += 1
    miss = [g for g in HEXPR if g not in have]
    if miss:
        print("FAIL: hexpr groups without the fields:", miss)
        fails += 1
    # controls
    t = json.load(open(os.path.join(lf, "C3v.json"), encoding="utf-8"))
    rho = {r["label"]: [[[re_(x) for x in row] for row in M] for M in r["matrices"]] for r in t["irreps"]}
    wrong = [dict(c, irrep={"A2": "A1"}.get(c["irrep"], c["irrep"])) for c in t["axial"]["components"]]
    c1 = act_ok(t, wrong, [], rho)
    flip = json.loads(json.dumps(t["tensor2"]))
    flip[1]["T"][0] = [[-x for x in row] for row in flip[1]["T"][0]]
    c2 = act_ok(t, [], flip, rho)
    if not (c1 > 0.5 and c2 > 0.5):
        print("FAIL: a control passed", c1, c2)
        fails += 1
    print("groups with the fields: %d (%s); %d axial copies, %d tensor copies; controls %.1f %.1f"
          % (len(have), " ".join(have), nax, nt2, c1, c2))
    print("all ok" if not fails else "FAILURES", fails)
    return fails


if __name__ == "__main__":
    sys.exit(1 if main() else 0)
