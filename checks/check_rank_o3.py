#!/usr/bin/env python3
"""Check tables/lf/rank_O3.json, the fields "axial" and "tensor2" of O(3) (hexpr R41; docs/SHELL_ENGINE.md section 26,
item 1). Checked, not proved. numpy.

  1. the table is what tools/gen_rank_o3.py writes, its tensors are lfrank.CART2 bit for bit, and "T_ssq" are their
     exact values (1e-15);
  2. the labels: the names are the letter of L and "o" for odd parity; the pseudoscalar has L = 0 and odd parity, the
     polar vector L = 1 odd, the axial vector L = 1 even, the tensor L = 2 even;
  3. they are the basis of the representation, as check_rank_fields.py states it for the point groups: for 200 random
     elements R of O(3) (half of them improper), with rho_(L, p)(R) = det(R)^(L + p) rho_L(R) and rho_L the matrices of
     the real harmonics r of l = L (tables/lf/real_harmonics.json, (R f)(n) = f(R^-1 n) = sum_p f_p(n) rho_pq),
        the pseudoscalar     rho_So(R) = det R,
        the polar vector     R u_q = sum_p u_p rho_Po(R)_(p q)    (u_q the unit vectors of "polar"),
        axial                det(R) R e_q = sum_p e_p rho_P(R)_(p q),
        tensor2              R T_q R^T = sum_p T_p rho_D(R)_(p q);
  4. the three axial components and the five tensors are orthonormal, the tensors symmetric and traceless, and
     sum_ab T_(q, ab) n_a n_b = sqrt(2/3) C^2_q(n), C^2_q = sqrt(4 pi/5) r_(2, q), at 50 random points.
Controls: the axial components in the order (x, y, z) (3 fails); the pseudoscalar S, so det R left out (3 fails for
the improper elements); one tensor with its sign flipped (3 fails).
Usage: python3 checks/check_rank_o3.py   (about 1 second)
"""
import json
import math
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "tools"))
import gen_rank_o3 as G  # noqa: E402
import gen_realharm as RH  # noqa: E402
import lfrank  # noqa: E402
import lftab  # noqa: E402

TOL = 1e-12
rng = np.random.default_rng(41)
FAILS = []


def check(name, ok, info=""):
    print(f"  {'ok  ' if ok else 'FAIL'} {name} {info}")
    if not ok:
        FAILS.append(name)


def harm_fns():
    H = json.load(open(os.path.join(ROOT, "tables", "lf", "real_harmonics.json"), encoding="utf-8"))
    return {l: [f for f in H["functions"] if f["l"] == l] for l in (1, 2)}


def harm_val(fs, n):
    return np.array([RH.value(f, *n) for f in fs])


def unit(v):
    return v / np.linalg.norm(v)


def rho_harm(fs, R, pts):
    """rho_L(R): (R f)(n) = f(R^-1 n) = sum_p f_p(n) rho_pq, least squares on the points"""
    A = np.array([harm_val(fs, n) for n in pts])
    B = np.array([harm_val(fs, R.T @ n) for n in pts])
    rho, *_ = np.linalg.lstsq(A, B, rcond=None)
    assert np.abs(A @ rho - B).max() < 1e-12
    return rho


def rand_rot():
    Q, Rr = np.linalg.qr(rng.normal(size=(3, 3)))
    Q = Q @ np.diag(np.sign(np.diag(Rr)))
    return Q if np.linalg.det(Q) > 0 else -Q


def law(t, rots, H, pts):
    """the largest error of the laws of item 3 over the elements rots"""
    lab = {r["label"]: (r["L"], r["parity"]) for r in t["irreps"]}
    P = t["axial"]["pseudoscalar"]
    err = 0.0
    for R in rots:
        d = np.linalg.det(R)
        rh = {L: rho_harm(H[L], R, pts) for L in (1, 2)}

        def rho(x):
            L, p = lab[x]
            return d ** (L + p) * (rh[L] if L else np.ones((1, 1)))
        err = max(err, abs(rho(P)[0, 0] - d))
        for c in t["axial"]["components"]:
            e, M = np.array(c["e"]), rho(c["irrep"])
            u, Mp = np.array(G.ZXY), rho(c["polar"])
            for q in range(len(e)):
                err = max(err, np.abs(d * R @ e[q] - sum(e[p] * M[p, q] for p in range(len(e)))).max())
                err = max(err, np.abs(R @ u[q] - sum(u[p] * Mp[p, q] for p in range(len(u)))).max())
        for c in t["tensor2"]:
            T, M = np.array(c["T"]), rho(c["irrep"])
            for q in range(len(T)):
                err = max(err, np.abs(R @ T[q] @ R.T - sum(T[p] * M[p, q] for p in range(len(T)))).max())
    return err


def main():
    path = os.path.join(ROOT, "tables", "lf", "rank_O3.json")
    t = json.load(open(path, encoding="utf-8"))
    H = harm_fns()
    pts = [unit(rng.normal(size=3)) for _ in range(12)]

    print("1. the table")
    check("as generated", t == json.loads(json.dumps(G.build())))
    T = t["tensor2"][0]["T"]
    check("tensors = lfrank.CART2", T == [[[float(x) for x in row] for row in M] for M in lfrank.CART2])
    e1 = max(abs(lftab.ssq_value(s) - x) for M, S in zip(T, t["tensor2"][0]["T_ssq"]) for r, rs in zip(M, S)
             for x, s in zip(r, rs))
    check("T_ssq exact", e1 < 1e-15, f"({e1:.1e})")

    print("2. the labels")
    lab = {r["label"]: (r["L"], r["parity"]) for r in t["irreps"]}
    check("names = letter of L + o for odd", all(k == G.NAMES[L] + ("o" if p else "") for k, (L, p) in lab.items()))
    c = t["axial"]["components"][0]
    check("So (0, odd), Po (1, odd), P (1, even), D (2, even)",
          [lab[t["axial"]["pseudoscalar"]], lab[c["polar"]], lab[c["irrep"]], lab[t["tensor2"][0]["irrep"]]]
          == [(0, 1), (1, 1), (1, 0), (2, 0)])

    print("3. the representation")
    rots = [rand_rot() for _ in range(100)]
    rots += [-R for R in [rand_rot() for _ in range(100)]]
    err = law(t, rots, H, pts)
    check("200 elements, 100 improper", err < TOL, f"(max {err:.1e})")

    print("4. orthonormal, symmetric, traceless, C^2")
    e = np.array(c["e"])
    Ta = np.array(T)
    g1 = np.abs(e @ e.T - np.eye(3)).max()
    g2 = np.abs(np.einsum("pab,qab->pq", Ta, Ta) - np.eye(5)).max()
    g3 = max(np.abs(Ta - Ta.transpose(0, 2, 1)).max(), np.abs(np.trace(Ta, axis1=1, axis2=2)).max())
    g4 = 0.0
    for _ in range(50):
        n = unit(rng.normal(size=3))
        g4 = max(g4, np.abs(np.einsum("qab,a,b->q", Ta, n, n)
                            - math.sqrt(2 / 3) * math.sqrt(4 * math.pi / 5) * harm_val(H[2], n)).max())
    check("axial orthonormal", g1 < TOL, f"({g1:.1e})")
    check("tensors orthonormal", g2 < TOL, f"({g2:.1e})")
    check("symmetric, traceless", g3 < TOL, f"({g3:.1e})")
    check("sum T_q n n = sqrt(2/3) C^2_q(n)", g4 < TOL, f"({g4:.1e})")

    print("controls (must fail item 3)")
    few = rots[:5] + rots[100:105]
    bad = json.loads(json.dumps(t))
    bad["axial"]["components"][0]["e"] = [[1.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 1.0]]
    x1 = law(bad, few, H, pts)
    bad = json.loads(json.dumps(t))
    bad["axial"]["pseudoscalar"] = "S"
    bad["irreps"].append({"label": "S", "L": 0, "parity": 0})
    bad["axial"]["components"][0]["irrep"] = "Po"
    x2 = law(bad, few, H, pts)
    bad = json.loads(json.dumps(t))
    bad["tensor2"][0]["T"][3] = [[-x for x in row] for row in bad["tensor2"][0]["T"][3]]
    x3 = law(bad, few, H, pts)
    check("axial in the order (x, y, z)", x1 > 0.1, f"({x1:.2f})")
    check("pseudoscalar S (no det)", x2 > 0.1, f"({x2:.2f})")
    check("one tensor with its sign flipped", x3 > 0.1, f"({x3:.2f})")

    print("FAILURES", len(FAILS), FAILS if FAILS else "")
    return 1 if FAILS else 0


if __name__ == "__main__":
    sys.exit(main())
