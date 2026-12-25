"""The tables of all operators inside a shell (tables/lf/shellops_*.json, tools/gen_shellops.py; requests R3, R4, R6)
against the older tables, LeanFS `HexprOpsU` and the quasi-spin relations. Standard library only.

 1. a+ against the cfp of shell_*.json:  R_cfp = s(Gamma0, gamma, Gamma) (-1)^(S0 + 1/2 - S) R.
 2. (a+ a~)^(kappa k) against optensor_*.json:  W = s(Gamma', kappa, Gamma) (-1)^(S' + k - S) R.
 3. Dimension-one shells: the values of LeanFS `HexprRed`, `HexprOpsU` (the unitary couplings of one orbital):
    a+: 1, sqrt 2;  a~: sqrt 2, -1;  (a+a~)^0: -sqrt(1/2), -sqrt 2;  (a+a~)^1: sqrt(3/2);  (a+a+)^0: sqrt 2;
    (a~a~)^0: -sqrt 2;  ((a+a+)^0 a~): 2;  (a+ (a~a~)^0): -sqrt 2;  ((a+a+)^0 (a~a~)^0)^0: -2
    (hexpr's xCCS = -(a+a+)^0, xCCA = -1/2 ((a+a+)^0 a~), xCAA = -1/2 (a+ (a~a~)^0), xCCAA = -1/2 (..)^0).
 4. Quasi-spin (Q = (d - v)/2, M_Q = (n - d)/2; LeanFS `QuasiSpinOps`, `create_norm`, `annihilate_norm`), for the
    same labels (v S Gamma tau | v' S' Gamma' tau') and different n:
      R(a+) = <1/2 +1/2 Q' M_Q' | Q M_Q> t,     R(a~) = <1/2 -1/2 Q' M_Q' | Q M_Q> t      (the same t);
      if (a+a+)^(kappa k) is not zero:
        R(CC) = <1 1 Q' M' | Q M> u,  R(AA) = <1 -1 Q' M' | Q M> u,  R(CA') = <1 0 Q' M' | Q M> u / sqrt 2,
        CA' = CA + sqrt(d/2) for (kappa, k) = (A1, 0) (then CA' = -(N - d)/sqrt(2 d)), else CA' = CA;
      otherwise (a+a~)^(kappa k) is a quasi-spin scalar: diagonal in v, the same for every n.
Usage: python checks/check_shellops.py
"""
import glob
import json
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "tools"))
import lftab as L  # noqa: E402
import lfshell as S  # noqa: E402

FAIL = 0
COUNT = {}


def check(tag, ok, msg=""):
    global FAIL
    COUNT[tag] = COUNT.get(tag, 0) + 1
    if not ok:
        FAIL += 1
        print("  FAIL", tag, msg)


def elements(t):
    el = {}
    for e in t["elements"]:
        o = t["ops"][e["o"]]
        key = (o["op"], tuple(map(tuple, o["inner"])), o["kappa"], o["2k"])
        el.setdefault(key, {})[(tuple(e["bra"]), tuple(e["ket"]))] = e["value"]
        if e.get("value_ssq") is not None:
            check("exact string", abs(L.ssq_value(e["value_ssq"]) - e["value"]) < 1e-9)
    return el


def one(path, groups):
    t = json.load(open(path, encoding="utf-8"))
    g, gamma, d = t["shell"]["group"], t["shell"]["orbital"], t["shell"]["dim"]
    if g not in groups:
        groups[g] = S.Grp(S.load_group(g))
    G = groups[g]
    el = elements(t)
    check("Wigner-Eckart at generation", t["checks"]["reconstruction_max_error"] < 1e-9)
    fn = os.path.basename(path)[len("shellops_"):]
    # 1. cfp
    p = os.path.join(ROOT, "tables", "lf", "shell_" + fn)
    if os.path.exists(p):
        old = json.load(open(p, encoding="utf-8"))
        C = el[("C", (), gamma, 1)]
        seen = 0
        for c in old["cfp"]:
            bra, ket = (c["n"],) + tuple(c["child"]), (c["n"] - 1,) + tuple(c["parent"])
            s = S.swap_sign(G, ket[3], gamma, bra[3]) * (-1) ** ((ket[2] + 1 - bra[2]) // 2)
            check("cfp of shell_*.json", abs(c["value"] - s * C.get((bra, ket), 0.0)) < 1e-9, f"{fn} {bra} {ket}")
            seen += 1
        check("cfp: same number of entries", seen == len(C), fn)
    # 2. unit tensors
    p = os.path.join(ROOT, "tables", "lf", "optensor_" + fn)
    if os.path.exists(p):
        old = json.load(open(p, encoding="utf-8"))
        seen = 0
        for o in old["operators"]:
            bra, ket = (o["n"],) + tuple(o["bra"]), (o["n"],) + tuple(o["ket"])
            W = el.get(("CA", (), o["kappa"], 2 * o["k"]), {})
            s = S.swap_sign(G, ket[3], o["kappa"], bra[3]) * (-1) ** ((ket[2] + 2 * o["k"] - bra[2]) // 2)
            check("W of optensor_*.json", abs(o["value"] - s * W.get((bra, ket), 0.0)) < 1e-9, f"{fn} {o}")
            seen += 1
        tot = sum(1 for k, v in el.items() if k[0] == "CA" for b, _ in v if b[0] < 2 * d)   # optensor: n < 2d
        check("W: same number of entries", seen == tot, f"{fn} {seen} {tot}")
    # 3. one orbital
    if d == 1:
        A1 = G.unit
        e0, e1, e2 = (0, 0, 0, A1, 0), (1, 1, 1, gamma, 0), (2, 0, 0, A1, 0)
        r2 = math.sqrt(2)
        want = {("I", (), A1, 0): {(e0, e0): 1, (e1, e1): 1, (e2, e2): 1},
                ("C", (), gamma, 1): {(e1, e0): 1, (e2, e1): r2},
                ("A", (), gamma, 1): {(e0, e1): r2, (e1, e2): -1},
                ("CA", (), A1, 0): {(e1, e1): -r2 / 2, (e2, e2): -r2},
                ("CA", (), A1, 2): {(e1, e1): math.sqrt(1.5)},
                ("CC", (), A1, 0): {(e2, e0): r2},
                ("AA", (), A1, 0): {(e0, e2): -r2},
                ("CCA", ((A1, 0),), gamma, 1): {(e2, e1): 2},
                ("CAA", ((A1, 0),), gamma, 1): {(e1, e2): -r2},
                ("CCAA", ((A1, 0), (A1, 0)), A1, 0): {(e2, e2): -2}}
        check("one orbital: the operators of HexprOpsU", set(el) == set(want), fn)
        for key, w in want.items():
            got = el.get(key, {})
            check("one orbital: the values of HexprOpsU",
                  set(got) == set(w) and all(abs(got[k] - w[k]) < 1e-12 for k in w), f"{fn} {key}")
    # 4. quasi-spin
    def q(lab):
        return d - lab[1], lab[0] - d

    def ratios(tabs):
        """tabs: [(table, rank2, mq2, factor)]; the triple-reduced numbers by labels."""
        red = {}
        for tab, k2, mq, fac in tabs:
            for (b, k), v in tab.items():
                (Q, M), (Qp, Mp) = q(b), q(k)
                c = S.cg(k2, mq, Qp, Mp, Q, M)
                if abs(c) < 1e-12:
                    check("quasi-spin: zero where the coefficient is zero", abs(v) < 1e-9, f"{fn} {b} {k}")
                    continue
                red.setdefault((b[1:], k[1:]), []).append(v * fac / c)
        return red
    red = ratios([(el[("C", (), gamma, 1)], 1, 1, 1.0), (el[("A", (), gamma, 1)], 1, -1, 1.0)])
    for key, lst in red.items():
        check("quasi-spin: a+ and a~", max(lst) - min(lst) < 1e-9, f"{fn} {key} {lst}")
    for (kind, inner, kap, k2), CA in sorted(el.items()):
        if kind != "CA":
            continue
        CC, AA = el.get(("CC", (), kap, k2)), el.get(("AA", (), kap, k2))
        check("quasi-spin: (a+a+) and (a~a~) vanish together", (CC is None) == (AA is None))
        if CC is None:
            grp = {}
            for (b, k), v in CA.items():
                check("quasi-spin: scalar is diagonal in v", b[1] == k[1])
                grp.setdefault((b[1:], k[1:]), []).append(v)
            for key, lst in grp.items():
                n_values = (2 * d - key[0][0]) - key[0][0] + 1         # n = v, v + 2, ..., 2d - v
                check("quasi-spin: scalar is the same for every n",
                      max(lst) - min(lst) < 1e-9 and len(lst) == (n_values + 1) // 2, f"{fn} {key}")
        else:
            CAp = dict(CA)
            if kap == G.unit and k2 == 0:
                for (b, k), v in el[("I", (), G.unit, 0)].items():
                    CAp[(b, k)] = CAp.get((b, k), 0.0) + math.sqrt(d / 2) * v
            red = ratios([(CC, 2, 2, 1.0), (AA, 2, -2, 1.0), (CAp, 2, 0, math.sqrt(2))])
            for key, lst in red.items():
                check("quasi-spin: (a+a+), (a+a~), (a~a~)", max(lst) - min(lst) < 1e-9, f"{fn} {key} {lst}")


def main():
    print("== tables of the operators inside a shell")
    groups = {}
    paths = sorted(p for p in glob.glob(os.path.join(ROOT, "tables", "lf", "shellops_*.json"))
                   if not os.path.basename(p).startswith("shellops_j")  # the j shells: check_shellops_j.py
                   and os.path.basename(p) not in ("shellops_p.json", "shellops_d.json"))  # LS: check_lsp.py, check_lsd.py
    for p in paths:
        one(p, groups)
    print(f"  {len(paths)} tables")
    for tag in sorted(COUNT):
        print(f"  {tag}: {COUNT[tag]}")
    print(f"FAILURES {FAIL}")
    return 1 if FAIL else 0


if __name__ == "__main__":
    sys.exit(main())
