"""All operators inside a shell (format `leanfs-table/1`, kind "shellops"): the reduced elements of the coupled
products of zero to four creation and annihilation operators of a shell gamma^n, gamma a real irrep of a point group
times spin 1/2, between the states of tools/gen_shells.py. Standard library only.

Convention L (tools/lfshell.py; the operator on the LEFT, as in LeanFS `TensorOp`, `OrbStep`):
  * a+ : the tensor (gamma, 1/2) with the components a+_(i sigma), sigma = +1/2, -1/2.
  * a~ : the tensor (gamma, 1/2) with a~_(i, +1/2) = a_(i, -1/2), a~_(i, -1/2) = -a_(i, +1/2)
    (a~_(i m) = (-1)^(1/2 - m) a_(i, -m); no factor 2; the orbitals are real, so the component i stays).
  * coupled product, A on the left:
      (A B)^(kappa k)_(q mu) = sum B^(kA kB -> kappa)[(qa, qb), q] <kA muA kB muB | k mu> A_(qa muA) B_(qb muB),
    B^(x y -> z) the coupling of the group table (rows qa * dim kB + qb), <..|..> Condon-Shortley.
  * the operators ("op", "inner"):
      I                          the identity, (A1, 0)
      C     = a+                 (gamma, 1/2)
      A     = a~                 (gamma, 1/2)
      CA    = (a+ a~)^(kappa k)
      CC    = (a+ a+)^(kappa k)
      AA    = (a~ a~)^(kappa k)
      CCA   = ((a+ a+)^(k1 k1) a~)^(kappa k)
      CAA   = (a+ (a~ a~)^(k1 k1))^(kappa k)
      CCAA  = ((a+ a+)^(k1 k1) (a~ a~)^(k2 k2))^(kappa k)
    (operators that vanish identically, such as (a+ a+) of the wrong exchange symmetry, are left out).
  * reduced element R ("value") between the states [n, v, 2S, Gamma, tau] of the shell:
      <Gamma g, S M| T_(q mu) |Gamma' g', S' M'> = B^(kappa Gamma' -> Gamma)[(q, g'), g] <k mu S' M' | S M> R.
    The spins are written doubled ("2k", "2S"). All numbers are real.
  * relation to the older tables: for a+ the cfp of shell_*.json (operator on the right) is
      R_cfp = s(Gamma0, gamma, Gamma) (-1)^(S0 + 1/2 - S) R,   s(x, y, z) the exchange sign of the table,
      B^(y x -> z)[(j, i), k] = s(x, y, z) B^(x y -> z)[(i, j), k];
    for CA the W of optensor_*.json is  W = s(Gamma', kappa, Gamma) (-1)^(S' + k - S) R.
Checked at generation: the Wigner-Eckart form on every component (all M). checks/check_shellops.py compares with
the older tables, with LeanFS `HexprOpsU` (group C1) and with the quasi-spin relations.
Usage: python tools/gen_shellops.py [group:irrep ...]   (writes tables/lf/shellops_<group>_<irrep>.json)
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import lftab as L  # noqa: E402
import lfshell as S  # noqa: E402

GROUPS = ["C1", "Cinfv", "C2v", "D2", "C3v", "C4v", "D2d", "C6v", "D3h", "Td", "O"]
CINFV = ["Sigma+", "Sigma-", "Pi", "Delta", "Phi"]


def fname(x):
    return x.replace("'", "p").replace('"', "pp")


def default_list():
    out = []
    for g in GROUPS:
        t = S.load_group(g)
        for r in t["irreps"]:
            if r["real"] and r["fs"] == 1 and (g != "Cinfv" or r["label"] in CINFV):
                out.append(f"{g}:{r['label']}")
    return out


def operators(sp):
    """[(descriptor, TOp)] of the shell 0 of the one-shell space sp."""
    G = sp.G
    C, A = S.create_op(sp, 0), S.ann_op(sp, 0)
    out = [({"op": "I", "inner": [], "kappa": G.unit, "2k": 0, "dn": 0}, S.unit_op(sp)),
           ({"op": "C", "inner": [], "kappa": C.kap, "2k": 1, "dn": 1}, C),
           ({"op": "A", "inner": [], "kappa": A.kap, "2k": 1, "dn": -1}, A)]
    pairs = {}
    for name, X, Y, dn in (("CA", C, A, 0), ("CC", C, C, 2), ("AA", A, A, -2)):
        pairs[name] = []
        for kap in G.products(X.kap, Y.kap):
            assert len(G.cgs(X.kap, Y.kap, kap)) == 1, "multiplicity: not supported here"
            for k2 in (0, 2):
                T = S.cprod(sp, X, Y, kap, k2)
                if T.is_zero():
                    continue
                pairs[name].append(T)
                out.append(({"op": name, "inner": [], "kappa": kap, "2k": k2, "dn": dn}, T))
    for T1 in pairs["CC"]:
        for kap in G.products(T1.kap, A.kap):
            for k2 in S.SPIN.products(T1.k2, 1):
                T = S.cprod(sp, T1, A, kap, k2)
                if not T.is_zero():
                    out.append(({"op": "CCA", "inner": [[T1.kap, T1.k2]], "kappa": kap, "2k": k2, "dn": 1}, T))
    for T1 in pairs["AA"]:
        for kap in G.products(C.kap, T1.kap):
            for k2 in S.SPIN.products(1, T1.k2):
                T = S.cprod(sp, C, T1, kap, k2)
                if not T.is_zero():
                    out.append(({"op": "CAA", "inner": [[T1.kap, T1.k2]], "kappa": kap, "2k": k2, "dn": -1}, T))
    for T1 in pairs["CC"]:
        for T2 in pairs["AA"]:
            for kap in G.products(T1.kap, T2.kap):
                for k2 in S.SPIN.products(T1.k2, T2.k2):
                    T = S.cprod(sp, T1, T2, kap, k2)
                    if not T.is_zero():
                        out.append(({"op": "CCAA", "inner": [[T1.kap, T1.k2], [T2.kap, T2.k2]], "kappa": kap,
                                     "2k": k2, "dn": 0}, T))
    return out


def build(group, gamma, t=None):
    t = t or S.load_group(group)
    sp = S.Space(t, [gamma])
    d = sp.d[0]
    states = S.shell_states(sp, 0)
    ops = operators(sp)
    elements = []
    worst = 0.0
    for idx, (desc, T) in enumerate(ops):
        for n in sorted(states):
            nb = n + desc["dn"]
            if nb not in states:
                continue
            for ket in states[n]:
                for bra in states[nb]:
                    rs, w = S.reduced(sp, bra, T, ket)
                    worst = max(worst, w)
                    if not rs:
                        assert S.nonzero_outside(sp, bra, T, ket) < 1e-9
                        continue
                    assert len(rs) == 1
                    if abs(rs[0]) > 1e-12:
                        elements.append({"o": idx, "bra": list(bra.label), "ket": list(ket.label),
                                         "value": round(rs[0], 13), "value_ssq": L.ssq(rs[0])})
    assert worst < 1e-9, (group, gamma, worst)
    used = sorted({e["o"] for e in elements})          # drop the operators without a nonzero element
    renum = {o: i for i, o in enumerate(used)}
    ops = [ops[o] for o in used]
    for e in elements:
        e["o"] = renum[e["o"]]
    st = {str(n): [list(m.label[1:]) for m in states[n]] for n in sorted(states)}
    return {"format": L.FORMAT, "kind": "shellops", "name": f"{group} {gamma} shell operators",
            "description": f"reduced elements of the coupled products of up to four creation and annihilation "
                           f"operators inside the shell {gamma}^n (n = 0..{2 * d}) of {group}; operator on the left",
            "convention": __doc__.split("Checked at generation:")[0].strip(),
            "generator": "tools/gen_shellops.py", "contract": L.CONTRACT,
            "lean": ["TensorOp (cprod)", "OrbStep (orb_step: r_A)", "HexprOps16", "HexprRed", "HexprOpsU",
                     "QuasiSpinOps", "CfpCar"],
            "shell": {"group": group, "table": f"{group}.json", "orbital": gamma, "dim": d, "spin": "1/2"},
            "labels": ["v", "2S", "Gamma", "tau"], "states": st,
            "ops": [desc for desc, _ in ops], "elements": elements,
            "checks": {"reconstruction_max_error": worst}}


def main(args):
    for s in args or default_list():
        g, x = s.split(":", 1)
        t = build(g, x)
        path = os.path.join(ROOT, "tables", "lf", f"shellops_{g}_{fname(x)}.json")
        L.dump(t, path)
        print(f"{g} {x}: d = {t['shell']['dim']}, {len(t['ops'])} operators, {len(t['elements'])} reduced elements, "
              f"error {t['checks']['reconstruction_max_error']:.1e} -> {os.path.relpath(path, ROOT)}", flush=True)


if __name__ == "__main__":
    main(sys.argv[1:])
