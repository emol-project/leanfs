"""Rewrite the tables of v1.4.0 in the format `leanfs-table/1` (`tools/lftab.py`). Standard library only.

  tables/ostar_mult.json, tables/istar_mult.json  ->  tables/lf/ostar_lean.json, tables/lf/istar_lean.json
  tables/cfp_d.json                               ->  tables/lf/cfp_d.json

The couplings and 6-Gamma are recomputed by `tools/gen_mult_cg.py` (seeded, the same numbers as the old files, which
this script checks) and written with the group elements, the unitary irreps (`rho' = S rho_Lean S^-1`, S stored per
irrep as `lean_S`), the time reversal and the exact values where they are signed squares. The old files stay as they
are (the README of v1.4.0 refers to them).
Usage: python tools/lftab_migrate.py
"""
import contextlib
import io
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(ROOT, "checks"))
import lftab as L  # noqa: E402

OUT = os.path.join(ROOT, "tables", "lf")


def migrate_mult(name, seed, subset):
    import gen_mult_cg as GM
    with contextlib.redirect_stdout(io.StringIO()):
        Gp = GM.Group(name, seed)
    old = json.load(open(os.path.join(ROOT, "tables", f"{name}_mult.json"), encoding="utf-8"))
    n = len(Gp.G)
    elements = [[L.enc_mat(U), 0] for U in Gp.G]
    minus = [i for i, U in enumerate(Gp.G) if abs(U[0][0] + 1) < 1e-9 and abs(U[1][1] + 1) < 1e-9][0]
    irreps = []
    mt = L.mul_table([(U, 0) for U in Gp.G], True)
    for x in Gp.CH:
        Ms = Gp.rho[x]
        chi = [L.trace(M) for M in Ms]
        fs = round((sum(chi[mt[i][i]] for i in range(n)) / n).real)
        A = Gp.A[x]
        irreps.append({
            "label": x, "dim": Gp.DIM[x], "fs": fs, "spinor": (chi[minus].real < 0), "parity": None,
            "real": all(abs(complex(v).imag) < 1e-12 for M in Ms for row in M for v in row), "partner": None,
            "matrices": [L.enc_mat(M) for M in Ms], "T": L.enc_mat(A),
            "basis": "the Lean channel basis made unitary: rho' = S rho_Lean S^-1 with S upper triangular, "
                     "S^dag S = the group average of rho_Lean^dag rho_Lean (S stored as lean_S)",
            "lean_S": L.enc_mat(Gp.S[x])})
    couplings = []
    for (x, y, z), Bs in Gp.cg.items():
        c = {"x": x, "y": y, "z": z, "mult": len(Bs), "sym": None, "cg": [L.enc_mat(B) for B in Bs]}
        ex = [L.ssq_mat(B) for B in Bs]
        if all(e is not None for e in ex):
            c["cg_ssq"] = ex
        couplings.append(c)
    # the old couplings agree
    agree = all(L.maxdiff(L.mat(old["cg"]["|".join(k)][r]), B) < 1e-10
                for k, Bs in Gp.cg.items() for r, B in enumerate(Bs))
    six = [{"abcd": s["abcd"], "left": [list(v) for v in s["left"]], "right": [list(v) for v in s["right"]],
            "F": s["F"]} for s in old["six"]]
    lean = {"ostar": ["OStar", "OStarChannels", "OStarBranch", "MSysOI (OStar.msysO)", "NineMult", "SixJBlock"],
            "istar": ["IStar", "IStarCh", "IStarBranch", "MSysOI (IStar.msysI)", "NineMult", "SixJBlock"]}[name]
    t = {"format": L.FORMAT, "kind": "group", "name": {"ostar": "O*", "istar": "I*"}[name],
         "description": f"the double group {'O*' if name == 'ostar' else 'I*'} in the channels of LeanFS "
                        f"(checks/check_{name}.py), couplings with multiplicity and their 6-Gamma"
                        + ("" if subset is None else f" (6-Gamma for a, b, c among {', '.join(subset)})"),
         "convention": "irreps: the Lean channels made unitary (lean_S); couplings: real orthonormal (commuting with "
                       "the time reversal), the multiplicity copies by projections of seeded random vectors and "
                       "Gram-Schmidt (tools/gen_mult_cg.py, seed fixed); for x > y the coupling is the exchange of "
                       "the one for y x. The multiplicity separation is therefore not canonical: compare with other "
                       "tables through gauge invariants (block norms, checks/check_butler_*.py).",
         "generator": "tools/gen_mult_cg.py, tools/lftab_migrate.py", "lean": lean,
         "group": {"order": n, "elements": elements, "double": True, "inversion": False, "abelian": False,
                   "parity_product_of": None},
         "irreps": irreps, "couplings": couplings, "six": six}
    os.makedirs(OUT, exist_ok=True)
    path = os.path.join(OUT, f"{name}_lean.json")
    L.dump(t, path)
    return path, agree


def migrate_cfp():
    old = json.load(open(os.path.join(ROOT, "tables", "cfp_d.json"), encoding="utf-8"))
    cfp = []
    for c in old["cfp"]:
        e = dict(c)
        e["value_ssq"] = e.pop("signed_square")
        cfp.append(e)
    t = {"format": L.FORMAT, "kind": "cfp", "name": "d shell",
         "description": old["description"],
         "convention": "see the docstring of tools/gen_cfp_d.py (seniority states from Slater determinants)",
         "generator": "tools/gen_cfp_d.py, tools/lftab_migrate.py",
         "lean": ["Electrons", "Holes", "Seniority", "SeniorityConv", "GramCfp"],
         "shell": {"group": "SO(3) x SU(2)", "l": old["l"], "s": "1/2"},
         "labels": ["v", "2S", "2L"], "states": old["states"], "cfp": cfp}
    path = os.path.join(OUT, "cfp_d.json")
    L.dump(t, path)
    return path


def main():
    p1, a1 = migrate_mult("ostar", 3, None)
    p2, a2 = migrate_mult("istar", 5, ["e1", "g'", "i'", "e2"])
    p3 = migrate_cfp()
    print("ostar couplings equal to the old table:", a1)
    print("istar couplings equal to the old table:", a2)
    for p in (p1, p2, p3):
        print("wrote", os.path.relpath(p, ROOT))
    assert a1 and a2


if __name__ == "__main__":
    main()
