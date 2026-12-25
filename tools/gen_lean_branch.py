#!/usr/bin/env python3
"""Lean kernel certificates of the branching tables tables/lf/branch_<G>_<H>.json (tools/gen_branch.py).

    python tools/gen_lean_branch.py [--out=DIR]      all pairs of PAIRS below, chained one after another

Standard library only, deterministic. For a pair whose two group tables are certified over Zq = Z[sqrt2, sqrt3, sqrt5, i]
(TabCertQ) and whose C are in that field, the module LeanFS/TabBr<G>_<H>.lean states about the data of the two tables
(`TabCertQ.<G>.r<x>`, `c<x>_<y>_<z>`, the same for H), each fact a Bool check evaluated by `decide +kernel`
(LeanFS/TabBranch.lean):
  emb_ok   the embedding is an injective homomorphism of the multiplication tables;
  br_<x>   the C of irrep x intertwine, are isometries orthogonal to each other, and complete;
  fac_<x>_<y>_<z>  every coupling of G between the adapted bases is the stated combination of the couplings of H.
Not covered: the double groups with turned axes (D3* in O*, C3v* in Td*, C2v* in D2d*, ...): the spinor C are the spin 1/2
along another axis, with numbers such as sqrt((3 + sqrt3)/6) outside the field; the icosahedral and the linear groups.
These are checked in Python (checks/check_branch.py). A product G x C_i over H x C_i has the branches and factors of the
cores, so it needs no module.
"""
import math
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import lftab as L  # noqa: E402
import gen_lean_tabq as G  # noqa: E402

TAB = os.path.join(ROOT, "tables", "lf")
LEAN = os.path.join(ROOT, "LeanFS")
AFTER = "TabD6dStarPent"
PAIRS = ["O_D4", "O_T", "O_D3", "D4_D2", "T_D2", "D6_D3", "D6_D2", "D4_C4", "D2_C2", "D3_C3", "Oh_Td", "Oh_O", "Td_D2d",
         "Td_C3v", "Td_T", "D2d_C2v", "D2d_D2", "D4h_C4v", "D4h_D2d", "D2h_C2v", "D6h_C6v", "D6h_D3h", "D3h_C3v",
         "D3h_C2v", "C4v_C2v", "C6v_C3v", "C6v_C2v", "C3v_Cs", "C2v_Cs",
         "O_D4_double", "O_T_double", "D4_D2_double", "T_D2_double", "D6_D3_double", "D6_D2_double", "D4_C4_double",
         "D2_C2_double", "D3_C3_double", "Oh_Td_double", "Oh_O_double", "Td_D2d_double", "Td_T_double", "D2d_D2_double",
         "D4h_C4v_double", "D4h_D2d_double", "D2h_C2v_double", "D6h_C6v_double", "D6h_D3h_double", "C4v_C2v_double",
         "C6v_C3v_double", "C6v_C2v_double", "D3h_C3v_double"]


def lean_name(g, dbl):
    return (g + "Star" if g != "D4" else "D4StarQ") if dbl else g


def scale(name):
    with open(os.path.join(LEAN, f"Tab{name}Data.lean"), encoding="utf-8") as fh:
        return int(re.search(r"times the scale `(\d+)`", fh.read()).group(1))


class Side:
    def __init__(self, g, dbl):
        self.t = t = L.load(os.path.join(TAB, g + ("_double" if dbl else "") + ".json"))
        self.name = lean_name(g, dbl)
        self.S = scale(self.name)
        self.labels = [r["label"] for r in t["irreps"]]
        self.ix = {a: i for i, a in enumerate(self.labels)}
        self.dim = [r["dim"] for r in t["irreps"]]
        par = t["group"].get("parity_product_of")
        cg = t["_cg"]
        if par:
            cg = {k: v for k, v in L.expand_parity(t, L.load(os.path.join(TAB, par + ".json")))[0].items()
                  if all(x in self.ix for x in k)}
        self.cg = {tuple(self.ix[v] for v in k): [G.rmat(B) for B in Bs] for k, Bs in cg.items()}
        self.n = t["group"]["order"]
        self.ns = "TabCertQ." + self.name

    def c(self, x, y, z, r):
        return f"{self.name}." + G.cname(x, y, z, r, len(self.cg[(x, y, z)]))


def lcm_den(vals):
    s = 1
    for v in vals:
        for c in v.v.values():
            s = s * c.denominator // math.gcd(s, c.denominator)
    return s


def emit(key, after):
    dbl = key.endswith("_double")
    g, h = key.replace("_double", "").split("_")
    t = L.load(os.path.join(TAB, f"branch_{key}.json"))
    A, B = Side(g, dbl), Side(h, dbl)
    br = {x: [] for x in range(len(A.labels))}
    for e in t["branches"]:
        br[A.ix[e["from"]]].append((B.ix[e["to"]], G.rmat(L.mat(e["C"]))))
    SC = lcm_den(v for lst in br.values() for _, C in lst for row in C for v in row)
    fac = {}
    for f in t["factors"]:
        x, y, z, r = A.ix[f["x"]], A.ix[f["y"]], A.ix[f["z"]], f["r"]
        tab = {tuple(q[:4]): G.L.num(q[4]) for q in f["f"]}
        Bg = A.cg[(x, y, z)][r]
        for c, (zc, Cc) in enumerate(br[z]):
            BC = G.mm(Bg, Cc)
            for a, (xa, Ca) in enumerate(br[x]):
                for b, (yb, Cb) in enumerate(br[y]):
                    K = G.mm(G.kr(G.adj(Ca), G.adj(Cb)), BC)
                    for s, Bh in enumerate(B.cg.get((xa, yb, zc), [])):
                        v = G.ip(Bh, K).scale(G.Fr(1, B.dim[zc]))
                        G.need(abs(v.cplx() - tab.get((a, b, c, s), 0)) < 1e-9, f"{key}: factor")
                        fac[(x, y, z, r, a, b, c, s)] = v
    SF = lcm_den(fac.values())
    nm = key.replace("_double", "")
    mod = f"TabBr{g}_{h}" + ("Star" if dbl else "")
    star = "*" if dbl else ""
    o = ["import LeanFS.TabBranch", f"import LeanFS.Tab{A.name}Data", f"import LeanFS.Tab{B.name}Data",
         f"import LeanFS.{after}", "", "/-!",
         f"# The branching `{g}{star} ⊃ {h}{star}` (table `branch_{key}.json`, generated)", "",
         "Written by `tools/gen_lean_branch.py`; do not edit. The numbers are those of the table: `emb h` the element of",
         f"`{g}{star}` that is the element `h` of `{h}{star}`, `b<x>_<a>` the matrix of the branch `a` of irrep `x` times the",
         f"scale `{SC}`. Irreps of `{g}{star}`: " + ", ".join(f"`{i}` = {a}" for i, a in enumerate(A.labels)) + f"; of `{h}{star}`: "
         + ", ".join(f"`{i}` = {a}" for i, a in enumerate(B.labels)) + ".",
         "* `emb_mul`, `emb_inj` : `emb` is an injective homomorphism;",
         "* `br_<x>` : the branches of irrep `x` intertwine, are isometries, orthogonal to each other, and complete;",
         "* `fac_<x>_<y>_<z>` : each coupling of the group, between the adapted bases, as a combination of the couplings of",
         f"  the subgroup; the numbers are the factors of the table times `{SF}`.",
         f"(It imports `{after}` only so that the tables are built one after another.)", "-/", "",
         f"namespace TabCertQ.Br{g}_{h}" + ("Star" if dbl else ""), "", "open TabCertQ", "",
         "set_option maxRecDepth 100000", ""]
    o.append(f"def embT : BT ℕ := {G.bt(t['embedding'], str, 0)}")
    o.append("")
    o.append(f"def emb (h : Fin {B.n}) : Fin {A.n} := ⟨embT.get h % {A.n}, Nat.mod_lt _ (by decide)⟩")
    o.append("")
    o.append(f"theorem emb_ok : embCheck {A.name}.mul {B.name}.mul emb = true := by decide +kernel")
    o.append(f"theorem emb_mul : ∀ g h, emb ({B.name}.mul g h) = {A.name}.mul (emb g) (emb h) := emb_mul_of_check emb_ok")
    o.append("theorem emb_inj : Function.Injective emb := emb_inj_of_check emb_ok")
    o.append("")
    for x, lst in br.items():
        for a, (y, C) in enumerate(lst):
            o.append(f"/-- {A.labels[x]} ⊃ {B.labels[y]}. -/")
            o.append(f"def b{x}_{a} : MV {A.dim[x]} {B.dim[y]} := {G.wmat(C, SC)}")
    o.append("")
    for x, lst in br.items():
        conds, pr = [], []
        for a, (y, _) in enumerate(lst):
            conds.append(f"(∀ h, ({B.S} : ℤ) • (Mof ({A.name}.r{x} (emb h)) * Mof b{x}_{a}) = ({A.S} : ℤ) • "
                         f"(Mof b{x}_{a} * Mof ({B.name}.r{y} h)))")
            pr.append("br_of_check (by decide +kernel)")
        for a in range(len(lst)):
            for b in range(a, len(lst)):
                if a == b:
                    conds.append(f"adj (Mof b{x}_{a}) * Mof b{x}_{b} = ({SC ** 2} : ℤ) • 1")
                    pr.append("adj_mul_of_check (by decide +kernel)")
                else:
                    conds.append(f"adj (Mof b{x}_{a}) * Mof b{x}_{b} = 0")
                    pr.append("adj_mul_zero_of_check (by decide +kernel)")
        conds.append(" + ".join(f"Mof b{x}_{a} * adj (Mof b{x}_{a})" for a in range(len(lst))) + f" = ({SC ** 2} : ℤ) • 1")
        w = f"mmW b{x}_0 (adjW b{x}_0)"
        for a in range(1, len(lst)):
            w = f"addW ({w}) (mmW b{x}_{a} (adjW b{x}_{a}))"
        pr.append("by\n      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using\n"
                  f"        eqW_sound (A := {w}) (B := scW {SC ** 2} oneW) (by decide +kernel)")
        o.append(f"theorem br_{x} :")
        o.append("    " + " ∧\n    ".join(conds) + " :=")
        o.append("  ⟨" + ",\n    ".join(pr) + "⟩")
    o.append("")
    t1, t2 = SF * B.S, SC ** 3 * A.S
    for (x, y, z), Bs in sorted(A.cg.items()):
        conds, pr = [], []
        for r in range(len(Bs)):
            for c, (zc, _) in enumerate(br[z]):
                for a, (xa, _) in enumerate(br[x]):
                    for b, (yb, _) in enumerate(br[y]):
                        l = [(s, fac[(x, y, z, r, a, b, c, s)]) for s in range(len(B.cg.get((xa, yb, zc), [])))]
                        l = [(s, v) for s, v in l if v.v]
                        lhs = (f"({t1} : ℤ) • (kr (adj (Mof b{x}_{a})) (adj (Mof b{y}_{b})) * (Mof {A.c(x, y, z, r)} * "
                               f"Mof b{z}_{c}))")
                        items = ", ".join(f"({G.wlit(v, SF)}, {B.c(xa, yb, zc, s)})" for s, v in l)
                        conds.append(f"{lhs} = ({t2} : ℤ) • (([{items}] :\n      List (V × MV ({B.dim[xa]} * {B.dim[yb]}) "
                                     f"{B.dim[zc]})).map fun x => dq x.1 • Mof x.2).sum")
                        pr.append("fac_of_check (by decide +kernel)")
        o.append(f"/-- {A.labels[x]} ⊗ {A.labels[y]} → {A.labels[z]}. -/")
        o.append(f"theorem fac_{x}_{y}_{z} :")
        o.append("    " + " ∧\n    ".join(conds) + " :=")
        o.append(("  ⟨" + ", ".join(pr) + "⟩") if len(pr) > 1 else "  " + pr[0])
    o.append("")
    o.append(f"end TabCertQ.Br{g}_{h}" + ("Star" if dbl else ""))
    return mod, "\n".join(o) + "\n", len(fac)


def all_modules():
    """[(module, text)] for all pairs, chained."""
    out, after = [], AFTER
    for key in PAIRS:
        mod, text, n = emit(key, after)
        out.append((mod, text))
        after = mod
    return out


if __name__ == "__main__":
    outdir = next((a[6:] for a in sys.argv[1:] if a.startswith("--out=")), LEAN)
    for mod, text in all_modules():
        with open(os.path.join(outdir, mod + ".lean"), "w", encoding="utf-8", newline="\n") as fh:
            fh.write(text)
        print(mod, text.count("\n"), "lines")
