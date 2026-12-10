#!/usr/bin/env python3
"""Lean kernel certificates of the tables of the linear groups, tables/lf/Cinfv.json and Cinfv_double.json.

    python tools/gen_lean_lin.py tables/lf/Cinfv.json Cinfv [outdir] [--after=<module>]
    python tools/gen_lean_lin.py tables/lf/Cinfv_double.json CinfvStar [outdir] [--after=<module>]

Standard library only, deterministic. The tables list matrices for C_25v (C_25v*), a finite group that stands for the
linear group; the certificates (LeanFS/TabLin.lean) are about the linear group itself, LinMol.axial: all diag(a, a^-1)
and (0, -b^-1; b, 0), |a| = |b| = 1. For every irrep of the table the channel of LinMol.Ch (0+, 0-, E_m, m = 2 Lambda
or 2 Omega) and the weight basis T are found here, such that the matrix of g is T std(g) T^H, std(g) the entries of g to
the power m; this is compared with the table for all its elements (1e-9). The rest is exact arithmetic in
Q(sqrt2, i): T is unitary; in the weight bases the entries of a coupling vanish unless the weights add up (as integers,
not modulo 25), and it commutes with (0, -1; 1, 0); the couplings are isometries, complete for the products x (x) y all
of whose channels are in the table; the 6-Gamma blocks of the table recouple the trees.

Written: Tab<Name>Rep.lean (data, irreps, couplings), Tab<Name>Six<k>.lean (the 6-Gamma blocks, SIXFILE each), and for
the pentagon Tab<Name>PentData.lean (the table as a TabPent.Tab), Tab<Name>PentOrth.lean, Tab<Name>Pent<k>.lean (the blocks recouple, RECFILE
triples each) and Tab<Name>Pent.lean: the pentagon equation for all labels and trees whose blocks are in the table
(TabPent.Tab.pentagonIn; the 6-Gamma stop at Lambda = 4, Omega = 7/2).
"""
import json
import os
import sys
from fractions import Fraction as Fr

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen_lean_tabq as G  # noqa: E402

SIXFILE = 300
RECFILE = 250
S = 2
H2 = G.Q({1: Fr(1, 2)})           # 1/sqrt 2
IH2 = G.Q({1 | G.IB: Fr(1, 2)})   # i/sqrt 2
LAMBDA = ["Pi", "Delta", "Phi", "Gamma", "H", "I", "K", "L"]


def channel(label):
    """('p',), ('m',) or ('e', m)."""
    if label == "Sigma+":
        return ("p",)
    if label == "Sigma-":
        return ("m",)
    if label in LAMBDA:
        return ("e", 2 * (LAMBDA.index(label) + 1))
    G.need(label.startswith("E") and label.endswith("/2"), f"label {label}")
    return ("e", int(label[1:-2]))


def lean_ch(c):
    return {"p": ".zp", "m": ".zm"}.get(c[0]) or f".e {c[1] - 1}"


def weights(c):
    return [0] if c[0] != "e" else [c[1], -c[1]]


def flip(c):
    """std(0, -1; 1, 0)."""
    if c[0] != "e":
        return [[G.ONE if c[0] == "p" else -G.ONE]]
    return [[G.ZERO, G.Q.of((-1) ** c[1])], [G.ONE, G.ZERO]]


def basis(c):
    """The columns are the weight basis in the basis of the table."""
    if c[0] != "e":
        return [[G.ONE]]
    if c[1] % 2:
        return G.eye(2)
    return [[H2, H2], [IH2, -IH2]]


def std(c, U):
    if c[0] == "p":
        return [[1]]
    if c[0] == "m":
        return [[U[0][0] * U[1][1] + U[0][1] * U[1][0]]]
    return [[U[i][j] ** c[1] for j in range(2)] for i in range(2)]


def num(v):
    return complex(*v) if isinstance(v, list) else complex(v)


def fmat(A):
    return [[v.cplx() for v in r] for r in A]


def fmm(A, B):
    return [[sum(x * y for x, y in zip(r, c)) for c in zip(*B)] for r in A]


def table_error(D, t=None):
    """The largest distance between the matrices of the table and T std(g) T^H (the irreps of the table t)."""
    t = t or D["t"]
    err = 0.0
    ch, T = D["ch"], D["T"]
    for x, r in enumerate(t["irreps"]):
        Tf, Ta = fmat(T[x]), fmat(G.adj(T[x]))
        for (U, _), M in zip(t["group"]["elements"], r["matrices"]):
            R = fmm(fmm(Tf, std(ch[x], [[num(v) for v in row] for row in U])), Ta)
            err = max(err, max(abs(a - num(b)) for p, q in zip(R, M) for a, b in zip(p, q)))
    return err


def build(path):
    with open(path, encoding="utf-8") as fh:
        t = json.load(fh)
    irr = t["irreps"]
    labels = [r["label"] for r in irr]
    ix = {s: i for i, s in enumerate(labels)}
    dim = [r["dim"] for r in irr]
    ch = [channel(s) for s in labels]
    G.need(len(set(ch)) == len(ch), "channels not distinct")
    T = [basis(c) for c in ch]
    D = dict(t=t, src=os.path.basename(path), labels=labels, dim=dim, ch=ch, T=T)
    for x in range(len(irr)):
        G.need(dim[x] == len(T[x]), f"dimension {labels[x]}")
        G.need(G.mm(G.adj(T[x]), T[x]) == G.eye(dim[x]), f"basis {labels[x]}")
    err = table_error(D)
    G.need(err < 1e-9, f"the matrices of the table: {err}")
    cg = {}
    for c in t["couplings"]:
        x, y, z = ix[c["x"]], ix[c["y"]], ix[c["z"]]
        G.need(c["mult"] == 1 and len(c["cg"]) == 1, "multiplicity")
        B = G.rmat([[num(v) for v in r] for r in c["cg"][0]])
        G.need(G.close(B, [[num(v) for v in r] for r in c["cg"][0]]), "coupling: recognition")
        W = G.mm(G.adj(G.kr(T[x], T[y])), G.mm(B, T[z]))
        wx, wy, wz = weights(ch[x]), weights(ch[y]), weights(ch[z])
        for p in range(dim[x] * dim[y]):
            for r in range(dim[z]):
                G.need(W[p][r].iszero() or wx[p // dim[y]] + wy[p % dim[y]] == wz[r], f"weights {x} {y} {z}")
        G.need(G.mm(G.kr(flip(ch[x]), flip(ch[y])), W) == G.mm(W, flip(ch[z])), f"flip {x} {y} {z}")
        G.need(G.mm(G.adj(B), B) == G.eye(dim[z]), f"isometry {x} {y} {z}")
        cg[(x, y, z)] = B
    n = len(irr)
    complete = []
    for x in range(n):
        for y in range(n):
            zs = [z for z in range(n) if (x, y, z) in cg]
            if sum(dim[z] for z in zs) < dim[x] * dim[y]:
                continue
            P = G.zeros(dim[x] * dim[y], dim[x] * dim[y])
            for z in zs:
                P = G.madd(P, G.mm(cg[(x, y, z)], G.adj(cg[(x, y, z)])))
            G.need(P == G.eye(dim[x] * dim[y]), f"completeness {x} {y}")
            complete.append((x, y, zs))
    six = []
    for s in t["six"]:
        a, b, c, d = (ix[v] for v in s["abcd"])
        left, right = [ix[e[0]] for e in s["left"]], [ix[f[0]] for f in s["right"]]
        Ls = [G.lt(cg[(a, b, e)], dim[c], cg[(e, c, d)]) for e in left]
        Rs = [G.rt(dim[a], cg[(b, c, f)], cg[(a, f, d)]) for f in right]
        F = [[G.ip(Li, Rj).scale(Fr(1, dim[d])) for Rj in Rs] for Li in Ls]
        G.need(G.close(F, [[num(v) for v in r] for r in s["F"]]), f"six {s['abcd']}: table value")
        for j, Rj in enumerate(Rs):
            acc = G.zeros(len(Rj), dim[d])
            for i, Li in enumerate(Ls):
                acc = G.madd(acc, [[F[i][j] * v for v in row] for row in Li])
            G.need(acc == Rj, f"six {s['abcd']}: not a recoupling")
        G.need(G.mm(F, G.adj(F)) == G.eye(len(Ls)), f"six {s['abcd']}: not unitary")
        six.append(((a, b, c, d), left, right, F))
    D.update(cg=cg, complete=complete, six=six)
    for M in [m for m in T] + list(cg.values()) + [s[3] for s in six]:
        for row in M:
            for v in row:
                G.need(all((c * S).denominator == 1 for c in v.v.values()), "scale")
    return D


def emit(D, name, outdir, after=None):
    labels, dim, ch, cg = D["labels"], D["dim"], D["ch"], D["cg"]
    n, ns, files = len(labels), f"TabCertQ.{name}", {}
    out = ["import LeanFS.TabLin", "import LeanFS.TabSixRow"] + ([f"import LeanFS.{after}"] if after else []) + [
        "", "/-!",
        f"# Kernel certificates for the table `{D['src']}`: irreps and couplings (generated)", "",
        f"Generated by `tools/gen_lean_lin.py` from `tables/lf/{D['src']}`; do not edit. Irreps "
        + ", ".join(f"`{i}` = {s}" for i, s in enumerate(labels)) + ".",
        "The group is the linear group `LinMol.axial` itself (all rotations about the axis), not the finite group that",
        f"stands for it in the table. Every matrix is stored times `{S}`; `t m c` as in `TabCertQ`.", "",
        "* `i<x>` : the irrep `x`, its channel and weight basis; `unit_<x>` : the basis is unitary, so the matrices",
        "  `i<x>.rep` are a unitary homomorphism (`TabLin.rep_mul`, `TabLin.rep_unitary`), irreducible",
        "  (`TabLin.rep_schur_eq`); **`inequiv`** : no two of them are equivalent.",
        "* `cg_<x>_<y>_<z>` : the coupling `c<x>_<y>_<z>` commutes with every element of the group and is an isometry",
        "  (`TabLin.Cpl`); `Cpl.par` carries it to the product with the inversion.",
        "* `complete_<x>_<y>` : the couplings of `x ⊗ y` add up to the identity (for all products whose channels are",
        "  in the table).",
    ] + ([f"(It imports `{after}` only so that the tables are built one after another.)"] if after else []) + [
        "-/", "", f"namespace {ns}", "", "open TabCertQ TabLin LinMol", ""]
    for x in range(n):
        out += [f"/-- {labels[x]}: the weight basis, times {S}. -/",
                f"def T{x} : MV {dim[x]} {dim[x]} := {G.wmat(D['T'][x], S)}",
                f"/-- {labels[x]}. -/", f"def i{x} : Irr := ⟨{lean_ch(ch[x])}, T{x}⟩",
                f"theorem unit_{x} : unitOK {S} i{x}.T = true := by decide +kernel"]
    out += ["", "/-- The irreps of the table. -/",
            f"def irr : Fin {n} → Irr := ![{', '.join(f'i{x}' for x in range(n))}]", "",
            f"theorem unit : ∀ x, unitOK {S} (irr x).T = true := by decide +kernel", "",
            "/-- **The irreps are pairwise inequivalent**: an intertwiner between two of them vanishes. -/",
            "theorem inequiv {x y : Fin " + str(n) + "} (h : x ≠ y)",
            "    {M : Matrix (Fin (dim (irr y).ch)) (Fin (dim (irr x).ch)) ℂ}",
            f"    (hM : ∀ g, (irr y).rep {S} g * M = M * (irr x).rep {S} g) : M = 0 :=",
            "  rep_schur_ne (by decide) ((by decide : ∀ x y, x ≠ y → (irr x).ch ≠ (irr y).ch) x y h) (unit x) (unit y) hM",
            ""]
    for (x, y, z), B in sorted(cg.items()):
        c = f"{x}_{y}_{z}"
        out += [f"/-- {labels[x]} ⊗ {labels[y]} → {labels[z]}, times {S}. -/",
                f"def c{c} : MV ({dim[x]} * {dim[y]}) {dim[z]} := {G.wmat(B, S)}",
                f"theorem cg_{c} : Cpl {S} i{x} i{y} i{z} c{c} :=",
                f"  cpl_of (by decide) unit_{x} unit_{y} unit_{z} (by decide +kernel)"]
    out.append("")
    for x, y, zs in D["complete"]:
        ts = [f"mmW c{x}_{y}_{z} (adjW c{x}_{y}_{z})" for z in zs]
        acc = ts[0]
        for u in ts[1:]:
            acc = f"addW ({acc}) ({u})"
        lhs = " + ".join(f"Mof c{x}_{y}_{z} * adj (Mof c{x}_{y}_{z})" for z in zs)
        out += [f"theorem complete_{x}_{y} : {lhs} = ({S * S} : ℤ) • 1 := by",
                "  simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using",
                f"    eqW_sound (A := {acc}) (B := scW {S * S} oneW) (by decide +kernel)"]
    out += ["", f"end {ns}"]
    files[f"Tab{name}Rep.lean"] = out
    prev = f"Tab{name}Rep"
    for k in range(0, len(D["six"]), SIXFILE):
        mod = f"Tab{name}Six{k // SIXFILE}"
        out = [f"import LeanFS.{prev}", "", "/-!",
               f"# Kernel certificates for the table `{D['src']}`: 6-Γ blocks, part {k // SIXFILE} (generated)", "",
               "Generated by `tools/gen_lean_lin.py`; do not edit. `six_<a>_<b>_<c>_<d>` : the table's block `F` recouples",
               "the left trees `(ab)c` to the right trees `a(bc)`, is unitary, and the right trees are orthogonal",
               f"(`TabCertQ.SixZ`); by `TabCertQ.SixZ.unique` it is the only such matrix. All matrices are the true ones",
               f"times `{S}`.", "-/", "", f"namespace {ns}", "", "open TabCertQ", ""]
        for (a, b, c, d), left, right, F in D["six"][k:k + SIXFILE]:
            L = ", ".join(f"ltW c{a}_{b}_{e} c{e}_{c}_{d}" for e in left)
            R = ", ".join(f"rtW c{b}_{c}_{f} c{a}_{f}_{d}" for f in right)
            out += [f"theorem six_{a}_{b}_{c}_{d} : SixZ (N := {dim[a] * dim[b] * dim[c]}) (d := {dim[d]}) {S}",
                    f"    (fun i => Mof (![{L}] i))", f"    (fun i => Mof (![{R}] i))",
                    f"    (Mof ({G.wmat(F, S)} : MV {len(left)} {len(left)})) := sixZ_of_check (by decide +kernel)"]
        out += ["", f"end {ns}"]
        files[mod + ".lean"] = out
        prev = mod
    written = []
    for fn, ls in files.items():
        with open(os.path.join(outdir, fn), "w", encoding="utf-8", newline="\n") as fh:
            fh.write("\n".join(ls) + "\n")
        written.append((fn, len(ls)))
    return written


def pent_layout(D):
    """The range of the blocks (the labels a of the blocks) and the blocks on the positions posL, posR."""
    n, cg = len(D["labels"]), D["cg"]
    inn = sorted({s[0][0] for s in D["six"]})
    six = {s[0]: s for s in D["six"]}
    G.need(all(v in inn for k in six for v in k), "labels of the blocks")
    out = {}
    for a in inn:
        for b in inn:
            for c in inn:
                for d in inn:
                    L = [e for e in range(n) if (a, b, e) in cg and (e, c, d) in cg]
                    R = [f for f in range(n) if (b, c, f) in cg and (a, f, d) in cg]
                    G.need(len(L) == len(R), f"block {a} {b} {c} {d}: trees")
                    if not L:
                        G.need((a, b, c, d) not in six, "empty block")
                        continue
                    G.need((a, b, c, d) in six, f"block {a} {b} {c} {d} missing from the table")
                    _, left, right, F = six[(a, b, c, d)]
                    G.need(sorted(left) == L and sorted(right) == R, f"block {a} {b} {c} {d}: labels")
                    out[(a, b, c, d)] = [[F[left.index(e)][right.index(f)] for f in R] for e in L]
    return inn, out


def pent_count(D):
    """The number of pentagon equations within the range (TabPent.PentIn), all checked exactly; multiplicity free."""
    n, cg = len(D["labels"]), D["cg"]
    inn, _ = pent_layout(D)
    six = {s[0]: s for s in D["six"]}
    to = {(x, y): [z for z in range(n) if (x, y, z) in cg] for x in range(n) for y in range(n)}

    def F(a, b, c, d, e, f):
        _, left, right, M = six[(a, b, c, d)]
        return M[left.index(e)][right.index(f)]
    count = 0
    for a in inn:
        for b in inn:
            for c in inn:
                for d in inn:
                    for e in inn:
                        hs = [(h, g) for h in to[c, d] for g in to[b, h] if e in to[a, g]]
                        for x in to[a, b]:
                            for y in to[x, c]:
                                fs = [f for f in to[b, c] if y in to[a, f]]
                                gs = {g for f in to[b, c] for g in to[f, d] if e in to[a, g]}
                                hh = {h for h in to[c, d] if e in to[x, h]}
                                if e not in to[y, d] or not ({x, y} | set(fs) | gs | hh) <= set(inn):
                                    continue
                                for h, g in hs:
                                    lhs = F(x, c, d, e, y, h) * F(a, b, h, e, x, g) if e in to[x, h] else G.ZERO
                                    rhs = G.ZERO
                                    for f in fs:
                                        if g in to[f, d]:
                                            rhs = rhs + F(a, b, c, y, x, f) * F(a, f, d, e, y, g) * F(b, c, d, g, f, h)
                                    G.need(lhs == rhs, f"pentagon {a} {b} {c} {d} {e}")
                                    count += 1
    return count


def emit_pent(D, name, outdir):
    labels, dim, cg = D["labels"], D["dim"], D["cg"]
    n, ns, files = len(labels), f"TabCertQ.{name}", {}
    inn, blocks = pent_layout(D)
    k = len(inn)
    keys = [(a, b, c, d) for a in inn for b in inn for c in inn for d in inn]
    triples = [(x, y, z) for x in range(n) for y in range(n) for z in range(n)]

    def blk(key):
        M = blocks.get(key)
        return "BT.lf (BT.lf V.z)" if M is None else G.bt(
            M, lambda row: G.bt(row, lambda v: G.wlit(v, S), 0), 0)
    prev = f"Tab{name}Six{(len(D['six']) - 1) // SIXFILE}"
    files[f"Tab{name}PentData.lean"] = [
        f"import LeanFS.{prev}", "import LeanFS.TabPentPart", "", "/-!",
        f"# The table `{D['src']}` on raw indices (generated)", "",
        f"Generated by `tools/gen_lean_lin.py`; do not edit. `tab` is the table as a `TabPent.Tab`, all times `{S}`: the",
        f"couplings of `Tab{name}Rep` and the 6-Γ blocks on the positions `TabPent.Tab.posL`, `posR`. The blocks are listed",
        "for the labels in the range `inn`: " + ", ".join(labels[x] for x in inn) + ".",
        "-/", "", f"namespace {ns}", "",
        "open TabCertQ TabPent", "", "set_option maxRecDepth 100000", "set_option maxHeartbeats 4000000", "",
        "/-- The dimensions. -/", f"def dimT : BT ℕ := {G.bt(dim, str, 0)}", "",
        "/-- The multiplicities, at `(x n + y) n + z`. -/", "def multT : BT ℕ :=",
        "  " + G.bt([int(u in cg) for u in triples], str, 0), "",
    ] + [v for x in range(n) for v in (
        f"/-- The couplings `{x} ⊗ y → z`, at `y n + z`. -/", f"noncomputable def cplT{x} : BT (ℕ → ℕ → V) :=",
        G.bt([u for u in triples if u[0] == x],
             lambda u: f"getW c{u[0]}_{u[1]}_{u[2]}" if u in cg else "fun _ _ => V.z", 1), "")] + [
        "/-- The couplings. -/", "noncomputable def cplT : BT (BT (ℕ → ℕ → V)) :=",
        "  " + G.bt([f"cplT{x}" for x in range(n)], str, 0), "",
        f"/-- The position of a label in the range, `{k}` outside. -/",
        f"def inT : BT ℕ := {G.bt([inn.index(x) if x in inn else k for x in range(n)], str, 0)}", "",
        "/-- The range of the blocks. -/", f"def inn (x : ℕ) : Bool := Nat.blt (inT.get x) {k}", "",
    ] + [v for a in inn for v in (
        f"/-- The 6-Γ blocks `({a} b c d)`, at `(b {k} + c) {k} + d` for the positions in the range, then the positions of",
        "the left and right trees. -/", f"noncomputable def sixT{a} : BT (BT (BT V)) :=",
        G.bt([q for q in keys if q[0] == a], blk, 1), "")] + [
        "/-- The 6-Γ blocks. -/", "noncomputable def sixT : BT (BT (BT (BT V))) :=",
        "  " + G.bt([f"sixT{a}" for a in inn], str, 0), "",
        "/-- The table on raw indices. -/", "noncomputable def tab : Tab where", f"  n := {n}", "  dim x := dimT.get x",
        f"  mult x y z := multT.get ((x * {n} + y) * {n} + z)", f"  cpl x y z _ := (cplT.get x).get (y * {n} + z)",
        f"  six a b c d i j := (((sixT.get (inT.get a)).get ((inT.get b * {k} + inT.get c) * {k} + inT.get d)).get i).get j",
        "", f"end {ns}"]
    files[f"Tab{name}PentOrth.lean"] = [
        f"import LeanFS.Tab{name}PentData", "", "/-!", f"# The table `{D['src']}`: the couplings on raw indices (generated)",
        "", "Generated by `tools/gen_lean_lin.py`; do not edit. `orth_ok`: the couplings of each `x ⊗ y` are orthonormal, one",
        "declaration for each `x`.", "-/", "", f"namespace {ns}", "", "open TabCertQ TabPent", ""] + [
        f"theorem orth_{x} : tab.orthRow {S} ⟨{x}, by decide⟩ = true := by decide +kernel" for x in range(n)] + [
        "", "/-- The couplings of each `x ⊗ y` are orthonormal. -/", f"theorem orth_ok : tab.orthOK {S} = true :=",
        "  Tab.orthOK_of_rows fun x => by", "    obtain ⟨x, hx⟩ := x", f"    change x < {n} at hx", "    interval_cases x",
        "    exacts [" + ", ".join(f"orth_{x}" for x in range(n)) + "]", "", f"end {ns}"]
    prev = f"Tab{name}PentOrth"
    recs = [(a, b, c) for a in inn for b in inn for c in inn]
    for q in range(0, len(recs), RECFILE):
        part, mod = recs[q:q + RECFILE], f"Tab{name}Pent{q // RECFILE}"
        files[mod + ".lean"] = [
            f"import LeanFS.{prev}", "", "/-!",
            f"# The table `{D['src']}`: the blocks recouple, part {q // RECFILE} (generated)", "",
            "Generated by `tools/gen_lean_lin.py`; do not edit. `rec_<a>_<b>_<c>`: the blocks `(a b c d)`, `d` in the range,",
            "recouple the conjugate trees (`TabPent.Tab.sixIn`).", "-/", "", f"namespace {ns}", "", "open TabCertQ TabPent", ""
        ] + [f"theorem rec_{a}_{b}_{c} : tab.sixIn {S} inn ⟨{a}, by decide⟩ ⟨{b}, by decide⟩ ⟨{c}, by decide⟩ = true := by "
             "decide +kernel" for a, b, c in part] + ["", f"end {ns}"]
        prev = mod
    fin = [f"import LeanFS.{prev}", "", "/-!", f"# The pentagon of the table `{D['src']}` (generated)", "",
           "Generated by `tools/gen_lean_lin.py`; do not edit. From `orth_ok` and the `rec_<a>_<b>_<c>`,",
           "`TabPent.Tab.pentagonIn` gives the pentagon equation for all labels and trees whose blocks are in the table.",
           "-/", "", f"namespace {ns}", "", "open TabCertQ TabPent", ""]

    def split(v, ind, goal):
        """Case split on the label v: the goal for the labels in the range, `h` excludes the others."""
        return [f"{ind}obtain ⟨{v}, h{v}'⟩ := {v}", f"{ind}change {v} < {n} at h{v}'",
                f"{ind}change inn {v} = true at h{v}", f"{ind}interval_cases {v}"] + [
            f"{ind}· exact {goal(x)}" if x in inn else f"{ind}· exact absurd h{v} (by decide)" for x in range(n)]
    for a in inn:
        for b in inn:
            fin += [f"theorem rec_{a}_{b} (c : tab.L) (hc : inn c = true) :",
                    f"    tab.sixIn {S} inn ⟨{a}, by decide⟩ ⟨{b}, by decide⟩ c = true := by"]
            fin += split("c", "  ", lambda x: f"rec_{a}_{b}_{x}")
        fin += [f"theorem rec_{a} (b c : tab.L) (hb : inn b = true) (hc : inn c = true) :",
                f"    tab.sixIn {S} inn ⟨{a}, by decide⟩ b c = true := by"]
        fin += split("b", "  ", lambda x: f"rec_{a}_{x} c hc")
    fin += ["", "/-- The blocks of the range recouple. -/",
            "theorem rec_ok (a b c : tab.L) (ha : inn a = true) (hb : inn b = true) (hc : inn c = true) :",
            f"    tab.sixIn {S} inn a b c = true := by"] + split("a", "  ", lambda x: f"rec_{x} b c hb hc")
    fin += ["", f"/-- **The pentagon equation of the table `{D['src']}`**, within the range of its 6-Γ blocks. -/",
            f"theorem pentagon : tab.PentR {S} inn :=",
            "  Tab.pentagonIn (by decide) (by decide +kernel) orth_ok rec_ok", "", f"end {ns}"]
    files[f"Tab{name}Pent.lean"] = fin
    written = []
    for fn, ls in files.items():
        txt = "\n".join(ls) + "\n"
        with open(os.path.join(outdir, fn), "w", encoding="utf-8", newline="\n") as fh:
            fh.write(txt)
        written.append((fn, txt.count("\n")))
    return written


def main():
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    after = next((a[len("--after="):] for a in sys.argv[1:] if a.startswith("--after=")), None)
    outdir = args[2] if len(args) > 2 else os.path.join(
        os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "LeanFS")
    try:
        D = build(args[0])
    except G.Fail as e:
        print("FAIL", e)
        sys.exit(1)
    print(f"{D['src']}: {len(D['labels'])} irreps, {len(D['cg'])} couplings, {len(D['complete'])} complete products, "
          f"{len(D['six'])} 6-Gamma blocks")
    for fn, k in emit(D, args[1], outdir, after) + emit_pent(D, args[1], outdir):
        print(f"wrote {fn} ({k} lines)")


if __name__ == "__main__":
    main()
