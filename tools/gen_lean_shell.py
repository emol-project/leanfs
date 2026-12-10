#!/usr/bin/env python3
"""Lean kernel certificates of the tables of cfp, tables/lf/shell_*.json and spinorshell_*.json.

    python tools/gen_lean_shell.py tables/lf/shell_O_T2.json [outdir] [--after=<module>]

Standard library only, deterministic. From the cfp R of the table, the couplings B of the group table and the
Clebsch-Gordan coefficients of spin 1/2 the matrices of the creation operators between the states of the shell,

    <child k, M| a+_(i sigma) |parent k0, M0> = <S0 M0 1/2 sigma|S M> sum_r conj(B_r[(k0, i), k]) R_r,

are formed exactly in Q(sqrt2, sqrt3, sqrt5, i), and it is checked that they satisfy a+_u a+_v + a+_v a+_u = 0,
a+_u a_v + a_v a+_u = delta, sum a+_u a_u = n. By LeanFS/CfpCar.lean they are then the matrix elements of the creation
operators between orthonormal states of the Fock space: no determinants are needed. The relations also hold for the
conjugate matrices, so they do not see whether B or conj(B) is right: that is the convention of the tables (the
couplings of the spinors are complex), and checks/check_lean_shell.py tests it on the group.

Written: TabSh<Group><Irrep>.lean (sparse rows of the matrices, the relations `rel_<n>`, the comparison with
couplings and cfp `val_<n>`, and `main`). Shells whose numbers leave the field (G, H of I; I5/2 of I*)
are refused.
"""
import json
import math
import os
import re
import sys
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import gen_lean_tabq as G  # noqa: E402

LEAN = os.path.join(ROOT, "LeanFS")


def num(v):
    return complex(*v) if isinstance(v, list) else complex(v)


def rt(k):
    """sqrt(k/12)."""
    return {0: G.ZERO, 3: G.Q({0: Fr(1, 2)}), 4: G.Q({2: Fr(1, 3)}), 6: G.Q({1: Fr(1, 2)}), 8: G.Q({3: Fr(1, 3)}),
            9: G.Q({2: Fr(1, 2)}), 12: G.ONE}[k]


def cg_half(S0, M0, s, S, M):
    """<S0 M0 1/2 s|S M>, doubled quantum numbers, Condon-Shortley."""
    if M0 + s != M or abs(S - S0) != 1:
        return G.ZERO
    n = S0 + 1 + s * M if S == S0 + 1 else S0 + 1 - s * M
    G.need(6 * n % (S0 + 1) == 0, "spin")
    v = rt(6 * n // (S0 + 1))
    return -v if S < S0 and s == 1 else v


def build(path):
    with open(path, encoding="utf-8") as fh:
        t = json.load(fh)
    gpath = os.path.join(os.path.dirname(path), t["shell"]["table"])
    if not os.path.exists(gpath):
        gpath = os.path.join(ROOT, "tables", "lf", t["shell"]["table"])
    with open(gpath, encoding="utf-8") as fh:
        g = json.load(fh)
    spin, gam = t["kind"] == "cfp" and t["shell"]["spin"] is not None, t["shell"]["orbital"]
    labels = [r["label"] for r in g["irreps"]]
    dim = {r["label"]: r["dim"] for r in g["irreps"]}
    d = dim[gam]
    cg = {}
    for c in g["couplings"]:
        if c["y"] == gam:
            cg[(c["x"], c["z"])] = c["cg"]
    us = [(i, s) for s in ((1, -1) if spin else (0,)) for i in range(d)]
    top = max(map(int, t["states"]))
    G.need(top == len(us), "the numbers of electrons")
    # the states: (term j, 2S, 2M, irrep, component)
    lab = []
    for n in range(top + 1):
        b = []
        for j, st in enumerate(t["states"][str(n)]):
            S, gg = (st[1], st[2]) if spin else (0, st[1])
            b += [(j, S, M, gg, k) for M in range(S, -S - 1, -2) for k in range(dim[gg])]
        G.need(len(b) == math.comb(len(us), n), f"the number of states of {n} electrons")
        lab.append(b)
    R, used = {}, {}
    for c in t["cfp"]:
        n = c["n"]
        j, j0 = t["states"][str(n)].index(c["child"]), t["states"][str(n - 1)].index(c["parent"])
        v = G.rec(num(c["value"]))
        G.need(G.close([[v]], [[num(c["value"])]]), "a cfp: recognition")
        R[(n - 1, j, j0, c["r"])] = v
        x, z = (c["parent"][2], c["child"][2]) if spin else (c["parent"][1], c["child"][1])
        for r, B in enumerate(cg[(x, z)]):
            if (x, z, r) not in used:
                B = [[num(v) for v in row] for row in B]
                used[(x, z, r)] = G.rmat(B)
                G.need(G.close(used[(x, z, r)], B), "a coupling: recognition")
    mr = 1 + max(k[2] for k in used)
    A = []
    for n in range(top):
        lev = []
        for i, s in us:
            rows = []
            for j, S, M, gg, k in lab[n + 1]:
                row = []
                for p, (j0, S0, M0, g0, k0) in enumerate(lab[n]):
                    x = cg_half(S0, M0, s, S, M) if spin else G.ONE
                    if x.iszero():
                        continue
                    v = G.ZERO
                    for r in range(mr):
                        if (n, j, j0, r) in R:
                            v = v + used[(g0, gg, r)][k0 * d + i][k].conj() * R[(n, j, j0, r)]
                    v = x * v
                    if v.v:
                        row.append((p, v))
                rows.append(row)
            lev.append(rows)
        A.append(lev)
    return dict(t=t, g=g, src=os.path.basename(path), gsrc=t["shell"]["table"], spin=spin, gam=gam, labels=labels, dim=dim,
                d=d, us=us, top=top, lab=lab, R=R, B=used, mr=mr, A=A)


def relations(D):
    """The relations, exactly."""
    m, top, A, lab = len(D["us"]), D["top"], D["A"], D["lab"]
    col = [[[{} for _ in lab[n]] for _ in range(m)] for n in range(top)]
    for n in range(top):
        for u in range(m):
            for c, row in enumerate(A[n][u]):
                for p, v in row:
                    col[n][u][p][c] = v

    def add(o, k, v):
        o[k] = o.get(k, G.ZERO) + v
    for n in range(top + 1):
        for u in range(m):
            for v in range(m):
                if n + 2 <= top and u <= v:
                    for c in range(len(lab[n + 2])):
                        o = {}
                        for a, b in ((u, v), (v, u)):
                            for p, x in A[n + 1][a][c]:
                                for q, y in A[n][b][p]:
                                    add(o, q, x * y)
                        G.need(all(x.iszero() for x in o.values()), f"anticommutator of {u} {v} on {n} electrons")
                for c in range(len(lab[n])):
                    o = {}
                    if n:
                        for p, x in A[n - 1][u][c]:
                            for c2, y in col[n - 1][v][p].items():
                                add(o, c2, x * y.conj())
                    if n < top:
                        for e, x in col[n][v][c].items():
                            for c2, y in A[n][u][e]:
                                add(o, c2, x.conj() * y)
                    G.need({k: x for k, x in o.items() if x.v} == ({c: G.ONE} if u == v else {}),
                           f"anticommutator with the adjoint, {u} {v} on {n} electrons")
    return True


def lcm_scale(vals):
    S = 1
    for v in vals:
        for c in v.v.values():
            S = S * c.denominator // math.gcd(S, c.denominator)
    return S


def lean_name(src):
    m = re.match(r"(spinor)?shell_(.*?)_(.*)\.json$", src)
    irr = m.group(3).replace("_", "")
    return f"{m.group(2)}{'Star' if m.group(1) else ''}{irr}", m.group(2) + ("Star" if m.group(1) else "")


def group_module(base):
    """The module with the couplings of the group, and their scale."""
    mod = f"Tab{base}Rep" if base.startswith("Cinfv") else f"Tab{base}Data"
    with open(os.path.join(LEAN, mod + ".lean"), encoding="utf-8") as fh:
        txt = fh.read()
    s = re.search(r"stored times (?:the scale )?`(\d+)`", txt)
    return mod, int(s.group(1)), txt


def emit(D, outdir, after=None):
    name, base = lean_name(D["src"])
    ns = f"TabShell.{name}"
    gmod, sB, gtxt = group_module(base)
    ix = {x: i for i, x in enumerate(D["labels"])}
    n_irr, m, top, d, mr = len(D["labels"]), len(D["us"]), D["top"], D["d"], D["mr"]
    S = lcm_scale([v for lev in D["A"] for rows in lev for row in rows for _, v in row])
    sR = lcm_scale(D["R"].values())
    own = base in ("I", "IStar")      # their couplings are stored without their norms
    y = ix[D["gam"]]
    names, data, props = {}, [], []
    if own:
        c0s, sB = sB, lcm_scale([v for B in D["B"].values() for row in B for v in row])
    for (x, z, r), B in sorted(D["B"].items(), key=lambda q: (ix[q[0][0]], ix[q[0][1]], q[0][2])):
        mult = sum(1 for k in D["B"] if k[:2] == (x, z))
        c = f"{ix[x]}_{y}_{ix[z]}" + (f"_{r}" if mult > 1 else "")
        G.need(re.search(rf"(?m)^(?:noncomputable )?def c{c} ", gtxt) is not None, f"c{c} not in {gmod}")
        names[(ix[x], ix[z], r)] = f"TabCertQ.{base}.c{c}" if not own else f"b{c}"
        if own:
            data += [f"/-- {x} ⊗ {D['gam']} → {z}, normalized, times {sB}. -/",
                     f"def b{c} : MV ({D['dim'][x]} * {d}) {D['dim'][z]} := {G.wmat(B, sB)}"]
            # b = t c0: the factor from the first entry
            m0 = re.search(rf"(?m)^def c{c} : .* := (.*)$", gtxt).group(1)
            C0 = parse_mat(m0, c0s)
            p, q = next((p, q) for p, row in enumerate(B) for q, v in enumerate(row) if v.v)
            f = ratio(B[p][q], C0[p][q])
            G.need([[f * v for v in row] for row in C0] == B, f"norm of c{c}")
            ft = lcm_scale([f])
            props += [f"/-- `b{c}` is the coupling `c{c}` of `{gmod}` times its norm. -/",
                      f"theorem norm_{c} : eqW (scW {c0s * ft} b{c}) (fun i j => OQ.mul (scV {sB} ({G.wlit(f, ft)})) "
                      f"(TabCertQ.{base}.c{c} i j)) = true := by decide +kernel"]
    dims = [len(b) for b in D["lab"]]
    out = [f"import LeanFS.TabShell", f"import LeanFS.{gmod}"] + ([f"import LeanFS.{after}"] if after else []) + [
        "", "/-!", f"# Kernel certificate of the table of cfp `{D['src']}` (generated)", "",
        f"Generated by `tools/gen_lean_shell.py` from `tables/lf/{D['src']}`; do not edit. The shell of the irrep",
        f"`{D['gam']}` of `{D['gsrc']}`" + (" with spin 1/2" if D["spin"] else "") + f": {m} spin-orbitals, {dims} states.",
        f"`T.row n u c` : the entries `⟨c| a⁺_u |p⟩`, times `{S}`; `R n j j₀ r` : the cfp of the table, times `{sR}`;",
        f"`B` : the couplings of `{gmod}`, times `{sB}`.", "",
        "* `zero_ok`, `rel_<n>` : the matrices anticommute as creation operators do.",
        "* `val_<n>` : they are the coupling of the spins times the conjugate coupling of the irreps times the cfp.",
        "* **`main`** : in every Fock space there are orthonormal states between which the matrix elements of `a⁺_u` are",
        "  those of the table (`Cfpt.main`).",
    ] + ([f"(It imports `{after}` only so that the tables are built one after another.)"] if after else []) + [
        "-/", "", f"namespace {ns}", "", "open TabCertQ TabPent TabShell", "", "set_option maxRecDepth 100000", ""] + data + props

    def row(r):
        return "[" + ", ".join(f"({p}, {G.wlit(v, S)})" for p, v in r) + "]"
    if data:
        out.append("")
    for n in range(top):
        out += [f"/-- The creation operators from {n} electrons. -/", f"def row{n} : BT (BT Row) :=",
                G.bt([G.bt(rows, row, 0) for rows in D["A"][n]], lambda v: v, 1), ""]
    out += ["/-- The creation operators. -/", "def T : Shell where", f"  m := {m}", f"  dims := {dims}",
            "  row n u c := match n with"]
    out += [f"    | {n} => (row{n}.get u).get c" for n in range(top)] + ["    | _ => []", ""]
    labs = [G.bt([f"⟨{j}, {Sp}, {M}, {ix[gg]}, {k}⟩" for j, Sp, M, gg, k in b], str, 0) for b in D["lab"]]
    for n, b in enumerate(labs):
        out += [f"/-- The states of {n} electrons. -/", f"def lab{n} : BT Lab := {b}", ""]
    out += ["/-- The cfp. -/", "def R (n j j₀ r : ℕ) : V := match n, j, j₀, r with"]
    out += [f"  | {n}, {j}, {j0}, {r} => {G.wlit(v, sR)}" for (n, j, j0, r), v in sorted(D["R"].items())] + [
        "  | _, _, _, _ => V.z", "", "/-- The couplings. -/", "def B (x z r : ℕ) : ℕ → ℕ → V := match x, z, r with"]
    out += [f"  | {x}, {z}, {r} => getW {c}" for (x, z, r), c in sorted(names.items())] + [
        "  | _, _, _ => fun _ _ => V.z", "", "/-- The table. -/", "def X : Cfpt where", "  T := T",
        f"  spin := {'true' if D['spin'] else 'false'}", f"  d := {d}",
        f"  orb u := (u % {d}, {f'if u < {d} then 1 else -1' if D['spin'] else '0'})", "  lab n c := match n with"]
    out += [f"    | {n} => lab{n}.get c" for n in range(top)] + [
        f"    | _ => lab{top}.get c", f"  mr := {mr}", "  B := B", "  R := R", "",
        f"theorem zero_ok : T.zeroOK {S} = true := by decide +kernel"]
    for n in range(top + 1):
        if m < 6:
            out.append(f"theorem rel_{n} : T.relOK {S} {n} = true := by decide +kernel")
            continue
        out += [f"theorem bnd_{n} : T.bndOK {n} = true := by decide +kernel",
                f"theorem anti_{n} : T.antiOK {n} = true := by decide +kernel",
                f"theorem num_{n} : T.numOK {S} {n} = true := by decide +kernel"]
        out += [f"theorem car_{n}_{u} : T.carAt {S} {n} {atom(u)} = true := by decide +kernel" for u in range(m)]
        out += [f"theorem rel_{n} : T.relOK {S} {n} = true := Shell.relOK_of bnd_{n} anti_{n} (fun u => by",
                "  change Fin " + str(m) + " at u", "  fin_cases u",
                "  exacts [" + ", ".join(f"car_{n}_{u}" for u in range(m)) + f"]) num_{n}"]
    out += [f"theorem val_{n} : X.valOK {S} {sB} {sR} {n} = true := by decide +kernel" for n in range(top + 1)]
    ex = ", ".join
    out += ["", "/-- **The table of cfp is right**: in every Fock space of its spin-orbitals the states built from it are",
            "orthonormal, and the matrix elements of the creation operators between them are the coupling of the spins times",
            "the conjugate of the coupling of the irreps times the cfp. -/",
            "theorem main {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] (S : CfpCar.Fock F (Fin X.T.m)) :",
            "    (∀ n, Orthonormal ℂ (CfpCar.Ψ (κ := fun n => Fin (X.T.dim n)) S (X.T.A " + str(S) + ") n)) ∧",
            "      ∀ (n : ℕ) (u : Fin X.T.m) (c : Fin (X.T.dim (n + 1))) (p : Fin (X.T.dim n)),",
            f"        inner ℂ (CfpCar.Ψ (κ := fun n => Fin (X.T.dim n)) S (X.T.A {S}) (n + 1) c)",
            f"            (S.cr u (CfpCar.Ψ (κ := fun n => Fin (X.T.dim n)) S (X.T.A {S}) n p)) =",
            "          (X.cgr (X.lab n p) (X.lab (n + 1) c) (X.orb u).2 : ℂ) *",
            f"            X.red {sB} {sR} n (X.lab n p) (X.lab (n + 1) c) (X.orb u).1 :=",
            "  X.main (by decide) (by decide) (by decide) rfl zero_ok (fun n hn => by",
            f"    change n < {top + 1} at hn", "    interval_cases n",
            f"    exacts [{ex(f'rel_{n}' for n in range(top + 1))}]) (fun n hn => by",
            f"    change n < {top + 1} at hn", "    interval_cases n",
            f"    exacts [{ex(f'val_{n}' for n in range(top + 1))}]) S", "", f"end {ns}"]
    fn = f"TabSh{name}.lean"
    txt = "\n".join(out) + "\n"
    with open(os.path.join(outdir, fn), "w", encoding="utf-8", newline="\n") as fh:
        fh.write(txt)
    return [(fn, txt.count("\n"))]


def atom(u):
    return f"(show Fin T.m from ⟨{u}, by decide⟩)"


def parse_mat(s, S):
    """Read back a literal of G.wmat."""
    py = re.sub(r"!\[", "[", s.strip()).replace("V.z", "Z()")
    py = re.sub(r"\bts (\[[^\]]*\])", r"TS(\1)", py)
    py = re.sub(r"\bt (\d+) (\(-?\d+\)|-?\d+)", r"T(\1, \2)", py)
    env = {"Z": lambda: G.ZERO, "T": lambda k, c: G.Q({k: Fr(c, S)}),
           "TS": lambda ts: G.Q({k: Fr(c, S) for k, c in ts})}
    return eval(py, {"__builtins__": {}}, env)


def ratio(a, b):
    """a / b for a single term b."""
    G.need(len(b.v) >= 1, "ratio")
    # multiply by the conjugates of b until it is rational
    nume, den = a, b
    for bit in (1, 2, 4, 8):
        s = G.Q({k: (-c if k & bit else c) for k, c in den.v.items()})
        nume, den = nume * s, den * s
    G.need(set(den.v) == {0}, "ratio: rational")
    return nume.scale(1 / den.v[0])


def main():
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    after = next((a[len("--after="):] for a in sys.argv[1:] if a.startswith("--after=")), None)
    outdir = args[1] if len(args) > 1 else LEAN
    try:
        D = build(args[0])
        relations(D)
    except (G.Fail, ValueError) as e:
        print("FAIL", e)
        sys.exit(1)
    for fn, k in emit(D, outdir, after):
        print(f"wrote {fn} ({k} lines)")


if __name__ == "__main__":
    main()
