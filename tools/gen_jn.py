#!/usr/bin/env python3
"""The atomic shell (9/2)^n (relativistic stage, step 4c): tables/lf/cfp_j9_2.json (kind "cfp") and
tables/lf/shellops_j9_2.json (kind "shellops_j"), computed without states (tools/jn.py), and with --lean the kernel
certificate LeanFS/TabJ92Data.lean, TabJ92.lean. With --lean 3 5 7 the same certificate for the smaller shells, in the
signs of tools/jn.py (a test; these files are not kept).

Labels [v, 2J, alpha]: seniority, doubled J, and alpha = 1, 2 for the terms that v and J do not fix (v = 4, 2J = 8 and 12;
alpha = 1 for all others).
The rule for alpha and for the signs: go through the parents (v - 1, J0, alpha0) of the primitive states in the order J0 = j
first, then J0 = 1/2, 3/2, ..., and alpha0 = 1, 2, ...; a parent p whose vector [a+ x p]^J is not a combination of the
earlier ones gives the next state alpha (Gram-Schmidt), and the reduced element of a+ to that parent is positive.
So for v = 4, 2J = 8, 12: alpha = 1 has the parent v = 3, 2J = 9; alpha = 2 is orthogonal to it and has no such parent.
States of n = v + 2k electrons: the pair creation operator on those of v electrons, with the sign of the tables j <= 7/2.
Reduced elements: cfp_j9_2 has R_cfp of cfp_j*.json, sum over the parents of R_cfp^2 = n (2J + 1); shellops_j9_2 has R with
<J M| T_mu |J' M'> = <k mu J' M' | J M> R, R = R_cfp / sqrt(2J + 1) for a+; operators C = a+, A = a~ (a~_m =
(-1)^(j - m) a_(-m)), CA, CC, AA (coupled products, the operator on the left), ranks doubled. Products of three and more
operators: tools/jn.py `product`, the formula of section 22.
Every number is exact (value_ssq = sign times the square).
Usage: python tools/gen_jn.py [--lean [3 5 7 9]]
"""
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import jn  # noqa: E402
import lftab as L  # noqa: E402
from gen_lean_cfpj import wrap  # noqa: E402
from gen_shellops_j import rs_lit  # noqa: E402


CHUNK = 25000


def val(x):
    return math.copysign(math.sqrt(abs(x)), x)


def shell(e):
    """terms, and the operators [(description, {(n, c, p): signed square}, x, y)]"""
    terms, R = jn.shell(e, (e + 1) // 2)
    assert jn.norms(terms, R, e) == 0
    C, A = jn.creation(R), jn.annihilation(e, terms, R)
    ops = [({"op": "C", "inner": [], "2k": e, "dn": 1}, C), ({"op": "A", "inner": [], "2k": e, "dn": -1}, A)]
    for name, X, dx, Y, dy in (("CA", C, 1, A, -1), ("CC", C, 1, C, 1), ("AA", A, -1, A, -1)):
        for k in range(0, 2 * e + 1, 2):
            Z = jn.product(terms, e, e, k, X, dx, Y, dy)
            if Z:
                ops.append(({"op": name, "inner": [], "2k": k, "dn": dx + dy}, Z))
    for k in range(0, 2 * e + 1, 2):  # the relations, and their 6j symbols for the certificate
        aa = jn.product(terms, e, e, k, A, -1, C, 1)
        ca = jn.product(terms, e, e, k, C, 1, A, -1)
        for n in range(e + 2):
            for c in terms[n]:
                for p in terms[n]:
                    l = [ca.get((n, c, p), 0), aa.get((n, c, p), 0) * (-1) ** ((2 * e - k) // 2)]
                    assert jn.add(l + ([jn.Fr(e + 1)] if k == 0 and c == p else [])) == 0
    return terms, R, ops


def tables(e, terms, R, ops):
    st = {str(n): [list(x) for x in terms[n]] for n in range(e + 2)}
    for n in range(e + 2):
        assert sum(x[1] + 1 for x in terms[n]) == math.comb(e + 1, n)
    conv = __doc__.split("Usage:")[0].strip()
    lean = ["RedCar", "RedKer", f"TabJ{e}2"]
    cfp = {"format": L.FORMAT, "kind": "cfp", "name": f"j = {e}/2 shell",
           "description": "Reduced elements <j^n x || a+ || j^(n-1) x0>; labels [v, 2J, alpha]",
           "convention": conv, "generator": "tools/gen_jn.py", "lean": lean, "shell": {"group": "SU(2)", "j": f"{e}/2"},
           "labels": ["v", "2J", "alpha"], "states": st,
           "cfp": [{"n": n, "child": list(c), "parent": list(p), "value": val(x * (c[1] + 1)),
                    "value_ssq": str(x * (c[1] + 1))} for (n, c, p), x in sorted(R.items())]}
    els = [{"o": o, "bra": [n + d["dn"]] + list(c), "ket": [n] + list(p), "value": round(val(x), 13), "value_ssq": str(x)}
           for o, (d, Z) in enumerate(ops)
           for (n, c, p), x in sorted(Z.items(), key=lambda q: (q[0][0] + d["dn"], q[0][1], q[0][0], q[0][2]))]
    op = {"format": L.FORMAT, "kind": "shellops_j", "name": f"j = {e}/2 shell operators",
          "description": f"reduced elements of a+, a~ and their coupled products of two inside the shell ({e}/2)^n "
                         f"(n = 0..{e + 1}); operator on the left",
          "convention": conv, "generator": "tools/gen_jn.py", "contract": L.CONTRACT, "lean": lean,
          "shell": {"group": "SU(2)", "j": f"{e}/2", "cfp": f"cfp_j{e}_2.json"},
          "labels": ["v", "2J", "alpha"], "states": st, "ops": [d for d, _ in ops], "elements": els}
    return cfp, op


def rows(terms, Z, dn, n):
    """the Lean literal of the elements from n electrons"""
    if not 0 <= n + dn < len(terms) - 1:
        return "[]"
    if not any(q[0] == n for q in Z):
        return "[]"
    return "[" + ", ".join("[" + ", ".join(rs_lit(Z[n, c, p]) if (n, c, p) in Z else "[]" for p in terms[n]) + "]"
                           for c in terms[n + dn]) + "]"


def six_tree(e, part, parts):
    """The tree (the low bits of the key removed: `parts` trees) of the 6j factors that the checks need, RI.keyT"""
    ent = {}
    for (kx, ky, k, jp, j, jc), x in jn.memo.items():
        if (kx, ky) == (e, e) and all(abs(a - b) <= c <= a + b for a, b, c in ((e, j, jc), (e, jp, j), (k, jp, jc))):
            key = k // 2 + 16 * (jp + 32 * (j + 32 * jc))
            if key % parts == part:
                ent[key // parts] = f"(({k}, {jp}, {j}, {jc}), " + (rs_lit(x)[1:-1] if x else "(0, 1, 0)") + ")"

    def go(d):
        if len(d) <= 1:
            return f"(.lf [{', '.join(d.values())}])"
        return "(.nd " + " ".join(go({a // 2: b for a, b in d.items() if a % 2 == i}) for i in (0, 1)) + ")"
    return go(ent), len(ent)


def lean(e, terms, ops):
    base, ns = f"TabJ{e}2", f"RedKer.J{e}2"
    N = e + 1
    o = [f"""import LeanFS.RedKer

/-!
# Data of the certificate of `cfp_j{e}_2.json` and `shellops_j{e}_2.json` (generated)

Generated by `tools/gen_jn.py --lean`; do not edit. `L` : the terms of `0 … {N}` electrons, (index, `2J`), in the order of
the tables; `C<n>`, `A<n>` : the reduced elements of `a⁺` from `n` electrons and of `ã` to `n` electrons, the rows are the
terms after the operator, a number `(n, d, r)` is `(n / d) √r`, `[]` is zero; `G<i>` : the 6j symbols (`RedSix`); `R<o>_<n>` : those of the operator number `o`
of the table (a product of two) from `n` electrons. The checks are in `{base}`.
-/

namespace {ns}

open RedKer

set_option maxRecDepth 100000
"""]

    def fam(name, doc, lits, zero="[]"):
        for n, x in enumerate(lits):
            o.append(f"def {name}{n} : Rows :=")
            o.append(wrap(x) + "\n")
        cases = "\n".join(f"  | {n} => {name}{n}" for n in range(len(lits)))
        o.append(f"/-- {doc} -/\ndef {name} (n : ℕ) : Rows := match n with\n{cases}\n  | _ => {zero}\n")

    o.append("/-- The terms. -/\ndef L : TabOpsJ.Terms :=")
    o.append(wrap("[" + ", ".join("[" + ", ".join(f"({i}, {t[1]})" for i, t in enumerate(terms[n])) + "]"
                                  for n in range(N + 1)) + "]") + "\n")
    fam("C", "The reduced elements of `a⁺`.", [rows(terms, ops[0][1], 1, n) for n in range(N)])
    fam("A", "The reduced elements of `ã`, by the number of electrons after it.",
        [rows(terms, ops[1][1], -1, n + 1) for n in range(N)])
    for i, (d, Z) in enumerate(ops):
        if i >= 2:
            fam(f"R{i}_", f"The reduced elements of the operator {i}: {d['op']} 2k = {d['2k']}.",
                [rows(terms, Z, d["dn"], n) for n in range(N + 1)])
    npart = {3: 1, 5: 1, 7: 4, 9: 16}[e]
    cnt = 0
    for i in range(npart):
        x, m = six_tree(e, i, npart)
        cnt += m
        o.append(f"def G{i} : TabCertQ.BT (List RI.Ent) :=\n" + wrap(x) + "\n")

    def join(xs):
        return xs[0] if len(xs) == 1 else f"(.nd {join(xs[0::2])} {join(xs[1::2])})"
    o.append(f"/-- The {cnt} recoupling factors `recU {e} {e}` that the checks need. -/\ndef GT : TabCertQ.BT (List RI.Ent) :=")
    o.append(wrap(join([f"G{i}" for i in range(npart)])) + "\n")
    o.append(f"/-- The data. -/\ndef T : Dat := ⟨{e}, L, C, A⟩\n\nend {ns}\n")
    out = {base + "Data": "\n".join(o)}
    fac = {"CA": (".C", ".A"), "CC": (".C", ".C"), "AA": (".A", ".A")}
    hol = {".C": "(holds_C Φ ok)", ".A": "(holds_A Φ ok)"}
    dat = {".C": "T.C", ".A": "(At T.A)"}
    head = f"""
namespace {ns}

open RedKer Dat RacahGeneral
open TabOpsJ (Op)
open TabCertQ (allF)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
"""

    def thm(name, st):
        return f"theorem {name} : {st} := by decide +kernel\n"
    # the checks, with their costs (the number of terms in the sums; a 6j symbol of the tree counts 5)
    G = "(RI.tabG GT)"
    cost = [0] * (N + 2)
    for (n, c, p) in ops[0][1]:
        for (n2, c2, p2) in ops[0][1]:
            for m, ok in ((n, n2 == n and p2 == p), (n + 1, n2 == n and c2 == c)):
                cost[m] += ok and sum(max(abs(a[1] - b[1]), 0) <= k <= a[1] + b[1] for k in range(0, 2 * e + 1, 2)
                                      for a, b in (((c, c2),) if m == n + 1 else ((p, p2),)))
    todo = [(5 * cnt // npart, thm(f"g{i}", f"RI.chkT {e} {e} G{i} = true")) for i in range(npart)]
    todo += [(0, thm("hl", f"(Nat.beq T.L.length ({N} + 1) && Nat.beq (T.L.nt 0) 1 && Nat.beq (T.L.jt 0 0) 0 && Nat.beq\n"
                           "    ((T.L.getD 0 []).getD 0 (0, 0)).1 0) = true")),
             (200, thm("ht", f"allF {N} (fun n => T.triOK n) = true")),
             (200, thm("hd", f"allF {N} (fun n => T.tldOK n) = true")),
             (500, thm("hn", f"allF {N} (fun n => T.numOK n) = true"))]
    for n in range(N - 1):
        todo.append((sum(cost) // (4 * N), thm(f"ha{n}", f"T.antiOK {G} {n} = true")))
    for n in range(N + 1):
        if len(terms[n]) < 15:
            todo.append((cost[n], thm(f"hc{n}", f"T.carOK {G} {n} = true")))
            continue
        m = len(terms[n])  # term by term: one theorem would need too much memory
        for c in range(m):
            todo.append((CHUNK // 10, thm(f"hc{n}_{c}", f"T.carRow {G} {n} {c} = true")))
        todo.append((0, f"theorem hc{n} : T.carOK {G} {n} = true := carOK_of_rows fun c hc => by\n"
                        f"  have hc : c < {m} := hc\n  interval_cases c\n" +
                        "\n".join(f"  · exact hc{n}_{c}" for c in range(m)) + "\n"))
    for i, (d, Z) in enumerate(ops):
        if i >= 2:
            x, y = fac[d["op"]]
            todo.append((len(Z) * 10, thm(f"c{i}", f"cpOK {G} T {N} {x} {y} {d['2k']} {dat[x]} {dat[y]} R{i}_ = true")))
    chunks, w = [[]], 0
    for c, s in todo:
        if chunks[-1] and w + c > CHUNK:
            chunks.append([])
            w = 0
        chunks[-1].append(s)
        w += c
    prev = base + "Data"
    for i, ch in enumerate(chunks):
        out[f"{base}Chk{i}"] = (f"import LeanFS.{prev}\n" + ("import LeanFS.RedRow\n" if any("carRow" in s for s in ch) else "") +
                                f"\n/-! Checks of the certificate of the tables of `j = {e}/2`, part {i} "
                                f"(generated by `tools/gen_jn.py --lean`; do not edit;\nimported in a chain so that lake builds "
                                f"one after the other). -/\n{head}\n" + "\n".join(ch) + f"\nend {ns}\n")
        prev = f"{base}Chk{i}"

    def nd(xs):
        return xs[0] if len(xs) == 1 else f"(RI.chkT_nd {nd(xs[0::2])} {nd(xs[1::2])})"
    gs = nd([f"g{i}" for i in range(npart)])
    b = [f"""import LeanFS.{prev}

/-!
# Kernel certificate of `cfp_j{e}_2.json` and `shellops_j{e}_2.json` (generated)

Generated by `tools/gen_jn.py --lean`; do not edit. The checks (`{base}Chk0` … `{base}Chk{len(chunks) - 1}`) are sums over terms
with 6j symbols (`RedKer`); no state occurs in them.
* **`ok`** : the reduced elements of `a⁺` satisfy the relations of creation operators. So the terms exist as orthonormal
  states `T.st Φ` in every Fock space `Φ` of the {N} orbitals (`Dat.orth`).
* **`main`** : every component of every operator of the table has, between these states, the matrix elements
  `⟨k t, J' m|J m'⟩ R` with the numbers of the table, every zero included.
-/
{head}
theorem good : RI.Good T.e T.e {G} := RI.good_tab (ex := {e}) (ey := {e})
  {gs}

theorem ha : allF ({N} - 1) (fun n => T.antiOK {G} n) = true :=
  TabCertQ.allF_of_forall fun n => match n with
{chr(10).join(f"    | {i} => ha{i}" for i in range(N - 1))}

theorem hc : allF ({N} + 1) (fun n => T.carOK {G} n) = true :=
  TabCertQ.allF_of_forall fun n => match n with
{chr(10).join(f"    | {i} => hc{i}" for i in range(N + 1))}

/-- **The relations of creation operators hold.** -/
theorem ok : T.OK {G} {N} := .of good hl ht hd ha hc hn
"""]
    cs = ["  | 0 => .C", "  | 1 => .A"] + [f"  | {i} => .cp {fac[d['op']][0]} {fac[d['op']][1]} {d['2k']}"
                                           for i, (d, _) in enumerate(ops) if i >= 2]
    rs = ["  | 0 => T.C", "  | 1 => At T.A"] + [f"  | {i} => R{i}_" for i in range(2, len(ops))]
    prf = ["  · exact holds_C Φ ok", "  · exact holds_A Φ ok"] + [
        f"  · exact holds_cp Φ ok {hol[fac[d['op']][0]]} {hol[fac[d['op']][1]]} good c{i}" for i, (d, _) in enumerate(ops) if i >= 2]
    b.append("/-- The operators of the table. -/\ndef op (o : ℕ) : Op := match o with\n" + "\n".join(cs) + "\n  | _ => .I\n")
    b.append("/-- Their reduced elements. -/\ndef R (o : ℕ) : ℕ → Rows := match o with\n" + "\n".join(rs) + "\n  | _ => fun _ => []\n")
    b.append(f"""/-- The number of operators. -/
def nops : ℕ := {len(ops)}

variable {{F : Type*}} [NormedAddCommGroup F] [InnerProductSpace ℂ F] (Φ : CfpCar.Fock F (Fin (T.e + 1)))

theorem holdsAll (o : Fin nops) : Holds Φ (op o) (R o) := by
  fin_cases o
""" + "\n".join(prf) + f"""

/-- **The tables are right**: on every Fock space, `⟨J m'|o_t|J' m⟩ = ⟨k t, J' m|J m'⟩ R` for every operator `o` of the
table, every component `t`, and all states. -/
theorem main (o : Fin nops) (n : ℕ) {{t : ℕ}} (ht : t ≤ (op o).spn T.e) (c : Fin (T.L.nt ((op o).tgt n)))
    (p : Fin (T.L.nt n)) {{m m' : ℕ}} (hm : m ≤ T.L.jt n p) (hm' : m' ≤ T.L.jt ((op o).tgt n) c) :
    inner ℂ (T.st Φ ((op o).tgt n) c m') (opF Φ (op o) t (T.st Φ n p m)) =
      (we ((op o).spn T.e) (T.L.jt n p) (T.L.jt ((op o).tgt n) c) t m m' (val (R o n) c p) : ℂ) :=
  elem Φ ok (holdsAll Φ o) n ht c p hm hm'

end {ns}
""")
    out[base] = "\n".join(b)
    for name, text in out.items():
        with open(os.path.join(ROOT, "LeanFS", name + ".lean"), "w", encoding="utf-8", newline="\n") as f:
            f.write(text)
    return list(out)


def main(args):
    es = [int(a) for a in args if a.isdigit()] or [9]
    for e in es:
        terms, R, ops = shell(e)
        if e == 9:
            cfp, op = tables(e, terms, R, ops)
            for t, name in ((cfp, "cfp_j9_2"), (op, "shellops_j9_2")):
                p = os.path.join(ROOT, "tables", "lf", name + ".json")
                L.dump(t, p)
                print(f"{name}: {len(t.get('cfp', t.get('elements')))} elements, {os.path.getsize(p) // 1024} kB")
        if "--lean" in args:
            print(lean(e, terms, ops))


if __name__ == "__main__":
    main(sys.argv[1:])
