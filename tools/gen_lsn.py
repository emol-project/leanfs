#!/usr/bin/env python3
"""The kernel certificate of an LS shell l^n on its terms alone (hexpr R37): LeanFS/TabLS<X>Data.lean,
TabLS<X>Chk<i>.lean, TabLS<X>.lean, from tools/lsn.py (shell(l)) and the checks of LeanFS/LSKer.lean.

For l = 2 the signs are those of cfp_d.json: the 10 terms of docs/SHELL_ENGINE.md, section 23, item 5 change sign; then
cfp_d.json (n <= 7) is sqrt((2S + 1)(2L + 1)) times the elements of a+ here, exactly. With --tables the table
tables/lf/shellops_d.json (kind "shellops_ls"): a+, a~ and all their coupled products of two, values R.
l = 1 is a test of the generator and of LSKer (its files are not kept; shellops_p.json has its own certificate).

Every sum the kernel does is checked here first, exactly, together with the rule of the kernel's sums (RadInt.addK):
the terms that are not zero have one square root.
Usage: python tools/gen_lsn.py L [--lean] [--tables] [--only N ...]
"""
import math
import os
import sys
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import jn  # noqa: E402
import lftab as LF  # noqa: E402
import lsn  # noqa: E402
from gen_lean_cfpj import wrap  # noqa: E402
from gen_shellops_j import rs_lit  # noqa: E402
from jn import add, mul, rec  # noqa: E402

CHUNK = 25000
LETTER = {1: "P", 2: "D", 3: "F"}
FLIP_D = {(3, 1, 8), (3, 3, 6), (4, 0, 6), (4, 2, 6), (4, 2, 10), (4, 4, 4), (5, 1, 6), (5, 1, 8), (5, 1, 12), (5, 5, 0)}


def sqf(x):
    """the square-free part of the root of the signed square x (0 for 0)"""
    if not x:
        return 0
    r = abs(x).numerator * abs(x).denominator
    f, d = 1, 2
    while d * d <= r:
        while r % (d * d) == 0:
            r //= d * d
        if r % d == 0:
            f *= d
            r //= d
        d += 1
    return f * r


def one_root(l, what):
    s = {sqf(x) for x in l if x}
    assert len(s) <= 1, (what, s)


def shell(l):
    terms, R = lsn.shell(l)
    if l == 2:
        g = lambda t: -1 if t[:3] in FLIP_D else 1  # noqa: E731
        R = {(n, c, p): x * g(c) * g(p) for (n, c, p), x in R.items()}
    assert lsn.norms(l, terms, R) == 0
    N = 4 * l + 2
    terms = {n: terms[n] for n in range(N + 1)}
    return terms, R


def ops_of(l, terms, R):
    """[(name, (2kS, 2kL), dn, {(n, c, p): signed square})]"""
    e = 2 * l
    C, A = lsn.creation(R), lsn.annihilation(l, R)
    out = [("C", (1, e), 1, C), ("A", (1, e), -1, A)]
    for nm, X, Y, dy, dn in (("CA", C, A, -1, 0), ("CC", C, C, 1, 2), ("AA", A, A, -1, -2)):
        for kS in (0, 2):
            for kL in range(0, 2 * e + 1, 2):
                P = lsn.product((1, e), (1, e), (kS, kL), X, Y, dy)
                if P:
                    out.append((nm, (kS, kL), dn, P))
    return out


def relations(l, terms, C, A):
    """the sums of LSKer.Dat2.carRow, antiOK, numOK, exactly; their 6j symbols go to jn.memo"""
    e, N = 2 * l, 4 * l + 2
    up, ua = {}, {}
    for (n, c, p), x in C.items():
        up.setdefault((n, c), {})[p] = x
    for (n, c, p), x in A.items():
        ua.setdefault((n, c), {})[p] = x
    ran = [(a, b) for a in (0, 2) for b in range(0, 2 * e + 1, 2)]
    tri = lsn.tri

    def S(X, Y, k, p, c):
        out = []
        for q, x in X.items():
            y = Y(q).get(p)
            if y:
                out.append(mul(mul(x, y), mul(rec(1, 1, k[0], p[1], q[1], c[1]), rec(e, e, k[1], p[2], q[2], c[2]))))
        return out
    cnt = 0
    for n in range(N + 1):
        for c in terms[n]:
            for p in terms[n]:
                for k in ran:
                    if not (tri(k[0], p[1], c[1]) and tri(k[1], p[2], c[2])):
                        continue
                    l1 = S(up.get((n - 1, c), {}), lambda q: ua.get((n, q), {}), k, p, c)
                    l2 = S(ua.get((n + 1, c), {}), lambda q: up.get((n, q), {}), k, p, c)
                    s = (-1) ** ((2 - k[0]) // 2 + (2 * e - k[1]) // 2)
                    want = Fr(2 * (e + 1)) if k == (0, 0) and c == p else Fr(0)
                    terms_ = [s * x for x in l1] + l2
                    assert add(terms_) == want, (n, c, p, k)
                    one_root(terms_ + ([want] if want else []), ("car", n, c, p, k))
                    cnt += len(terms_)
    for n in range(N - 1):
        for c in terms[n + 2]:
            for p in terms[n]:
                for k in ran:
                    if ((2 - k[0]) // 2 + (2 * e - k[1]) // 2) % 2 or not (tri(k[0], p[1], c[1]) and tri(k[1], p[2], c[2])):
                        continue
                    t = S(up.get((n + 1, c), {}), lambda q: up.get((n, q), {}), k, p, c)
                    assert add(t) == 0
                    one_root(t, ("anti", n, c, p, k))
                    cnt += len(t)
    for n in range(N):
        for c in terms[n + 1]:
            for c2 in terms[n + 1]:
                if c[1:3] != c2[1:3]:
                    continue
                t = [mul(x, up[n, c2][q]) for q, x in up.get((n, c), {}).items() if q in up.get((n, c2), {})]
                assert add(t) == (Fr((n + 1) ** 2) if c == c2 else 0)  # signed squares
                one_root(t + ([Fr((n + 1) ** 2)] if c == c2 else []), ("num", n, c, c2))
    return cnt


def product_sums(l, terms, ops):
    """the sums of the products (LSKer.Dat2.mulOK): one square root each"""
    e = 2 * l
    for nm, k, dn, Z in ops[2:]:
        X = ops[0][3] if nm[0] == "C" else ops[1][3]
        Y = ops[0][3] if nm[1] == "C" else ops[1][3]
        dy = 1 if nm[1] == "C" else -1
        row = {}
        for (n, c, q), x in X.items():
            row.setdefault((n, q), []).append((c, x))
        sums = {}
        for (n, q, p), y in Y.items():
            for c, x in row.get((n + dy, q), []):
                if lsn.tri(k[0], p[1], c[1]) and lsn.tri(k[1], p[2], c[2]):
                    w = mul(rec(1, 1, k[0], p[1], q[1], c[1]), rec(e, e, k[1], p[2], q[2], c[2]))
                    sums.setdefault((n, c, p), []).append(mul(mul(x, y), w))
        for key, t in sums.items():
            one_root(t + ([Z[key]] if key in Z else []), (nm, k, key))


def rows(terms, Z, dn, n):
    """the Lean literal of the elements from n electrons"""
    if not 0 <= n + dn < len(terms) or not any(q[0] == n for q in Z):
        return "[]"
    return "[" + ", ".join("[" + ", ".join(rs_lit(Z[n, c, p]) if (n, c, p) in Z else "[]" for p in terms[n]) + "]"
                           for c in terms[n + dn]) + "]"


def six_tree(e, part, parts):
    """the tree of the 6j factors recU e e (RI.keyT); `parts` trees, the low bits of the key removed"""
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


def lean(l, terms, ops, only=None):
    e, X = 2 * l, LETTER[l]
    base, ns = f"TabLS{X}", f"LSKer.LS{X}"
    N = 4 * l + 2
    o = [f"""import LeanFS.LSKer

/-!
# Data of the certificate of the LS shell `{X.lower()}^n` (generated)

Generated by `tools/gen_lsn.py {l} --lean`; do not edit. `L` : the terms of `0 … {N}` electrons, (index, `2L`, `2S`), in
the order of the tables; `C<n>`, `A<n>` : the reduced elements of `a⁺` from `n` electrons and of `ã` to `n` electrons,
the rows are the terms after the operator, a number `(n, d, r)` is `(n / d) √r`, `[]` is zero; `G<i>`, `H<i>` : the 6j
symbols of `L` and of `S` (`RedSix`); `R<o>_<n>` : those of the operator number `o` of the table (a product of two)
from `n` electrons. The checks are in `{base}`.
-/

namespace {ns}

open LSKer RedKer

set_option maxRecDepth 100000
"""]

    def fam(name, doc, lits, zero="[]"):
        for n, x in enumerate(lits):
            o.append(f"def {name}{n} : Rows :=")
            o.append(wrap(x) + "\n")
        cases = "\n".join(f"  | {n} => {name}{n}" for n in range(len(lits)))
        o.append(f"/-- {doc} -/\ndef {name} (n : ℕ) : Rows := match n with\n{cases}\n  | _ => {zero}\n")

    o.append("/-- The terms. -/\ndef L : Terms :=")
    o.append(wrap("[" + ", ".join("[" + ", ".join(f"({i}, {t[2]}, {t[1]})" for i, t in enumerate(terms[n])) + "]"
                                  for n in range(N + 1)) + "]") + "\n")
    fam("C", "The reduced elements of `a⁺`.", [rows(terms, ops[0][3], 1, n) for n in range(N)])
    fam("A", "The reduced elements of `ã`, by the number of electrons after it.",
        [rows(terms, ops[1][3], -1, n + 1) for n in range(N)])
    for i, (nm, k, dn, Z) in enumerate(ops):
        if i >= 2:
            fam(f"R{i}_", f"The reduced elements of the operator {i}: {nm} 2kS = {k[0]}, 2kL = {k[1]}.",
                [rows(terms, Z, dn, n) for n in range(N + 1)])
    npart = {1: 1, 2: 4, 3: 16}[l]
    cnt = 0
    for i in range(npart):
        x, m = six_tree(e, i, npart)
        cnt += m
        o.append(f"def G{i} : TabCertQ.BT (List RI.Ent) :=\n" + wrap(x) + "\n")
    x, ms = six_tree(1, 0, 1)
    o.append("def H0 : TabCertQ.BT (List RI.Ent) :=\n" + wrap(x) + "\n")

    def join(xs):
        return xs[0] if len(xs) == 1 else f"(.nd {join(xs[0::2])} {join(xs[1::2])})"
    o.append(f"/-- The {cnt} recoupling factors `recU {e} {e}` that the checks need. -/\ndef GT : TabCertQ.BT (List RI.Ent) :=")
    o.append(wrap(join([f"G{i}" for i in range(npart)])) + "\n")
    o.append(f"/-- The {ms} recoupling factors `recU 1 1`. -/\ndef HT : TabCertQ.BT (List RI.Ent) := H0\n")
    o.append(f"/-- The data. -/\ndef T : Dat2 := ⟨{e}, 1, L, C, A⟩\n\nend {ns}\n")
    out = {base + "Data": "\n".join(o)}
    fac = {"CA": (".C", ".A"), "CC": (".C", ".C"), "AA": (".A", ".A")}
    hol = {".C": "(holds_C Φ ok)", ".A": "(holds_A Φ ok)"}
    dat = {".C": "T.C", ".A": "(At T.A)"}
    head = f"""
namespace {ns}

open LSKer Dat2 RacahGeneral RedKer
open TabCertQ (allF)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
"""

    def thm(name, st):
        return f"theorem {name} : {st} := by decide +kernel\n"
    G, H = "(RI.tabG GT)", "(RI.tabG HT)"
    # costs: the number of products in the sums
    C = ops[0][3]
    cost = [0] * (N + 2)
    rowsC = {}
    for (n, c, p) in C:
        rowsC.setdefault((n, p), []).append(c)
    for n in range(N + 1):
        cost[n] = sum(len(rowsC.get((n, p), [])) for p in terms[n]) * len(terms[n]) * 4 + 10
    todo = [(5 * cnt // npart, thm(f"g{i}", f"RI.chkT {e} {e} G{i} = true")) for i in range(npart)]
    todo += [(5 * ms, thm("h0", "RI.chkT 1 1 H0 = true")),
             (0, thm("hl", f"Nat.beq T.L.length ({N} + 1) = true")),
             (0, "theorem hv : T.L.getD 0 [] = [(0, 0, 0)] := rfl\n"),
             (200, thm("ht", f"allF {N} (fun n => T.triOK n) = true")),
             (200, thm("hd", f"allF {N} (fun n => T.tldOK n) = true")),
             (500, thm("hn", f"allF {N} (fun n => T.numOK n) = true"))]
    for n in range(N - 1):
        todo.append((cost[n + 1], thm(f"ha{n}", f"T.antiOK {G} {H} {n} = true")))
    for n in range(N + 1):
        if len(terms[n]) < 10:
            todo.append((cost[n], thm(f"hc{n}", f"T.carOK {G} {H} {n} = true")))
            continue
        m = len(terms[n])
        for c in range(m):
            todo.append((cost[n] // m, thm(f"hc{n}_{c}", f"T.carRow {G} {H} {n} {c} = true")))
        todo.append((0, f"theorem hc{n} : T.carOK {G} {H} {n} = true := TabCertQ.allF_of_forall fun c => by\n"
                        f"  have hc : (c : ℕ) < {m} := c.2\n  obtain ⟨c, _⟩ := c\n  interval_cases c\n" +
                        "\n".join(f"  · exact hc{n}_{c}" for c in range(m)) + "\n"))
    for i, (nm, k, dn, Z) in enumerate(ops):
        if i >= 2:
            x, y = fac[nm]
            todo.append((len(Z) * 10, thm(f"c{i}", f"cpOK {G} {H} T {N} {x} {y} {k[1]} {k[0]} {dat[x]} {dat[y]} R{i}_ = true")))
    if only is not None:
        todo = [t for t in todo if any(t[1].startswith(f"theorem {w} ") for w in only)]
    chunks, w = [[]], 0
    for c, s in todo:
        if chunks[-1] and w + c > CHUNK:
            chunks.append([])
            w = 0
        chunks[-1].append(s)
        w += c
    prev = base + "Data"
    for i, ch in enumerate(chunks):
        out[f"{base}Chk{i}"] = (f"import LeanFS.{prev}\n\n/-! Checks of the certificate of the LS shell `{X.lower()}^n`, "
                                f"part {i} (generated by `tools/gen_lsn.py {l} --lean`; do not edit;\nimported in a chain so "
                                f"that lake builds one after the other). -/\n{head}\n" + "\n".join(ch) + f"\nend {ns}\n")
        prev = f"{base}Chk{i}"
    if only is not None:
        return out, len(chunks)

    def nd(xs):
        return xs[0] if len(xs) == 1 else f"(RI.chkT_nd {nd(xs[0::2])} {nd(xs[1::2])})"
    b = [f"""import LeanFS.{prev}

/-!
# Kernel certificate of the LS shell `{X.lower()}^n` (generated)

Generated by `tools/gen_lsn.py {l} --lean`; do not edit. The checks (`{base}Chk0` … `{base}Chk{len(chunks) - 1}`) are sums
over terms with 6j symbols of `L` and of `S` (`LSKer`); no state occurs in them.
* **`ok`** : the reduced elements of `a⁺` satisfy the relations of creation operators. So the terms exist as orthonormal
  states `T.st Φ` in every Fock space `Φ` of the {2 * (e + 1)} spin orbitals (`Dat2.orth`).
* **`main`** : every component of every operator of the table has, between these states, the matrix elements
  `⟨kL t, L' m|L m'⟩ ⟨kS t', S' k|S k'⟩ R` with the numbers of the table, every zero included.
-/
{head}
theorem goodG : RI.Good T.e T.e {G} := RI.good_tab (ex := {e}) (ey := {e})
  {nd([f"g{i}" for i in range(npart)])}

theorem goodH : RI.Good T.f T.f {H} := RI.good_tab (ex := 1) (ey := 1) h0

theorem ha : allF ({N} - 1) (fun n => T.antiOK {G} {H} n) = true :=
  TabCertQ.allF_of_forall fun n => match n with
{chr(10).join(f"    | {i} => ha{i}" for i in range(N - 1))}

theorem hc : allF ({N} + 1) (fun n => T.carOK {G} {H} n) = true :=
  TabCertQ.allF_of_forall fun n => match n with
{chr(10).join(f"    | {i} => hc{i}" for i in range(N + 1))}

/-- **The relations of creation operators hold.** -/
theorem ok : T.OK {G} {H} {N} := .of goodG goodH hl hv ht hd ha hc hn
"""]
    cs = ["  | 0 => .C", "  | 1 => .A"] + [f"  | {i} => .cp {fac[nm][0]} {fac[nm][1]} {k[1]} {k[0]}"
                                           for i, (nm, k, dn, Z) in enumerate(ops) if i >= 2]
    rs = ["  | 0 => T.C", "  | 1 => At T.A"] + [f"  | {i} => R{i}_" for i in range(2, len(ops))]
    prf = ["  · exact holds_C Φ ok", "  · exact holds_A Φ ok"] + [
        f"  · exact holds_cp Φ ok {hol[fac[nm][0]]} {hol[fac[nm][1]]} goodG goodH c{i}"
        for i, (nm, k, dn, Z) in enumerate(ops) if i >= 2]
    b.append("/-- The operators of the table. -/\ndef op (o : ℕ) : Op2 := match o with\n" + "\n".join(cs) + "\n  | _ => .I\n")
    b.append("/-- Their reduced elements. -/\ndef R (o : ℕ) : ℕ → Rows := match o with\n" + "\n".join(rs) +
             "\n  | _ => fun _ => []\n")
    b.append(f"""/-- The number of operators. -/
def nops : ℕ := {len(ops)}

variable {{F : Type*}} [NormedAddCommGroup F] [InnerProductSpace ℂ F] (Φ : CfpCar.Fock F (Fin (T.e + 1) × Fin (T.f + 1)))

theorem holdsAll (o : Fin nops) : Holds Φ (op o) (R o) := by
  fin_cases o
""" + "\n".join(prf) + f"""

/-- **The tables are right**: on every Fock space, `⟨L m', S k'|o_(t t')|L' m, S' k⟩ = ⟨kL t, L' m|L m'⟩ ⟨kS t', S' k|S k'⟩ R`
for every operator `o` of the table, every component `(t, t')`, and all states. -/
theorem main (o : Fin nops) (n : ℕ) {{t t' : ℕ}} (ht : t ≤ (op o).spL T.e) (ht' : t' ≤ (op o).spS T.f)
    (c : Fin (T.L.nt ((op o).tgt n))) (p : Fin (T.L.nt n)) {{m k m' k' : ℕ}} (hm : m ≤ T.L.lt n p) (hk : k ≤ T.L.sp n p)
    (hm' : m' ≤ T.L.lt ((op o).tgt n) c) (hk' : k' ≤ T.L.sp ((op o).tgt n) c) :
    inner ℂ (T.st Φ ((op o).tgt n) c m' k') (opF Φ (op o) t t' (T.st Φ n p m k)) =
      (we2 ((op o).spL T.e) ((op o).spS T.f) (T.L.lt n p) (T.L.sp n p) (T.L.lt ((op o).tgt n) c)
        (T.L.sp ((op o).tgt n) c) t t' m k m' k' (val (R o n) c p) : ℂ) :=
  elem Φ ok (holdsAll Φ o) n ht ht' c p hm hk hm' hk'

end {ns}
""")
    out[base] = "\n".join(b)
    return out, len(chunks)


def root(x):
    return math.copysign(math.sqrt(abs(x)), x)


def tables(l, terms, ops):
    """shellops_<x>.json (kind "shellops_ls"), values R; l = 2 only"""
    N = 4 * l + 2
    for n in range(N + 1):
        assert all(c[3] == 1 for c in terms[n]), "alpha"
    states = {str(n): [list(c[:3]) for c in terms[n]] for n in range(N + 1)}
    conv = ("The atomic shell d^n of LS coupling (hexpr R37): tables/lf/shellops_d.json (kind \"shellops_ls\"), "
            "tools/gen_lsn.py from tools/lsn.py (shell(2)) with the signs of cfp_d.json (docs/SHELL_ENGINE.md, section 23, "
            "item 5: 10 terms change sign). Labels [v, 2S, 2L]: seniority, doubled S, doubled L; [v, 2S, 2L] fixes every "
            "term of d^n (n = 0..10).\n"
            "Normalization. R: <S MS L ML| T^(kS kL)_(muS muL) |S' MS' L' ML'> = <kL muL L' ML'|L ML> <kS muS S' MS'|S MS> R "
            "(docs/SHELL_ENGINE.md, section 23; the operator first in both Clebsch-Gordan coefficients). cfp_d.json has "
            "R_cfp = sqrt((2S + 1)(2L + 1)) R of a+ (n <= 7); they agree exactly (checks/check_lsd.py).\n"
            "Operators: C = a+ (ranks 1/2, l), A = a~ with a~_(m s) = (-1)^(l - m + 1/2 - s) a_(-m, -s), and the coupled "
            "products CA, CC, AA of two, X on the left, (X Y)^(kS kL)_(muS muL) = sum <kSX muSX kSY muSY|kS muS> "
            "<kLX muLX kLY muLY|kL muL> X Y (standard Clebsch-Gordan coefficients); ranks doubled, '2kS', '2kL'. "
            "Operators that vanish identically are left out.\n"
            "Kernel certificate: LeanFS/TabLSD.lean, `LSKer.LSD.main` (LeanFS/LSKer.lean, LSRed.lean): the reduced elements "
            "of a+ satisfy the relations of creation operators, checked on the terms alone with 6j symbols; so the terms "
            "exist as orthonormal states in every Fock space of the 10 spin orbitals, and every component of every operator "
            "of this table has between them the matrix elements above with these R. The certificate is in the standard "
            "basis of the orbitals; the real basis of the harmonics is reached by docs/SHELL_ENGINE.md, section 24, item 1. "
            "The label v is a name: the certificate is about S, L and the numbers, not about v. "
            "Every number is exact (value_ssq = sign times the square).")
    els, olist = [], []
    for o, (nm, (kS, kL), dn, X) in enumerate(ops):
        olist.append({"op": nm, "inner": [], "2kS": kS, "2kL": kL, "dn": dn})
        for (n, c, p), x in sorted(X.items()):
            els.append({"o": o, "bra": [n + dn] + list(c[:3]), "ket": [n] + list(p[:3]),
                        "value": root(x), "value_ssq": str(x)})
    return {"format": "leanfs-table/1", "kind": "shellops_ls", "name": "d shell operators",
            "description": "reduced elements of a+, a~ and their coupled products of two inside the shell d^n "
                           "(n = 0..10); operator on the left; values R",
            "convention": conv, "generator": "tools/gen_lsn.py", "contract": "shell-contract/1",
            "lean": ["LSRed", "LSKer", "TabLSD"],
            "shell": {"group": "SO(3) x SU(2)", "l": l, "s": "1/2", "cfp": "cfp_d.json"},
            "labels": ["v", "2S", "2L"], "states": states, "ops": olist, "elements": els}


def write(out):
    for name, text in out.items():
        with open(os.path.join(ROOT, "LeanFS", name + ".lean"), "w", encoding="utf-8", newline="\n") as f:
            f.write(text)


def main(args):
    l = int(args[0])
    terms, R = shell(l)
    N = 4 * l + 2
    for n in range(N + 1):
        assert sum(lsn.dim(t) for t in terms[n]) == math.comb(2 * (2 * l + 1), n)
        assert len({t[:3] for t in terms[n]}) == len(terms[n])
    ops = ops_of(l, terms, R)
    cnt = relations(l, terms, ops[0][3], ops[1][3])
    product_sums(l, terms, ops)
    print(f"l = {l}: terms {[len(terms[n]) for n in range(N + 1)]}, operators {len(ops)}, "
          f"elements {sum(len(z[3]) for z in ops)}, products in the relations {cnt}, 6j symbols {len(jn.memo)}")
    if "--tables" in args and l == 2:
        t = tables(l, terms, ops)
        path = os.path.join(ROOT, "tables", "lf", "shellops_d.json")
        LF.dump(t, path)
        print(f"shellops_d.json: {len(t['ops'])} operators, {len(t['elements'])} elements, {os.path.getsize(path) // 1024} kB")
    if "--lean" in args:
        only = None
        if "--only" in args:
            only = args[args.index("--only") + 1:]
        out, nch = lean(l, terms, ops, only)
        write(out)
        print(sorted(out), nch)


if __name__ == "__main__":
    main(sys.argv[1:])
