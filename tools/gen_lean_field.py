"""The kernel-certificate library over two more fields (v1.8.0), copied from the one over Q(sqrt2, sqrt3, sqrt5, i).

    python tools/gen_lean_field.py [--check]

The tables of the five-fold groups (C5v, D5, D5h, D5d and their double groups) need sin 72 deg = sqrt(10 + 2 sqrt5)/4,
and the double group of D4d needs cos 22.5 deg = sqrt(2 + sqrt2)/2. Neither lies in Q(sqrt2, sqrt3, sqrt5, i), the
field of LeanFS/TabCertQ.lean and of the 64 crystallographic tables; neither kind of table needs sqrt3. This script
writes the same definitions and soundness lemmas over the towers

    K5 = Z[sqrt2][sqrt5][sqrt r5][i],  r5 = 10 + 2 sqrt5      (four levels, as TabCertQ)
    K8 = Z[sqrt2][sqrt r8][i],         r8 = 2 + sqrt2          (three levels)

whose level sqrt r has a radicand in the level below (`V.Ops.liftV`, `V.Model.succV`, added here; the radicand is
an `irreducible_def`, so that the elaborator does not evaluate it inside the types):

  LeanFS/TabCertK5.lean, TabFaithK5, TabChiRowK5, TabSixRowK5, TabPentK5   (namespaces TabCertK5, TabPentK5)
  LeanFS/TabCertK8.lean, TabFaithK8, TabChiRowK8, TabSixRowK8, TabPentK8   (namespaces TabCertK8, TabPentK8)

from LeanFS/TabCertQ.lean, TabFaith, TabChiRow, TabSixRow, TabPent. Every replacement must match exactly once
(else the script stops), so a change of the sources cannot slip past it; the modules over Q and their 64 tables
are not touched. `--check` compares the files with what the script writes now. The tables over K5, K8 are written
by tools/gen_lean_tabq.py --field=K5 / --field=K8. Standard library only.
"""
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEAN = os.path.join(ROOT, "LeanFS")
FQ = "`ℤ[√2, √3, √5, i]`"
NOTE = "(written by `tools/gen_lean_field.py` from `LeanFS/{src}.lean`; do not edit)"
HELPERS = ("TabFaith", "TabChiRow", "TabSixRow", "TabPent")


class Fail(Exception):
    pass


def sub(s, a, b, what):
    if s.count(a) != 1:
        raise Fail(f"{what}: {a[:60]!r} occurs {s.count(a)} times")
    return s.replace(a, b)


LIFTV = """/-- `a + b √r` over the ring of `o`, for an element `r` of that ring (the radicand need not be an integer). -/
def Ops.liftV (o : Ops) (r : V) : Ops where
  lit x := V.mk (o.lit x) V.z
  neg := liftNeg o.neg
  add := liftAdd o.add
  mul := liftMul o.add o.mul r
  eq := liftEq o.eq

/-- One more quadratic extension, by the square root of `r' = den r`. -/
theorem Model.succV {o : Ops} {R : Type} [CommRing R] {den : V → R} (h : Model o R den) (r : V) (r' : R)
    (hr : den r = r') : Model (o.liftV r) (QuadraticAlgebra R r' 0) (denS den r') where
  z := by ext <;> simp [denS, h.z]
  lit x := by ext <;> simp [Ops.liftV, denS, h.lit, h.z]
  neg u := by
    cases u <;> simp only [Ops.liftV, liftNeg] <;> ext <;> simp [denS, h.neg, h.z]
  add u v := by
    cases u <;> cases v <;> simp only [Ops.liftV, liftAdd] <;> ext <;> simp [denS, h.add, h.z]
  mul u v := by
    subst hr
    cases u <;> cases v <;> simp only [Ops.liftV, liftMul] <;> ext <;>
      simp [denS, h.add, h.mul, h.z]
    ring
  eq u v := by
    cases u <;> cases v <;> simp only [Ops.liftV, liftEq] <;>
      simp [denS, h.eq, h.z, QuadraticAlgebra.ext_iff]

end V"""

TOWER_TOP_Q = """/-- `ℤ[√2]`. -/
abbrev Q1 := QuadraticAlgebra ℤ (2 : ℤ) 0
/-- `ℤ[√2, √3]`. -/
abbrev Q2 := QuadraticAlgebra Q1 ((3 : ℤ) : Q1) 0
/-- `ℤ[√2, √3, √5]`. -/
abbrev Q3 := QuadraticAlgebra Q2 ((5 : ℤ) : Q2) 0
/-- `ℤ[√2, √3, √5, i]`. -/
abbrev Zq := QuadraticAlgebra Q3 ((-1 : ℤ) : Q3) 0

"""

TOWER_Q = """/-- The operations of `ℤ[√2, √3, √5]`. -/
def O3 : V.Ops := ((V.Ops.base.lift 2).lift 3).lift 5

/-- The operations of `Zq = ℤ[√2, √3, √5, i]`. -/
def OQ : V.Ops := O3.lift (-1)

/-- The element of `ℤ[√2, √3, √5]`. -/
def d3 : V → Q3 := V.denS (V.denS (V.denS V.val ((2 : ℤ) : ℤ)) ((3 : ℤ) : Q1)) ((5 : ℤ) : Q2)

/-- The element of `Zq`. -/
def dq : V → Zq := V.denS d3 ((-1 : ℤ) : Q3)

theorem mq3 : V.Model O3 Q3 d3 := ((V.Model.base.succ 2).succ 3).succ 5

theorem mq : V.Model OQ Zq dq := mq3.succ (-1)"""

TERM_Q = ("/-- `c √(2^b₀ 3^b₁ 5^b₂) i^b₃` for the bits `b` of `m` (outermost bit first in `bs`). -/",
          "/-- One term: `t m c = c √(2^b₀ 3^b₁ 5^b₂) i^b₃`, `m = b₀ + 2 b₁ + 4 b₂ + 8 b₃`. -/\n"
          "def t (m : ℕ) (c : ℤ) : V := tm [m.testBit 3, m.testBit 2, m.testBit 1, m.testBit 0] c")

FIELDS = {
    "K5": dict(
        name="`ℤ[√2, √5, √(10 + 2√5), i]`",
        need="`sin 72° = √(10 + 2√5)/4` (the five-fold groups `C₅ᵥ`, `D₅`, `D₅ₕ`, `D₅d` and their double groups)",
        levels="`Q2 = ℤ[√2, √5]`, `Q3 = Q2[√r5]` with `r5 = 10 + 2√5` (`R5`, `d2_r5`), `Zq = Q3[i]`",
        bits="`√2, √5, √r5, i`",
        top="""/-- `ℤ[√2]`. -/
abbrev Q1 := QuadraticAlgebra ℤ (2 : ℤ) 0
/-- `ℤ[√2, √5]`. -/
abbrev Q2 := QuadraticAlgebra Q1 ((5 : ℤ) : Q1) 0

""",
        tower="""/-- The operations of `ℤ[√2, √5]`. -/
def O2 : V.Ops := (V.Ops.base.lift 2).lift 5

/-- The element of `ℤ[√2, √5]`. -/
def d2 : V → Q2 := V.denS (V.denS V.val ((2 : ℤ) : ℤ)) ((5 : ℤ) : Q1)

theorem mq2 : V.Model O2 Q2 d2 := (V.Model.base.succ 2).succ 5

/-- `r5 = 10 + 2√5` as a sparse element of `ℤ[√2, √5]`: the square of `4 sin 72°`. -/
def r5 : V := V.p (V.p (V.n 10) V.z) (V.p (V.n 2) V.z)

/-- `10 + 2√5` in `ℤ[√2, √5]`. -/
irreducible_def R5 : Q2 := ⟨10, 2⟩

theorem d2_r5 : d2 r5 = R5 := by
  rw [R5_def]; rfl

/-- `ℤ[√2, √5, √r5]`. -/
abbrev Q3 := QuadraticAlgebra Q2 R5 0

/-- `ℤ[√2, √5, √r5, i]`. -/
abbrev Zq := QuadraticAlgebra Q3 ((-1 : ℤ) : Q3) 0

/-- The operations of `ℤ[√2, √5, √r5]`. -/
def O3 : V.Ops := O2.liftV r5

/-- The operations of `Zq = ℤ[√2, √5, √r5, i]`. -/
def OQ : V.Ops := O3.lift (-1)

/-- The element of `ℤ[√2, √5, √r5]`. -/
def d3 : V → Q3 := V.denS d2 R5

/-- The element of `Zq`. -/
def dq : V → Zq := V.denS d3 ((-1 : ℤ) : Q3)

theorem mq3 : V.Model O3 Q3 d3 := mq2.succV r5 R5 d2_r5

theorem mq : V.Model OQ Zq dq := mq3.succ (-1)""",
        rest=[],
        term=("/-- `c √2^b₀ √5^b₁ √r5^b₂ i^b₃` for the bits `b` of `m` (outermost bit first in `bs`). -/",
              "/-- One term: `t m c = c √2^b₀ √5^b₁ √r5^b₂ i^b₃`, `m = b₀ + 2 b₁ + 4 b₂ + 8 b₃`. -/\n"
              "def t (m : ℕ) (c : ℤ) : V := tm [m.testBit 3, m.testBit 2, m.testBit 1, m.testBit 0] c")),
    "K8": dict(
        name="`ℤ[√2, √(2 + √2), i]`",
        need="`cos 22.5° = √(2 + √2)/2` (the double group of `D₄d`)",
        levels="`Q1 = ℤ[√2]`, `Q2 = Q1[√r8]` with `r8 = 2 + √2` (`R8`, `d1_r8`), `Zq = Q2[i]`",
        bits="`√2, √r8, i`",
        top="""/-- `ℤ[√2]`. -/
abbrev Q1 := QuadraticAlgebra ℤ (2 : ℤ) 0

""",
        tower="""/-- The operations of `ℤ[√2]`. -/
def O1 : V.Ops := V.Ops.base.lift 2

/-- The element of `ℤ[√2]`. -/
def d1 : V → Q1 := V.denS V.val ((2 : ℤ) : ℤ)

theorem mq1 : V.Model O1 Q1 d1 := V.Model.base.succ 2

/-- `r8 = 2 + √2` as a sparse element of `ℤ[√2]`: the square of `2 cos 22.5°`. -/
def r8 : V := V.p (V.n 2) (V.n 1)

/-- `2 + √2` in `ℤ[√2]`. -/
irreducible_def R8 : Q1 := ⟨2, 1⟩

theorem d1_r8 : d1 r8 = R8 := by
  rw [R8_def]; rfl

/-- `ℤ[√2, √r8]`. -/
abbrev Q2 := QuadraticAlgebra Q1 R8 0

/-- `ℤ[√2, √r8, i]`. -/
abbrev Zq := QuadraticAlgebra Q2 ((-1 : ℤ) : Q2) 0

/-- The operations of `ℤ[√2, √r8]`. -/
def O2 : V.Ops := O1.liftV r8

/-- The operations of `Zq = ℤ[√2, √r8, i]`. -/
def OQ : V.Ops := O2.lift (-1)

/-- The element of `ℤ[√2, √r8]`. -/
def d2 : V → Q2 := V.denS d1 R8

/-- The element of `Zq`. -/
def dq : V → Zq := V.denS d2 ((-1 : ℤ) : Q2)

theorem mq2 : V.Model O2 Q2 d2 := mq1.succV r8 R8 d1_r8

theorem mq : V.Model OQ Zq dq := mq2.succ (-1)""",
        rest=[("def cjV (u : V) : V := V.mk (V.fst u) (O3.neg (V.snd u))",
               "def cjV (u : V) : V := V.mk (V.fst u) (O2.neg (V.snd u))"),
              ("V.fst_mk, V.snd_mk, mq3.neg]", "V.fst_mk, V.snd_mk, mq2.neg]"),
              ("(noTors_succ (noTors_succ (noTors_succ (noTors_succ noTors_int)))",
               "(noTors_succ (noTors_succ (noTors_succ noTors_int))")],
        term=("/-- `c √2^b₀ √r8^b₁ i^b₂` for the bits `b` of `m` (outermost bit first in `bs`). -/",
              "/-- One term: `t m c = c √2^b₀ √r8^b₁ i^b₂`, `m = b₀ + 2 b₁ + 4 b₂`. -/\n"
              "def t (m : ℕ) (c : ℤ) : V := tm [m.testBit 2, m.testBit 1, m.testBit 0] c")),
}


def head(k, F):
    return ("/-!\n# Kernel certificates for the coupling tables over " + F["name"] + "\n\n"
            + NOTE.format(src="TabCertQ") + "\n\n"
            "The same definitions and soundness lemmas as `TabCertQ`, over another tower, for the tables whose numbers\n"
            "need " + F["need"] + ", which is not in `ℚ(√2, √3, √5, i)`.\n\n"
            "* The level `√r` has a radicand `r` in the level below: `V.Ops.liftV` and `V.Model.succV` (as\n"
            "  `V.Ops.lift`, `V.Model.succ`, with an element `r : V` in place of an integer). The tower: " + F["levels"]
            + ";\n  `mq : Model OQ Zq dq` as before.\n"
            "* Complex conjugation is that of the top level, as in `TabCertQ`. A term `t m c` is `c` times the monomial\n"
            "  of the bits of `m`: " + F["bits"] + ".\n"
            "* The tables over `ℤ[√2, √3, √5, i]` stay with `TabCertQ`; the modules over this tower are those of\n"
            "  `tools/gen_lean_tabq.py --field=" + k + "`.\n-/")


def make_cert(k):
    F = FIELDS[k]
    s = open(os.path.join(LEAN, "TabCertQ.lean"), encoding="utf-8").read()
    w = f"TabCertQ.lean -> TabCert{k}"
    i, j = s.index("/-!\n# Kernel certificates"), s.index("-/\n") + 2
    s = s[:i] + "HEADER" + s[j:]
    s = sub(s, TOWER_TOP_Q, F["top"], w)
    s = sub(s, "\nend V\n", "\n" + LIFTV + "\n", w)
    s = sub(s, TOWER_Q, F["tower"], w)
    for a, b in F["rest"]:
        s = sub(s, a, b, w)
    s = sub(s, TERM_Q[0], F["term"][0], w)
    s = sub(s, TERM_Q[1], F["term"][1], w)
    s = re.sub(r"\bTabCertQ\b", f"TabCert{k}", s)
    if FQ in s or "√5, i]" in s.replace(F["name"], ""):
        raise Fail(f"{w}: a mention of the old field is left")
    return sub(s, "HEADER", head(k, F), w)


def make_helper(k, src):
    F = FIELDS[k]
    s = open(os.path.join(LEAN, f"{src}.lean"), encoding="utf-8").read()
    w = f"{src}.lean -> {src}{k}"
    s = s.replace(FQ, F["name"])
    s = re.sub(r"\bTabCertQ\b", f"TabCert{k}", s)
    s = re.sub(r"\bTab(Pent|SixRow|ChiRow|Faith)\b", r"Tab\g<1>" + k, s)
    if FQ in s or "√3, √5, i]" in s:
        raise Fail(f"{w}: a mention of the old field is left")
    i = s.index("/-!\n# ")
    j = s.index("\n", i + 4)
    return s[:j] + "\n\n" + NOTE.format(src=src) + s[j:]


def files():
    out = {}
    for k in FIELDS:
        out[f"TabCert{k}.lean"] = (make_cert, k)
        for h in HELPERS:
            out[f"{h}{k}.lean"] = (make_helper, k, h)
    return out


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    check = "--check" in sys.argv
    bad = 0
    for fn, (f, *a) in files().items():
        try:
            txt = f(*a)
        except Fail as e:
            print("FAIL", e)
            sys.exit(1)
        p = os.path.join(LEAN, fn)
        if check:
            ok = os.path.exists(p) and open(p, encoding="utf-8").read() == txt
            print(("ok  " if ok else "DIFF") + f" LeanFS/{fn}")
            bad += not ok
        else:
            with open(p, "w", encoding="utf-8", newline="\n") as fh:
                fh.write(txt)
            print(f"wrote LeanFS/{fn} ({txt.count(chr(10))} lines)")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
