import LeanFS.TabBranch
import LeanFS.TabD4hData
import LeanFS.TabC4vData
import LeanFS.TabBrD2d_D2

/-!
# The branching `D4h ⊃ C4v` (table `branch_D4h_C4v.json`, generated)

Written by `tools/gen_lean_branch.py`; do not edit. The numbers are those of the table: `emb h` the element of
`D4h` that is the element `h` of `C4v`, `b<x>_<a>` the matrix of the branch `a` of irrep `x` times the
scale `1`. Irreps of `D4h`: `0` = A1g, `1` = A2g, `2` = Eg, `3` = B1g, `4` = B2g, `5` = A1u, `6` = A2u, `7` = Eu, `8` = B1u, `9` = B2u; of `C4v`: `0` = A1, `1` = E, `2` = B1, `3` = B2, `4` = A2.
* `emb_mul`, `emb_inj` : `emb` is an injective homomorphism;
* `br_<x>` : the branches of irrep `x` intertwine, are isometries, orthogonal to each other, and complete;
* `fac_<x>_<y>_<z>` : each coupling of the group, between the adapted bases, as a combination of the couplings of
  the subgroup; the numbers are the factors of the table times `1`.
(It imports `TabBrD2d_D2` only so that the tables are built one after another.)
-/

namespace TabCertQ.BrD4h_C4v

open TabCertQ

set_option maxRecDepth 100000

def embT : BT ℕ := BT.nd (BT.nd (BT.nd (BT.lf (0)) (BT.lf (13))) (BT.nd (BT.lf (15)) (BT.lf (6)))) (BT.nd (BT.nd (BT.lf (1)) (BT.lf (12))) (BT.nd (BT.lf (3)) (BT.lf (10))))

def emb (h : Fin 8) : Fin 16 := ⟨embT.get h % 16, Nat.mod_lt _ (by decide)⟩

theorem emb_ok : embCheck D4h.mul C4v.mul emb = true := by decide +kernel
theorem emb_mul : ∀ g h, emb (C4v.mul g h) = D4h.mul (emb g) (emb h) := emb_mul_of_check emb_ok
theorem emb_inj : Function.Injective emb := emb_inj_of_check emb_ok

/-- A1g ⊃ A1. -/
def b0_0 : MV 1 1 := ![![t 0 1]]
/-- A2g ⊃ A2. -/
def b1_0 : MV 1 1 := ![![t 0 1]]
/-- Eg ⊃ E. -/
def b2_0 : MV 2 2 := ![![V.z, t 0 (-1)], ![t 0 1, V.z]]
/-- B1g ⊃ B1. -/
def b3_0 : MV 1 1 := ![![t 0 1]]
/-- B2g ⊃ B2. -/
def b4_0 : MV 1 1 := ![![t 0 1]]
/-- A1u ⊃ A2. -/
def b5_0 : MV 1 1 := ![![t 0 1]]
/-- A2u ⊃ A1. -/
def b6_0 : MV 1 1 := ![![t 0 1]]
/-- Eu ⊃ E. -/
def b7_0 : MV 2 2 := ![![t 0 1, V.z], ![V.z, t 0 1]]
/-- B1u ⊃ B2. -/
def b8_0 : MV 1 1 := ![![t 0 1]]
/-- B2u ⊃ B1. -/
def b9_0 : MV 1 1 := ![![t 0 1]]

theorem br_0 :
    (∀ h, (2 : ℤ) • (Mof (D4h.r0 (emb h)) * Mof b0_0) = (2 : ℤ) • (Mof b0_0 * Mof (C4v.r0 h))) ∧
    adj (Mof b0_0) * Mof b0_0 = (1 : ℤ) • 1 ∧
    Mof b0_0 * adj (Mof b0_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b0_0 (adjW b0_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_1 :
    (∀ h, (2 : ℤ) • (Mof (D4h.r1 (emb h)) * Mof b1_0) = (2 : ℤ) • (Mof b1_0 * Mof (C4v.r4 h))) ∧
    adj (Mof b1_0) * Mof b1_0 = (1 : ℤ) • 1 ∧
    Mof b1_0 * adj (Mof b1_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b1_0 (adjW b1_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_2 :
    (∀ h, (2 : ℤ) • (Mof (D4h.r2 (emb h)) * Mof b2_0) = (2 : ℤ) • (Mof b2_0 * Mof (C4v.r1 h))) ∧
    adj (Mof b2_0) * Mof b2_0 = (1 : ℤ) • 1 ∧
    Mof b2_0 * adj (Mof b2_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b2_0 (adjW b2_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_3 :
    (∀ h, (2 : ℤ) • (Mof (D4h.r3 (emb h)) * Mof b3_0) = (2 : ℤ) • (Mof b3_0 * Mof (C4v.r2 h))) ∧
    adj (Mof b3_0) * Mof b3_0 = (1 : ℤ) • 1 ∧
    Mof b3_0 * adj (Mof b3_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b3_0 (adjW b3_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_4 :
    (∀ h, (2 : ℤ) • (Mof (D4h.r4 (emb h)) * Mof b4_0) = (2 : ℤ) • (Mof b4_0 * Mof (C4v.r3 h))) ∧
    adj (Mof b4_0) * Mof b4_0 = (1 : ℤ) • 1 ∧
    Mof b4_0 * adj (Mof b4_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b4_0 (adjW b4_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_5 :
    (∀ h, (2 : ℤ) • (Mof (D4h.r5 (emb h)) * Mof b5_0) = (2 : ℤ) • (Mof b5_0 * Mof (C4v.r4 h))) ∧
    adj (Mof b5_0) * Mof b5_0 = (1 : ℤ) • 1 ∧
    Mof b5_0 * adj (Mof b5_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b5_0 (adjW b5_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_6 :
    (∀ h, (2 : ℤ) • (Mof (D4h.r6 (emb h)) * Mof b6_0) = (2 : ℤ) • (Mof b6_0 * Mof (C4v.r0 h))) ∧
    adj (Mof b6_0) * Mof b6_0 = (1 : ℤ) • 1 ∧
    Mof b6_0 * adj (Mof b6_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b6_0 (adjW b6_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_7 :
    (∀ h, (2 : ℤ) • (Mof (D4h.r7 (emb h)) * Mof b7_0) = (2 : ℤ) • (Mof b7_0 * Mof (C4v.r1 h))) ∧
    adj (Mof b7_0) * Mof b7_0 = (1 : ℤ) • 1 ∧
    Mof b7_0 * adj (Mof b7_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b7_0 (adjW b7_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_8 :
    (∀ h, (2 : ℤ) • (Mof (D4h.r8 (emb h)) * Mof b8_0) = (2 : ℤ) • (Mof b8_0 * Mof (C4v.r3 h))) ∧
    adj (Mof b8_0) * Mof b8_0 = (1 : ℤ) • 1 ∧
    Mof b8_0 * adj (Mof b8_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b8_0 (adjW b8_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_9 :
    (∀ h, (2 : ℤ) • (Mof (D4h.r9 (emb h)) * Mof b9_0) = (2 : ℤ) • (Mof b9_0 * Mof (C4v.r2 h))) ∧
    adj (Mof b9_0) * Mof b9_0 = (1 : ℤ) • 1 ∧
    Mof b9_0 * adj (Mof b9_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b9_0 (adjW b9_0)) (B := scW 1 oneW) (by decide +kernel)⟩

/-- A1g ⊗ A1g → A1g. -/
theorem fac_0_0_0 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b0_0)) * (Mof D4h.c0_0_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 1, C4v.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1g ⊗ A2g → A2g. -/
theorem fac_0_1_1 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b1_0)) * (Mof D4h.c0_1_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 1, C4v.c0_4_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1g ⊗ Eg → Eg. -/
theorem fac_0_2_2 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b2_0)) * (Mof D4h.c0_2_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 1, C4v.c0_1_1)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1g ⊗ B1g → B1g. -/
theorem fac_0_3_3 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b3_0)) * (Mof D4h.c0_3_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 1, C4v.c0_2_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1g ⊗ B2g → B2g. -/
theorem fac_0_4_4 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b4_0)) * (Mof D4h.c0_4_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 1, C4v.c0_3_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1g ⊗ A1u → A1u. -/
theorem fac_0_5_5 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b5_0)) * (Mof D4h.c0_5_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 1, C4v.c0_4_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1g ⊗ A2u → A2u. -/
theorem fac_0_6_6 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b6_0)) * (Mof D4h.c0_6_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 1, C4v.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1g ⊗ Eu → Eu. -/
theorem fac_0_7_7 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b7_0)) * (Mof D4h.c0_7_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 1, C4v.c0_1_1)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1g ⊗ B1u → B1u. -/
theorem fac_0_8_8 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b8_0)) * (Mof D4h.c0_8_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 1, C4v.c0_3_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1g ⊗ B2u → B2u. -/
theorem fac_0_9_9 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b9_0)) * (Mof D4h.c0_9_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 1, C4v.c0_2_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ A1g → A2g. -/
theorem fac_1_0_1 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b0_0)) * (Mof D4h.c1_0_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 1, C4v.c4_0_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ A2g → A1g. -/
theorem fac_1_1_0 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof D4h.c1_1_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 1, C4v.c4_4_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ Eg → Eg. -/
theorem fac_1_2_2 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b2_0)) * (Mof D4h.c1_2_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 1, C4v.c4_1_1)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ B1g → B2g. -/
theorem fac_1_3_4 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b3_0)) * (Mof D4h.c1_3_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 1, C4v.c4_2_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ B2g → B1g. -/
theorem fac_1_4_3 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b4_0)) * (Mof D4h.c1_4_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 1, C4v.c4_3_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ A1u → A2u. -/
theorem fac_1_5_6 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b5_0)) * (Mof D4h.c1_5_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 1, C4v.c4_4_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ A2u → A1u. -/
theorem fac_1_6_5 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b6_0)) * (Mof D4h.c1_6_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 1, C4v.c4_0_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ Eu → Eu. -/
theorem fac_1_7_7 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b7_0)) * (Mof D4h.c1_7_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 1, C4v.c4_1_1)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ B1u → B2u. -/
theorem fac_1_8_9 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b8_0)) * (Mof D4h.c1_8_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 1, C4v.c4_3_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ B2u → B1u. -/
theorem fac_1_9_8 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b9_0)) * (Mof D4h.c1_9_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 1, C4v.c4_2_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ A1g → Eg. -/
theorem fac_2_0_2 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b0_0)) * (Mof D4h.c2_0_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 1, C4v.c1_0_1)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ A2g → Eg. -/
theorem fac_2_1_2 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_0)) * (Mof D4h.c2_1_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 1, C4v.c1_4_1)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ Eg → A1g. -/
theorem fac_2_2_0 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_0)) * (Mof D4h.c2_2_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 1, C4v.c1_1_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ Eg → A2g. -/
theorem fac_2_2_1 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_0)) * (Mof D4h.c2_2_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 1, C4v.c1_1_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ Eg → B1g. -/
theorem fac_2_2_3 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_0)) * (Mof D4h.c2_2_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 (-1), C4v.c1_1_2)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ Eg → B2g. -/
theorem fac_2_2_4 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_0)) * (Mof D4h.c2_2_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 (-1), C4v.c1_1_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ B1g → Eg. -/
theorem fac_2_3_2 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b3_0)) * (Mof D4h.c2_3_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 (-1), C4v.c1_2_1)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ B2g → Eg. -/
theorem fac_2_4_2 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b4_0)) * (Mof D4h.c2_4_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 (-1), C4v.c1_3_1)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ A1u → Eu. -/
theorem fac_2_5_7 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b5_0)) * (Mof D4h.c2_5_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 (-1), C4v.c1_4_1)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ A2u → Eu. -/
theorem fac_2_6_7 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b6_0)) * (Mof D4h.c2_6_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 1, C4v.c1_0_1)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ Eu → A1u. -/
theorem fac_2_7_5 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b7_0)) * (Mof D4h.c2_7_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 1, C4v.c1_1_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ Eu → A2u. -/
theorem fac_2_7_6 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b7_0)) * (Mof D4h.c2_7_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 (-1), C4v.c1_1_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ Eu → B1u. -/
theorem fac_2_7_8 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b7_0)) * (Mof D4h.c2_7_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 (-1), C4v.c1_1_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ Eu → B2u. -/
theorem fac_2_7_9 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b7_0)) * (Mof D4h.c2_7_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 1, C4v.c1_1_2)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ B1u → Eu. -/
theorem fac_2_8_7 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b8_0)) * (Mof D4h.c2_8_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 (-1), C4v.c1_3_1)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ B2u → Eu. -/
theorem fac_2_9_7 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b9_0)) * (Mof D4h.c2_9_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 1, C4v.c1_2_1)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1g ⊗ A1g → B1g. -/
theorem fac_3_0_3 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b0_0)) * (Mof D4h.c3_0_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 1, C4v.c2_0_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1g ⊗ A2g → B2g. -/
theorem fac_3_1_4 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_0)) * (Mof D4h.c3_1_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 1, C4v.c2_4_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1g ⊗ Eg → Eg. -/
theorem fac_3_2_2 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b2_0)) * (Mof D4h.c3_2_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 (-1), C4v.c2_1_1)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1g ⊗ B1g → A1g. -/
theorem fac_3_3_0 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_0)) * (Mof D4h.c3_3_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 1, C4v.c2_2_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1g ⊗ B2g → A2g. -/
theorem fac_3_4_1 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b4_0)) * (Mof D4h.c3_4_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 1, C4v.c2_3_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1g ⊗ A1u → B1u. -/
theorem fac_3_5_8 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b5_0)) * (Mof D4h.c3_5_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 1, C4v.c2_4_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1g ⊗ A2u → B2u. -/
theorem fac_3_6_9 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b6_0)) * (Mof D4h.c3_6_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 1, C4v.c2_0_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1g ⊗ Eu → Eu. -/
theorem fac_3_7_7 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b7_0)) * (Mof D4h.c3_7_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 1, C4v.c2_1_1)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1g ⊗ B1u → A1u. -/
theorem fac_3_8_5 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b8_0)) * (Mof D4h.c3_8_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 1, C4v.c2_3_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1g ⊗ B2u → A2u. -/
theorem fac_3_9_6 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b9_0)) * (Mof D4h.c3_9_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 1, C4v.c2_2_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2g ⊗ A1g → B2g. -/
theorem fac_4_0_4 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b0_0)) * (Mof D4h.c4_0_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 1, C4v.c3_0_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2g ⊗ A2g → B1g. -/
theorem fac_4_1_3 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b1_0)) * (Mof D4h.c4_1_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 1, C4v.c3_4_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2g ⊗ Eg → Eg. -/
theorem fac_4_2_2 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b2_0)) * (Mof D4h.c4_2_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 (-1), C4v.c3_1_1)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2g ⊗ B1g → A2g. -/
theorem fac_4_3_1 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b3_0)) * (Mof D4h.c4_3_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 1, C4v.c3_2_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2g ⊗ B2g → A1g. -/
theorem fac_4_4_0 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b4_0)) * (Mof D4h.c4_4_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 1, C4v.c3_3_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2g ⊗ A1u → B2u. -/
theorem fac_4_5_9 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b5_0)) * (Mof D4h.c4_5_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 1, C4v.c3_4_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2g ⊗ A2u → B1u. -/
theorem fac_4_6_8 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b6_0)) * (Mof D4h.c4_6_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 1, C4v.c3_0_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2g ⊗ Eu → Eu. -/
theorem fac_4_7_7 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b7_0)) * (Mof D4h.c4_7_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 1, C4v.c3_1_1)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2g ⊗ B1u → A2u. -/
theorem fac_4_8_6 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b8_0)) * (Mof D4h.c4_8_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 1, C4v.c3_3_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2g ⊗ B2u → A1u. -/
theorem fac_4_9_5 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b9_0)) * (Mof D4h.c4_9_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 1, C4v.c3_2_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ A1g → A1u. -/
theorem fac_5_0_5 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b0_0)) * (Mof D4h.c5_0_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 1, C4v.c4_0_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ A2g → A2u. -/
theorem fac_5_1_6 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b1_0)) * (Mof D4h.c5_1_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 1, C4v.c4_4_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ Eg → Eu. -/
theorem fac_5_2_7 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b2_0)) * (Mof D4h.c5_2_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 (-1), C4v.c4_1_1)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ B1g → B1u. -/
theorem fac_5_3_8 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b3_0)) * (Mof D4h.c5_3_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 1, C4v.c4_2_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ B2g → B2u. -/
theorem fac_5_4_9 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b4_0)) * (Mof D4h.c5_4_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 1, C4v.c4_3_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ A1u → A1g. -/
theorem fac_5_5_0 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b5_0)) * (Mof D4h.c5_5_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 1, C4v.c4_4_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ A2u → A2g. -/
theorem fac_5_6_1 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b6_0)) * (Mof D4h.c5_6_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 1, C4v.c4_0_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ Eu → Eg. -/
theorem fac_5_7_2 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b7_0)) * (Mof D4h.c5_7_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 1, C4v.c4_1_1)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ B1u → B1g. -/
theorem fac_5_8_3 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b8_0)) * (Mof D4h.c5_8_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 1, C4v.c4_3_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ B2u → B2g. -/
theorem fac_5_9_4 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b9_0)) * (Mof D4h.c5_9_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 1, C4v.c4_2_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ A1g → A2u. -/
theorem fac_6_0_6 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b0_0)) * (Mof D4h.c6_0_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 1, C4v.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ A2g → A1u. -/
theorem fac_6_1_5 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b1_0)) * (Mof D4h.c6_1_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 1, C4v.c0_4_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ Eg → Eu. -/
theorem fac_6_2_7 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b2_0)) * (Mof D4h.c6_2_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 1, C4v.c0_1_1)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ B1g → B2u. -/
theorem fac_6_3_9 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b3_0)) * (Mof D4h.c6_3_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 1, C4v.c0_2_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ B2g → B1u. -/
theorem fac_6_4_8 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b4_0)) * (Mof D4h.c6_4_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 1, C4v.c0_3_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ A1u → A2g. -/
theorem fac_6_5_1 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b5_0)) * (Mof D4h.c6_5_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 1, C4v.c0_4_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ A2u → A1g. -/
theorem fac_6_6_0 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b6_0)) * (Mof D4h.c6_6_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 1, C4v.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ Eu → Eg. -/
theorem fac_6_7_2 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b7_0)) * (Mof D4h.c6_7_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 (-1), C4v.c0_1_1)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ B1u → B2g. -/
theorem fac_6_8_4 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b8_0)) * (Mof D4h.c6_8_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 1, C4v.c0_3_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ B2u → B1g. -/
theorem fac_6_9_3 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b9_0)) * (Mof D4h.c6_9_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 1, C4v.c0_2_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ A1g → Eu. -/
theorem fac_7_0_7 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b0_0)) * (Mof D4h.c7_0_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 1, C4v.c1_0_1)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ A2g → Eu. -/
theorem fac_7_1_7 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b1_0)) * (Mof D4h.c7_1_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 1, C4v.c1_4_1)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ Eg → A1u. -/
theorem fac_7_2_5 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b2_0)) * (Mof D4h.c7_2_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 (-1), C4v.c1_1_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ Eg → A2u. -/
theorem fac_7_2_6 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b2_0)) * (Mof D4h.c7_2_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 1, C4v.c1_1_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ Eg → B1u. -/
theorem fac_7_2_8 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b2_0)) * (Mof D4h.c7_2_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 (-1), C4v.c1_1_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ Eg → B2u. -/
theorem fac_7_2_9 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b2_0)) * (Mof D4h.c7_2_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 1, C4v.c1_1_2)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ B1g → Eu. -/
theorem fac_7_3_7 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b3_0)) * (Mof D4h.c7_3_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 1, C4v.c1_2_1)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ B2g → Eu. -/
theorem fac_7_4_7 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b4_0)) * (Mof D4h.c7_4_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 1, C4v.c1_3_1)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ A1u → Eg. -/
theorem fac_7_5_2 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b5_0)) * (Mof D4h.c7_5_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 1, C4v.c1_4_1)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ A2u → Eg. -/
theorem fac_7_6_2 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b6_0)) * (Mof D4h.c7_6_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 (-1), C4v.c1_0_1)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ Eu → A1g. -/
theorem fac_7_7_0 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b7_0)) * (Mof D4h.c7_7_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 1, C4v.c1_1_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ Eu → A2g. -/
theorem fac_7_7_1 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b7_0)) * (Mof D4h.c7_7_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 1, C4v.c1_1_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ Eu → B1g. -/
theorem fac_7_7_3 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b7_0)) * (Mof D4h.c7_7_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 1, C4v.c1_1_2)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ Eu → B2g. -/
theorem fac_7_7_4 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b7_0)) * (Mof D4h.c7_7_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 1, C4v.c1_1_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ B1u → Eg. -/
theorem fac_7_8_2 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b8_0)) * (Mof D4h.c7_8_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 (-1), C4v.c1_3_1)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ B2u → Eg. -/
theorem fac_7_9_2 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b9_0)) * (Mof D4h.c7_9_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 1, C4v.c1_2_1)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1u ⊗ A1g → B1u. -/
theorem fac_8_0_8 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b0_0)) * (Mof D4h.c8_0_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 1, C4v.c3_0_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1u ⊗ A2g → B2u. -/
theorem fac_8_1_9 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b1_0)) * (Mof D4h.c8_1_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 1, C4v.c3_4_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1u ⊗ Eg → Eu. -/
theorem fac_8_2_7 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b2_0)) * (Mof D4h.c8_2_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 (-1), C4v.c3_1_1)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1u ⊗ B1g → A1u. -/
theorem fac_8_3_5 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b3_0)) * (Mof D4h.c8_3_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 1, C4v.c3_2_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1u ⊗ B2g → A2u. -/
theorem fac_8_4_6 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b4_0)) * (Mof D4h.c8_4_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 1, C4v.c3_3_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1u ⊗ A1u → B1g. -/
theorem fac_8_5_3 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b5_0)) * (Mof D4h.c8_5_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 1, C4v.c3_4_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1u ⊗ A2u → B2g. -/
theorem fac_8_6_4 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b6_0)) * (Mof D4h.c8_6_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 1, C4v.c3_0_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1u ⊗ Eu → Eg. -/
theorem fac_8_7_2 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b7_0)) * (Mof D4h.c8_7_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 (-1), C4v.c3_1_1)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1u ⊗ B1u → A1g. -/
theorem fac_8_8_0 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b8_0)) * (Mof D4h.c8_8_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 1, C4v.c3_3_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1u ⊗ B2u → A2g. -/
theorem fac_8_9_1 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b9_0)) * (Mof D4h.c8_9_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 1, C4v.c3_2_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2u ⊗ A1g → B2u. -/
theorem fac_9_0_9 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b0_0)) * (Mof D4h.c9_0_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 1, C4v.c2_0_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2u ⊗ A2g → B1u. -/
theorem fac_9_1_8 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b1_0)) * (Mof D4h.c9_1_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 1, C4v.c2_4_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2u ⊗ Eg → Eu. -/
theorem fac_9_2_7 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b2_0)) * (Mof D4h.c9_2_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 1, C4v.c2_1_1)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2u ⊗ B1g → A2u. -/
theorem fac_9_3_6 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b3_0)) * (Mof D4h.c9_3_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 1, C4v.c2_2_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2u ⊗ B2g → A1u. -/
theorem fac_9_4_5 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b4_0)) * (Mof D4h.c9_4_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 1, C4v.c2_3_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2u ⊗ A1u → B2g. -/
theorem fac_9_5_4 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b5_0)) * (Mof D4h.c9_5_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 1, C4v.c2_4_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2u ⊗ A2u → B1g. -/
theorem fac_9_6_3 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b6_0)) * (Mof D4h.c9_6_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 1, C4v.c2_0_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2u ⊗ Eu → Eg. -/
theorem fac_9_7_2 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b7_0)) * (Mof D4h.c9_7_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 1, C4v.c2_1_1)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2u ⊗ B1u → A2g. -/
theorem fac_9_8_1 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b8_0)) * (Mof D4h.c9_8_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 1, C4v.c2_3_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2u ⊗ B2u → A1g. -/
theorem fac_9_9_0 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b9_0)) * (Mof D4h.c9_9_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 1, C4v.c2_2_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)

end TabCertQ.BrD4h_C4v
