import LeanFS.TabBranch
import LeanFS.TabD4StarQData
import LeanFS.TabC4StarData
import LeanFS.TabBrD6_D2Star

/-!
# The branching `D4* ⊃ C4*` (table `branch_D4_C4_double.json`, generated)

Written by `tools/gen_lean_branch.py`; do not edit. The numbers are those of the table: `emb h` the element of
`D4*` that is the element `h` of `C4*`, `b<x>_<a>` the matrix of the branch `a` of irrep `x` times the
scale `2`. Irreps of `D4*`: `0` = A1, `1` = A2, `2` = E, `3` = B1, `4` = B2, `5` = E1/2, `6` = E3/2; of `C4*`: `0` = A, `1` = E(2), `2` = E(1), `3` = B, `4` = A1/2(2), `5` = A1/2(1), `6` = A3/2(2), `7` = A3/2(1).
* `emb_mul`, `emb_inj` : `emb` is an injective homomorphism;
* `br_<x>` : the branches of irrep `x` intertwine, are isometries, orthogonal to each other, and complete;
* `fac_<x>_<y>_<z>` : each coupling of the group, between the adapted bases, as a combination of the couplings of
  the subgroup; the numbers are the factors of the table times `2`.
(It imports `TabBrD6_D2Star` only so that the tables are built one after another.)
-/

namespace TabCertQ.BrD4_C4Star

open TabCertQ

set_option maxRecDepth 100000

def embT : BT ℕ := BT.nd (BT.nd (BT.nd (BT.lf (0)) (BT.lf (6))) (BT.nd (BT.lf (3)) (BT.lf (13)))) (BT.nd (BT.nd (BT.lf (1)) (BT.lf (9))) (BT.nd (BT.lf (7)) (BT.lf (15))))

def emb (h : Fin 8) : Fin 16 := ⟨embT.get h % 16, Nat.mod_lt _ (by decide)⟩

theorem emb_ok : embCheck D4StarQ.mul C4Star.mul emb = true := by decide +kernel
theorem emb_mul : ∀ g h, emb (C4Star.mul g h) = D4StarQ.mul (emb g) (emb h) := emb_mul_of_check emb_ok
theorem emb_inj : Function.Injective emb := emb_inj_of_check emb_ok

/-- A1 ⊃ A. -/
def b0_0 : MV 1 1 := ![![t 0 2]]
/-- A2 ⊃ A. -/
def b1_0 : MV 1 1 := ![![t 0 2]]
/-- E ⊃ E(2). -/
def b2_0 : MV 2 1 := ![![t 1 1], ![t 9 1]]
/-- E ⊃ E(1). -/
def b2_1 : MV 2 1 := ![![t 1 1], ![t 9 (-1)]]
/-- B1 ⊃ B. -/
def b3_0 : MV 1 1 := ![![t 0 2]]
/-- B2 ⊃ B. -/
def b4_0 : MV 1 1 := ![![t 0 2]]
/-- E1/2 ⊃ A1/2(2). -/
def b5_0 : MV 2 1 := ![![t 0 2], ![V.z]]
/-- E1/2 ⊃ A1/2(1). -/
def b5_1 : MV 2 1 := ![![V.z], ![t 0 2]]
/-- E3/2 ⊃ A3/2(2). -/
def b6_0 : MV 2 1 := ![![t 0 2], ![V.z]]
/-- E3/2 ⊃ A3/2(1). -/
def b6_1 : MV 2 1 := ![![V.z], ![t 0 2]]

theorem br_0 :
    (∀ h, (2 : ℤ) • (Mof (D4StarQ.r0 (emb h)) * Mof b0_0) = (2 : ℤ) • (Mof b0_0 * Mof (C4Star.r0 h))) ∧
    adj (Mof b0_0) * Mof b0_0 = (4 : ℤ) • 1 ∧
    Mof b0_0 * adj (Mof b0_0) = (4 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b0_0 (adjW b0_0)) (B := scW 4 oneW) (by decide +kernel)⟩
theorem br_1 :
    (∀ h, (2 : ℤ) • (Mof (D4StarQ.r1 (emb h)) * Mof b1_0) = (2 : ℤ) • (Mof b1_0 * Mof (C4Star.r0 h))) ∧
    adj (Mof b1_0) * Mof b1_0 = (4 : ℤ) • 1 ∧
    Mof b1_0 * adj (Mof b1_0) = (4 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b1_0 (adjW b1_0)) (B := scW 4 oneW) (by decide +kernel)⟩
theorem br_2 :
    (∀ h, (2 : ℤ) • (Mof (D4StarQ.r2 (emb h)) * Mof b2_0) = (2 : ℤ) • (Mof b2_0 * Mof (C4Star.r1 h))) ∧
    (∀ h, (2 : ℤ) • (Mof (D4StarQ.r2 (emb h)) * Mof b2_1) = (2 : ℤ) • (Mof b2_1 * Mof (C4Star.r2 h))) ∧
    adj (Mof b2_0) * Mof b2_0 = (4 : ℤ) • 1 ∧
    adj (Mof b2_0) * Mof b2_1 = 0 ∧
    adj (Mof b2_1) * Mof b2_1 = (4 : ℤ) • 1 ∧
    Mof b2_0 * adj (Mof b2_0) + Mof b2_1 * adj (Mof b2_1) = (4 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    adj_mul_zero_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := addW (mmW b2_0 (adjW b2_0)) (mmW b2_1 (adjW b2_1))) (B := scW 4 oneW) (by decide +kernel)⟩
theorem br_3 :
    (∀ h, (2 : ℤ) • (Mof (D4StarQ.r3 (emb h)) * Mof b3_0) = (2 : ℤ) • (Mof b3_0 * Mof (C4Star.r3 h))) ∧
    adj (Mof b3_0) * Mof b3_0 = (4 : ℤ) • 1 ∧
    Mof b3_0 * adj (Mof b3_0) = (4 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b3_0 (adjW b3_0)) (B := scW 4 oneW) (by decide +kernel)⟩
theorem br_4 :
    (∀ h, (2 : ℤ) • (Mof (D4StarQ.r4 (emb h)) * Mof b4_0) = (2 : ℤ) • (Mof b4_0 * Mof (C4Star.r3 h))) ∧
    adj (Mof b4_0) * Mof b4_0 = (4 : ℤ) • 1 ∧
    Mof b4_0 * adj (Mof b4_0) = (4 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b4_0 (adjW b4_0)) (B := scW 4 oneW) (by decide +kernel)⟩
theorem br_5 :
    (∀ h, (2 : ℤ) • (Mof (D4StarQ.r5 (emb h)) * Mof b5_0) = (2 : ℤ) • (Mof b5_0 * Mof (C4Star.r4 h))) ∧
    (∀ h, (2 : ℤ) • (Mof (D4StarQ.r5 (emb h)) * Mof b5_1) = (2 : ℤ) • (Mof b5_1 * Mof (C4Star.r5 h))) ∧
    adj (Mof b5_0) * Mof b5_0 = (4 : ℤ) • 1 ∧
    adj (Mof b5_0) * Mof b5_1 = 0 ∧
    adj (Mof b5_1) * Mof b5_1 = (4 : ℤ) • 1 ∧
    Mof b5_0 * adj (Mof b5_0) + Mof b5_1 * adj (Mof b5_1) = (4 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    adj_mul_zero_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := addW (mmW b5_0 (adjW b5_0)) (mmW b5_1 (adjW b5_1))) (B := scW 4 oneW) (by decide +kernel)⟩
theorem br_6 :
    (∀ h, (2 : ℤ) • (Mof (D4StarQ.r6 (emb h)) * Mof b6_0) = (2 : ℤ) • (Mof b6_0 * Mof (C4Star.r6 h))) ∧
    (∀ h, (2 : ℤ) • (Mof (D4StarQ.r6 (emb h)) * Mof b6_1) = (2 : ℤ) • (Mof b6_1 * Mof (C4Star.r7 h))) ∧
    adj (Mof b6_0) * Mof b6_0 = (4 : ℤ) • 1 ∧
    adj (Mof b6_0) * Mof b6_1 = 0 ∧
    adj (Mof b6_1) * Mof b6_1 = (4 : ℤ) • 1 ∧
    Mof b6_0 * adj (Mof b6_0) + Mof b6_1 * adj (Mof b6_1) = (4 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    adj_mul_zero_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := addW (mmW b6_0 (adjW b6_0)) (mmW b6_1 (adjW b6_1))) (B := scW 4 oneW) (by decide +kernel)⟩

/-- A1 ⊗ A1 → A1. -/
theorem fac_0_0_0 :
    (4 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b0_0)) * (Mof D4StarQ.c0_0_0 * Mof b0_0)) = (16 : ℤ) • (([(t 0 2, C4Star.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1 ⊗ A2 → A2. -/
theorem fac_0_1_1 :
    (4 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b1_0)) * (Mof D4StarQ.c0_1_1 * Mof b1_0)) = (16 : ℤ) • (([(t 0 2, C4Star.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1 ⊗ E → E. -/
theorem fac_0_2_2 :
    (4 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b2_0)) * (Mof D4StarQ.c0_2_2 * Mof b2_0)) = (16 : ℤ) • (([(t 0 2, C4Star.c0_1_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b2_1)) * (Mof D4StarQ.c0_2_2 * Mof b2_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b2_0)) * (Mof D4StarQ.c0_2_2 * Mof b2_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b2_1)) * (Mof D4StarQ.c0_2_2 * Mof b2_1)) = (16 : ℤ) • (([(t 0 2, C4Star.c0_2_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- A1 ⊗ B1 → B1. -/
theorem fac_0_3_3 :
    (4 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b3_0)) * (Mof D4StarQ.c0_3_3 * Mof b3_0)) = (16 : ℤ) • (([(t 0 2, C4Star.c0_3_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1 ⊗ B2 → B2. -/
theorem fac_0_4_4 :
    (4 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b4_0)) * (Mof D4StarQ.c0_4_4 * Mof b4_0)) = (16 : ℤ) • (([(t 0 2, C4Star.c0_3_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1 ⊗ E1/2 → E1/2. -/
theorem fac_0_5_5 :
    (4 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b5_0)) * (Mof D4StarQ.c0_5_5 * Mof b5_0)) = (16 : ℤ) • (([(t 0 2, C4Star.c0_4_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b5_1)) * (Mof D4StarQ.c0_5_5 * Mof b5_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b5_0)) * (Mof D4StarQ.c0_5_5 * Mof b5_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b5_1)) * (Mof D4StarQ.c0_5_5 * Mof b5_1)) = (16 : ℤ) • (([(t 0 2, C4Star.c0_5_5)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- A1 ⊗ E3/2 → E3/2. -/
theorem fac_0_6_6 :
    (4 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b6_0)) * (Mof D4StarQ.c0_6_6 * Mof b6_0)) = (16 : ℤ) • (([(t 0 2, C4Star.c0_6_6)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b6_1)) * (Mof D4StarQ.c0_6_6 * Mof b6_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b6_0)) * (Mof D4StarQ.c0_6_6 * Mof b6_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b6_1)) * (Mof D4StarQ.c0_6_6 * Mof b6_1)) = (16 : ℤ) • (([(t 0 2, C4Star.c0_7_7)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- A2 ⊗ A1 → A2. -/
theorem fac_1_0_1 :
    (4 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b0_0)) * (Mof D4StarQ.c1_0_1 * Mof b1_0)) = (16 : ℤ) • (([(t 0 2, C4Star.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2 ⊗ A2 → A1. -/
theorem fac_1_1_0 :
    (4 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof D4StarQ.c1_1_0 * Mof b0_0)) = (16 : ℤ) • (([(t 0 2, C4Star.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2 ⊗ E → E. -/
theorem fac_1_2_2 :
    (4 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b2_0)) * (Mof D4StarQ.c1_2_2 * Mof b2_0)) = (16 : ℤ) • (([(t 8 (-2), C4Star.c0_1_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b2_1)) * (Mof D4StarQ.c1_2_2 * Mof b2_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b2_0)) * (Mof D4StarQ.c1_2_2 * Mof b2_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b2_1)) * (Mof D4StarQ.c1_2_2 * Mof b2_1)) = (16 : ℤ) • (([(t 8 2, C4Star.c0_2_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- A2 ⊗ B1 → B2. -/
theorem fac_1_3_4 :
    (4 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b3_0)) * (Mof D4StarQ.c1_3_4 * Mof b4_0)) = (16 : ℤ) • (([(t 0 2, C4Star.c0_3_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2 ⊗ B2 → B1. -/
theorem fac_1_4_3 :
    (4 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b4_0)) * (Mof D4StarQ.c1_4_3 * Mof b3_0)) = (16 : ℤ) • (([(t 0 2, C4Star.c0_3_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2 ⊗ E1/2 → E1/2. -/
theorem fac_1_5_5 :
    (4 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b5_0)) * (Mof D4StarQ.c1_5_5 * Mof b5_0)) = (16 : ℤ) • (([(t 8 2, C4Star.c0_4_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b5_1)) * (Mof D4StarQ.c1_5_5 * Mof b5_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b5_0)) * (Mof D4StarQ.c1_5_5 * Mof b5_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b5_1)) * (Mof D4StarQ.c1_5_5 * Mof b5_1)) = (16 : ℤ) • (([(t 8 (-2), C4Star.c0_5_5)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- A2 ⊗ E3/2 → E3/2. -/
theorem fac_1_6_6 :
    (4 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b6_0)) * (Mof D4StarQ.c1_6_6 * Mof b6_0)) = (16 : ℤ) • (([(t 8 2, C4Star.c0_6_6)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b6_1)) * (Mof D4StarQ.c1_6_6 * Mof b6_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b6_0)) * (Mof D4StarQ.c1_6_6 * Mof b6_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b6_1)) * (Mof D4StarQ.c1_6_6 * Mof b6_1)) = (16 : ℤ) • (([(t 8 (-2), C4Star.c0_7_7)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ A1 → E. -/
theorem fac_2_0_2 :
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b0_0)) * (Mof D4StarQ.c2_0_2 * Mof b2_0)) = (16 : ℤ) • (([(t 0 2, C4Star.c1_0_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b0_0)) * (Mof D4StarQ.c2_0_2 * Mof b2_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b0_0)) * (Mof D4StarQ.c2_0_2 * Mof b2_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b0_0)) * (Mof D4StarQ.c2_0_2 * Mof b2_1)) = (16 : ℤ) • (([(t 0 2, C4Star.c2_0_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ A2 → E. -/
theorem fac_2_1_2 :
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_0)) * (Mof D4StarQ.c2_1_2 * Mof b2_0)) = (16 : ℤ) • (([(t 8 (-2), C4Star.c1_0_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b1_0)) * (Mof D4StarQ.c2_1_2 * Mof b2_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_0)) * (Mof D4StarQ.c2_1_2 * Mof b2_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b1_0)) * (Mof D4StarQ.c2_1_2 * Mof b2_1)) = (16 : ℤ) • (([(t 8 2, C4Star.c2_0_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ E → A1. -/
theorem fac_2_2_0 :
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_0)) * (Mof D4StarQ.c2_2_0 * Mof b0_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_1)) * (Mof D4StarQ.c2_2_0 * Mof b0_0)) = (16 : ℤ) • (([(t 1 1, C4Star.c1_2_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b2_0)) * (Mof D4StarQ.c2_2_0 * Mof b0_0)) = (16 : ℤ) • (([(t 1 1, C4Star.c2_1_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b2_1)) * (Mof D4StarQ.c2_2_0 * Mof b0_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ E → A2. -/
theorem fac_2_2_1 :
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_0)) * (Mof D4StarQ.c2_2_1 * Mof b1_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_1)) * (Mof D4StarQ.c2_2_1 * Mof b1_0)) = (16 : ℤ) • (([(t 9 1, C4Star.c1_2_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b2_0)) * (Mof D4StarQ.c2_2_1 * Mof b1_0)) = (16 : ℤ) • (([(t 9 (-1), C4Star.c2_1_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b2_1)) * (Mof D4StarQ.c2_2_1 * Mof b1_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ E → B1. -/
theorem fac_2_2_3 :
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_0)) * (Mof D4StarQ.c2_2_3 * Mof b3_0)) = (16 : ℤ) • (([(t 1 1, C4Star.c1_1_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_1)) * (Mof D4StarQ.c2_2_3 * Mof b3_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b2_0)) * (Mof D4StarQ.c2_2_3 * Mof b3_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b2_1)) * (Mof D4StarQ.c2_2_3 * Mof b3_0)) = (16 : ℤ) • (([(t 1 1, C4Star.c2_2_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ E → B2. -/
theorem fac_2_2_4 :
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_0)) * (Mof D4StarQ.c2_2_4 * Mof b4_0)) = (16 : ℤ) • (([(t 9 (-1), C4Star.c1_1_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_1)) * (Mof D4StarQ.c2_2_4 * Mof b4_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b2_0)) * (Mof D4StarQ.c2_2_4 * Mof b4_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b2_1)) * (Mof D4StarQ.c2_2_4 * Mof b4_0)) = (16 : ℤ) • (([(t 9 1, C4Star.c2_2_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ B1 → E. -/
theorem fac_2_3_2 :
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b3_0)) * (Mof D4StarQ.c2_3_2 * Mof b2_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b3_0)) * (Mof D4StarQ.c2_3_2 * Mof b2_0)) = (16 : ℤ) • (([(t 0 2, C4Star.c2_3_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b3_0)) * (Mof D4StarQ.c2_3_2 * Mof b2_1)) = (16 : ℤ) • (([(t 0 2, C4Star.c1_3_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b3_0)) * (Mof D4StarQ.c2_3_2 * Mof b2_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ B2 → E. -/
theorem fac_2_4_2 :
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b4_0)) * (Mof D4StarQ.c2_4_2 * Mof b2_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b4_0)) * (Mof D4StarQ.c2_4_2 * Mof b2_0)) = (16 : ℤ) • (([(t 8 2, C4Star.c2_3_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b4_0)) * (Mof D4StarQ.c2_4_2 * Mof b2_1)) = (16 : ℤ) • (([(t 8 (-2), C4Star.c1_3_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b4_0)) * (Mof D4StarQ.c2_4_2 * Mof b2_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ E1/2 → E1/2. -/
theorem fac_2_5_5 :
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b5_0)) * (Mof D4StarQ.c2_5_5 * Mof b5_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b5_1)) * (Mof D4StarQ.c2_5_5 * Mof b5_0)) = (16 : ℤ) • (([(t 8 2, C4Star.c1_5_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b5_0)) * (Mof D4StarQ.c2_5_5 * Mof b5_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b5_1)) * (Mof D4StarQ.c2_5_5 * Mof b5_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b5_0)) * (Mof D4StarQ.c2_5_5 * Mof b5_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b5_1)) * (Mof D4StarQ.c2_5_5 * Mof b5_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b5_0)) * (Mof D4StarQ.c2_5_5 * Mof b5_1)) = (16 : ℤ) • (([(t 8 2, C4Star.c2_4_5)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b5_1)) * (Mof D4StarQ.c2_5_5 * Mof b5_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ E1/2 → E3/2. -/
theorem fac_2_5_6 :
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b5_0)) * (Mof D4StarQ.c2_5_6 * Mof b6_0)) = (16 : ℤ) • (([(t 8 2, C4Star.c1_4_6)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b5_1)) * (Mof D4StarQ.c2_5_6 * Mof b6_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b5_0)) * (Mof D4StarQ.c2_5_6 * Mof b6_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b5_1)) * (Mof D4StarQ.c2_5_6 * Mof b6_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b5_0)) * (Mof D4StarQ.c2_5_6 * Mof b6_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b5_1)) * (Mof D4StarQ.c2_5_6 * Mof b6_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b5_0)) * (Mof D4StarQ.c2_5_6 * Mof b6_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b5_1)) * (Mof D4StarQ.c2_5_6 * Mof b6_1)) = (16 : ℤ) • (([(t 8 (-2), C4Star.c2_5_7)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ E3/2 → E1/2. -/
theorem fac_2_6_5 :
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b6_0)) * (Mof D4StarQ.c2_6_5 * Mof b5_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b6_1)) * (Mof D4StarQ.c2_6_5 * Mof b5_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b6_0)) * (Mof D4StarQ.c2_6_5 * Mof b5_0)) = (16 : ℤ) • (([(t 8 2, C4Star.c2_6_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b6_1)) * (Mof D4StarQ.c2_6_5 * Mof b5_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b6_0)) * (Mof D4StarQ.c2_6_5 * Mof b5_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b6_1)) * (Mof D4StarQ.c2_6_5 * Mof b5_1)) = (16 : ℤ) • (([(t 8 (-2), C4Star.c1_7_5)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b6_0)) * (Mof D4StarQ.c2_6_5 * Mof b5_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b6_1)) * (Mof D4StarQ.c2_6_5 * Mof b5_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ E3/2 → E3/2. -/
theorem fac_2_6_6 :
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b6_0)) * (Mof D4StarQ.c2_6_6 * Mof b6_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b6_1)) * (Mof D4StarQ.c2_6_6 * Mof b6_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b6_0)) * (Mof D4StarQ.c2_6_6 * Mof b6_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b6_1)) * (Mof D4StarQ.c2_6_6 * Mof b6_0)) = (16 : ℤ) • (([(t 8 2, C4Star.c2_7_6)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b6_0)) * (Mof D4StarQ.c2_6_6 * Mof b6_1)) = (16 : ℤ) • (([(t 8 2, C4Star.c1_6_7)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b6_1)) * (Mof D4StarQ.c2_6_6 * Mof b6_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b6_0)) * (Mof D4StarQ.c2_6_6 * Mof b6_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b6_1)) * (Mof D4StarQ.c2_6_6 * Mof b6_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- B1 ⊗ A1 → B1. -/
theorem fac_3_0_3 :
    (4 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b0_0)) * (Mof D4StarQ.c3_0_3 * Mof b3_0)) = (16 : ℤ) • (([(t 0 2, C4Star.c3_0_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1 ⊗ A2 → B2. -/
theorem fac_3_1_4 :
    (4 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_0)) * (Mof D4StarQ.c3_1_4 * Mof b4_0)) = (16 : ℤ) • (([(t 0 2, C4Star.c3_0_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1 ⊗ E → E. -/
theorem fac_3_2_2 :
    (4 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b2_0)) * (Mof D4StarQ.c3_2_2 * Mof b2_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b2_1)) * (Mof D4StarQ.c3_2_2 * Mof b2_0)) = (16 : ℤ) • (([(t 0 2, C4Star.c3_2_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b2_0)) * (Mof D4StarQ.c3_2_2 * Mof b2_1)) = (16 : ℤ) • (([(t 0 2, C4Star.c3_1_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b2_1)) * (Mof D4StarQ.c3_2_2 * Mof b2_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- B1 ⊗ B1 → A1. -/
theorem fac_3_3_0 :
    (4 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_0)) * (Mof D4StarQ.c3_3_0 * Mof b0_0)) = (16 : ℤ) • (([(t 0 2, C4Star.c3_3_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1 ⊗ B2 → A2. -/
theorem fac_3_4_1 :
    (4 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b4_0)) * (Mof D4StarQ.c3_4_1 * Mof b1_0)) = (16 : ℤ) • (([(t 0 2, C4Star.c3_3_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1 ⊗ E1/2 → E3/2. -/
theorem fac_3_5_6 :
    (4 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b5_0)) * (Mof D4StarQ.c3_5_6 * Mof b6_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b5_1)) * (Mof D4StarQ.c3_5_6 * Mof b6_0)) = (16 : ℤ) • (([(t 0 2, C4Star.c3_5_6)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b5_0)) * (Mof D4StarQ.c3_5_6 * Mof b6_1)) = (16 : ℤ) • (([(t 0 (-2), C4Star.c3_4_7)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b5_1)) * (Mof D4StarQ.c3_5_6 * Mof b6_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- B1 ⊗ E3/2 → E1/2. -/
theorem fac_3_6_5 :
    (4 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b6_0)) * (Mof D4StarQ.c3_6_5 * Mof b5_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b6_1)) * (Mof D4StarQ.c3_6_5 * Mof b5_0)) = (16 : ℤ) • (([(t 0 2, C4Star.c3_7_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b6_0)) * (Mof D4StarQ.c3_6_5 * Mof b5_1)) = (16 : ℤ) • (([(t 0 (-2), C4Star.c3_6_5)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b6_1)) * (Mof D4StarQ.c3_6_5 * Mof b5_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- B2 ⊗ A1 → B2. -/
theorem fac_4_0_4 :
    (4 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b0_0)) * (Mof D4StarQ.c4_0_4 * Mof b4_0)) = (16 : ℤ) • (([(t 0 2, C4Star.c3_0_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2 ⊗ A2 → B1. -/
theorem fac_4_1_3 :
    (4 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b1_0)) * (Mof D4StarQ.c4_1_3 * Mof b3_0)) = (16 : ℤ) • (([(t 0 2, C4Star.c3_0_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2 ⊗ E → E. -/
theorem fac_4_2_2 :
    (4 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b2_0)) * (Mof D4StarQ.c4_2_2 * Mof b2_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b2_1)) * (Mof D4StarQ.c4_2_2 * Mof b2_0)) = (16 : ℤ) • (([(t 8 2, C4Star.c3_2_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b2_0)) * (Mof D4StarQ.c4_2_2 * Mof b2_1)) = (16 : ℤ) • (([(t 8 (-2), C4Star.c3_1_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b2_1)) * (Mof D4StarQ.c4_2_2 * Mof b2_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- B2 ⊗ B1 → A2. -/
theorem fac_4_3_1 :
    (4 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b3_0)) * (Mof D4StarQ.c4_3_1 * Mof b1_0)) = (16 : ℤ) • (([(t 0 2, C4Star.c3_3_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2 ⊗ B2 → A1. -/
theorem fac_4_4_0 :
    (4 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b4_0)) * (Mof D4StarQ.c4_4_0 * Mof b0_0)) = (16 : ℤ) • (([(t 0 2, C4Star.c3_3_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2 ⊗ E1/2 → E3/2. -/
theorem fac_4_5_6 :
    (4 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b5_0)) * (Mof D4StarQ.c4_5_6 * Mof b6_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b5_1)) * (Mof D4StarQ.c4_5_6 * Mof b6_0)) = (16 : ℤ) • (([(t 8 2, C4Star.c3_5_6)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b5_0)) * (Mof D4StarQ.c4_5_6 * Mof b6_1)) = (16 : ℤ) • (([(t 8 2, C4Star.c3_4_7)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b5_1)) * (Mof D4StarQ.c4_5_6 * Mof b6_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- B2 ⊗ E3/2 → E1/2. -/
theorem fac_4_6_5 :
    (4 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b6_0)) * (Mof D4StarQ.c4_6_5 * Mof b5_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b6_1)) * (Mof D4StarQ.c4_6_5 * Mof b5_0)) = (16 : ℤ) • (([(t 8 2, C4Star.c3_7_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b6_0)) * (Mof D4StarQ.c4_6_5 * Mof b5_1)) = (16 : ℤ) • (([(t 8 2, C4Star.c3_6_5)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b6_1)) * (Mof D4StarQ.c4_6_5 * Mof b5_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1/2 ⊗ A1 → E1/2. -/
theorem fac_5_0_5 :
    (4 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b0_0)) * (Mof D4StarQ.c5_0_5 * Mof b5_0)) = (16 : ℤ) • (([(t 0 2, C4Star.c4_0_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b5_1)) (adj (Mof b0_0)) * (Mof D4StarQ.c5_0_5 * Mof b5_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b0_0)) * (Mof D4StarQ.c5_0_5 * Mof b5_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b5_1)) (adj (Mof b0_0)) * (Mof D4StarQ.c5_0_5 * Mof b5_1)) = (16 : ℤ) • (([(t 0 2, C4Star.c5_0_5)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1/2 ⊗ A2 → E1/2. -/
theorem fac_5_1_5 :
    (4 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b1_0)) * (Mof D4StarQ.c5_1_5 * Mof b5_0)) = (16 : ℤ) • (([(t 8 2, C4Star.c4_0_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b5_1)) (adj (Mof b1_0)) * (Mof D4StarQ.c5_1_5 * Mof b5_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b1_0)) * (Mof D4StarQ.c5_1_5 * Mof b5_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b5_1)) (adj (Mof b1_0)) * (Mof D4StarQ.c5_1_5 * Mof b5_1)) = (16 : ℤ) • (([(t 8 (-2), C4Star.c5_0_5)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1/2 ⊗ E → E1/2. -/
theorem fac_5_2_5 :
    (4 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b2_0)) * (Mof D4StarQ.c5_2_5 * Mof b5_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b2_1)) * (Mof D4StarQ.c5_2_5 * Mof b5_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b5_1)) (adj (Mof b2_0)) * (Mof D4StarQ.c5_2_5 * Mof b5_0)) = (16 : ℤ) • (([(t 8 2, C4Star.c5_1_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b5_1)) (adj (Mof b2_1)) * (Mof D4StarQ.c5_2_5 * Mof b5_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b2_0)) * (Mof D4StarQ.c5_2_5 * Mof b5_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b2_1)) * (Mof D4StarQ.c5_2_5 * Mof b5_1)) = (16 : ℤ) • (([(t 8 2, C4Star.c4_2_5)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b5_1)) (adj (Mof b2_0)) * (Mof D4StarQ.c5_2_5 * Mof b5_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b5_1)) (adj (Mof b2_1)) * (Mof D4StarQ.c5_2_5 * Mof b5_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1/2 ⊗ E → E3/2. -/
theorem fac_5_2_6 :
    (4 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b2_0)) * (Mof D4StarQ.c5_2_6 * Mof b6_0)) = (16 : ℤ) • (([(t 8 2, C4Star.c4_1_6)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b2_1)) * (Mof D4StarQ.c5_2_6 * Mof b6_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b5_1)) (adj (Mof b2_0)) * (Mof D4StarQ.c5_2_6 * Mof b6_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b5_1)) (adj (Mof b2_1)) * (Mof D4StarQ.c5_2_6 * Mof b6_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b2_0)) * (Mof D4StarQ.c5_2_6 * Mof b6_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b2_1)) * (Mof D4StarQ.c5_2_6 * Mof b6_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b5_1)) (adj (Mof b2_0)) * (Mof D4StarQ.c5_2_6 * Mof b6_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b5_1)) (adj (Mof b2_1)) * (Mof D4StarQ.c5_2_6 * Mof b6_1)) = (16 : ℤ) • (([(t 8 (-2), C4Star.c5_2_7)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1/2 ⊗ B1 → E3/2. -/
theorem fac_5_3_6 :
    (4 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b3_0)) * (Mof D4StarQ.c5_3_6 * Mof b6_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b5_1)) (adj (Mof b3_0)) * (Mof D4StarQ.c5_3_6 * Mof b6_0)) = (16 : ℤ) • (([(t 0 2, C4Star.c5_3_6)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b3_0)) * (Mof D4StarQ.c5_3_6 * Mof b6_1)) = (16 : ℤ) • (([(t 0 (-2), C4Star.c4_3_7)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b5_1)) (adj (Mof b3_0)) * (Mof D4StarQ.c5_3_6 * Mof b6_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1/2 ⊗ B2 → E3/2. -/
theorem fac_5_4_6 :
    (4 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b4_0)) * (Mof D4StarQ.c5_4_6 * Mof b6_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b5_1)) (adj (Mof b4_0)) * (Mof D4StarQ.c5_4_6 * Mof b6_0)) = (16 : ℤ) • (([(t 8 2, C4Star.c5_3_6)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b4_0)) * (Mof D4StarQ.c5_4_6 * Mof b6_1)) = (16 : ℤ) • (([(t 8 2, C4Star.c4_3_7)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b5_1)) (adj (Mof b4_0)) * (Mof D4StarQ.c5_4_6 * Mof b6_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1/2 ⊗ E1/2 → A1. -/
theorem fac_5_5_0 :
    (4 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b5_0)) * (Mof D4StarQ.c5_5_0 * Mof b0_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b5_1)) * (Mof D4StarQ.c5_5_0 * Mof b0_0)) = (16 : ℤ) • (([(t 1 1, C4Star.c4_5_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b5_1)) (adj (Mof b5_0)) * (Mof D4StarQ.c5_5_0 * Mof b0_0)) = (16 : ℤ) • (([(t 1 (-1), C4Star.c5_4_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b5_1)) (adj (Mof b5_1)) * (Mof D4StarQ.c5_5_0 * Mof b0_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1/2 ⊗ E1/2 → A2. -/
theorem fac_5_5_1 :
    (4 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b5_0)) * (Mof D4StarQ.c5_5_1 * Mof b1_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b5_1)) * (Mof D4StarQ.c5_5_1 * Mof b1_0)) = (16 : ℤ) • (([(t 9 1, C4Star.c4_5_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b5_1)) (adj (Mof b5_0)) * (Mof D4StarQ.c5_5_1 * Mof b1_0)) = (16 : ℤ) • (([(t 9 1, C4Star.c5_4_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b5_1)) (adj (Mof b5_1)) * (Mof D4StarQ.c5_5_1 * Mof b1_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1/2 ⊗ E1/2 → E. -/
theorem fac_5_5_2 :
    (4 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b5_0)) * (Mof D4StarQ.c5_5_2 * Mof b2_0)) = (16 : ℤ) • (([(t 8 2, C4Star.c4_4_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b5_1)) * (Mof D4StarQ.c5_5_2 * Mof b2_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b5_1)) (adj (Mof b5_0)) * (Mof D4StarQ.c5_5_2 * Mof b2_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b5_1)) (adj (Mof b5_1)) * (Mof D4StarQ.c5_5_2 * Mof b2_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b5_0)) * (Mof D4StarQ.c5_5_2 * Mof b2_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b5_1)) * (Mof D4StarQ.c5_5_2 * Mof b2_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b5_1)) (adj (Mof b5_0)) * (Mof D4StarQ.c5_5_2 * Mof b2_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b5_1)) (adj (Mof b5_1)) * (Mof D4StarQ.c5_5_2 * Mof b2_1)) = (16 : ℤ) • (([(t 8 (-2), C4Star.c5_5_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1/2 ⊗ E3/2 → E. -/
theorem fac_5_6_2 :
    (4 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b6_0)) * (Mof D4StarQ.c5_6_2 * Mof b2_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b6_1)) * (Mof D4StarQ.c5_6_2 * Mof b2_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b5_1)) (adj (Mof b6_0)) * (Mof D4StarQ.c5_6_2 * Mof b2_0)) = (16 : ℤ) • (([(t 8 2, C4Star.c5_6_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b5_1)) (adj (Mof b6_1)) * (Mof D4StarQ.c5_6_2 * Mof b2_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b6_0)) * (Mof D4StarQ.c5_6_2 * Mof b2_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b6_1)) * (Mof D4StarQ.c5_6_2 * Mof b2_1)) = (16 : ℤ) • (([(t 8 2, C4Star.c4_7_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b5_1)) (adj (Mof b6_0)) * (Mof D4StarQ.c5_6_2 * Mof b2_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b5_1)) (adj (Mof b6_1)) * (Mof D4StarQ.c5_6_2 * Mof b2_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1/2 ⊗ E3/2 → B1. -/
theorem fac_5_6_3 :
    (4 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b6_0)) * (Mof D4StarQ.c5_6_3 * Mof b3_0)) = (16 : ℤ) • (([(t 1 1, C4Star.c4_6_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b6_1)) * (Mof D4StarQ.c5_6_3 * Mof b3_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b5_1)) (adj (Mof b6_0)) * (Mof D4StarQ.c5_6_3 * Mof b3_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b5_1)) (adj (Mof b6_1)) * (Mof D4StarQ.c5_6_3 * Mof b3_0)) = (16 : ℤ) • (([(t 1 1, C4Star.c5_7_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1/2 ⊗ E3/2 → B2. -/
theorem fac_5_6_4 :
    (4 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b6_0)) * (Mof D4StarQ.c5_6_4 * Mof b4_0)) = (16 : ℤ) • (([(t 9 1, C4Star.c4_6_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b6_1)) * (Mof D4StarQ.c5_6_4 * Mof b4_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b5_1)) (adj (Mof b6_0)) * (Mof D4StarQ.c5_6_4 * Mof b4_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b5_1)) (adj (Mof b6_1)) * (Mof D4StarQ.c5_6_4 * Mof b4_0)) = (16 : ℤ) • (([(t 9 (-1), C4Star.c5_7_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E3/2 ⊗ A1 → E3/2. -/
theorem fac_6_0_6 :
    (4 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b0_0)) * (Mof D4StarQ.c6_0_6 * Mof b6_0)) = (16 : ℤ) • (([(t 0 2, C4Star.c6_0_6)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b0_0)) * (Mof D4StarQ.c6_0_6 * Mof b6_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b0_0)) * (Mof D4StarQ.c6_0_6 * Mof b6_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b0_0)) * (Mof D4StarQ.c6_0_6 * Mof b6_1)) = (16 : ℤ) • (([(t 0 2, C4Star.c7_0_7)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E3/2 ⊗ A2 → E3/2. -/
theorem fac_6_1_6 :
    (4 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b1_0)) * (Mof D4StarQ.c6_1_6 * Mof b6_0)) = (16 : ℤ) • (([(t 8 2, C4Star.c6_0_6)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b1_0)) * (Mof D4StarQ.c6_1_6 * Mof b6_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b1_0)) * (Mof D4StarQ.c6_1_6 * Mof b6_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b1_0)) * (Mof D4StarQ.c6_1_6 * Mof b6_1)) = (16 : ℤ) • (([(t 8 (-2), C4Star.c7_0_7)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E3/2 ⊗ E → E1/2. -/
theorem fac_6_2_5 :
    (4 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b2_0)) * (Mof D4StarQ.c6_2_5 * Mof b5_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b2_1)) * (Mof D4StarQ.c6_2_5 * Mof b5_0)) = (16 : ℤ) • (([(t 8 2, C4Star.c6_2_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b2_0)) * (Mof D4StarQ.c6_2_5 * Mof b5_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b2_1)) * (Mof D4StarQ.c6_2_5 * Mof b5_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b2_0)) * (Mof D4StarQ.c6_2_5 * Mof b5_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b2_1)) * (Mof D4StarQ.c6_2_5 * Mof b5_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b2_0)) * (Mof D4StarQ.c6_2_5 * Mof b5_1)) = (16 : ℤ) • (([(t 8 (-2), C4Star.c7_1_5)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b2_1)) * (Mof D4StarQ.c6_2_5 * Mof b5_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E3/2 ⊗ E → E3/2. -/
theorem fac_6_2_6 :
    (4 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b2_0)) * (Mof D4StarQ.c6_2_6 * Mof b6_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b2_1)) * (Mof D4StarQ.c6_2_6 * Mof b6_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b2_0)) * (Mof D4StarQ.c6_2_6 * Mof b6_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b2_1)) * (Mof D4StarQ.c6_2_6 * Mof b6_0)) = (16 : ℤ) • (([(t 8 2, C4Star.c7_2_6)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b2_0)) * (Mof D4StarQ.c6_2_6 * Mof b6_1)) = (16 : ℤ) • (([(t 8 2, C4Star.c6_1_7)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b2_1)) * (Mof D4StarQ.c6_2_6 * Mof b6_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b2_0)) * (Mof D4StarQ.c6_2_6 * Mof b6_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b2_1)) * (Mof D4StarQ.c6_2_6 * Mof b6_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E3/2 ⊗ B1 → E1/2. -/
theorem fac_6_3_5 :
    (4 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b3_0)) * (Mof D4StarQ.c6_3_5 * Mof b5_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b3_0)) * (Mof D4StarQ.c6_3_5 * Mof b5_0)) = (16 : ℤ) • (([(t 0 2, C4Star.c7_3_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b3_0)) * (Mof D4StarQ.c6_3_5 * Mof b5_1)) = (16 : ℤ) • (([(t 0 (-2), C4Star.c6_3_5)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b3_0)) * (Mof D4StarQ.c6_3_5 * Mof b5_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E3/2 ⊗ B2 → E1/2. -/
theorem fac_6_4_5 :
    (4 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b4_0)) * (Mof D4StarQ.c6_4_5 * Mof b5_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b4_0)) * (Mof D4StarQ.c6_4_5 * Mof b5_0)) = (16 : ℤ) • (([(t 8 2, C4Star.c7_3_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b4_0)) * (Mof D4StarQ.c6_4_5 * Mof b5_1)) = (16 : ℤ) • (([(t 8 2, C4Star.c6_3_5)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b4_0)) * (Mof D4StarQ.c6_4_5 * Mof b5_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E3/2 ⊗ E1/2 → E. -/
theorem fac_6_5_2 :
    (4 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b5_0)) * (Mof D4StarQ.c6_5_2 * Mof b2_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b5_1)) * (Mof D4StarQ.c6_5_2 * Mof b2_0)) = (16 : ℤ) • (([(t 8 2, C4Star.c6_5_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b5_0)) * (Mof D4StarQ.c6_5_2 * Mof b2_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b5_1)) * (Mof D4StarQ.c6_5_2 * Mof b2_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b5_0)) * (Mof D4StarQ.c6_5_2 * Mof b2_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b5_1)) * (Mof D4StarQ.c6_5_2 * Mof b2_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b5_0)) * (Mof D4StarQ.c6_5_2 * Mof b2_1)) = (16 : ℤ) • (([(t 8 2, C4Star.c7_4_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b5_1)) * (Mof D4StarQ.c6_5_2 * Mof b2_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E3/2 ⊗ E1/2 → B1. -/
theorem fac_6_5_3 :
    (4 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b5_0)) * (Mof D4StarQ.c6_5_3 * Mof b3_0)) = (16 : ℤ) • (([(t 1 1, C4Star.c6_4_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b5_1)) * (Mof D4StarQ.c6_5_3 * Mof b3_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b5_0)) * (Mof D4StarQ.c6_5_3 * Mof b3_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b5_1)) * (Mof D4StarQ.c6_5_3 * Mof b3_0)) = (16 : ℤ) • (([(t 1 1, C4Star.c7_5_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E3/2 ⊗ E1/2 → B2. -/
theorem fac_6_5_4 :
    (4 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b5_0)) * (Mof D4StarQ.c6_5_4 * Mof b4_0)) = (16 : ℤ) • (([(t 9 1, C4Star.c6_4_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b5_1)) * (Mof D4StarQ.c6_5_4 * Mof b4_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b5_0)) * (Mof D4StarQ.c6_5_4 * Mof b4_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b5_1)) * (Mof D4StarQ.c6_5_4 * Mof b4_0)) = (16 : ℤ) • (([(t 9 (-1), C4Star.c7_5_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E3/2 ⊗ E3/2 → A1. -/
theorem fac_6_6_0 :
    (4 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b6_0)) * (Mof D4StarQ.c6_6_0 * Mof b0_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b6_1)) * (Mof D4StarQ.c6_6_0 * Mof b0_0)) = (16 : ℤ) • (([(t 1 1, C4Star.c6_7_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b6_0)) * (Mof D4StarQ.c6_6_0 * Mof b0_0)) = (16 : ℤ) • (([(t 1 (-1), C4Star.c7_6_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b6_1)) * (Mof D4StarQ.c6_6_0 * Mof b0_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E3/2 ⊗ E3/2 → A2. -/
theorem fac_6_6_1 :
    (4 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b6_0)) * (Mof D4StarQ.c6_6_1 * Mof b1_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b6_1)) * (Mof D4StarQ.c6_6_1 * Mof b1_0)) = (16 : ℤ) • (([(t 9 1, C4Star.c6_7_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b6_0)) * (Mof D4StarQ.c6_6_1 * Mof b1_0)) = (16 : ℤ) • (([(t 9 1, C4Star.c7_6_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b6_1)) * (Mof D4StarQ.c6_6_1 * Mof b1_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E3/2 ⊗ E3/2 → E. -/
theorem fac_6_6_2 :
    (4 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b6_0)) * (Mof D4StarQ.c6_6_2 * Mof b2_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b6_1)) * (Mof D4StarQ.c6_6_2 * Mof b2_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b6_0)) * (Mof D4StarQ.c6_6_2 * Mof b2_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b6_1)) * (Mof D4StarQ.c6_6_2 * Mof b2_0)) = (16 : ℤ) • (([(t 8 (-2), C4Star.c7_7_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b6_0)) * (Mof D4StarQ.c6_6_2 * Mof b2_1)) = (16 : ℤ) • (([(t 8 2, C4Star.c6_6_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b6_1)) * (Mof D4StarQ.c6_6_2 * Mof b2_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b6_0)) * (Mof D4StarQ.c6_6_2 * Mof b2_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b6_1)) * (Mof D4StarQ.c6_6_2 * Mof b2_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩

end TabCertQ.BrD4_C4Star
