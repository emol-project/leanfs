import LeanFS.TabBranch
import LeanFS.TabD6Data
import LeanFS.TabD2Data
import LeanFS.TabBrD6_D3

/-!
# The branching `D6 ⊃ D2` (table `branch_D6_D2.json`, generated)

Written by `tools/gen_lean_branch.py`; do not edit. The numbers are those of the table: `emb h` the element of
`D6` that is the element `h` of `D2`, `b<x>_<a>` the matrix of the branch `a` of irrep `x` times the
scale `1`. Irreps of `D6`: `0` = A1, `1` = A2, `2` = E1, `3` = E2, `4` = B1, `5` = B2; of `D2`: `0` = A, `1` = B1, `2` = B3, `3` = B2.
* `emb_mul`, `emb_inj` : `emb` is an injective homomorphism;
* `br_<x>` : the branches of irrep `x` intertwine, are isometries, orthogonal to each other, and complete;
* `fac_<x>_<y>_<z>` : each coupling of the group, between the adapted bases, as a combination of the couplings of
  the subgroup; the numbers are the factors of the table times `2`.
(It imports `TabBrD6_D3` only so that the tables are built one after another.)
-/

namespace TabCertQ.BrD6_D2

open TabCertQ

set_option maxRecDepth 100000

def embT : BT ℕ := BT.nd (BT.nd (BT.lf (0)) (BT.lf (2))) (BT.nd (BT.lf (6)) (BT.lf (11)))

def emb (h : Fin 4) : Fin 12 := ⟨embT.get h % 12, Nat.mod_lt _ (by decide)⟩

theorem emb_ok : embCheck D6.mul D2.mul emb = true := by decide +kernel
theorem emb_mul : ∀ g h, emb (D2.mul g h) = D6.mul (emb g) (emb h) := emb_mul_of_check emb_ok
theorem emb_inj : Function.Injective emb := emb_inj_of_check emb_ok

/-- A1 ⊃ A. -/
def b0_0 : MV 1 1 := ![![t 0 1]]
/-- A2 ⊃ B1. -/
def b1_0 : MV 1 1 := ![![t 0 1]]
/-- E1 ⊃ B3. -/
def b2_0 : MV 2 1 := ![![t 0 1], ![V.z]]
/-- E1 ⊃ B2. -/
def b2_1 : MV 2 1 := ![![V.z], ![t 0 1]]
/-- E2 ⊃ A. -/
def b3_0 : MV 2 1 := ![![t 0 1], ![V.z]]
/-- E2 ⊃ B1. -/
def b3_1 : MV 2 1 := ![![V.z], ![t 0 1]]
/-- B1 ⊃ B3. -/
def b4_0 : MV 1 1 := ![![t 0 1]]
/-- B2 ⊃ B2. -/
def b5_0 : MV 1 1 := ![![t 0 1]]

theorem br_0 :
    (∀ h, (1 : ℤ) • (Mof (D6.r0 (emb h)) * Mof b0_0) = (2 : ℤ) • (Mof b0_0 * Mof (D2.r0 h))) ∧
    adj (Mof b0_0) * Mof b0_0 = (1 : ℤ) • 1 ∧
    Mof b0_0 * adj (Mof b0_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b0_0 (adjW b0_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_1 :
    (∀ h, (1 : ℤ) • (Mof (D6.r1 (emb h)) * Mof b1_0) = (2 : ℤ) • (Mof b1_0 * Mof (D2.r1 h))) ∧
    adj (Mof b1_0) * Mof b1_0 = (1 : ℤ) • 1 ∧
    Mof b1_0 * adj (Mof b1_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b1_0 (adjW b1_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_2 :
    (∀ h, (1 : ℤ) • (Mof (D6.r2 (emb h)) * Mof b2_0) = (2 : ℤ) • (Mof b2_0 * Mof (D2.r2 h))) ∧
    (∀ h, (1 : ℤ) • (Mof (D6.r2 (emb h)) * Mof b2_1) = (2 : ℤ) • (Mof b2_1 * Mof (D2.r3 h))) ∧
    adj (Mof b2_0) * Mof b2_0 = (1 : ℤ) • 1 ∧
    adj (Mof b2_0) * Mof b2_1 = 0 ∧
    adj (Mof b2_1) * Mof b2_1 = (1 : ℤ) • 1 ∧
    Mof b2_0 * adj (Mof b2_0) + Mof b2_1 * adj (Mof b2_1) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    adj_mul_zero_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := addW (mmW b2_0 (adjW b2_0)) (mmW b2_1 (adjW b2_1))) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_3 :
    (∀ h, (1 : ℤ) • (Mof (D6.r3 (emb h)) * Mof b3_0) = (2 : ℤ) • (Mof b3_0 * Mof (D2.r0 h))) ∧
    (∀ h, (1 : ℤ) • (Mof (D6.r3 (emb h)) * Mof b3_1) = (2 : ℤ) • (Mof b3_1 * Mof (D2.r1 h))) ∧
    adj (Mof b3_0) * Mof b3_0 = (1 : ℤ) • 1 ∧
    adj (Mof b3_0) * Mof b3_1 = 0 ∧
    adj (Mof b3_1) * Mof b3_1 = (1 : ℤ) • 1 ∧
    Mof b3_0 * adj (Mof b3_0) + Mof b3_1 * adj (Mof b3_1) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    adj_mul_zero_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := addW (mmW b3_0 (adjW b3_0)) (mmW b3_1 (adjW b3_1))) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_4 :
    (∀ h, (1 : ℤ) • (Mof (D6.r4 (emb h)) * Mof b4_0) = (2 : ℤ) • (Mof b4_0 * Mof (D2.r2 h))) ∧
    adj (Mof b4_0) * Mof b4_0 = (1 : ℤ) • 1 ∧
    Mof b4_0 * adj (Mof b4_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b4_0 (adjW b4_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_5 :
    (∀ h, (1 : ℤ) • (Mof (D6.r5 (emb h)) * Mof b5_0) = (2 : ℤ) • (Mof b5_0 * Mof (D2.r3 h))) ∧
    adj (Mof b5_0) * Mof b5_0 = (1 : ℤ) • 1 ∧
    Mof b5_0 * adj (Mof b5_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b5_0 (adjW b5_0)) (B := scW 1 oneW) (by decide +kernel)⟩

/-- A1 ⊗ A1 → A1. -/
theorem fac_0_0_0 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b0_0)) * (Mof D6.c0_0_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 2, D2.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1 ⊗ A2 → A2. -/
theorem fac_0_1_1 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b1_0)) * (Mof D6.c0_1_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 2, D2.c0_1_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1 ⊗ E1 → E1. -/
theorem fac_0_2_2 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b2_0)) * (Mof D6.c0_2_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 2, D2.c0_2_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b2_1)) * (Mof D6.c0_2_2 * Mof b2_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b2_0)) * (Mof D6.c0_2_2 * Mof b2_1)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b2_1)) * (Mof D6.c0_2_2 * Mof b2_1)) = (2 : ℤ) • (([(t 0 2, D2.c0_3_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- A1 ⊗ E2 → E2. -/
theorem fac_0_3_3 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b3_0)) * (Mof D6.c0_3_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 2, D2.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b3_1)) * (Mof D6.c0_3_3 * Mof b3_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b3_0)) * (Mof D6.c0_3_3 * Mof b3_1)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b3_1)) * (Mof D6.c0_3_3 * Mof b3_1)) = (2 : ℤ) • (([(t 0 2, D2.c0_1_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- A1 ⊗ B1 → B1. -/
theorem fac_0_4_4 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b4_0)) * (Mof D6.c0_4_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 2, D2.c0_2_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1 ⊗ B2 → B2. -/
theorem fac_0_5_5 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b5_0)) * (Mof D6.c0_5_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 2, D2.c0_3_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2 ⊗ A1 → A2. -/
theorem fac_1_0_1 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b0_0)) * (Mof D6.c1_0_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 2, D2.c1_0_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2 ⊗ A2 → A1. -/
theorem fac_1_1_0 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof D6.c1_1_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 2, D2.c1_1_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2 ⊗ E1 → E1. -/
theorem fac_1_2_2 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b2_0)) * (Mof D6.c1_2_2 * Mof b2_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b2_1)) * (Mof D6.c1_2_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 2, D2.c1_3_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b2_0)) * (Mof D6.c1_2_2 * Mof b2_1)) = (2 : ℤ) • (([(t 0 (-2), D2.c1_2_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b2_1)) * (Mof D6.c1_2_2 * Mof b2_1)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- A2 ⊗ E2 → E2. -/
theorem fac_1_3_3 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b3_0)) * (Mof D6.c1_3_3 * Mof b3_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b3_1)) * (Mof D6.c1_3_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 2, D2.c1_1_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b3_0)) * (Mof D6.c1_3_3 * Mof b3_1)) = (2 : ℤ) • (([(t 0 (-2), D2.c1_0_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b3_1)) * (Mof D6.c1_3_3 * Mof b3_1)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- A2 ⊗ B1 → B2. -/
theorem fac_1_4_5 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b4_0)) * (Mof D6.c1_4_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 2, D2.c1_2_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2 ⊗ B2 → B1. -/
theorem fac_1_5_4 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b5_0)) * (Mof D6.c1_5_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 2, D2.c1_3_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1 ⊗ A1 → E1. -/
theorem fac_2_0_2 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b0_0)) * (Mof D6.c2_0_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 2, D2.c2_0_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b0_0)) * (Mof D6.c2_0_2 * Mof b2_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b0_0)) * (Mof D6.c2_0_2 * Mof b2_1)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b0_0)) * (Mof D6.c2_0_2 * Mof b2_1)) = (2 : ℤ) • (([(t 0 2, D2.c3_0_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1 ⊗ A2 → E1. -/
theorem fac_2_1_2 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_0)) * (Mof D6.c2_1_2 * Mof b2_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b1_0)) * (Mof D6.c2_1_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 2, D2.c3_1_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_0)) * (Mof D6.c2_1_2 * Mof b2_1)) = (2 : ℤ) • (([(t 0 (-2), D2.c2_1_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b1_0)) * (Mof D6.c2_1_2 * Mof b2_1)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1 ⊗ E1 → A1. -/
theorem fac_2_2_0 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_0)) * (Mof D6.c2_2_0 * Mof b0_0)) = (2 : ℤ) • (([(t 1 1, D2.c2_2_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_1)) * (Mof D6.c2_2_0 * Mof b0_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b2_0)) * (Mof D6.c2_2_0 * Mof b0_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b2_1)) * (Mof D6.c2_2_0 * Mof b0_0)) = (2 : ℤ) • (([(t 1 1, D2.c3_3_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1 ⊗ E1 → A2. -/
theorem fac_2_2_1 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_0)) * (Mof D6.c2_2_1 * Mof b1_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_1)) * (Mof D6.c2_2_1 * Mof b1_0)) = (2 : ℤ) • (([(t 1 1, D2.c2_3_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b2_0)) * (Mof D6.c2_2_1 * Mof b1_0)) = (2 : ℤ) • (([(t 1 (-1), D2.c3_2_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b2_1)) * (Mof D6.c2_2_1 * Mof b1_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1 ⊗ E1 → E2. -/
theorem fac_2_2_3 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_0)) * (Mof D6.c2_2_3 * Mof b3_0)) = (2 : ℤ) • (([(t 1 1, D2.c2_2_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_1)) * (Mof D6.c2_2_3 * Mof b3_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b2_0)) * (Mof D6.c2_2_3 * Mof b3_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b2_1)) * (Mof D6.c2_2_3 * Mof b3_0)) = (2 : ℤ) • (([(t 1 (-1), D2.c3_3_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_0)) * (Mof D6.c2_2_3 * Mof b3_1)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_1)) * (Mof D6.c2_2_3 * Mof b3_1)) = (2 : ℤ) • (([(t 1 1, D2.c2_3_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b2_0)) * (Mof D6.c2_2_3 * Mof b3_1)) = (2 : ℤ) • (([(t 1 1, D2.c3_2_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b2_1)) * (Mof D6.c2_2_3 * Mof b3_1)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1 ⊗ E2 → E1. -/
theorem fac_2_3_2 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b3_0)) * (Mof D6.c2_3_2 * Mof b2_0)) = (2 : ℤ) • (([(t 1 1, D2.c2_0_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b3_1)) * (Mof D6.c2_3_2 * Mof b2_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b3_0)) * (Mof D6.c2_3_2 * Mof b2_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b3_1)) * (Mof D6.c2_3_2 * Mof b2_0)) = (2 : ℤ) • (([(t 1 1, D2.c3_1_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b3_0)) * (Mof D6.c2_3_2 * Mof b2_1)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b3_1)) * (Mof D6.c2_3_2 * Mof b2_1)) = (2 : ℤ) • (([(t 1 1, D2.c2_1_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b3_0)) * (Mof D6.c2_3_2 * Mof b2_1)) = (2 : ℤ) • (([(t 1 (-1), D2.c3_0_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b3_1)) * (Mof D6.c2_3_2 * Mof b2_1)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1 ⊗ E2 → B1. -/
theorem fac_2_3_4 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b3_0)) * (Mof D6.c2_3_4 * Mof b4_0)) = (2 : ℤ) • (([(t 1 1, D2.c2_0_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b3_1)) * (Mof D6.c2_3_4 * Mof b4_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b3_0)) * (Mof D6.c2_3_4 * Mof b4_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b3_1)) * (Mof D6.c2_3_4 * Mof b4_0)) = (2 : ℤ) • (([(t 1 (-1), D2.c3_1_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1 ⊗ E2 → B2. -/
theorem fac_2_3_5 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b3_0)) * (Mof D6.c2_3_5 * Mof b5_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b3_1)) * (Mof D6.c2_3_5 * Mof b5_0)) = (2 : ℤ) • (([(t 1 1, D2.c2_1_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b3_0)) * (Mof D6.c2_3_5 * Mof b5_0)) = (2 : ℤ) • (([(t 1 1, D2.c3_0_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b3_1)) * (Mof D6.c2_3_5 * Mof b5_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1 ⊗ B1 → E2. -/
theorem fac_2_4_3 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b4_0)) * (Mof D6.c2_4_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 2, D2.c2_2_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b4_0)) * (Mof D6.c2_4_3 * Mof b3_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b4_0)) * (Mof D6.c2_4_3 * Mof b3_1)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b4_0)) * (Mof D6.c2_4_3 * Mof b3_1)) = (2 : ℤ) • (([(t 0 (-2), D2.c3_2_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1 ⊗ B2 → E2. -/
theorem fac_2_5_3 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b5_0)) * (Mof D6.c2_5_3 * Mof b3_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b5_0)) * (Mof D6.c2_5_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 2, D2.c3_3_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b5_0)) * (Mof D6.c2_5_3 * Mof b3_1)) = (2 : ℤ) • (([(t 0 2, D2.c2_3_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b5_0)) * (Mof D6.c2_5_3 * Mof b3_1)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E2 ⊗ A1 → E2. -/
theorem fac_3_0_3 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b0_0)) * (Mof D6.c3_0_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 2, D2.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b0_0)) * (Mof D6.c3_0_3 * Mof b3_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b0_0)) * (Mof D6.c3_0_3 * Mof b3_1)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b0_0)) * (Mof D6.c3_0_3 * Mof b3_1)) = (2 : ℤ) • (([(t 0 2, D2.c1_0_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E2 ⊗ A2 → E2. -/
theorem fac_3_1_3 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_0)) * (Mof D6.c3_1_3 * Mof b3_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b1_0)) * (Mof D6.c3_1_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 2, D2.c1_1_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_0)) * (Mof D6.c3_1_3 * Mof b3_1)) = (2 : ℤ) • (([(t 0 (-2), D2.c0_1_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b1_0)) * (Mof D6.c3_1_3 * Mof b3_1)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E2 ⊗ E1 → E1. -/
theorem fac_3_2_2 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b2_0)) * (Mof D6.c3_2_2 * Mof b2_0)) = (2 : ℤ) • (([(t 1 1, D2.c0_2_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b2_1)) * (Mof D6.c3_2_2 * Mof b2_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b2_0)) * (Mof D6.c3_2_2 * Mof b2_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b2_1)) * (Mof D6.c3_2_2 * Mof b2_0)) = (2 : ℤ) • (([(t 1 1, D2.c1_3_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b2_0)) * (Mof D6.c3_2_2 * Mof b2_1)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b2_1)) * (Mof D6.c3_2_2 * Mof b2_1)) = (2 : ℤ) • (([(t 1 (-1), D2.c0_3_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b2_0)) * (Mof D6.c3_2_2 * Mof b2_1)) = (2 : ℤ) • (([(t 1 1, D2.c1_2_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b2_1)) * (Mof D6.c3_2_2 * Mof b2_1)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E2 ⊗ E1 → B1. -/
theorem fac_3_2_4 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b2_0)) * (Mof D6.c3_2_4 * Mof b4_0)) = (2 : ℤ) • (([(t 1 1, D2.c0_2_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b2_1)) * (Mof D6.c3_2_4 * Mof b4_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b2_0)) * (Mof D6.c3_2_4 * Mof b4_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b2_1)) * (Mof D6.c3_2_4 * Mof b4_0)) = (2 : ℤ) • (([(t 1 (-1), D2.c1_3_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E2 ⊗ E1 → B2. -/
theorem fac_3_2_5 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b2_0)) * (Mof D6.c3_2_5 * Mof b5_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b2_1)) * (Mof D6.c3_2_5 * Mof b5_0)) = (2 : ℤ) • (([(t 1 1, D2.c0_3_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b2_0)) * (Mof D6.c3_2_5 * Mof b5_0)) = (2 : ℤ) • (([(t 1 1, D2.c1_2_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b2_1)) * (Mof D6.c3_2_5 * Mof b5_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E2 ⊗ E2 → A1. -/
theorem fac_3_3_0 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_0)) * (Mof D6.c3_3_0 * Mof b0_0)) = (2 : ℤ) • (([(t 1 1, D2.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_1)) * (Mof D6.c3_3_0 * Mof b0_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b3_0)) * (Mof D6.c3_3_0 * Mof b0_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b3_1)) * (Mof D6.c3_3_0 * Mof b0_0)) = (2 : ℤ) • (([(t 1 1, D2.c1_1_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E2 ⊗ E2 → A2. -/
theorem fac_3_3_1 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_0)) * (Mof D6.c3_3_1 * Mof b1_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_1)) * (Mof D6.c3_3_1 * Mof b1_0)) = (2 : ℤ) • (([(t 1 1, D2.c0_1_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b3_0)) * (Mof D6.c3_3_1 * Mof b1_0)) = (2 : ℤ) • (([(t 1 (-1), D2.c1_0_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b3_1)) * (Mof D6.c3_3_1 * Mof b1_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E2 ⊗ E2 → E2. -/
theorem fac_3_3_3 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_0)) * (Mof D6.c3_3_3 * Mof b3_0)) = (2 : ℤ) • (([(t 1 1, D2.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_1)) * (Mof D6.c3_3_3 * Mof b3_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b3_0)) * (Mof D6.c3_3_3 * Mof b3_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b3_1)) * (Mof D6.c3_3_3 * Mof b3_0)) = (2 : ℤ) • (([(t 1 (-1), D2.c1_1_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_0)) * (Mof D6.c3_3_3 * Mof b3_1)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_1)) * (Mof D6.c3_3_3 * Mof b3_1)) = (2 : ℤ) • (([(t 1 (-1), D2.c0_1_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b3_0)) * (Mof D6.c3_3_3 * Mof b3_1)) = (2 : ℤ) • (([(t 1 (-1), D2.c1_0_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b3_1)) * (Mof D6.c3_3_3 * Mof b3_1)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E2 ⊗ B1 → E1. -/
theorem fac_3_4_2 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b4_0)) * (Mof D6.c3_4_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 2, D2.c0_2_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b4_0)) * (Mof D6.c3_4_2 * Mof b2_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b4_0)) * (Mof D6.c3_4_2 * Mof b2_1)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b4_0)) * (Mof D6.c3_4_2 * Mof b2_1)) = (2 : ℤ) • (([(t 0 (-2), D2.c1_2_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E2 ⊗ B2 → E1. -/
theorem fac_3_5_2 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b5_0)) * (Mof D6.c3_5_2 * Mof b2_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b5_0)) * (Mof D6.c3_5_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 2, D2.c1_3_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b5_0)) * (Mof D6.c3_5_2 * Mof b2_1)) = (2 : ℤ) • (([(t 0 2, D2.c0_3_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b5_0)) * (Mof D6.c3_5_2 * Mof b2_1)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- B1 ⊗ A1 → B1. -/
theorem fac_4_0_4 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b0_0)) * (Mof D6.c4_0_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 2, D2.c2_0_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1 ⊗ A2 → B2. -/
theorem fac_4_1_5 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b1_0)) * (Mof D6.c4_1_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 2, D2.c2_1_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1 ⊗ E1 → E2. -/
theorem fac_4_2_3 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b2_0)) * (Mof D6.c4_2_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 2, D2.c2_2_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b2_1)) * (Mof D6.c4_2_3 * Mof b3_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b2_0)) * (Mof D6.c4_2_3 * Mof b3_1)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b2_1)) * (Mof D6.c4_2_3 * Mof b3_1)) = (2 : ℤ) • (([(t 0 (-2), D2.c2_3_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- B1 ⊗ E2 → E1. -/
theorem fac_4_3_2 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b3_0)) * (Mof D6.c4_3_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 2, D2.c2_0_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b3_1)) * (Mof D6.c4_3_2 * Mof b2_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b3_0)) * (Mof D6.c4_3_2 * Mof b2_1)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b3_1)) * (Mof D6.c4_3_2 * Mof b2_1)) = (2 : ℤ) • (([(t 0 (-2), D2.c2_1_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- B1 ⊗ B1 → A1. -/
theorem fac_4_4_0 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b4_0)) * (Mof D6.c4_4_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 2, D2.c2_2_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1 ⊗ B2 → A2. -/
theorem fac_4_5_1 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b5_0)) * (Mof D6.c4_5_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 2, D2.c2_3_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2 ⊗ A1 → B2. -/
theorem fac_5_0_5 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b0_0)) * (Mof D6.c5_0_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 2, D2.c3_0_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2 ⊗ A2 → B1. -/
theorem fac_5_1_4 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b1_0)) * (Mof D6.c5_1_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 2, D2.c3_1_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2 ⊗ E1 → E2. -/
theorem fac_5_2_3 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b2_0)) * (Mof D6.c5_2_3 * Mof b3_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b2_1)) * (Mof D6.c5_2_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 2, D2.c3_3_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b2_0)) * (Mof D6.c5_2_3 * Mof b3_1)) = (2 : ℤ) • (([(t 0 2, D2.c3_2_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b2_1)) * (Mof D6.c5_2_3 * Mof b3_1)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- B2 ⊗ E2 → E1. -/
theorem fac_5_3_2 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b3_0)) * (Mof D6.c5_3_2 * Mof b2_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b3_1)) * (Mof D6.c5_3_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 2, D2.c3_1_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b3_0)) * (Mof D6.c5_3_2 * Mof b2_1)) = (2 : ℤ) • (([(t 0 2, D2.c3_0_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b3_1)) * (Mof D6.c5_3_2 * Mof b2_1)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- B2 ⊗ B1 → A2. -/
theorem fac_5_4_1 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b4_0)) * (Mof D6.c5_4_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 2, D2.c3_2_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2 ⊗ B2 → A1. -/
theorem fac_5_5_0 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b5_0)) * (Mof D6.c5_5_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 2, D2.c3_3_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)

end TabCertQ.BrD6_D2
