import LeanFS.TabBranch
import LeanFS.TabTData
import LeanFS.TabD2Data
import LeanFS.TabBrD4_D2

/-!
# The branching `T ⊃ D2` (table `branch_T_D2.json`, generated)

Written by `tools/gen_lean_branch.py`; do not edit. The numbers are those of the table: `emb h` the element of
`T` that is the element `h` of `D2`, `b<x>_<a>` the matrix of the branch `a` of irrep `x` times the
scale `1`. Irreps of `T`: `0` = A, `1` = T, `2` = E(1), `3` = E(2); of `D2`: `0` = A, `1` = B1, `2` = B3, `3` = B2.
* `emb_mul`, `emb_inj` : `emb` is an injective homomorphism;
* `br_<x>` : the branches of irrep `x` intertwine, are isometries, orthogonal to each other, and complete;
* `fac_<x>_<y>_<z>` : each coupling of the group, between the adapted bases, as a combination of the couplings of
  the subgroup; the numbers are the factors of the table times `6`.
(It imports `TabBrD4_D2` only so that the tables are built one after another.)
-/

namespace TabCertQ.BrT_D2

open TabCertQ

set_option maxRecDepth 100000

def embT : BT ℕ := BT.nd (BT.nd (BT.lf (0)) (BT.lf (11))) (BT.nd (BT.lf (2)) (BT.lf (10)))

def emb (h : Fin 4) : Fin 12 := ⟨embT.get h % 12, Nat.mod_lt _ (by decide)⟩

theorem emb_ok : embCheck T.mul D2.mul emb = true := by decide +kernel
theorem emb_mul : ∀ g h, emb (D2.mul g h) = T.mul (emb g) (emb h) := emb_mul_of_check emb_ok
theorem emb_inj : Function.Injective emb := emb_inj_of_check emb_ok

/-- A ⊃ A. -/
def b0_0 : MV 1 1 := ![![t 0 1]]
/-- T ⊃ B1. -/
def b1_0 : MV 3 1 := ![![t 0 1], ![V.z], ![V.z]]
/-- T ⊃ B3. -/
def b1_1 : MV 3 1 := ![![V.z], ![t 0 1], ![V.z]]
/-- T ⊃ B2. -/
def b1_2 : MV 3 1 := ![![V.z], ![V.z], ![t 0 1]]
/-- E(1) ⊃ A. -/
def b2_0 : MV 1 1 := ![![t 0 1]]
/-- E(2) ⊃ A. -/
def b3_0 : MV 1 1 := ![![t 0 1]]

theorem br_0 :
    (∀ h, (1 : ℤ) • (Mof (T.r0 (emb h)) * Mof b0_0) = (6 : ℤ) • (Mof b0_0 * Mof (D2.r0 h))) ∧
    adj (Mof b0_0) * Mof b0_0 = (1 : ℤ) • 1 ∧
    Mof b0_0 * adj (Mof b0_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b0_0 (adjW b0_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_1 :
    (∀ h, (1 : ℤ) • (Mof (T.r1 (emb h)) * Mof b1_0) = (6 : ℤ) • (Mof b1_0 * Mof (D2.r1 h))) ∧
    (∀ h, (1 : ℤ) • (Mof (T.r1 (emb h)) * Mof b1_1) = (6 : ℤ) • (Mof b1_1 * Mof (D2.r2 h))) ∧
    (∀ h, (1 : ℤ) • (Mof (T.r1 (emb h)) * Mof b1_2) = (6 : ℤ) • (Mof b1_2 * Mof (D2.r3 h))) ∧
    adj (Mof b1_0) * Mof b1_0 = (1 : ℤ) • 1 ∧
    adj (Mof b1_0) * Mof b1_1 = 0 ∧
    adj (Mof b1_0) * Mof b1_2 = 0 ∧
    adj (Mof b1_1) * Mof b1_1 = (1 : ℤ) • 1 ∧
    adj (Mof b1_1) * Mof b1_2 = 0 ∧
    adj (Mof b1_2) * Mof b1_2 = (1 : ℤ) • 1 ∧
    Mof b1_0 * adj (Mof b1_0) + Mof b1_1 * adj (Mof b1_1) + Mof b1_2 * adj (Mof b1_2) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    br_of_check (by decide +kernel),
    br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    adj_mul_zero_of_check (by decide +kernel),
    adj_mul_zero_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    adj_mul_zero_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := addW (addW (mmW b1_0 (adjW b1_0)) (mmW b1_1 (adjW b1_1))) (mmW b1_2 (adjW b1_2))) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_2 :
    (∀ h, (1 : ℤ) • (Mof (T.r2 (emb h)) * Mof b2_0) = (6 : ℤ) • (Mof b2_0 * Mof (D2.r0 h))) ∧
    adj (Mof b2_0) * Mof b2_0 = (1 : ℤ) • 1 ∧
    Mof b2_0 * adj (Mof b2_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b2_0 (adjW b2_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_3 :
    (∀ h, (1 : ℤ) • (Mof (T.r3 (emb h)) * Mof b3_0) = (6 : ℤ) • (Mof b3_0 * Mof (D2.r0 h))) ∧
    adj (Mof b3_0) * Mof b3_0 = (1 : ℤ) • 1 ∧
    Mof b3_0 * adj (Mof b3_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b3_0 (adjW b3_0)) (B := scW 1 oneW) (by decide +kernel)⟩

/-- A ⊗ A → A. -/
theorem fac_0_0_0 :
    (6 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b0_0)) * (Mof T.c0_0_0 * Mof b0_0)) = (6 : ℤ) • (([(t 0 6, D2.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A ⊗ T → T. -/
theorem fac_0_1_1 :
    (6 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b1_0)) * (Mof T.c0_1_1 * Mof b1_0)) = (6 : ℤ) • (([(t 0 6, D2.c0_1_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b1_1)) * (Mof T.c0_1_1 * Mof b1_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b1_2)) * (Mof T.c0_1_1 * Mof b1_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b1_0)) * (Mof T.c0_1_1 * Mof b1_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b1_1)) * (Mof T.c0_1_1 * Mof b1_1)) = (6 : ℤ) • (([(t 0 6, D2.c0_2_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b1_2)) * (Mof T.c0_1_1 * Mof b1_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b1_0)) * (Mof T.c0_1_1 * Mof b1_2)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b1_1)) * (Mof T.c0_1_1 * Mof b1_2)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b1_2)) * (Mof T.c0_1_1 * Mof b1_2)) = (6 : ℤ) • (([(t 0 6, D2.c0_3_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- A ⊗ E(1) → E(1). -/
theorem fac_0_2_2 :
    (6 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b2_0)) * (Mof T.c0_2_2 * Mof b2_0)) = (6 : ℤ) • (([(t 0 6, D2.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A ⊗ E(2) → E(2). -/
theorem fac_0_3_3 :
    (6 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b3_0)) * (Mof T.c0_3_3 * Mof b3_0)) = (6 : ℤ) • (([(t 0 6, D2.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T ⊗ A → T. -/
theorem fac_1_0_1 :
    (6 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b0_0)) * (Mof T.c1_0_1 * Mof b1_0)) = (6 : ℤ) • (([(t 0 6, D2.c1_0_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b0_0)) * (Mof T.c1_0_1 * Mof b1_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b0_0)) * (Mof T.c1_0_1 * Mof b1_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b0_0)) * (Mof T.c1_0_1 * Mof b1_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b0_0)) * (Mof T.c1_0_1 * Mof b1_1)) = (6 : ℤ) • (([(t 0 6, D2.c2_0_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b0_0)) * (Mof T.c1_0_1 * Mof b1_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b0_0)) * (Mof T.c1_0_1 * Mof b1_2)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b0_0)) * (Mof T.c1_0_1 * Mof b1_2)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b0_0)) * (Mof T.c1_0_1 * Mof b1_2)) = (6 : ℤ) • (([(t 0 6, D2.c3_0_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T ⊗ T → A. -/
theorem fac_1_1_0 :
    (6 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof T.c1_1_0 * Mof b0_0)) = (6 : ℤ) • (([(t 2 2, D2.c1_1_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_1)) * (Mof T.c1_1_0 * Mof b0_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_2)) * (Mof T.c1_1_0 * Mof b0_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_0)) * (Mof T.c1_1_0 * Mof b0_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_1)) * (Mof T.c1_1_0 * Mof b0_0)) = (6 : ℤ) • (([(t 2 2, D2.c2_2_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_2)) * (Mof T.c1_1_0 * Mof b0_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b1_0)) * (Mof T.c1_1_0 * Mof b0_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b1_1)) * (Mof T.c1_1_0 * Mof b0_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b1_2)) * (Mof T.c1_1_0 * Mof b0_0)) = (6 : ℤ) • (([(t 2 2, D2.c3_3_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T ⊗ T → T. -/
theorem fac_1_1_1 :
    (6 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof T.c1_1_1_0 * Mof b1_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_1)) * (Mof T.c1_1_1_0 * Mof b1_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_2)) * (Mof T.c1_1_1_0 * Mof b1_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_0)) * (Mof T.c1_1_1_0 * Mof b1_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_1)) * (Mof T.c1_1_1_0 * Mof b1_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_2)) * (Mof T.c1_1_1_0 * Mof b1_0)) = (6 : ℤ) • (([(t 1 3, D2.c2_3_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b1_0)) * (Mof T.c1_1_1_0 * Mof b1_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b1_1)) * (Mof T.c1_1_1_0 * Mof b1_0)) = (6 : ℤ) • (([(t 1 3, D2.c3_2_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b1_2)) * (Mof T.c1_1_1_0 * Mof b1_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof T.c1_1_1_0 * Mof b1_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_1)) * (Mof T.c1_1_1_0 * Mof b1_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_2)) * (Mof T.c1_1_1_0 * Mof b1_1)) = (6 : ℤ) • (([(t 1 3, D2.c1_3_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_0)) * (Mof T.c1_1_1_0 * Mof b1_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_1)) * (Mof T.c1_1_1_0 * Mof b1_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_2)) * (Mof T.c1_1_1_0 * Mof b1_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b1_0)) * (Mof T.c1_1_1_0 * Mof b1_1)) = (6 : ℤ) • (([(t 1 3, D2.c3_1_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b1_1)) * (Mof T.c1_1_1_0 * Mof b1_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b1_2)) * (Mof T.c1_1_1_0 * Mof b1_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof T.c1_1_1_0 * Mof b1_2)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_1)) * (Mof T.c1_1_1_0 * Mof b1_2)) = (6 : ℤ) • (([(t 1 3, D2.c1_2_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_2)) * (Mof T.c1_1_1_0 * Mof b1_2)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_0)) * (Mof T.c1_1_1_0 * Mof b1_2)) = (6 : ℤ) • (([(t 1 3, D2.c2_1_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_1)) * (Mof T.c1_1_1_0 * Mof b1_2)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_2)) * (Mof T.c1_1_1_0 * Mof b1_2)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b1_0)) * (Mof T.c1_1_1_0 * Mof b1_2)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b1_1)) * (Mof T.c1_1_1_0 * Mof b1_2)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b1_2)) * (Mof T.c1_1_1_0 * Mof b1_2)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof T.c1_1_1_1 * Mof b1_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_1)) * (Mof T.c1_1_1_1 * Mof b1_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_2)) * (Mof T.c1_1_1_1 * Mof b1_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_0)) * (Mof T.c1_1_1_1 * Mof b1_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_1)) * (Mof T.c1_1_1_1 * Mof b1_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_2)) * (Mof T.c1_1_1_1 * Mof b1_0)) = (6 : ℤ) • (([(t 1 3, D2.c2_3_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b1_0)) * (Mof T.c1_1_1_1 * Mof b1_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b1_1)) * (Mof T.c1_1_1_1 * Mof b1_0)) = (6 : ℤ) • (([(t 1 (-3), D2.c3_2_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b1_2)) * (Mof T.c1_1_1_1 * Mof b1_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof T.c1_1_1_1 * Mof b1_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_1)) * (Mof T.c1_1_1_1 * Mof b1_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_2)) * (Mof T.c1_1_1_1 * Mof b1_1)) = (6 : ℤ) • (([(t 1 (-3), D2.c1_3_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_0)) * (Mof T.c1_1_1_1 * Mof b1_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_1)) * (Mof T.c1_1_1_1 * Mof b1_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_2)) * (Mof T.c1_1_1_1 * Mof b1_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b1_0)) * (Mof T.c1_1_1_1 * Mof b1_1)) = (6 : ℤ) • (([(t 1 3, D2.c3_1_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b1_1)) * (Mof T.c1_1_1_1 * Mof b1_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b1_2)) * (Mof T.c1_1_1_1 * Mof b1_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof T.c1_1_1_1 * Mof b1_2)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_1)) * (Mof T.c1_1_1_1 * Mof b1_2)) = (6 : ℤ) • (([(t 1 3, D2.c1_2_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_2)) * (Mof T.c1_1_1_1 * Mof b1_2)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_0)) * (Mof T.c1_1_1_1 * Mof b1_2)) = (6 : ℤ) • (([(t 1 (-3), D2.c2_1_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_1)) * (Mof T.c1_1_1_1 * Mof b1_2)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_2)) * (Mof T.c1_1_1_1 * Mof b1_2)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b1_0)) * (Mof T.c1_1_1_1 * Mof b1_2)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b1_1)) * (Mof T.c1_1_1_1 * Mof b1_2)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b1_2)) * (Mof T.c1_1_1_1 * Mof b1_2)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T ⊗ T → E(1). -/
theorem fac_1_1_2 :
    (6 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof T.c1_1_2 * Mof b2_0)) = (6 : ℤ) • (([(t 2 2, D2.c1_1_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_1)) * (Mof T.c1_1_2 * Mof b2_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_2)) * (Mof T.c1_1_2 * Mof b2_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_0)) * (Mof T.c1_1_2 * Mof b2_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_1)) * (Mof T.c1_1_2 * Mof b2_0)) = (6 : ℤ) • (([(ts [(2, -1), (8, -3)], D2.c2_2_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_2)) * (Mof T.c1_1_2 * Mof b2_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b1_0)) * (Mof T.c1_1_2 * Mof b2_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b1_1)) * (Mof T.c1_1_2 * Mof b2_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b1_2)) * (Mof T.c1_1_2 * Mof b2_0)) = (6 : ℤ) • (([(ts [(2, -1), (8, 3)], D2.c3_3_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T ⊗ T → E(2). -/
theorem fac_1_1_3 :
    (6 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof T.c1_1_3 * Mof b3_0)) = (6 : ℤ) • (([(t 2 2, D2.c1_1_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_1)) * (Mof T.c1_1_3 * Mof b3_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_2)) * (Mof T.c1_1_3 * Mof b3_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_0)) * (Mof T.c1_1_3 * Mof b3_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_1)) * (Mof T.c1_1_3 * Mof b3_0)) = (6 : ℤ) • (([(ts [(2, -1), (8, 3)], D2.c2_2_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_2)) * (Mof T.c1_1_3 * Mof b3_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b1_0)) * (Mof T.c1_1_3 * Mof b3_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b1_1)) * (Mof T.c1_1_3 * Mof b3_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b1_2)) * (Mof T.c1_1_3 * Mof b3_0)) = (6 : ℤ) • (([(ts [(2, -1), (8, -3)], D2.c3_3_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T ⊗ E(1) → T. -/
theorem fac_1_2_1 :
    (6 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b2_0)) * (Mof T.c1_2_1 * Mof b1_0)) = (6 : ℤ) • (([(t 0 6, D2.c1_0_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b2_0)) * (Mof T.c1_2_1 * Mof b1_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b2_0)) * (Mof T.c1_2_1 * Mof b1_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b2_0)) * (Mof T.c1_2_1 * Mof b1_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b2_0)) * (Mof T.c1_2_1 * Mof b1_1)) = (6 : ℤ) • (([(ts [(0, -3), (10, 3)], D2.c2_0_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b2_0)) * (Mof T.c1_2_1 * Mof b1_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b2_0)) * (Mof T.c1_2_1 * Mof b1_2)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b2_0)) * (Mof T.c1_2_1 * Mof b1_2)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b2_0)) * (Mof T.c1_2_1 * Mof b1_2)) = (6 : ℤ) • (([(ts [(0, -3), (10, -3)], D2.c3_0_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T ⊗ E(2) → T. -/
theorem fac_1_3_1 :
    (6 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b3_0)) * (Mof T.c1_3_1 * Mof b1_0)) = (6 : ℤ) • (([(t 0 6, D2.c1_0_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b3_0)) * (Mof T.c1_3_1 * Mof b1_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b3_0)) * (Mof T.c1_3_1 * Mof b1_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b3_0)) * (Mof T.c1_3_1 * Mof b1_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b3_0)) * (Mof T.c1_3_1 * Mof b1_1)) = (6 : ℤ) • (([(ts [(0, -3), (10, -3)], D2.c2_0_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b3_0)) * (Mof T.c1_3_1 * Mof b1_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b3_0)) * (Mof T.c1_3_1 * Mof b1_2)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b3_0)) * (Mof T.c1_3_1 * Mof b1_2)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b3_0)) * (Mof T.c1_3_1 * Mof b1_2)) = (6 : ℤ) • (([(ts [(0, -3), (10, 3)], D2.c3_0_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E(1) ⊗ A → E(1). -/
theorem fac_2_0_2 :
    (6 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b0_0)) * (Mof T.c2_0_2 * Mof b2_0)) = (6 : ℤ) • (([(t 0 6, D2.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E(1) ⊗ T → T. -/
theorem fac_2_1_1 :
    (6 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_0)) * (Mof T.c2_1_1 * Mof b1_0)) = (6 : ℤ) • (([(t 0 6, D2.c0_1_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_1)) * (Mof T.c2_1_1 * Mof b1_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_2)) * (Mof T.c2_1_1 * Mof b1_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_0)) * (Mof T.c2_1_1 * Mof b1_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_1)) * (Mof T.c2_1_1 * Mof b1_1)) = (6 : ℤ) • (([(ts [(0, -3), (10, 3)], D2.c0_2_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_2)) * (Mof T.c2_1_1 * Mof b1_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_0)) * (Mof T.c2_1_1 * Mof b1_2)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_1)) * (Mof T.c2_1_1 * Mof b1_2)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_2)) * (Mof T.c2_1_1 * Mof b1_2)) = (6 : ℤ) • (([(ts [(0, -3), (10, -3)], D2.c0_3_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E(1) ⊗ E(1) → E(2). -/
theorem fac_2_2_3 :
    (6 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_0)) * (Mof T.c2_2_3 * Mof b3_0)) = (6 : ℤ) • (([(t 0 6, D2.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E(1) ⊗ E(2) → A. -/
theorem fac_2_3_0 :
    (6 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b3_0)) * (Mof T.c2_3_0 * Mof b0_0)) = (6 : ℤ) • (([(t 0 6, D2.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E(2) ⊗ A → E(2). -/
theorem fac_3_0_3 :
    (6 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b0_0)) * (Mof T.c3_0_3 * Mof b3_0)) = (6 : ℤ) • (([(t 0 6, D2.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E(2) ⊗ T → T. -/
theorem fac_3_1_1 :
    (6 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_0)) * (Mof T.c3_1_1 * Mof b1_0)) = (6 : ℤ) • (([(t 0 6, D2.c0_1_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_1)) * (Mof T.c3_1_1 * Mof b1_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_2)) * (Mof T.c3_1_1 * Mof b1_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_0)) * (Mof T.c3_1_1 * Mof b1_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_1)) * (Mof T.c3_1_1 * Mof b1_1)) = (6 : ℤ) • (([(ts [(0, -3), (10, -3)], D2.c0_2_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_2)) * (Mof T.c3_1_1 * Mof b1_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_0)) * (Mof T.c3_1_1 * Mof b1_2)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_1)) * (Mof T.c3_1_1 * Mof b1_2)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_2)) * (Mof T.c3_1_1 * Mof b1_2)) = (6 : ℤ) • (([(ts [(0, -3), (10, 3)], D2.c0_3_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E(2) ⊗ E(1) → A. -/
theorem fac_3_2_0 :
    (6 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b2_0)) * (Mof T.c3_2_0 * Mof b0_0)) = (6 : ℤ) • (([(t 0 6, D2.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E(2) ⊗ E(2) → E(1). -/
theorem fac_3_3_2 :
    (6 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_0)) * (Mof T.c3_3_2 * Mof b2_0)) = (6 : ℤ) • (([(t 0 6, D2.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)

end TabCertQ.BrT_D2
