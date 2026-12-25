import LeanFS.TabBranch
import LeanFS.TabD2Data
import LeanFS.TabC2Data
import LeanFS.TabBrD4_C4

/-!
# The branching `D2 ⊃ C2` (table `branch_D2_C2.json`, generated)

Written by `tools/gen_lean_branch.py`; do not edit. The numbers are those of the table: `emb h` the element of
`D2` that is the element `h` of `C2`, `b<x>_<a>` the matrix of the branch `a` of irrep `x` times the
scale `1`. Irreps of `D2`: `0` = A, `1` = B1, `2` = B3, `3` = B2; of `C2`: `0` = A, `1` = B.
* `emb_mul`, `emb_inj` : `emb` is an injective homomorphism;
* `br_<x>` : the branches of irrep `x` intertwine, are isometries, orthogonal to each other, and complete;
* `fac_<x>_<y>_<z>` : each coupling of the group, between the adapted bases, as a combination of the couplings of
  the subgroup; the numbers are the factors of the table times `1`.
(It imports `TabBrD4_C4` only so that the tables are built one after another.)
-/

namespace TabCertQ.BrD2_C2

open TabCertQ

set_option maxRecDepth 100000

def embT : BT ℕ := BT.nd (BT.lf (0)) (BT.lf (1))

def emb (h : Fin 2) : Fin 4 := ⟨embT.get h % 4, Nat.mod_lt _ (by decide)⟩

theorem emb_ok : embCheck D2.mul C2.mul emb = true := by decide +kernel
theorem emb_mul : ∀ g h, emb (C2.mul g h) = D2.mul (emb g) (emb h) := emb_mul_of_check emb_ok
theorem emb_inj : Function.Injective emb := emb_inj_of_check emb_ok

/-- A ⊃ A. -/
def b0_0 : MV 1 1 := ![![t 0 1]]
/-- B1 ⊃ A. -/
def b1_0 : MV 1 1 := ![![t 0 1]]
/-- B3 ⊃ B. -/
def b2_0 : MV 1 1 := ![![t 0 1]]
/-- B2 ⊃ B. -/
def b3_0 : MV 1 1 := ![![t 0 1]]

theorem br_0 :
    (∀ h, (1 : ℤ) • (Mof (D2.r0 (emb h)) * Mof b0_0) = (1 : ℤ) • (Mof b0_0 * Mof (C2.r0 h))) ∧
    adj (Mof b0_0) * Mof b0_0 = (1 : ℤ) • 1 ∧
    Mof b0_0 * adj (Mof b0_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b0_0 (adjW b0_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_1 :
    (∀ h, (1 : ℤ) • (Mof (D2.r1 (emb h)) * Mof b1_0) = (1 : ℤ) • (Mof b1_0 * Mof (C2.r0 h))) ∧
    adj (Mof b1_0) * Mof b1_0 = (1 : ℤ) • 1 ∧
    Mof b1_0 * adj (Mof b1_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b1_0 (adjW b1_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_2 :
    (∀ h, (1 : ℤ) • (Mof (D2.r2 (emb h)) * Mof b2_0) = (1 : ℤ) • (Mof b2_0 * Mof (C2.r1 h))) ∧
    adj (Mof b2_0) * Mof b2_0 = (1 : ℤ) • 1 ∧
    Mof b2_0 * adj (Mof b2_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b2_0 (adjW b2_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_3 :
    (∀ h, (1 : ℤ) • (Mof (D2.r3 (emb h)) * Mof b3_0) = (1 : ℤ) • (Mof b3_0 * Mof (C2.r1 h))) ∧
    adj (Mof b3_0) * Mof b3_0 = (1 : ℤ) • 1 ∧
    Mof b3_0 * adj (Mof b3_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b3_0 (adjW b3_0)) (B := scW 1 oneW) (by decide +kernel)⟩

/-- A ⊗ A → A. -/
theorem fac_0_0_0 :
    (1 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b0_0)) * (Mof D2.c0_0_0 * Mof b0_0)) = (1 : ℤ) • (([(t 0 1, C2.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A ⊗ B1 → B1. -/
theorem fac_0_1_1 :
    (1 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b1_0)) * (Mof D2.c0_1_1 * Mof b1_0)) = (1 : ℤ) • (([(t 0 1, C2.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A ⊗ B3 → B3. -/
theorem fac_0_2_2 :
    (1 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b2_0)) * (Mof D2.c0_2_2 * Mof b2_0)) = (1 : ℤ) • (([(t 0 1, C2.c0_1_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A ⊗ B2 → B2. -/
theorem fac_0_3_3 :
    (1 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b3_0)) * (Mof D2.c0_3_3 * Mof b3_0)) = (1 : ℤ) • (([(t 0 1, C2.c0_1_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1 ⊗ A → B1. -/
theorem fac_1_0_1 :
    (1 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b0_0)) * (Mof D2.c1_0_1 * Mof b1_0)) = (1 : ℤ) • (([(t 0 1, C2.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1 ⊗ B1 → A. -/
theorem fac_1_1_0 :
    (1 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof D2.c1_1_0 * Mof b0_0)) = (1 : ℤ) • (([(t 0 1, C2.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1 ⊗ B3 → B2. -/
theorem fac_1_2_3 :
    (1 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b2_0)) * (Mof D2.c1_2_3 * Mof b3_0)) = (1 : ℤ) • (([(t 0 1, C2.c0_1_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1 ⊗ B2 → B3. -/
theorem fac_1_3_2 :
    (1 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b3_0)) * (Mof D2.c1_3_2 * Mof b2_0)) = (1 : ℤ) • (([(t 0 1, C2.c0_1_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B3 ⊗ A → B3. -/
theorem fac_2_0_2 :
    (1 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b0_0)) * (Mof D2.c2_0_2 * Mof b2_0)) = (1 : ℤ) • (([(t 0 1, C2.c1_0_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B3 ⊗ B1 → B2. -/
theorem fac_2_1_3 :
    (1 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_0)) * (Mof D2.c2_1_3 * Mof b3_0)) = (1 : ℤ) • (([(t 0 1, C2.c1_0_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B3 ⊗ B3 → A. -/
theorem fac_2_2_0 :
    (1 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_0)) * (Mof D2.c2_2_0 * Mof b0_0)) = (1 : ℤ) • (([(t 0 1, C2.c1_1_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B3 ⊗ B2 → B1. -/
theorem fac_2_3_1 :
    (1 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b3_0)) * (Mof D2.c2_3_1 * Mof b1_0)) = (1 : ℤ) • (([(t 0 1, C2.c1_1_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2 ⊗ A → B2. -/
theorem fac_3_0_3 :
    (1 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b0_0)) * (Mof D2.c3_0_3 * Mof b3_0)) = (1 : ℤ) • (([(t 0 1, C2.c1_0_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2 ⊗ B1 → B3. -/
theorem fac_3_1_2 :
    (1 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_0)) * (Mof D2.c3_1_2 * Mof b2_0)) = (1 : ℤ) • (([(t 0 1, C2.c1_0_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2 ⊗ B3 → B1. -/
theorem fac_3_2_1 :
    (1 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b2_0)) * (Mof D2.c3_2_1 * Mof b1_0)) = (1 : ℤ) • (([(t 0 1, C2.c1_1_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2 ⊗ B2 → A. -/
theorem fac_3_3_0 :
    (1 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_0)) * (Mof D2.c3_3_0 * Mof b0_0)) = (1 : ℤ) • (([(t 0 1, C2.c1_1_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)

end TabCertQ.BrD2_C2
