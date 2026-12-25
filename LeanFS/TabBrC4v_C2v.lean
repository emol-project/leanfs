import LeanFS.TabBranch
import LeanFS.TabC4vData
import LeanFS.TabC2vData
import LeanFS.TabBrD3h_C2v

/-!
# The branching `C4v ⊃ C2v` (table `branch_C4v_C2v.json`, generated)

Written by `tools/gen_lean_branch.py`; do not edit. The numbers are those of the table: `emb h` the element of
`C4v` that is the element `h` of `C2v`, `b<x>_<a>` the matrix of the branch `a` of irrep `x` times the
scale `1`. Irreps of `C4v`: `0` = A1, `1` = E, `2` = B1, `3` = B2, `4` = A2; of `C2v`: `0` = A1, `1` = B1, `2` = B2, `3` = A2.
* `emb_mul`, `emb_inj` : `emb` is an injective homomorphism;
* `br_<x>` : the branches of irrep `x` intertwine, are isometries, orthogonal to each other, and complete;
* `fac_<x>_<y>_<z>` : each coupling of the group, between the adapted bases, as a combination of the couplings of
  the subgroup; the numbers are the factors of the table times `2`.
(It imports `TabBrD3h_C2v` only so that the tables are built one after another.)
-/

namespace TabCertQ.BrC4v_C2v

open TabCertQ

set_option maxRecDepth 100000

def embT : BT ℕ := BT.nd (BT.nd (BT.lf (0)) (BT.lf (2))) (BT.nd (BT.lf (3)) (BT.lf (7)))

def emb (h : Fin 4) : Fin 8 := ⟨embT.get h % 8, Nat.mod_lt _ (by decide)⟩

theorem emb_ok : embCheck C4v.mul C2v.mul emb = true := by decide +kernel
theorem emb_mul : ∀ g h, emb (C2v.mul g h) = C4v.mul (emb g) (emb h) := emb_mul_of_check emb_ok
theorem emb_inj : Function.Injective emb := emb_inj_of_check emb_ok

/-- A1 ⊃ A1. -/
def b0_0 : MV 1 1 := ![![t 0 1]]
/-- E ⊃ B1. -/
def b1_0 : MV 2 1 := ![![t 0 1], ![V.z]]
/-- E ⊃ B2. -/
def b1_1 : MV 2 1 := ![![V.z], ![t 0 1]]
/-- B1 ⊃ A1. -/
def b2_0 : MV 1 1 := ![![t 0 1]]
/-- B2 ⊃ A2. -/
def b3_0 : MV 1 1 := ![![t 0 1]]
/-- A2 ⊃ A2. -/
def b4_0 : MV 1 1 := ![![t 0 1]]

theorem br_0 :
    (∀ h, (1 : ℤ) • (Mof (C4v.r0 (emb h)) * Mof b0_0) = (2 : ℤ) • (Mof b0_0 * Mof (C2v.r0 h))) ∧
    adj (Mof b0_0) * Mof b0_0 = (1 : ℤ) • 1 ∧
    Mof b0_0 * adj (Mof b0_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b0_0 (adjW b0_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_1 :
    (∀ h, (1 : ℤ) • (Mof (C4v.r1 (emb h)) * Mof b1_0) = (2 : ℤ) • (Mof b1_0 * Mof (C2v.r1 h))) ∧
    (∀ h, (1 : ℤ) • (Mof (C4v.r1 (emb h)) * Mof b1_1) = (2 : ℤ) • (Mof b1_1 * Mof (C2v.r2 h))) ∧
    adj (Mof b1_0) * Mof b1_0 = (1 : ℤ) • 1 ∧
    adj (Mof b1_0) * Mof b1_1 = 0 ∧
    adj (Mof b1_1) * Mof b1_1 = (1 : ℤ) • 1 ∧
    Mof b1_0 * adj (Mof b1_0) + Mof b1_1 * adj (Mof b1_1) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    adj_mul_zero_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := addW (mmW b1_0 (adjW b1_0)) (mmW b1_1 (adjW b1_1))) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_2 :
    (∀ h, (1 : ℤ) • (Mof (C4v.r2 (emb h)) * Mof b2_0) = (2 : ℤ) • (Mof b2_0 * Mof (C2v.r0 h))) ∧
    adj (Mof b2_0) * Mof b2_0 = (1 : ℤ) • 1 ∧
    Mof b2_0 * adj (Mof b2_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b2_0 (adjW b2_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_3 :
    (∀ h, (1 : ℤ) • (Mof (C4v.r3 (emb h)) * Mof b3_0) = (2 : ℤ) • (Mof b3_0 * Mof (C2v.r3 h))) ∧
    adj (Mof b3_0) * Mof b3_0 = (1 : ℤ) • 1 ∧
    Mof b3_0 * adj (Mof b3_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b3_0 (adjW b3_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_4 :
    (∀ h, (1 : ℤ) • (Mof (C4v.r4 (emb h)) * Mof b4_0) = (2 : ℤ) • (Mof b4_0 * Mof (C2v.r3 h))) ∧
    adj (Mof b4_0) * Mof b4_0 = (1 : ℤ) • 1 ∧
    Mof b4_0 * adj (Mof b4_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b4_0 (adjW b4_0)) (B := scW 1 oneW) (by decide +kernel)⟩

/-- A1 ⊗ A1 → A1. -/
theorem fac_0_0_0 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b0_0)) * (Mof C4v.c0_0_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 2, C2v.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1 ⊗ E → E. -/
theorem fac_0_1_1 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b1_0)) * (Mof C4v.c0_1_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 2, C2v.c0_1_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b1_1)) * (Mof C4v.c0_1_1 * Mof b1_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b1_0)) * (Mof C4v.c0_1_1 * Mof b1_1)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b1_1)) * (Mof C4v.c0_1_1 * Mof b1_1)) = (2 : ℤ) • (([(t 0 2, C2v.c0_2_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- A1 ⊗ B1 → B1. -/
theorem fac_0_2_2 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b2_0)) * (Mof C4v.c0_2_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 2, C2v.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1 ⊗ B2 → B2. -/
theorem fac_0_3_3 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b3_0)) * (Mof C4v.c0_3_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 2, C2v.c0_3_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1 ⊗ A2 → A2. -/
theorem fac_0_4_4 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b4_0)) * (Mof C4v.c0_4_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 2, C2v.c0_3_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E ⊗ A1 → E. -/
theorem fac_1_0_1 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b0_0)) * (Mof C4v.c1_0_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 2, C2v.c1_0_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b0_0)) * (Mof C4v.c1_0_1 * Mof b1_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b0_0)) * (Mof C4v.c1_0_1 * Mof b1_1)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b0_0)) * (Mof C4v.c1_0_1 * Mof b1_1)) = (2 : ℤ) • (([(t 0 2, C2v.c2_0_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ E → A1. -/
theorem fac_1_1_0 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof C4v.c1_1_0 * Mof b0_0)) = (2 : ℤ) • (([(t 1 1, C2v.c1_1_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_1)) * (Mof C4v.c1_1_0 * Mof b0_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_0)) * (Mof C4v.c1_1_0 * Mof b0_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_1)) * (Mof C4v.c1_1_0 * Mof b0_0)) = (2 : ℤ) • (([(t 1 1, C2v.c2_2_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ E → B1. -/
theorem fac_1_1_2 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof C4v.c1_1_2 * Mof b2_0)) = (2 : ℤ) • (([(t 1 1, C2v.c1_1_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_1)) * (Mof C4v.c1_1_2 * Mof b2_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_0)) * (Mof C4v.c1_1_2 * Mof b2_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_1)) * (Mof C4v.c1_1_2 * Mof b2_0)) = (2 : ℤ) • (([(t 1 (-1), C2v.c2_2_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ E → B2. -/
theorem fac_1_1_3 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof C4v.c1_1_3 * Mof b3_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_1)) * (Mof C4v.c1_1_3 * Mof b3_0)) = (2 : ℤ) • (([(t 1 1, C2v.c1_2_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_0)) * (Mof C4v.c1_1_3 * Mof b3_0)) = (2 : ℤ) • (([(t 1 1, C2v.c2_1_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_1)) * (Mof C4v.c1_1_3 * Mof b3_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ E → A2. -/
theorem fac_1_1_4 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof C4v.c1_1_4 * Mof b4_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_1)) * (Mof C4v.c1_1_4 * Mof b4_0)) = (2 : ℤ) • (([(t 1 1, C2v.c1_2_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_0)) * (Mof C4v.c1_1_4 * Mof b4_0)) = (2 : ℤ) • (([(t 1 (-1), C2v.c2_1_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_1)) * (Mof C4v.c1_1_4 * Mof b4_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ B1 → E. -/
theorem fac_1_2_1 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b2_0)) * (Mof C4v.c1_2_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 2, C2v.c1_0_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b2_0)) * (Mof C4v.c1_2_1 * Mof b1_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b2_0)) * (Mof C4v.c1_2_1 * Mof b1_1)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b2_0)) * (Mof C4v.c1_2_1 * Mof b1_1)) = (2 : ℤ) • (([(t 0 (-2), C2v.c2_0_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ B2 → E. -/
theorem fac_1_3_1 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b3_0)) * (Mof C4v.c1_3_1 * Mof b1_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b3_0)) * (Mof C4v.c1_3_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 2, C2v.c2_3_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b3_0)) * (Mof C4v.c1_3_1 * Mof b1_1)) = (2 : ℤ) • (([(t 0 2, C2v.c1_3_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b3_0)) * (Mof C4v.c1_3_1 * Mof b1_1)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ A2 → E. -/
theorem fac_1_4_1 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b4_0)) * (Mof C4v.c1_4_1 * Mof b1_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b4_0)) * (Mof C4v.c1_4_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 2, C2v.c2_3_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b4_0)) * (Mof C4v.c1_4_1 * Mof b1_1)) = (2 : ℤ) • (([(t 0 (-2), C2v.c1_3_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b4_0)) * (Mof C4v.c1_4_1 * Mof b1_1)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- B1 ⊗ A1 → B1. -/
theorem fac_2_0_2 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b0_0)) * (Mof C4v.c2_0_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 2, C2v.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1 ⊗ E → E. -/
theorem fac_2_1_1 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_0)) * (Mof C4v.c2_1_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 2, C2v.c0_1_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_1)) * (Mof C4v.c2_1_1 * Mof b1_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_0)) * (Mof C4v.c2_1_1 * Mof b1_1)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_1)) * (Mof C4v.c2_1_1 * Mof b1_1)) = (2 : ℤ) • (([(t 0 (-2), C2v.c0_2_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- B1 ⊗ B1 → A1. -/
theorem fac_2_2_0 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_0)) * (Mof C4v.c2_2_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 2, C2v.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1 ⊗ B2 → A2. -/
theorem fac_2_3_4 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b3_0)) * (Mof C4v.c2_3_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 2, C2v.c0_3_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1 ⊗ A2 → B2. -/
theorem fac_2_4_3 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b4_0)) * (Mof C4v.c2_4_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 2, C2v.c0_3_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2 ⊗ A1 → B2. -/
theorem fac_3_0_3 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b0_0)) * (Mof C4v.c3_0_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 2, C2v.c3_0_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2 ⊗ E → E. -/
theorem fac_3_1_1 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_0)) * (Mof C4v.c3_1_1 * Mof b1_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_1)) * (Mof C4v.c3_1_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 2, C2v.c3_2_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_0)) * (Mof C4v.c3_1_1 * Mof b1_1)) = (2 : ℤ) • (([(t 0 2, C2v.c3_1_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_1)) * (Mof C4v.c3_1_1 * Mof b1_1)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- B2 ⊗ B1 → A2. -/
theorem fac_3_2_4 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b2_0)) * (Mof C4v.c3_2_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 2, C2v.c3_0_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2 ⊗ B2 → A1. -/
theorem fac_3_3_0 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_0)) * (Mof C4v.c3_3_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 2, C2v.c3_3_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2 ⊗ A2 → B1. -/
theorem fac_3_4_2 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b4_0)) * (Mof C4v.c3_4_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 2, C2v.c3_3_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2 ⊗ A1 → A2. -/
theorem fac_4_0_4 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b0_0)) * (Mof C4v.c4_0_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 2, C2v.c3_0_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2 ⊗ E → E. -/
theorem fac_4_1_1 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b1_0)) * (Mof C4v.c4_1_1 * Mof b1_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b1_1)) * (Mof C4v.c4_1_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 2, C2v.c3_2_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b1_0)) * (Mof C4v.c4_1_1 * Mof b1_1)) = (2 : ℤ) • (([(t 0 (-2), C2v.c3_1_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b1_1)) * (Mof C4v.c4_1_1 * Mof b1_1)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- A2 ⊗ B1 → B2. -/
theorem fac_4_2_3 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b2_0)) * (Mof C4v.c4_2_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 2, C2v.c3_0_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2 ⊗ B2 → B1. -/
theorem fac_4_3_2 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b3_0)) * (Mof C4v.c4_3_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 2, C2v.c3_3_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2 ⊗ A2 → A1. -/
theorem fac_4_4_0 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b4_0)) * (Mof C4v.c4_4_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 2, C2v.c3_3_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)

end TabCertQ.BrC4v_C2v
