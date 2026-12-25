import LeanFS.TabBranch
import LeanFS.TabD3StarData
import LeanFS.TabC3StarData
import LeanFS.TabBrD2_C2Star

/-!
# The branching `D3* ⊃ C3*` (table `branch_D3_C3_double.json`, generated)

Written by `tools/gen_lean_branch.py`; do not edit. The numbers are those of the table: `emb h` the element of
`D3*` that is the element `h` of `C3*`, `b<x>_<a>` the matrix of the branch `a` of irrep `x` times the
scale `2`. Irreps of `D3*`: `0` = A1, `1` = A2, `2` = E, `3` = E1/2, `4` = A3/2(2), `5` = A3/2(1); of `C3*`: `0` = A, `1` = E(2), `2` = E(1), `3` = A1/2(2), `4` = A1/2(1), `5` = A3/2.
* `emb_mul`, `emb_inj` : `emb` is an injective homomorphism;
* `br_<x>` : the branches of irrep `x` intertwine, are isometries, orthogonal to each other, and complete;
* `fac_<x>_<y>_<z>` : each coupling of the group, between the adapted bases, as a combination of the couplings of
  the subgroup; the numbers are the factors of the table times `2`.
(It imports `TabBrD2_C2Star` only so that the tables are built one after another.)
-/

namespace TabCertQ.BrD3_C3Star

open TabCertQ

set_option maxRecDepth 100000

def embT : BT ℕ := BT.nd (BT.nd (BT.nd (BT.lf (0)) (BT.lf (8))) (BT.lf (3))) (BT.nd (BT.nd (BT.lf (1)) (BT.lf (11))) (BT.lf (6)))

def emb (h : Fin 6) : Fin 12 := ⟨embT.get h % 12, Nat.mod_lt _ (by decide)⟩

theorem emb_ok : embCheck D3Star.mul C3Star.mul emb = true := by decide +kernel
theorem emb_mul : ∀ g h, emb (C3Star.mul g h) = D3Star.mul (emb g) (emb h) := emb_mul_of_check emb_ok
theorem emb_inj : Function.Injective emb := emb_inj_of_check emb_ok

/-- A1 ⊃ A. -/
def b0_0 : MV 1 1 := ![![t 0 2]]
/-- A2 ⊃ A. -/
def b1_0 : MV 1 1 := ![![t 0 2]]
/-- E ⊃ E(2). -/
def b2_0 : MV 2 1 := ![![t 1 1], ![t 9 1]]
/-- E ⊃ E(1). -/
def b2_1 : MV 2 1 := ![![t 1 1], ![t 9 (-1)]]
/-- E1/2 ⊃ A1/2(2). -/
def b3_0 : MV 2 1 := ![![t 0 2], ![V.z]]
/-- E1/2 ⊃ A1/2(1). -/
def b3_1 : MV 2 1 := ![![V.z], ![t 0 2]]
/-- A3/2(2) ⊃ A3/2. -/
def b4_0 : MV 1 1 := ![![t 0 2]]
/-- A3/2(1) ⊃ A3/2. -/
def b5_0 : MV 1 1 := ![![t 0 2]]

theorem br_0 :
    (∀ h, (2 : ℤ) • (Mof (D3Star.r0 (emb h)) * Mof b0_0) = (2 : ℤ) • (Mof b0_0 * Mof (C3Star.r0 h))) ∧
    adj (Mof b0_0) * Mof b0_0 = (4 : ℤ) • 1 ∧
    Mof b0_0 * adj (Mof b0_0) = (4 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b0_0 (adjW b0_0)) (B := scW 4 oneW) (by decide +kernel)⟩
theorem br_1 :
    (∀ h, (2 : ℤ) • (Mof (D3Star.r1 (emb h)) * Mof b1_0) = (2 : ℤ) • (Mof b1_0 * Mof (C3Star.r0 h))) ∧
    adj (Mof b1_0) * Mof b1_0 = (4 : ℤ) • 1 ∧
    Mof b1_0 * adj (Mof b1_0) = (4 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b1_0 (adjW b1_0)) (B := scW 4 oneW) (by decide +kernel)⟩
theorem br_2 :
    (∀ h, (2 : ℤ) • (Mof (D3Star.r2 (emb h)) * Mof b2_0) = (2 : ℤ) • (Mof b2_0 * Mof (C3Star.r1 h))) ∧
    (∀ h, (2 : ℤ) • (Mof (D3Star.r2 (emb h)) * Mof b2_1) = (2 : ℤ) • (Mof b2_1 * Mof (C3Star.r2 h))) ∧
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
    (∀ h, (2 : ℤ) • (Mof (D3Star.r3 (emb h)) * Mof b3_0) = (2 : ℤ) • (Mof b3_0 * Mof (C3Star.r3 h))) ∧
    (∀ h, (2 : ℤ) • (Mof (D3Star.r3 (emb h)) * Mof b3_1) = (2 : ℤ) • (Mof b3_1 * Mof (C3Star.r4 h))) ∧
    adj (Mof b3_0) * Mof b3_0 = (4 : ℤ) • 1 ∧
    adj (Mof b3_0) * Mof b3_1 = 0 ∧
    adj (Mof b3_1) * Mof b3_1 = (4 : ℤ) • 1 ∧
    Mof b3_0 * adj (Mof b3_0) + Mof b3_1 * adj (Mof b3_1) = (4 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    adj_mul_zero_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := addW (mmW b3_0 (adjW b3_0)) (mmW b3_1 (adjW b3_1))) (B := scW 4 oneW) (by decide +kernel)⟩
theorem br_4 :
    (∀ h, (2 : ℤ) • (Mof (D3Star.r4 (emb h)) * Mof b4_0) = (2 : ℤ) • (Mof b4_0 * Mof (C3Star.r5 h))) ∧
    adj (Mof b4_0) * Mof b4_0 = (4 : ℤ) • 1 ∧
    Mof b4_0 * adj (Mof b4_0) = (4 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b4_0 (adjW b4_0)) (B := scW 4 oneW) (by decide +kernel)⟩
theorem br_5 :
    (∀ h, (2 : ℤ) • (Mof (D3Star.r5 (emb h)) * Mof b5_0) = (2 : ℤ) • (Mof b5_0 * Mof (C3Star.r5 h))) ∧
    adj (Mof b5_0) * Mof b5_0 = (4 : ℤ) • 1 ∧
    Mof b5_0 * adj (Mof b5_0) = (4 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b5_0 (adjW b5_0)) (B := scW 4 oneW) (by decide +kernel)⟩

/-- A1 ⊗ A1 → A1. -/
theorem fac_0_0_0 :
    (4 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b0_0)) * (Mof D3Star.c0_0_0 * Mof b0_0)) = (16 : ℤ) • (([(t 0 2, C3Star.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1 ⊗ A2 → A2. -/
theorem fac_0_1_1 :
    (4 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b1_0)) * (Mof D3Star.c0_1_1 * Mof b1_0)) = (16 : ℤ) • (([(t 0 2, C3Star.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1 ⊗ E → E. -/
theorem fac_0_2_2 :
    (4 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b2_0)) * (Mof D3Star.c0_2_2 * Mof b2_0)) = (16 : ℤ) • (([(t 0 2, C3Star.c0_1_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b2_1)) * (Mof D3Star.c0_2_2 * Mof b2_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b2_0)) * (Mof D3Star.c0_2_2 * Mof b2_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b2_1)) * (Mof D3Star.c0_2_2 * Mof b2_1)) = (16 : ℤ) • (([(t 0 2, C3Star.c0_2_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- A1 ⊗ E1/2 → E1/2. -/
theorem fac_0_3_3 :
    (4 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b3_0)) * (Mof D3Star.c0_3_3 * Mof b3_0)) = (16 : ℤ) • (([(t 0 2, C3Star.c0_3_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b3_1)) * (Mof D3Star.c0_3_3 * Mof b3_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b3_0)) * (Mof D3Star.c0_3_3 * Mof b3_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b3_1)) * (Mof D3Star.c0_3_3 * Mof b3_1)) = (16 : ℤ) • (([(t 0 2, C3Star.c0_4_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- A1 ⊗ A3/2(2) → A3/2(2). -/
theorem fac_0_4_4 :
    (4 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b4_0)) * (Mof D3Star.c0_4_4 * Mof b4_0)) = (16 : ℤ) • (([(t 0 2, C3Star.c0_5_5)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1 ⊗ A3/2(1) → A3/2(1). -/
theorem fac_0_5_5 :
    (4 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b5_0)) * (Mof D3Star.c0_5_5 * Mof b5_0)) = (16 : ℤ) • (([(t 0 2, C3Star.c0_5_5)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2 ⊗ A1 → A2. -/
theorem fac_1_0_1 :
    (4 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b0_0)) * (Mof D3Star.c1_0_1 * Mof b1_0)) = (16 : ℤ) • (([(t 0 2, C3Star.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2 ⊗ A2 → A1. -/
theorem fac_1_1_0 :
    (4 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof D3Star.c1_1_0 * Mof b0_0)) = (16 : ℤ) • (([(t 0 2, C3Star.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2 ⊗ E → E. -/
theorem fac_1_2_2 :
    (4 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b2_0)) * (Mof D3Star.c1_2_2 * Mof b2_0)) = (16 : ℤ) • (([(t 8 (-2), C3Star.c0_1_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b2_1)) * (Mof D3Star.c1_2_2 * Mof b2_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b2_0)) * (Mof D3Star.c1_2_2 * Mof b2_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b2_1)) * (Mof D3Star.c1_2_2 * Mof b2_1)) = (16 : ℤ) • (([(t 8 2, C3Star.c0_2_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- A2 ⊗ E1/2 → E1/2. -/
theorem fac_1_3_3 :
    (4 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b3_0)) * (Mof D3Star.c1_3_3 * Mof b3_0)) = (16 : ℤ) • (([(t 8 2, C3Star.c0_3_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b3_1)) * (Mof D3Star.c1_3_3 * Mof b3_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b3_0)) * (Mof D3Star.c1_3_3 * Mof b3_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b3_1)) * (Mof D3Star.c1_3_3 * Mof b3_1)) = (16 : ℤ) • (([(t 8 (-2), C3Star.c0_4_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- A2 ⊗ A3/2(2) → A3/2(1). -/
theorem fac_1_4_5 :
    (4 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b4_0)) * (Mof D3Star.c1_4_5 * Mof b5_0)) = (16 : ℤ) • (([(t 0 2, C3Star.c0_5_5)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2 ⊗ A3/2(1) → A3/2(2). -/
theorem fac_1_5_4 :
    (4 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b5_0)) * (Mof D3Star.c1_5_4 * Mof b4_0)) = (16 : ℤ) • (([(t 0 2, C3Star.c0_5_5)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E ⊗ A1 → E. -/
theorem fac_2_0_2 :
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b0_0)) * (Mof D3Star.c2_0_2 * Mof b2_0)) = (16 : ℤ) • (([(t 0 2, C3Star.c1_0_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b0_0)) * (Mof D3Star.c2_0_2 * Mof b2_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b0_0)) * (Mof D3Star.c2_0_2 * Mof b2_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b0_0)) * (Mof D3Star.c2_0_2 * Mof b2_1)) = (16 : ℤ) • (([(t 0 2, C3Star.c2_0_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ A2 → E. -/
theorem fac_2_1_2 :
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_0)) * (Mof D3Star.c2_1_2 * Mof b2_0)) = (16 : ℤ) • (([(t 8 (-2), C3Star.c1_0_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b1_0)) * (Mof D3Star.c2_1_2 * Mof b2_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_0)) * (Mof D3Star.c2_1_2 * Mof b2_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b1_0)) * (Mof D3Star.c2_1_2 * Mof b2_1)) = (16 : ℤ) • (([(t 8 2, C3Star.c2_0_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ E → A1. -/
theorem fac_2_2_0 :
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_0)) * (Mof D3Star.c2_2_0 * Mof b0_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_1)) * (Mof D3Star.c2_2_0 * Mof b0_0)) = (16 : ℤ) • (([(t 1 1, C3Star.c1_2_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b2_0)) * (Mof D3Star.c2_2_0 * Mof b0_0)) = (16 : ℤ) • (([(t 1 1, C3Star.c2_1_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b2_1)) * (Mof D3Star.c2_2_0 * Mof b0_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ E → A2. -/
theorem fac_2_2_1 :
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_0)) * (Mof D3Star.c2_2_1 * Mof b1_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_1)) * (Mof D3Star.c2_2_1 * Mof b1_0)) = (16 : ℤ) • (([(t 9 1, C3Star.c1_2_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b2_0)) * (Mof D3Star.c2_2_1 * Mof b1_0)) = (16 : ℤ) • (([(t 9 (-1), C3Star.c2_1_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b2_1)) * (Mof D3Star.c2_2_1 * Mof b1_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ E → E. -/
theorem fac_2_2_2 :
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_0)) * (Mof D3Star.c2_2_2 * Mof b2_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_1)) * (Mof D3Star.c2_2_2 * Mof b2_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b2_0)) * (Mof D3Star.c2_2_2 * Mof b2_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b2_1)) * (Mof D3Star.c2_2_2 * Mof b2_0)) = (16 : ℤ) • (([(t 0 2, C3Star.c2_2_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_0)) * (Mof D3Star.c2_2_2 * Mof b2_1)) = (16 : ℤ) • (([(t 0 2, C3Star.c1_1_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_1)) * (Mof D3Star.c2_2_2 * Mof b2_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b2_0)) * (Mof D3Star.c2_2_2 * Mof b2_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b2_1)) * (Mof D3Star.c2_2_2 * Mof b2_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ E1/2 → E1/2. -/
theorem fac_2_3_3 :
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b3_0)) * (Mof D3Star.c2_3_3 * Mof b3_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b3_1)) * (Mof D3Star.c2_3_3 * Mof b3_0)) = (16 : ℤ) • (([(t 8 2, C3Star.c1_4_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b3_0)) * (Mof D3Star.c2_3_3 * Mof b3_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b3_1)) * (Mof D3Star.c2_3_3 * Mof b3_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b3_0)) * (Mof D3Star.c2_3_3 * Mof b3_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b3_1)) * (Mof D3Star.c2_3_3 * Mof b3_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b3_0)) * (Mof D3Star.c2_3_3 * Mof b3_1)) = (16 : ℤ) • (([(t 8 2, C3Star.c2_3_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b3_1)) * (Mof D3Star.c2_3_3 * Mof b3_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ E1/2 → A3/2(2). -/
theorem fac_2_3_4 :
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b3_0)) * (Mof D3Star.c2_3_4 * Mof b4_0)) = (16 : ℤ) • (([(t 1 1, C3Star.c1_3_5)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b3_1)) * (Mof D3Star.c2_3_4 * Mof b4_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b3_0)) * (Mof D3Star.c2_3_4 * Mof b4_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b3_1)) * (Mof D3Star.c2_3_4 * Mof b4_0)) = (16 : ℤ) • (([(t 1 1, C3Star.c2_4_5)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ E1/2 → A3/2(1). -/
theorem fac_2_3_5 :
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b3_0)) * (Mof D3Star.c2_3_5 * Mof b5_0)) = (16 : ℤ) • (([(t 1 1, C3Star.c1_3_5)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b3_1)) * (Mof D3Star.c2_3_5 * Mof b5_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b3_0)) * (Mof D3Star.c2_3_5 * Mof b5_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b3_1)) * (Mof D3Star.c2_3_5 * Mof b5_0)) = (16 : ℤ) • (([(t 1 (-1), C3Star.c2_4_5)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ A3/2(2) → E1/2. -/
theorem fac_2_4_3 :
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b4_0)) * (Mof D3Star.c2_4_3 * Mof b3_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b4_0)) * (Mof D3Star.c2_4_3 * Mof b3_0)) = (16 : ℤ) • (([(t 0 2, C3Star.c2_5_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b4_0)) * (Mof D3Star.c2_4_3 * Mof b3_1)) = (16 : ℤ) • (([(t 0 2, C3Star.c1_5_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b4_0)) * (Mof D3Star.c2_4_3 * Mof b3_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ A3/2(1) → E1/2. -/
theorem fac_2_5_3 :
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b5_0)) * (Mof D3Star.c2_5_3 * Mof b3_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b5_0)) * (Mof D3Star.c2_5_3 * Mof b3_0)) = (16 : ℤ) • (([(t 0 2, C3Star.c2_5_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b5_0)) * (Mof D3Star.c2_5_3 * Mof b3_1)) = (16 : ℤ) • (([(t 0 (-2), C3Star.c1_5_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b5_0)) * (Mof D3Star.c2_5_3 * Mof b3_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1/2 ⊗ A1 → E1/2. -/
theorem fac_3_0_3 :
    (4 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b0_0)) * (Mof D3Star.c3_0_3 * Mof b3_0)) = (16 : ℤ) • (([(t 0 2, C3Star.c3_0_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b0_0)) * (Mof D3Star.c3_0_3 * Mof b3_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b0_0)) * (Mof D3Star.c3_0_3 * Mof b3_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b0_0)) * (Mof D3Star.c3_0_3 * Mof b3_1)) = (16 : ℤ) • (([(t 0 2, C3Star.c4_0_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1/2 ⊗ A2 → E1/2. -/
theorem fac_3_1_3 :
    (4 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_0)) * (Mof D3Star.c3_1_3 * Mof b3_0)) = (16 : ℤ) • (([(t 8 2, C3Star.c3_0_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b1_0)) * (Mof D3Star.c3_1_3 * Mof b3_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_0)) * (Mof D3Star.c3_1_3 * Mof b3_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b1_0)) * (Mof D3Star.c3_1_3 * Mof b3_1)) = (16 : ℤ) • (([(t 8 (-2), C3Star.c4_0_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1/2 ⊗ E → E1/2. -/
theorem fac_3_2_3 :
    (4 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b2_0)) * (Mof D3Star.c3_2_3 * Mof b3_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b2_1)) * (Mof D3Star.c3_2_3 * Mof b3_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b2_0)) * (Mof D3Star.c3_2_3 * Mof b3_0)) = (16 : ℤ) • (([(t 8 2, C3Star.c4_1_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b2_1)) * (Mof D3Star.c3_2_3 * Mof b3_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b2_0)) * (Mof D3Star.c3_2_3 * Mof b3_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b2_1)) * (Mof D3Star.c3_2_3 * Mof b3_1)) = (16 : ℤ) • (([(t 8 2, C3Star.c3_2_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b2_0)) * (Mof D3Star.c3_2_3 * Mof b3_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b2_1)) * (Mof D3Star.c3_2_3 * Mof b3_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1/2 ⊗ E → A3/2(2). -/
theorem fac_3_2_4 :
    (4 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b2_0)) * (Mof D3Star.c3_2_4 * Mof b4_0)) = (16 : ℤ) • (([(t 1 1, C3Star.c3_1_5)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b2_1)) * (Mof D3Star.c3_2_4 * Mof b4_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b2_0)) * (Mof D3Star.c3_2_4 * Mof b4_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b2_1)) * (Mof D3Star.c3_2_4 * Mof b4_0)) = (16 : ℤ) • (([(t 1 1, C3Star.c4_2_5)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1/2 ⊗ E → A3/2(1). -/
theorem fac_3_2_5 :
    (4 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b2_0)) * (Mof D3Star.c3_2_5 * Mof b5_0)) = (16 : ℤ) • (([(t 1 1, C3Star.c3_1_5)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b2_1)) * (Mof D3Star.c3_2_5 * Mof b5_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b2_0)) * (Mof D3Star.c3_2_5 * Mof b5_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b2_1)) * (Mof D3Star.c3_2_5 * Mof b5_0)) = (16 : ℤ) • (([(t 1 (-1), C3Star.c4_2_5)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1/2 ⊗ E1/2 → A1. -/
theorem fac_3_3_0 :
    (4 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_0)) * (Mof D3Star.c3_3_0 * Mof b0_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_1)) * (Mof D3Star.c3_3_0 * Mof b0_0)) = (16 : ℤ) • (([(t 1 1, C3Star.c3_4_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b3_0)) * (Mof D3Star.c3_3_0 * Mof b0_0)) = (16 : ℤ) • (([(t 1 (-1), C3Star.c4_3_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b3_1)) * (Mof D3Star.c3_3_0 * Mof b0_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1/2 ⊗ E1/2 → A2. -/
theorem fac_3_3_1 :
    (4 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_0)) * (Mof D3Star.c3_3_1 * Mof b1_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_1)) * (Mof D3Star.c3_3_1 * Mof b1_0)) = (16 : ℤ) • (([(t 9 1, C3Star.c3_4_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b3_0)) * (Mof D3Star.c3_3_1 * Mof b1_0)) = (16 : ℤ) • (([(t 9 1, C3Star.c4_3_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b3_1)) * (Mof D3Star.c3_3_1 * Mof b1_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1/2 ⊗ E1/2 → E. -/
theorem fac_3_3_2 :
    (4 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_0)) * (Mof D3Star.c3_3_2 * Mof b2_0)) = (16 : ℤ) • (([(t 8 2, C3Star.c3_3_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_1)) * (Mof D3Star.c3_3_2 * Mof b2_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b3_0)) * (Mof D3Star.c3_3_2 * Mof b2_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b3_1)) * (Mof D3Star.c3_3_2 * Mof b2_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_0)) * (Mof D3Star.c3_3_2 * Mof b2_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_1)) * (Mof D3Star.c3_3_2 * Mof b2_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b3_0)) * (Mof D3Star.c3_3_2 * Mof b2_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b3_1)) * (Mof D3Star.c3_3_2 * Mof b2_1)) = (16 : ℤ) • (([(t 8 (-2), C3Star.c4_4_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1/2 ⊗ A3/2(2) → E. -/
theorem fac_3_4_2 :
    (4 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b4_0)) * (Mof D3Star.c3_4_2 * Mof b2_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b4_0)) * (Mof D3Star.c3_4_2 * Mof b2_0)) = (16 : ℤ) • (([(t 0 (-2), C3Star.c4_5_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b4_0)) * (Mof D3Star.c3_4_2 * Mof b2_1)) = (16 : ℤ) • (([(t 0 2, C3Star.c3_5_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b4_0)) * (Mof D3Star.c3_4_2 * Mof b2_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1/2 ⊗ A3/2(1) → E. -/
theorem fac_3_5_2 :
    (4 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b5_0)) * (Mof D3Star.c3_5_2 * Mof b2_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b5_0)) * (Mof D3Star.c3_5_2 * Mof b2_0)) = (16 : ℤ) • (([(t 0 2, C3Star.c4_5_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b5_0)) * (Mof D3Star.c3_5_2 * Mof b2_1)) = (16 : ℤ) • (([(t 0 2, C3Star.c3_5_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b5_0)) * (Mof D3Star.c3_5_2 * Mof b2_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- A3/2(2) ⊗ A1 → A3/2(2). -/
theorem fac_4_0_4 :
    (4 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b0_0)) * (Mof D3Star.c4_0_4 * Mof b4_0)) = (16 : ℤ) • (([(t 0 2, C3Star.c5_0_5)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A3/2(2) ⊗ A2 → A3/2(1). -/
theorem fac_4_1_5 :
    (4 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b1_0)) * (Mof D3Star.c4_1_5 * Mof b5_0)) = (16 : ℤ) • (([(t 0 2, C3Star.c5_0_5)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A3/2(2) ⊗ E → E1/2. -/
theorem fac_4_2_3 :
    (4 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b2_0)) * (Mof D3Star.c4_2_3 * Mof b3_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b2_1)) * (Mof D3Star.c4_2_3 * Mof b3_0)) = (16 : ℤ) • (([(t 0 2, C3Star.c5_2_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b2_0)) * (Mof D3Star.c4_2_3 * Mof b3_1)) = (16 : ℤ) • (([(t 0 2, C3Star.c5_1_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b2_1)) * (Mof D3Star.c4_2_3 * Mof b3_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- A3/2(2) ⊗ E1/2 → E. -/
theorem fac_4_3_2 :
    (4 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b3_0)) * (Mof D3Star.c4_3_2 * Mof b2_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b3_1)) * (Mof D3Star.c4_3_2 * Mof b2_0)) = (16 : ℤ) • (([(t 0 (-2), C3Star.c5_4_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b3_0)) * (Mof D3Star.c4_3_2 * Mof b2_1)) = (16 : ℤ) • (([(t 0 2, C3Star.c5_3_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b3_1)) * (Mof D3Star.c4_3_2 * Mof b2_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- A3/2(2) ⊗ A3/2(2) → A2. -/
theorem fac_4_4_1 :
    (4 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b4_0)) * (Mof D3Star.c4_4_1 * Mof b1_0)) = (16 : ℤ) • (([(t 0 2, C3Star.c5_5_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A3/2(2) ⊗ A3/2(1) → A1. -/
theorem fac_4_5_0 :
    (4 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b5_0)) * (Mof D3Star.c4_5_0 * Mof b0_0)) = (16 : ℤ) • (([(t 0 2, C3Star.c5_5_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A3/2(1) ⊗ A1 → A3/2(1). -/
theorem fac_5_0_5 :
    (4 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b0_0)) * (Mof D3Star.c5_0_5 * Mof b5_0)) = (16 : ℤ) • (([(t 0 2, C3Star.c5_0_5)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A3/2(1) ⊗ A2 → A3/2(2). -/
theorem fac_5_1_4 :
    (4 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b1_0)) * (Mof D3Star.c5_1_4 * Mof b4_0)) = (16 : ℤ) • (([(t 0 2, C3Star.c5_0_5)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A3/2(1) ⊗ E → E1/2. -/
theorem fac_5_2_3 :
    (4 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b2_0)) * (Mof D3Star.c5_2_3 * Mof b3_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b2_1)) * (Mof D3Star.c5_2_3 * Mof b3_0)) = (16 : ℤ) • (([(t 0 2, C3Star.c5_2_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b2_0)) * (Mof D3Star.c5_2_3 * Mof b3_1)) = (16 : ℤ) • (([(t 0 (-2), C3Star.c5_1_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b2_1)) * (Mof D3Star.c5_2_3 * Mof b3_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- A3/2(1) ⊗ E1/2 → E. -/
theorem fac_5_3_2 :
    (4 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b3_0)) * (Mof D3Star.c5_3_2 * Mof b2_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b3_1)) * (Mof D3Star.c5_3_2 * Mof b2_0)) = (16 : ℤ) • (([(t 0 2, C3Star.c5_4_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b3_0)) * (Mof D3Star.c5_3_2 * Mof b2_1)) = (16 : ℤ) • (([(t 0 2, C3Star.c5_3_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b3_1)) * (Mof D3Star.c5_3_2 * Mof b2_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- A3/2(1) ⊗ A3/2(2) → A1. -/
theorem fac_5_4_0 :
    (4 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b4_0)) * (Mof D3Star.c5_4_0 * Mof b0_0)) = (16 : ℤ) • (([(t 0 2, C3Star.c5_5_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A3/2(1) ⊗ A3/2(1) → A2. -/
theorem fac_5_5_1 :
    (4 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b5_0)) * (Mof D3Star.c5_5_1 * Mof b1_0)) = (16 : ℤ) • (([(t 0 2, C3Star.c5_5_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)

end TabCertQ.BrD3_C3Star
