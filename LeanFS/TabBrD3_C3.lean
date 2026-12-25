import LeanFS.TabBranch
import LeanFS.TabD3Data
import LeanFS.TabC3Data
import LeanFS.TabBrD2_C2

/-!
# The branching `D3 ⊃ C3` (table `branch_D3_C3.json`, generated)

Written by `tools/gen_lean_branch.py`; do not edit. The numbers are those of the table: `emb h` the element of
`D3` that is the element `h` of `C3`, `b<x>_<a>` the matrix of the branch `a` of irrep `x` times the
scale `2`. Irreps of `D3`: `0` = A1, `1` = A2, `2` = E; of `C3`: `0` = A, `1` = E(2), `2` = E(1).
* `emb_mul`, `emb_inj` : `emb` is an injective homomorphism;
* `br_<x>` : the branches of irrep `x` intertwine, are isometries, orthogonal to each other, and complete;
* `fac_<x>_<y>_<z>` : each coupling of the group, between the adapted bases, as a combination of the couplings of
  the subgroup; the numbers are the factors of the table times `2`.
(It imports `TabBrD2_C2` only so that the tables are built one after another.)
-/

namespace TabCertQ.BrD3_C3

open TabCertQ

set_option maxRecDepth 100000

def embT : BT ℕ := BT.nd (BT.nd (BT.lf (0)) (BT.lf (3))) (BT.lf (1))

def emb (h : Fin 3) : Fin 6 := ⟨embT.get h % 6, Nat.mod_lt _ (by decide)⟩

theorem emb_ok : embCheck D3.mul C3.mul emb = true := by decide +kernel
theorem emb_mul : ∀ g h, emb (C3.mul g h) = D3.mul (emb g) (emb h) := emb_mul_of_check emb_ok
theorem emb_inj : Function.Injective emb := emb_inj_of_check emb_ok

/-- A1 ⊃ A. -/
def b0_0 : MV 1 1 := ![![t 0 2]]
/-- A2 ⊃ A. -/
def b1_0 : MV 1 1 := ![![t 0 2]]
/-- E ⊃ E(2). -/
def b2_0 : MV 2 1 := ![![t 1 1], ![t 9 1]]
/-- E ⊃ E(1). -/
def b2_1 : MV 2 1 := ![![t 1 1], ![t 9 (-1)]]

theorem br_0 :
    (∀ h, (2 : ℤ) • (Mof (D3.r0 (emb h)) * Mof b0_0) = (2 : ℤ) • (Mof b0_0 * Mof (C3.r0 h))) ∧
    adj (Mof b0_0) * Mof b0_0 = (4 : ℤ) • 1 ∧
    Mof b0_0 * adj (Mof b0_0) = (4 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b0_0 (adjW b0_0)) (B := scW 4 oneW) (by decide +kernel)⟩
theorem br_1 :
    (∀ h, (2 : ℤ) • (Mof (D3.r1 (emb h)) * Mof b1_0) = (2 : ℤ) • (Mof b1_0 * Mof (C3.r0 h))) ∧
    adj (Mof b1_0) * Mof b1_0 = (4 : ℤ) • 1 ∧
    Mof b1_0 * adj (Mof b1_0) = (4 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b1_0 (adjW b1_0)) (B := scW 4 oneW) (by decide +kernel)⟩
theorem br_2 :
    (∀ h, (2 : ℤ) • (Mof (D3.r2 (emb h)) * Mof b2_0) = (2 : ℤ) • (Mof b2_0 * Mof (C3.r1 h))) ∧
    (∀ h, (2 : ℤ) • (Mof (D3.r2 (emb h)) * Mof b2_1) = (2 : ℤ) • (Mof b2_1 * Mof (C3.r2 h))) ∧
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

/-- A1 ⊗ A1 → A1. -/
theorem fac_0_0_0 :
    (4 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b0_0)) * (Mof D3.c0_0_0 * Mof b0_0)) = (16 : ℤ) • (([(t 0 2, C3.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1 ⊗ A2 → A2. -/
theorem fac_0_1_1 :
    (4 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b1_0)) * (Mof D3.c0_1_1 * Mof b1_0)) = (16 : ℤ) • (([(t 0 2, C3.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1 ⊗ E → E. -/
theorem fac_0_2_2 :
    (4 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b2_0)) * (Mof D3.c0_2_2 * Mof b2_0)) = (16 : ℤ) • (([(t 0 2, C3.c0_1_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b2_1)) * (Mof D3.c0_2_2 * Mof b2_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b2_0)) * (Mof D3.c0_2_2 * Mof b2_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b2_1)) * (Mof D3.c0_2_2 * Mof b2_1)) = (16 : ℤ) • (([(t 0 2, C3.c0_2_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- A2 ⊗ A1 → A2. -/
theorem fac_1_0_1 :
    (4 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b0_0)) * (Mof D3.c1_0_1 * Mof b1_0)) = (16 : ℤ) • (([(t 0 2, C3.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2 ⊗ A2 → A1. -/
theorem fac_1_1_0 :
    (4 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof D3.c1_1_0 * Mof b0_0)) = (16 : ℤ) • (([(t 0 2, C3.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2 ⊗ E → E. -/
theorem fac_1_2_2 :
    (4 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b2_0)) * (Mof D3.c1_2_2 * Mof b2_0)) = (16 : ℤ) • (([(t 8 (-2), C3.c0_1_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b2_1)) * (Mof D3.c1_2_2 * Mof b2_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b2_0)) * (Mof D3.c1_2_2 * Mof b2_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b2_1)) * (Mof D3.c1_2_2 * Mof b2_1)) = (16 : ℤ) • (([(t 8 2, C3.c0_2_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ A1 → E. -/
theorem fac_2_0_2 :
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b0_0)) * (Mof D3.c2_0_2 * Mof b2_0)) = (16 : ℤ) • (([(t 0 2, C3.c1_0_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b0_0)) * (Mof D3.c2_0_2 * Mof b2_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b0_0)) * (Mof D3.c2_0_2 * Mof b2_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b0_0)) * (Mof D3.c2_0_2 * Mof b2_1)) = (16 : ℤ) • (([(t 0 2, C3.c2_0_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ A2 → E. -/
theorem fac_2_1_2 :
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_0)) * (Mof D3.c2_1_2 * Mof b2_0)) = (16 : ℤ) • (([(t 8 (-2), C3.c1_0_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b1_0)) * (Mof D3.c2_1_2 * Mof b2_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_0)) * (Mof D3.c2_1_2 * Mof b2_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b1_0)) * (Mof D3.c2_1_2 * Mof b2_1)) = (16 : ℤ) • (([(t 8 2, C3.c2_0_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ E → A1. -/
theorem fac_2_2_0 :
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_0)) * (Mof D3.c2_2_0 * Mof b0_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_1)) * (Mof D3.c2_2_0 * Mof b0_0)) = (16 : ℤ) • (([(t 1 1, C3.c1_2_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b2_0)) * (Mof D3.c2_2_0 * Mof b0_0)) = (16 : ℤ) • (([(t 1 1, C3.c2_1_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b2_1)) * (Mof D3.c2_2_0 * Mof b0_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ E → A2. -/
theorem fac_2_2_1 :
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_0)) * (Mof D3.c2_2_1 * Mof b1_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_1)) * (Mof D3.c2_2_1 * Mof b1_0)) = (16 : ℤ) • (([(t 9 1, C3.c1_2_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b2_0)) * (Mof D3.c2_2_1 * Mof b1_0)) = (16 : ℤ) • (([(t 9 (-1), C3.c2_1_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b2_1)) * (Mof D3.c2_2_1 * Mof b1_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ E → E. -/
theorem fac_2_2_2 :
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_0)) * (Mof D3.c2_2_2 * Mof b2_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_1)) * (Mof D3.c2_2_2 * Mof b2_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b2_0)) * (Mof D3.c2_2_2 * Mof b2_0)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b2_1)) * (Mof D3.c2_2_2 * Mof b2_0)) = (16 : ℤ) • (([(t 0 2, C3.c2_2_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_0)) * (Mof D3.c2_2_2 * Mof b2_1)) = (16 : ℤ) • (([(t 0 2, C3.c1_1_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_1)) * (Mof D3.c2_2_2 * Mof b2_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b2_0)) * (Mof D3.c2_2_2 * Mof b2_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b2_1)) * (Mof D3.c2_2_2 * Mof b2_1)) = (16 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩

end TabCertQ.BrD3_C3
