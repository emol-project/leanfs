import LeanFS.TabBranch
import LeanFS.TabC3vData
import LeanFS.TabCsData
import LeanFS.TabBrC6v_C2v

/-!
# The branching `C3v ⊃ Cs` (table `branch_C3v_Cs.json`, generated)

Written by `tools/gen_lean_branch.py`; do not edit. The numbers are those of the table: `emb h` the element of
`C3v` that is the element `h` of `Cs`, `b<x>_<a>` the matrix of the branch `a` of irrep `x` times the
scale `1`. Irreps of `C3v`: `0` = A1, `1` = E, `2` = A2; of `Cs`: `0` = A', `1` = A".
* `emb_mul`, `emb_inj` : `emb` is an injective homomorphism;
* `br_<x>` : the branches of irrep `x` intertwine, are isometries, orthogonal to each other, and complete;
* `fac_<x>_<y>_<z>` : each coupling of the group, between the adapted bases, as a combination of the couplings of
  the subgroup; the numbers are the factors of the table times `2`.
(It imports `TabBrC6v_C2v` only so that the tables are built one after another.)
-/

namespace TabCertQ.BrC3v_Cs

open TabCertQ

set_option maxRecDepth 100000

def embT : BT ℕ := BT.nd (BT.lf (0)) (BT.lf (2))

def emb (h : Fin 2) : Fin 6 := ⟨embT.get h % 6, Nat.mod_lt _ (by decide)⟩

theorem emb_ok : embCheck C3v.mul Cs.mul emb = true := by decide +kernel
theorem emb_mul : ∀ g h, emb (Cs.mul g h) = C3v.mul (emb g) (emb h) := emb_mul_of_check emb_ok
theorem emb_inj : Function.Injective emb := emb_inj_of_check emb_ok

/-- A1 ⊃ A'. -/
def b0_0 : MV 1 1 := ![![t 0 1]]
/-- E ⊃ A'. -/
def b1_0 : MV 2 1 := ![![t 0 1], ![V.z]]
/-- E ⊃ A". -/
def b1_1 : MV 2 1 := ![![V.z], ![t 0 1]]
/-- A2 ⊃ A". -/
def b2_0 : MV 1 1 := ![![t 0 1]]

theorem br_0 :
    (∀ h, (1 : ℤ) • (Mof (C3v.r0 (emb h)) * Mof b0_0) = (2 : ℤ) • (Mof b0_0 * Mof (Cs.r0 h))) ∧
    adj (Mof b0_0) * Mof b0_0 = (1 : ℤ) • 1 ∧
    Mof b0_0 * adj (Mof b0_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b0_0 (adjW b0_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_1 :
    (∀ h, (1 : ℤ) • (Mof (C3v.r1 (emb h)) * Mof b1_0) = (2 : ℤ) • (Mof b1_0 * Mof (Cs.r0 h))) ∧
    (∀ h, (1 : ℤ) • (Mof (C3v.r1 (emb h)) * Mof b1_1) = (2 : ℤ) • (Mof b1_1 * Mof (Cs.r1 h))) ∧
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
    (∀ h, (1 : ℤ) • (Mof (C3v.r2 (emb h)) * Mof b2_0) = (2 : ℤ) • (Mof b2_0 * Mof (Cs.r1 h))) ∧
    adj (Mof b2_0) * Mof b2_0 = (1 : ℤ) • 1 ∧
    Mof b2_0 * adj (Mof b2_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b2_0 (adjW b2_0)) (B := scW 1 oneW) (by decide +kernel)⟩

/-- A1 ⊗ A1 → A1. -/
theorem fac_0_0_0 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b0_0)) * (Mof C3v.c0_0_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 2, Cs.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1 ⊗ E → E. -/
theorem fac_0_1_1 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b1_0)) * (Mof C3v.c0_1_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 2, Cs.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b1_1)) * (Mof C3v.c0_1_1 * Mof b1_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b1_0)) * (Mof C3v.c0_1_1 * Mof b1_1)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b1_1)) * (Mof C3v.c0_1_1 * Mof b1_1)) = (2 : ℤ) • (([(t 0 2, Cs.c0_1_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- A1 ⊗ A2 → A2. -/
theorem fac_0_2_2 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b2_0)) * (Mof C3v.c0_2_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 2, Cs.c0_1_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E ⊗ A1 → E. -/
theorem fac_1_0_1 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b0_0)) * (Mof C3v.c1_0_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 2, Cs.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b0_0)) * (Mof C3v.c1_0_1 * Mof b1_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b0_0)) * (Mof C3v.c1_0_1 * Mof b1_1)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b0_0)) * (Mof C3v.c1_0_1 * Mof b1_1)) = (2 : ℤ) • (([(t 0 2, Cs.c1_0_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ E → A1. -/
theorem fac_1_1_0 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof C3v.c1_1_0 * Mof b0_0)) = (2 : ℤ) • (([(t 1 1, Cs.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_1)) * (Mof C3v.c1_1_0 * Mof b0_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_0)) * (Mof C3v.c1_1_0 * Mof b0_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_1)) * (Mof C3v.c1_1_0 * Mof b0_0)) = (2 : ℤ) • (([(t 1 1, Cs.c1_1_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ E → E. -/
theorem fac_1_1_1 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof C3v.c1_1_1 * Mof b1_0)) = (2 : ℤ) • (([(t 1 1, Cs.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_1)) * (Mof C3v.c1_1_1 * Mof b1_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_0)) * (Mof C3v.c1_1_1 * Mof b1_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_1)) * (Mof C3v.c1_1_1 * Mof b1_0)) = (2 : ℤ) • (([(t 1 (-1), Cs.c1_1_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof C3v.c1_1_1 * Mof b1_1)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_1)) * (Mof C3v.c1_1_1 * Mof b1_1)) = (2 : ℤ) • (([(t 1 (-1), Cs.c0_1_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_0)) * (Mof C3v.c1_1_1 * Mof b1_1)) = (2 : ℤ) • (([(t 1 (-1), Cs.c1_0_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_1)) * (Mof C3v.c1_1_1 * Mof b1_1)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ E → A2. -/
theorem fac_1_1_2 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof C3v.c1_1_2 * Mof b2_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_1)) * (Mof C3v.c1_1_2 * Mof b2_0)) = (2 : ℤ) • (([(t 1 1, Cs.c0_1_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_0)) * (Mof C3v.c1_1_2 * Mof b2_0)) = (2 : ℤ) • (([(t 1 (-1), Cs.c1_0_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_1)) * (Mof C3v.c1_1_2 * Mof b2_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ A2 → E. -/
theorem fac_1_2_1 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b2_0)) * (Mof C3v.c1_2_1 * Mof b1_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b2_0)) * (Mof C3v.c1_2_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 2, Cs.c1_1_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b2_0)) * (Mof C3v.c1_2_1 * Mof b1_1)) = (2 : ℤ) • (([(t 0 (-2), Cs.c0_1_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b2_0)) * (Mof C3v.c1_2_1 * Mof b1_1)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- A2 ⊗ A1 → A2. -/
theorem fac_2_0_2 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b0_0)) * (Mof C3v.c2_0_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 2, Cs.c1_0_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2 ⊗ E → E. -/
theorem fac_2_1_1 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_0)) * (Mof C3v.c2_1_1 * Mof b1_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_1)) * (Mof C3v.c2_1_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 2, Cs.c1_1_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_0)) * (Mof C3v.c2_1_1 * Mof b1_1)) = (2 : ℤ) • (([(t 0 (-2), Cs.c1_0_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_1)) * (Mof C3v.c2_1_1 * Mof b1_1)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- A2 ⊗ A2 → A1. -/
theorem fac_2_2_0 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_0)) * (Mof C3v.c2_2_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 2, Cs.c1_1_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)

end TabCertQ.BrC3v_Cs
