import LeanFS.TabBranch
import LeanFS.TabOData
import LeanFS.TabD4Data
import LeanFS.TabD6dStarPent

/-!
# The branching `O ⊃ D4` (table `branch_O_D4.json`, generated)

Written by `tools/gen_lean_branch.py`; do not edit. The numbers are those of the table: `emb h` the element of
`O` that is the element `h` of `D4`, `b<x>_<a>` the matrix of the branch `a` of irrep `x` times the
scale `1`. Irreps of `O`: `0` = A1, `1` = T1, `2` = E, `3` = T2, `4` = A2; of `D4`: `0` = A1, `1` = A2, `2` = E, `3` = B1, `4` = B2.
* `emb_mul`, `emb_inj` : `emb` is an injective homomorphism;
* `br_<x>` : the branches of irrep `x` intertwine, are isometries, orthogonal to each other, and complete;
* `fac_<x>_<y>_<z>` : each coupling of the group, between the adapted bases, as a combination of the couplings of
  the subgroup; the numbers are the factors of the table times `6`.
(It imports `TabD6dStarPent` only so that the tables are built one after another.)
-/

namespace TabCertQ.BrO_D4

open TabCertQ

set_option maxRecDepth 100000

def embT : BT ℕ := BT.nd (BT.nd (BT.nd (BT.lf (0)) (BT.lf (18))) (BT.nd (BT.lf (20)) (BT.lf (8)))) (BT.nd (BT.nd (BT.lf (2)) (BT.lf (23))) (BT.nd (BT.lf (6)) (BT.lf (19))))

def emb (h : Fin 8) : Fin 24 := ⟨embT.get h % 24, Nat.mod_lt _ (by decide)⟩

theorem emb_ok : embCheck O.mul D4.mul emb = true := by decide +kernel
theorem emb_mul : ∀ g h, emb (D4.mul g h) = O.mul (emb g) (emb h) := emb_mul_of_check emb_ok
theorem emb_inj : Function.Injective emb := emb_inj_of_check emb_ok

/-- A1 ⊃ A1. -/
def b0_0 : MV 1 1 := ![![t 0 1]]
/-- T1 ⊃ A2. -/
def b1_0 : MV 3 1 := ![![t 0 1], ![V.z], ![V.z]]
/-- T1 ⊃ E. -/
def b1_1 : MV 3 2 := ![![V.z, V.z], ![t 0 1, V.z], ![V.z, t 0 1]]
/-- E ⊃ A1. -/
def b2_0 : MV 2 1 := ![![t 0 1], ![V.z]]
/-- E ⊃ B1. -/
def b2_1 : MV 2 1 := ![![V.z], ![t 0 1]]
/-- T2 ⊃ E. -/
def b3_0 : MV 3 2 := ![![V.z, t 0 (-1)], ![t 0 1, V.z], ![V.z, V.z]]
/-- T2 ⊃ B2. -/
def b3_1 : MV 3 1 := ![![V.z], ![V.z], ![t 0 1]]
/-- A2 ⊃ B1. -/
def b4_0 : MV 1 1 := ![![t 0 1]]

theorem br_0 :
    (∀ h, (2 : ℤ) • (Mof (O.r0 (emb h)) * Mof b0_0) = (6 : ℤ) • (Mof b0_0 * Mof (D4.r0 h))) ∧
    adj (Mof b0_0) * Mof b0_0 = (1 : ℤ) • 1 ∧
    Mof b0_0 * adj (Mof b0_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b0_0 (adjW b0_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_1 :
    (∀ h, (2 : ℤ) • (Mof (O.r1 (emb h)) * Mof b1_0) = (6 : ℤ) • (Mof b1_0 * Mof (D4.r1 h))) ∧
    (∀ h, (2 : ℤ) • (Mof (O.r1 (emb h)) * Mof b1_1) = (6 : ℤ) • (Mof b1_1 * Mof (D4.r2 h))) ∧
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
    (∀ h, (2 : ℤ) • (Mof (O.r2 (emb h)) * Mof b2_0) = (6 : ℤ) • (Mof b2_0 * Mof (D4.r0 h))) ∧
    (∀ h, (2 : ℤ) • (Mof (O.r2 (emb h)) * Mof b2_1) = (6 : ℤ) • (Mof b2_1 * Mof (D4.r3 h))) ∧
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
    (∀ h, (2 : ℤ) • (Mof (O.r3 (emb h)) * Mof b3_0) = (6 : ℤ) • (Mof b3_0 * Mof (D4.r2 h))) ∧
    (∀ h, (2 : ℤ) • (Mof (O.r3 (emb h)) * Mof b3_1) = (6 : ℤ) • (Mof b3_1 * Mof (D4.r4 h))) ∧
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
    (∀ h, (2 : ℤ) • (Mof (O.r4 (emb h)) * Mof b4_0) = (6 : ℤ) • (Mof b4_0 * Mof (D4.r3 h))) ∧
    adj (Mof b4_0) * Mof b4_0 = (1 : ℤ) • 1 ∧
    Mof b4_0 * adj (Mof b4_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b4_0 (adjW b4_0)) (B := scW 1 oneW) (by decide +kernel)⟩

/-- A1 ⊗ A1 → A1. -/
theorem fac_0_0_0 :
    (12 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b0_0)) * (Mof O.c0_0_0 * Mof b0_0)) = (6 : ℤ) • (([(t 0 6, D4.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1 ⊗ T1 → T1. -/
theorem fac_0_1_1 :
    (12 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b1_0)) * (Mof O.c0_1_1 * Mof b1_0)) = (6 : ℤ) • (([(t 0 6, D4.c0_1_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b1_1)) * (Mof O.c0_1_1 * Mof b1_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b1_0)) * (Mof O.c0_1_1 * Mof b1_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b1_1)) * (Mof O.c0_1_1 * Mof b1_1)) = (6 : ℤ) • (([(t 0 6, D4.c0_2_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- A1 ⊗ E → E. -/
theorem fac_0_2_2 :
    (12 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b2_0)) * (Mof O.c0_2_2 * Mof b2_0)) = (6 : ℤ) • (([(t 0 6, D4.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b2_1)) * (Mof O.c0_2_2 * Mof b2_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b2_0)) * (Mof O.c0_2_2 * Mof b2_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b2_1)) * (Mof O.c0_2_2 * Mof b2_1)) = (6 : ℤ) • (([(t 0 6, D4.c0_3_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- A1 ⊗ T2 → T2. -/
theorem fac_0_3_3 :
    (12 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b3_0)) * (Mof O.c0_3_3 * Mof b3_0)) = (6 : ℤ) • (([(t 0 6, D4.c0_2_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b3_1)) * (Mof O.c0_3_3 * Mof b3_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b3_0)) * (Mof O.c0_3_3 * Mof b3_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b3_1)) * (Mof O.c0_3_3 * Mof b3_1)) = (6 : ℤ) • (([(t 0 6, D4.c0_4_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- A1 ⊗ A2 → A2. -/
theorem fac_0_4_4 :
    (12 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b4_0)) * (Mof O.c0_4_4 * Mof b4_0)) = (6 : ℤ) • (([(t 0 6, D4.c0_3_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1 ⊗ A1 → T1. -/
theorem fac_1_0_1 :
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b0_0)) * (Mof O.c1_0_1 * Mof b1_0)) = (6 : ℤ) • (([(t 0 6, D4.c1_0_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b0_0)) * (Mof O.c1_0_1 * Mof b1_0)) = (6 : ℤ) • (([] :
      List (V × MV (2 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b0_0)) * (Mof O.c1_0_1 * Mof b1_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b0_0)) * (Mof O.c1_0_1 * Mof b1_1)) = (6 : ℤ) • (([(t 0 6, D4.c2_0_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T1 ⊗ T1 → A1. -/
theorem fac_1_1_0 :
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof O.c1_1_0 * Mof b0_0)) = (6 : ℤ) • (([(t 2 2, D4.c1_1_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_1)) * (Mof O.c1_1_0 * Mof b0_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_0)) * (Mof O.c1_1_0 * Mof b0_0)) = (6 : ℤ) • (([] :
      List (V × MV (2 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_1)) * (Mof O.c1_1_0 * Mof b0_0)) = (6 : ℤ) • (([(t 3 2, D4.c2_2_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T1 ⊗ T1 → T1. -/
theorem fac_1_1_1 :
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof O.c1_1_1 * Mof b1_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_1)) * (Mof O.c1_1_1 * Mof b1_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_0)) * (Mof O.c1_1_1 * Mof b1_0)) = (6 : ℤ) • (([] :
      List (V × MV (2 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_1)) * (Mof O.c1_1_1 * Mof b1_0)) = (6 : ℤ) • (([(t 0 6, D4.c2_2_1)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof O.c1_1_1 * Mof b1_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_1)) * (Mof O.c1_1_1 * Mof b1_1)) = (6 : ℤ) • (([(t 1 (-3), D4.c1_2_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_0)) * (Mof O.c1_1_1 * Mof b1_1)) = (6 : ℤ) • (([(t 1 3, D4.c2_1_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_1)) * (Mof O.c1_1_1 * Mof b1_1)) = (6 : ℤ) • (([] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T1 ⊗ T1 → E. -/
theorem fac_1_1_2 :
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof O.c1_1_2 * Mof b2_0)) = (6 : ℤ) • (([(t 3 2, D4.c1_1_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_1)) * (Mof O.c1_1_2 * Mof b2_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_0)) * (Mof O.c1_1_2 * Mof b2_0)) = (6 : ℤ) • (([] :
      List (V × MV (2 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_1)) * (Mof O.c1_1_2 * Mof b2_0)) = (6 : ℤ) • (([(t 2 (-2), D4.c2_2_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof O.c1_1_2 * Mof b2_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_1)) * (Mof O.c1_1_2 * Mof b2_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_0)) * (Mof O.c1_1_2 * Mof b2_1)) = (6 : ℤ) • (([] :
      List (V × MV (2 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_1)) * (Mof O.c1_1_2 * Mof b2_1)) = (6 : ℤ) • (([(t 0 6, D4.c2_2_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T1 ⊗ T1 → T2. -/
theorem fac_1_1_3 :
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof O.c1_1_3 * Mof b3_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_1)) * (Mof O.c1_1_3 * Mof b3_0)) = (6 : ℤ) • (([(t 1 3, D4.c1_2_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_0)) * (Mof O.c1_1_3 * Mof b3_0)) = (6 : ℤ) • (([(t 1 3, D4.c2_1_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_1)) * (Mof O.c1_1_3 * Mof b3_0)) = (6 : ℤ) • (([] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof O.c1_1_3 * Mof b3_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_1)) * (Mof O.c1_1_3 * Mof b3_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_0)) * (Mof O.c1_1_3 * Mof b3_1)) = (6 : ℤ) • (([] :
      List (V × MV (2 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_1)) * (Mof O.c1_1_3 * Mof b3_1)) = (6 : ℤ) • (([(t 0 6, D4.c2_2_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T1 ⊗ E → T1. -/
theorem fac_1_2_1 :
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b2_0)) * (Mof O.c1_2_1 * Mof b1_0)) = (6 : ℤ) • (([(t 0 6, D4.c1_0_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b2_1)) * (Mof O.c1_2_1 * Mof b1_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b2_0)) * (Mof O.c1_2_1 * Mof b1_0)) = (6 : ℤ) • (([] :
      List (V × MV (2 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b2_1)) * (Mof O.c1_2_1 * Mof b1_0)) = (6 : ℤ) • (([] :
      List (V × MV (2 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b2_0)) * (Mof O.c1_2_1 * Mof b1_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b2_1)) * (Mof O.c1_2_1 * Mof b1_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b2_0)) * (Mof O.c1_2_1 * Mof b1_1)) = (6 : ℤ) • (([(t 0 (-3), D4.c2_0_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b2_1)) * (Mof O.c1_2_1 * Mof b1_1)) = (6 : ℤ) • (([(t 2 3, D4.c2_3_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T1 ⊗ E → T2. -/
theorem fac_1_2_3 :
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b2_0)) * (Mof O.c1_2_3 * Mof b3_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b2_1)) * (Mof O.c1_2_3 * Mof b3_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b2_0)) * (Mof O.c1_2_3 * Mof b3_0)) = (6 : ℤ) • (([(t 2 (-3), D4.c2_0_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b2_1)) * (Mof O.c1_2_3 * Mof b3_0)) = (6 : ℤ) • (([(t 0 (-3), D4.c2_3_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b2_0)) * (Mof O.c1_2_3 * Mof b3_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b2_1)) * (Mof O.c1_2_3 * Mof b3_1)) = (6 : ℤ) • (([(t 0 6, D4.c1_3_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b2_0)) * (Mof O.c1_2_3 * Mof b3_1)) = (6 : ℤ) • (([] :
      List (V × MV (2 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b2_1)) * (Mof O.c1_2_3 * Mof b3_1)) = (6 : ℤ) • (([] :
      List (V × MV (2 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T1 ⊗ T2 → T1. -/
theorem fac_1_3_1 :
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b3_0)) * (Mof O.c1_3_1 * Mof b1_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b3_1)) * (Mof O.c1_3_1 * Mof b1_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b3_0)) * (Mof O.c1_3_1 * Mof b1_0)) = (6 : ℤ) • (([(t 0 (-6), D4.c2_2_1)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b3_1)) * (Mof O.c1_3_1 * Mof b1_0)) = (6 : ℤ) • (([] :
      List (V × MV (2 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b3_0)) * (Mof O.c1_3_1 * Mof b1_1)) = (6 : ℤ) • (([(t 1 (-3), D4.c1_2_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b3_1)) * (Mof O.c1_3_1 * Mof b1_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b3_0)) * (Mof O.c1_3_1 * Mof b1_1)) = (6 : ℤ) • (([] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b3_1)) * (Mof O.c1_3_1 * Mof b1_1)) = (6 : ℤ) • (([(t 1 3, D4.c2_4_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T1 ⊗ T2 → E. -/
theorem fac_1_3_2 :
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b3_0)) * (Mof O.c1_3_2 * Mof b2_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b3_1)) * (Mof O.c1_3_2 * Mof b2_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b3_0)) * (Mof O.c1_3_2 * Mof b2_0)) = (6 : ℤ) • (([(t 0 6, D4.c2_2_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b3_1)) * (Mof O.c1_3_2 * Mof b2_0)) = (6 : ℤ) • (([] :
      List (V × MV (2 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b3_0)) * (Mof O.c1_3_2 * Mof b2_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b3_1)) * (Mof O.c1_3_2 * Mof b2_1)) = (6 : ℤ) • (([(t 3 (-2), D4.c1_4_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b3_0)) * (Mof O.c1_3_2 * Mof b2_1)) = (6 : ℤ) • (([(t 2 2, D4.c2_2_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b3_1)) * (Mof O.c1_3_2 * Mof b2_1)) = (6 : ℤ) • (([] :
      List (V × MV (2 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T1 ⊗ T2 → T2. -/
theorem fac_1_3_3 :
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b3_0)) * (Mof O.c1_3_3 * Mof b3_0)) = (6 : ℤ) • (([(t 1 3, D4.c1_2_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b3_1)) * (Mof O.c1_3_3 * Mof b3_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b3_0)) * (Mof O.c1_3_3 * Mof b3_0)) = (6 : ℤ) • (([] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b3_1)) * (Mof O.c1_3_3 * Mof b3_0)) = (6 : ℤ) • (([(t 1 3, D4.c2_4_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b3_0)) * (Mof O.c1_3_3 * Mof b3_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b3_1)) * (Mof O.c1_3_3 * Mof b3_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b3_0)) * (Mof O.c1_3_3 * Mof b3_1)) = (6 : ℤ) • (([(t 0 (-6), D4.c2_2_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b3_1)) * (Mof O.c1_3_3 * Mof b3_1)) = (6 : ℤ) • (([] :
      List (V × MV (2 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T1 ⊗ T2 → A2. -/
theorem fac_1_3_4 :
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b3_0)) * (Mof O.c1_3_4 * Mof b4_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b3_1)) * (Mof O.c1_3_4 * Mof b4_0)) = (6 : ℤ) • (([(t 2 2, D4.c1_4_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b3_0)) * (Mof O.c1_3_4 * Mof b4_0)) = (6 : ℤ) • (([(t 3 2, D4.c2_2_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b3_1)) * (Mof O.c1_3_4 * Mof b4_0)) = (6 : ℤ) • (([] :
      List (V × MV (2 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T1 ⊗ A2 → T2. -/
theorem fac_1_4_3 :
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b4_0)) * (Mof O.c1_4_3 * Mof b3_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b4_0)) * (Mof O.c1_4_3 * Mof b3_0)) = (6 : ℤ) • (([(t 0 6, D4.c2_3_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b4_0)) * (Mof O.c1_4_3 * Mof b3_1)) = (6 : ℤ) • (([(t 0 6, D4.c1_3_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b4_0)) * (Mof O.c1_4_3 * Mof b3_1)) = (6 : ℤ) • (([] :
      List (V × MV (2 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ A1 → E. -/
theorem fac_2_0_2 :
    (12 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b0_0)) * (Mof O.c2_0_2 * Mof b2_0)) = (6 : ℤ) • (([(t 0 6, D4.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b0_0)) * (Mof O.c2_0_2 * Mof b2_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b0_0)) * (Mof O.c2_0_2 * Mof b2_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b0_0)) * (Mof O.c2_0_2 * Mof b2_1)) = (6 : ℤ) • (([(t 0 6, D4.c3_0_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ T1 → T1. -/
theorem fac_2_1_1 :
    (12 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_0)) * (Mof O.c2_1_1 * Mof b1_0)) = (6 : ℤ) • (([(t 0 6, D4.c0_1_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_1)) * (Mof O.c2_1_1 * Mof b1_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b1_0)) * (Mof O.c2_1_1 * Mof b1_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b1_1)) * (Mof O.c2_1_1 * Mof b1_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_0)) * (Mof O.c2_1_1 * Mof b1_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_1)) * (Mof O.c2_1_1 * Mof b1_1)) = (6 : ℤ) • (([(t 0 (-3), D4.c0_2_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b1_0)) * (Mof O.c2_1_1 * Mof b1_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b1_1)) * (Mof O.c2_1_1 * Mof b1_1)) = (6 : ℤ) • (([(t 2 3, D4.c3_2_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ T1 → T2. -/
theorem fac_2_1_3 :
    (12 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_0)) * (Mof O.c2_1_3 * Mof b3_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_1)) * (Mof O.c2_1_3 * Mof b3_0)) = (6 : ℤ) • (([(t 2 (-3), D4.c0_2_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b1_0)) * (Mof O.c2_1_3 * Mof b3_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b1_1)) * (Mof O.c2_1_3 * Mof b3_0)) = (6 : ℤ) • (([(t 0 (-3), D4.c3_2_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_0)) * (Mof O.c2_1_3 * Mof b3_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_1)) * (Mof O.c2_1_3 * Mof b3_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b1_0)) * (Mof O.c2_1_3 * Mof b3_1)) = (6 : ℤ) • (([(t 0 6, D4.c3_1_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b1_1)) * (Mof O.c2_1_3 * Mof b3_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ E → A1. -/
theorem fac_2_2_0 :
    (12 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_0)) * (Mof O.c2_2_0 * Mof b0_0)) = (6 : ℤ) • (([(t 1 3, D4.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_1)) * (Mof O.c2_2_0 * Mof b0_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b2_0)) * (Mof O.c2_2_0 * Mof b0_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b2_1)) * (Mof O.c2_2_0 * Mof b0_0)) = (6 : ℤ) • (([(t 1 3, D4.c3_3_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ E → E. -/
theorem fac_2_2_2 :
    (12 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_0)) * (Mof O.c2_2_2 * Mof b2_0)) = (6 : ℤ) • (([(t 1 3, D4.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_1)) * (Mof O.c2_2_2 * Mof b2_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b2_0)) * (Mof O.c2_2_2 * Mof b2_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b2_1)) * (Mof O.c2_2_2 * Mof b2_0)) = (6 : ℤ) • (([(t 1 (-3), D4.c3_3_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_0)) * (Mof O.c2_2_2 * Mof b2_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_1)) * (Mof O.c2_2_2 * Mof b2_1)) = (6 : ℤ) • (([(t 1 (-3), D4.c0_3_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b2_0)) * (Mof O.c2_2_2 * Mof b2_1)) = (6 : ℤ) • (([(t 1 (-3), D4.c3_0_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b2_1)) * (Mof O.c2_2_2 * Mof b2_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ E → A2. -/
theorem fac_2_2_4 :
    (12 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_0)) * (Mof O.c2_2_4 * Mof b4_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_1)) * (Mof O.c2_2_4 * Mof b4_0)) = (6 : ℤ) • (([(t 1 3, D4.c0_3_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b2_0)) * (Mof O.c2_2_4 * Mof b4_0)) = (6 : ℤ) • (([(t 1 (-3), D4.c3_0_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b2_1)) * (Mof O.c2_2_4 * Mof b4_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ T2 → T1. -/
theorem fac_2_3_1 :
    (12 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b3_0)) * (Mof O.c2_3_1 * Mof b1_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b3_1)) * (Mof O.c2_3_1 * Mof b1_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b3_0)) * (Mof O.c2_3_1 * Mof b1_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b3_1)) * (Mof O.c2_3_1 * Mof b1_0)) = (6 : ℤ) • (([(t 0 6, D4.c3_4_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b3_0)) * (Mof O.c2_3_1 * Mof b1_1)) = (6 : ℤ) • (([(t 2 (-3), D4.c0_2_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b3_1)) * (Mof O.c2_3_1 * Mof b1_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b3_0)) * (Mof O.c2_3_1 * Mof b1_1)) = (6 : ℤ) • (([(t 0 (-3), D4.c3_2_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b3_1)) * (Mof O.c2_3_1 * Mof b1_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ T2 → T2. -/
theorem fac_2_3_3 :
    (12 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b3_0)) * (Mof O.c2_3_3 * Mof b3_0)) = (6 : ℤ) • (([(t 0 3, D4.c0_2_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b3_1)) * (Mof O.c2_3_3 * Mof b3_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b3_0)) * (Mof O.c2_3_3 * Mof b3_0)) = (6 : ℤ) • (([(t 2 (-3), D4.c3_2_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b3_1)) * (Mof O.c2_3_3 * Mof b3_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b3_0)) * (Mof O.c2_3_3 * Mof b3_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b3_1)) * (Mof O.c2_3_3 * Mof b3_1)) = (6 : ℤ) • (([(t 0 (-6), D4.c0_4_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b3_0)) * (Mof O.c2_3_3 * Mof b3_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b3_1)) * (Mof O.c2_3_3 * Mof b3_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ A2 → E. -/
theorem fac_2_4_2 :
    (12 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b4_0)) * (Mof O.c2_4_2 * Mof b2_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b4_0)) * (Mof O.c2_4_2 * Mof b2_0)) = (6 : ℤ) • (([(t 0 6, D4.c3_3_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b4_0)) * (Mof O.c2_4_2 * Mof b2_1)) = (6 : ℤ) • (([(t 0 (-6), D4.c0_3_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b4_0)) * (Mof O.c2_4_2 * Mof b2_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T2 ⊗ A1 → T2. -/
theorem fac_3_0_3 :
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b0_0)) * (Mof O.c3_0_3 * Mof b3_0)) = (6 : ℤ) • (([(t 0 6, D4.c2_0_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b0_0)) * (Mof O.c3_0_3 * Mof b3_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b0_0)) * (Mof O.c3_0_3 * Mof b3_1)) = (6 : ℤ) • (([] :
      List (V × MV (2 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b0_0)) * (Mof O.c3_0_3 * Mof b3_1)) = (6 : ℤ) • (([(t 0 6, D4.c4_0_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T2 ⊗ T1 → T1. -/
theorem fac_3_1_1 :
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_0)) * (Mof O.c3_1_1 * Mof b1_0)) = (6 : ℤ) • (([] :
      List (V × MV (2 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_1)) * (Mof O.c3_1_1 * Mof b1_0)) = (6 : ℤ) • (([(t 0 6, D4.c2_2_1)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b1_0)) * (Mof O.c3_1_1 * Mof b1_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b1_1)) * (Mof O.c3_1_1 * Mof b1_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_0)) * (Mof O.c3_1_1 * Mof b1_1)) = (6 : ℤ) • (([(t 1 (-3), D4.c2_1_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_1)) * (Mof O.c3_1_1 * Mof b1_1)) = (6 : ℤ) • (([] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b1_0)) * (Mof O.c3_1_1 * Mof b1_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b1_1)) * (Mof O.c3_1_1 * Mof b1_1)) = (6 : ℤ) • (([(t 1 3, D4.c4_2_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T2 ⊗ T1 → E. -/
theorem fac_3_1_2 :
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_0)) * (Mof O.c3_1_2 * Mof b2_0)) = (6 : ℤ) • (([] :
      List (V × MV (2 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_1)) * (Mof O.c3_1_2 * Mof b2_0)) = (6 : ℤ) • (([(t 0 (-6), D4.c2_2_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b1_0)) * (Mof O.c3_1_2 * Mof b2_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b1_1)) * (Mof O.c3_1_2 * Mof b2_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_0)) * (Mof O.c3_1_2 * Mof b2_1)) = (6 : ℤ) • (([] :
      List (V × MV (2 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_1)) * (Mof O.c3_1_2 * Mof b2_1)) = (6 : ℤ) • (([(t 2 (-2), D4.c2_2_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b1_0)) * (Mof O.c3_1_2 * Mof b2_1)) = (6 : ℤ) • (([(t 3 2, D4.c4_1_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b1_1)) * (Mof O.c3_1_2 * Mof b2_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T2 ⊗ T1 → T2. -/
theorem fac_3_1_3 :
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_0)) * (Mof O.c3_1_3 * Mof b3_0)) = (6 : ℤ) • (([(t 1 3, D4.c2_1_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_1)) * (Mof O.c3_1_3 * Mof b3_0)) = (6 : ℤ) • (([] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b1_0)) * (Mof O.c3_1_3 * Mof b3_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b1_1)) * (Mof O.c3_1_3 * Mof b3_0)) = (6 : ℤ) • (([(t 1 3, D4.c4_2_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_0)) * (Mof O.c3_1_3 * Mof b3_1)) = (6 : ℤ) • (([] :
      List (V × MV (2 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_1)) * (Mof O.c3_1_3 * Mof b3_1)) = (6 : ℤ) • (([(t 0 (-6), D4.c2_2_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b1_0)) * (Mof O.c3_1_3 * Mof b3_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b1_1)) * (Mof O.c3_1_3 * Mof b3_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T2 ⊗ T1 → A2. -/
theorem fac_3_1_4 :
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_0)) * (Mof O.c3_1_4 * Mof b4_0)) = (6 : ℤ) • (([] :
      List (V × MV (2 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_1)) * (Mof O.c3_1_4 * Mof b4_0)) = (6 : ℤ) • (([(t 3 2, D4.c2_2_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b1_0)) * (Mof O.c3_1_4 * Mof b4_0)) = (6 : ℤ) • (([(t 2 2, D4.c4_1_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b1_1)) * (Mof O.c3_1_4 * Mof b4_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T2 ⊗ E → T1. -/
theorem fac_3_2_1 :
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b2_0)) * (Mof O.c3_2_1 * Mof b1_0)) = (6 : ℤ) • (([] :
      List (V × MV (2 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b2_1)) * (Mof O.c3_2_1 * Mof b1_0)) = (6 : ℤ) • (([] :
      List (V × MV (2 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b2_0)) * (Mof O.c3_2_1 * Mof b1_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b2_1)) * (Mof O.c3_2_1 * Mof b1_0)) = (6 : ℤ) • (([(t 0 6, D4.c4_3_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b2_0)) * (Mof O.c3_2_1 * Mof b1_1)) = (6 : ℤ) • (([(t 2 (-3), D4.c2_0_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b2_1)) * (Mof O.c3_2_1 * Mof b1_1)) = (6 : ℤ) • (([(t 0 (-3), D4.c2_3_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b2_0)) * (Mof O.c3_2_1 * Mof b1_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b2_1)) * (Mof O.c3_2_1 * Mof b1_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T2 ⊗ E → T2. -/
theorem fac_3_2_3 :
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b2_0)) * (Mof O.c3_2_3 * Mof b3_0)) = (6 : ℤ) • (([(t 0 3, D4.c2_0_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b2_1)) * (Mof O.c3_2_3 * Mof b3_0)) = (6 : ℤ) • (([(t 2 (-3), D4.c2_3_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b2_0)) * (Mof O.c3_2_3 * Mof b3_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b2_1)) * (Mof O.c3_2_3 * Mof b3_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b2_0)) * (Mof O.c3_2_3 * Mof b3_1)) = (6 : ℤ) • (([] :
      List (V × MV (2 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b2_1)) * (Mof O.c3_2_3 * Mof b3_1)) = (6 : ℤ) • (([] :
      List (V × MV (2 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b2_0)) * (Mof O.c3_2_3 * Mof b3_1)) = (6 : ℤ) • (([(t 0 (-6), D4.c4_0_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b2_1)) * (Mof O.c3_2_3 * Mof b3_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T2 ⊗ T2 → A1. -/
theorem fac_3_3_0 :
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_0)) * (Mof O.c3_3_0 * Mof b0_0)) = (6 : ℤ) • (([(t 3 2, D4.c2_2_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_1)) * (Mof O.c3_3_0 * Mof b0_0)) = (6 : ℤ) • (([] :
      List (V × MV (2 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b3_0)) * (Mof O.c3_3_0 * Mof b0_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b3_1)) * (Mof O.c3_3_0 * Mof b0_0)) = (6 : ℤ) • (([(t 2 2, D4.c4_4_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T2 ⊗ T2 → T1. -/
theorem fac_3_3_1 :
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_0)) * (Mof O.c3_3_1 * Mof b1_0)) = (6 : ℤ) • (([(t 0 6, D4.c2_2_1)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_1)) * (Mof O.c3_3_1 * Mof b1_0)) = (6 : ℤ) • (([] :
      List (V × MV (2 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b3_0)) * (Mof O.c3_3_1 * Mof b1_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b3_1)) * (Mof O.c3_3_1 * Mof b1_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_0)) * (Mof O.c3_3_1 * Mof b1_1)) = (6 : ℤ) • (([] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_1)) * (Mof O.c3_3_1 * Mof b1_1)) = (6 : ℤ) • (([(t 1 3, D4.c2_4_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b3_0)) * (Mof O.c3_3_1 * Mof b1_1)) = (6 : ℤ) • (([(t 1 (-3), D4.c4_2_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b3_1)) * (Mof O.c3_3_1 * Mof b1_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T2 ⊗ T2 → E. -/
theorem fac_3_3_2 :
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_0)) * (Mof O.c3_3_2 * Mof b2_0)) = (6 : ℤ) • (([(t 2 2, D4.c2_2_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_1)) * (Mof O.c3_3_2 * Mof b2_0)) = (6 : ℤ) • (([] :
      List (V × MV (2 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b3_0)) * (Mof O.c3_3_2 * Mof b2_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b3_1)) * (Mof O.c3_3_2 * Mof b2_0)) = (6 : ℤ) • (([(t 3 (-2), D4.c4_4_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_0)) * (Mof O.c3_3_2 * Mof b2_1)) = (6 : ℤ) • (([(t 0 (-6), D4.c2_2_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_1)) * (Mof O.c3_3_2 * Mof b2_1)) = (6 : ℤ) • (([] :
      List (V × MV (2 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b3_0)) * (Mof O.c3_3_2 * Mof b2_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b3_1)) * (Mof O.c3_3_2 * Mof b2_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T2 ⊗ T2 → T2. -/
theorem fac_3_3_3 :
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_0)) * (Mof O.c3_3_3 * Mof b3_0)) = (6 : ℤ) • (([] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_1)) * (Mof O.c3_3_3 * Mof b3_0)) = (6 : ℤ) • (([(t 1 (-3), D4.c2_4_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b3_0)) * (Mof O.c3_3_3 * Mof b3_0)) = (6 : ℤ) • (([(t 1 (-3), D4.c4_2_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b3_1)) * (Mof O.c3_3_3 * Mof b3_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_0)) * (Mof O.c3_3_3 * Mof b3_1)) = (6 : ℤ) • (([(t 0 (-6), D4.c2_2_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_1)) * (Mof O.c3_3_3 * Mof b3_1)) = (6 : ℤ) • (([] :
      List (V × MV (2 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b3_0)) * (Mof O.c3_3_3 * Mof b3_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b3_1)) * (Mof O.c3_3_3 * Mof b3_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T2 ⊗ A2 → T1. -/
theorem fac_3_4_1 :
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b4_0)) * (Mof O.c3_4_1 * Mof b1_0)) = (6 : ℤ) • (([] :
      List (V × MV (2 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b4_0)) * (Mof O.c3_4_1 * Mof b1_0)) = (6 : ℤ) • (([(t 0 6, D4.c4_3_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b4_0)) * (Mof O.c3_4_1 * Mof b1_1)) = (6 : ℤ) • (([(t 0 6, D4.c2_3_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b4_0)) * (Mof O.c3_4_1 * Mof b1_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- A2 ⊗ A1 → A2. -/
theorem fac_4_0_4 :
    (12 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b0_0)) * (Mof O.c4_0_4 * Mof b4_0)) = (6 : ℤ) • (([(t 0 6, D4.c3_0_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2 ⊗ T1 → T2. -/
theorem fac_4_1_3 :
    (12 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b1_0)) * (Mof O.c4_1_3 * Mof b3_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b1_1)) * (Mof O.c4_1_3 * Mof b3_0)) = (6 : ℤ) • (([(t 0 6, D4.c3_2_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b1_0)) * (Mof O.c4_1_3 * Mof b3_1)) = (6 : ℤ) • (([(t 0 6, D4.c3_1_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b1_1)) * (Mof O.c4_1_3 * Mof b3_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- A2 ⊗ E → E. -/
theorem fac_4_2_2 :
    (12 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b2_0)) * (Mof O.c4_2_2 * Mof b2_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b2_1)) * (Mof O.c4_2_2 * Mof b2_0)) = (6 : ℤ) • (([(t 0 6, D4.c3_3_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b2_0)) * (Mof O.c4_2_2 * Mof b2_1)) = (6 : ℤ) • (([(t 0 (-6), D4.c3_0_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b2_1)) * (Mof O.c4_2_2 * Mof b2_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- A2 ⊗ T2 → T1. -/
theorem fac_4_3_1 :
    (12 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b3_0)) * (Mof O.c4_3_1 * Mof b1_0)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b3_1)) * (Mof O.c4_3_1 * Mof b1_0)) = (6 : ℤ) • (([(t 0 6, D4.c3_4_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b3_0)) * (Mof O.c4_3_1 * Mof b1_1)) = (6 : ℤ) • (([(t 0 6, D4.c3_2_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b3_1)) * (Mof O.c4_3_1 * Mof b1_1)) = (6 : ℤ) • (([] :
      List (V × MV (1 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- A2 ⊗ A2 → A1. -/
theorem fac_4_4_0 :
    (12 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b4_0)) * (Mof O.c4_4_0 * Mof b0_0)) = (6 : ℤ) • (([(t 0 6, D4.c3_3_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)

end TabCertQ.BrO_D4
