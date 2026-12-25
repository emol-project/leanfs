import LeanFS.TabBranch
import LeanFS.TabTdData
import LeanFS.TabTData
import LeanFS.TabBrTd_C3v

/-!
# The branching `Td ⊃ T` (table `branch_Td_T.json`, generated)

Written by `tools/gen_lean_branch.py`; do not edit. The numbers are those of the table: `emb h` the element of
`Td` that is the element `h` of `T`, `b<x>_<a>` the matrix of the branch `a` of irrep `x` times the
scale `2`. Irreps of `Td`: `0` = A1, `1` = T2, `2` = E, `3` = T1, `4` = A2; of `T`: `0` = A, `1` = T, `2` = E(1), `3` = E(2).
* `emb_mul`, `emb_inj` : `emb` is an injective homomorphism;
* `br_<x>` : the branches of irrep `x` intertwine, are isometries, orthogonal to each other, and complete;
* `fac_<x>_<y>_<z>` : each coupling of the group, between the adapted bases, as a combination of the couplings of
  the subgroup; the numbers are the factors of the table times `2`.
(It imports `TabBrTd_C3v` only so that the tables are built one after another.)
-/

namespace TabCertQ.BrTd_T

open TabCertQ

set_option maxRecDepth 100000

def embT : BT ℕ := BT.nd (BT.nd (BT.nd (BT.nd (BT.lf (0)) (BT.lf (20))) (BT.lf (9))) (BT.nd (BT.nd (BT.lf (6)) (BT.lf (17))) (BT.lf (15)))) (BT.nd (BT.nd (BT.nd (BT.lf (1)) (BT.lf (22))) (BT.lf (12))) (BT.nd (BT.nd (BT.lf (3)) (BT.lf (18))) (BT.lf (11))))

def emb (h : Fin 12) : Fin 24 := ⟨embT.get h % 24, Nat.mod_lt _ (by decide)⟩

theorem emb_ok : embCheck Td.mul T.mul emb = true := by decide +kernel
theorem emb_mul : ∀ g h, emb (T.mul g h) = Td.mul (emb g) (emb h) := emb_mul_of_check emb_ok
theorem emb_inj : Function.Injective emb := emb_inj_of_check emb_ok

/-- A1 ⊃ A. -/
def b0_0 : MV 1 1 := ![![t 0 2]]
/-- T2 ⊃ T. -/
def b1_0 : MV 3 3 := ![![t 0 2, V.z, V.z], ![V.z, t 0 2, V.z], ![V.z, V.z, t 0 2]]
/-- E ⊃ E(1). -/
def b2_0 : MV 2 1 := ![![t 1 1], ![t 9 (-1)]]
/-- E ⊃ E(2). -/
def b2_1 : MV 2 1 := ![![t 1 1], ![t 9 1]]
/-- T1 ⊃ T. -/
def b3_0 : MV 3 3 := ![![V.z, t 0 (-2), V.z], ![V.z, V.z, t 0 2], ![t 0 2, V.z, V.z]]
/-- A2 ⊃ A. -/
def b4_0 : MV 1 1 := ![![t 0 2]]

theorem br_0 :
    (∀ h, (6 : ℤ) • (Mof (Td.r0 (emb h)) * Mof b0_0) = (6 : ℤ) • (Mof b0_0 * Mof (T.r0 h))) ∧
    adj (Mof b0_0) * Mof b0_0 = (4 : ℤ) • 1 ∧
    Mof b0_0 * adj (Mof b0_0) = (4 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b0_0 (adjW b0_0)) (B := scW 4 oneW) (by decide +kernel)⟩
theorem br_1 :
    (∀ h, (6 : ℤ) • (Mof (Td.r1 (emb h)) * Mof b1_0) = (6 : ℤ) • (Mof b1_0 * Mof (T.r1 h))) ∧
    adj (Mof b1_0) * Mof b1_0 = (4 : ℤ) • 1 ∧
    Mof b1_0 * adj (Mof b1_0) = (4 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b1_0 (adjW b1_0)) (B := scW 4 oneW) (by decide +kernel)⟩
theorem br_2 :
    (∀ h, (6 : ℤ) • (Mof (Td.r2 (emb h)) * Mof b2_0) = (6 : ℤ) • (Mof b2_0 * Mof (T.r2 h))) ∧
    (∀ h, (6 : ℤ) • (Mof (Td.r2 (emb h)) * Mof b2_1) = (6 : ℤ) • (Mof b2_1 * Mof (T.r3 h))) ∧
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
    (∀ h, (6 : ℤ) • (Mof (Td.r3 (emb h)) * Mof b3_0) = (6 : ℤ) • (Mof b3_0 * Mof (T.r1 h))) ∧
    adj (Mof b3_0) * Mof b3_0 = (4 : ℤ) • 1 ∧
    Mof b3_0 * adj (Mof b3_0) = (4 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b3_0 (adjW b3_0)) (B := scW 4 oneW) (by decide +kernel)⟩
theorem br_4 :
    (∀ h, (6 : ℤ) • (Mof (Td.r4 (emb h)) * Mof b4_0) = (6 : ℤ) • (Mof b4_0 * Mof (T.r0 h))) ∧
    adj (Mof b4_0) * Mof b4_0 = (4 : ℤ) • 1 ∧
    Mof b4_0 * adj (Mof b4_0) = (4 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b4_0 (adjW b4_0)) (B := scW 4 oneW) (by decide +kernel)⟩

/-- A1 ⊗ A1 → A1. -/
theorem fac_0_0_0 :
    (12 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b0_0)) * (Mof Td.c0_0_0 * Mof b0_0)) = (48 : ℤ) • (([(t 0 2, T.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1 ⊗ T2 → T2. -/
theorem fac_0_1_1 :
    (12 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b1_0)) * (Mof Td.c0_1_1 * Mof b1_0)) = (48 : ℤ) • (([(t 0 2, T.c0_1_1)] :
      List (V × MV (1 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1 ⊗ E → E. -/
theorem fac_0_2_2 :
    (12 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b2_0)) * (Mof Td.c0_2_2 * Mof b2_0)) = (48 : ℤ) • (([(t 0 2, T.c0_2_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b2_1)) * (Mof Td.c0_2_2 * Mof b2_0)) = (48 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b2_0)) * (Mof Td.c0_2_2 * Mof b2_1)) = (48 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b2_1)) * (Mof Td.c0_2_2 * Mof b2_1)) = (48 : ℤ) • (([(t 0 2, T.c0_3_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- A1 ⊗ T1 → T1. -/
theorem fac_0_3_3 :
    (12 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b3_0)) * (Mof Td.c0_3_3 * Mof b3_0)) = (48 : ℤ) • (([(t 0 2, T.c0_1_1)] :
      List (V × MV (1 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1 ⊗ A2 → A2. -/
theorem fac_0_4_4 :
    (12 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b4_0)) * (Mof Td.c0_4_4 * Mof b4_0)) = (48 : ℤ) • (([(t 0 2, T.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2 ⊗ A1 → T2. -/
theorem fac_1_0_1 :
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b0_0)) * (Mof Td.c1_0_1 * Mof b1_0)) = (48 : ℤ) • (([(t 0 2, T.c1_0_1)] :
      List (V × MV (3 * 1) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2 ⊗ T2 → A1. -/
theorem fac_1_1_0 :
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof Td.c1_1_0 * Mof b0_0)) = (48 : ℤ) • (([(t 0 2, T.c1_1_0)] :
      List (V × MV (3 * 3) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2 ⊗ T2 → T2. -/
theorem fac_1_1_1 :
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof Td.c1_1_1 * Mof b1_0)) = (48 : ℤ) • (([(t 0 2, T.c1_1_1_0)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2 ⊗ T2 → E. -/
theorem fac_1_1_2 :
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof Td.c1_1_2 * Mof b2_0)) = (48 : ℤ) • (([(t 0 2, T.c1_1_2)] :
      List (V × MV (3 * 3) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof Td.c1_1_2 * Mof b2_1)) = (48 : ℤ) • (([(t 0 2, T.c1_1_3)] :
      List (V × MV (3 * 3) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T2 ⊗ T2 → T1. -/
theorem fac_1_1_3 :
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof Td.c1_1_3 * Mof b3_0)) = (48 : ℤ) • (([(t 0 2, T.c1_1_1_1)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2 ⊗ E → T2. -/
theorem fac_1_2_1 :
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b2_0)) * (Mof Td.c1_2_1 * Mof b1_0)) = (48 : ℤ) • (([(t 1 1, T.c1_2_1)] :
      List (V × MV (3 * 1) 3)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b2_1)) * (Mof Td.c1_2_1 * Mof b1_0)) = (48 : ℤ) • (([(t 1 1, T.c1_3_1)] :
      List (V × MV (3 * 1) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T2 ⊗ E → T1. -/
theorem fac_1_2_3 :
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b2_0)) * (Mof Td.c1_2_3 * Mof b3_0)) = (48 : ℤ) • (([(t 9 1, T.c1_2_1)] :
      List (V × MV (3 * 1) 3)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b2_1)) * (Mof Td.c1_2_3 * Mof b3_0)) = (48 : ℤ) • (([(t 9 (-1), T.c1_3_1)] :
      List (V × MV (3 * 1) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T2 ⊗ T1 → T2. -/
theorem fac_1_3_1 :
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b3_0)) * (Mof Td.c1_3_1 * Mof b1_0)) = (48 : ℤ) • (([(t 0 2, T.c1_1_1_1)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2 ⊗ T1 → E. -/
theorem fac_1_3_2 :
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b3_0)) * (Mof Td.c1_3_2 * Mof b2_0)) = (48 : ℤ) • (([(t 8 (-2), T.c1_1_2)] :
      List (V × MV (3 * 3) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b3_0)) * (Mof Td.c1_3_2 * Mof b2_1)) = (48 : ℤ) • (([(t 8 2, T.c1_1_3)] :
      List (V × MV (3 * 3) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T2 ⊗ T1 → T1. -/
theorem fac_1_3_3 :
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b3_0)) * (Mof Td.c1_3_3 * Mof b3_0)) = (48 : ℤ) • (([(t 0 (-2), T.c1_1_1_0)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2 ⊗ T1 → A2. -/
theorem fac_1_3_4 :
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b3_0)) * (Mof Td.c1_3_4 * Mof b4_0)) = (48 : ℤ) • (([(t 0 2, T.c1_1_0)] :
      List (V × MV (3 * 3) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2 ⊗ A2 → T1. -/
theorem fac_1_4_3 :
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b4_0)) * (Mof Td.c1_4_3 * Mof b3_0)) = (48 : ℤ) • (([(t 0 (-2), T.c1_0_1)] :
      List (V × MV (3 * 1) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E ⊗ A1 → E. -/
theorem fac_2_0_2 :
    (12 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b0_0)) * (Mof Td.c2_0_2 * Mof b2_0)) = (48 : ℤ) • (([(t 0 2, T.c2_0_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b0_0)) * (Mof Td.c2_0_2 * Mof b2_0)) = (48 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b0_0)) * (Mof Td.c2_0_2 * Mof b2_1)) = (48 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b0_0)) * (Mof Td.c2_0_2 * Mof b2_1)) = (48 : ℤ) • (([(t 0 2, T.c3_0_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ T2 → T2. -/
theorem fac_2_1_1 :
    (12 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_0)) * (Mof Td.c2_1_1 * Mof b1_0)) = (48 : ℤ) • (([(t 1 1, T.c2_1_1)] :
      List (V × MV (1 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b1_0)) * (Mof Td.c2_1_1 * Mof b1_0)) = (48 : ℤ) • (([(t 1 1, T.c3_1_1)] :
      List (V × MV (1 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ T2 → T1. -/
theorem fac_2_1_3 :
    (12 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_0)) * (Mof Td.c2_1_3 * Mof b3_0)) = (48 : ℤ) • (([(t 9 1, T.c2_1_1)] :
      List (V × MV (1 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b1_0)) * (Mof Td.c2_1_3 * Mof b3_0)) = (48 : ℤ) • (([(t 9 (-1), T.c3_1_1)] :
      List (V × MV (1 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ E → A1. -/
theorem fac_2_2_0 :
    (12 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_0)) * (Mof Td.c2_2_0 * Mof b0_0)) = (48 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_1)) * (Mof Td.c2_2_0 * Mof b0_0)) = (48 : ℤ) • (([(t 1 1, T.c2_3_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b2_0)) * (Mof Td.c2_2_0 * Mof b0_0)) = (48 : ℤ) • (([(t 1 1, T.c3_2_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b2_1)) * (Mof Td.c2_2_0 * Mof b0_0)) = (48 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ E → E. -/
theorem fac_2_2_2 :
    (12 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_0)) * (Mof Td.c2_2_2 * Mof b2_0)) = (48 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_1)) * (Mof Td.c2_2_2 * Mof b2_0)) = (48 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b2_0)) * (Mof Td.c2_2_2 * Mof b2_0)) = (48 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b2_1)) * (Mof Td.c2_2_2 * Mof b2_0)) = (48 : ℤ) • (([(t 0 2, T.c3_3_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_0)) * (Mof Td.c2_2_2 * Mof b2_1)) = (48 : ℤ) • (([(t 0 2, T.c2_2_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_1)) * (Mof Td.c2_2_2 * Mof b2_1)) = (48 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b2_0)) * (Mof Td.c2_2_2 * Mof b2_1)) = (48 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b2_1)) * (Mof Td.c2_2_2 * Mof b2_1)) = (48 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ E → A2. -/
theorem fac_2_2_4 :
    (12 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_0)) * (Mof Td.c2_2_4 * Mof b4_0)) = (48 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_1)) * (Mof Td.c2_2_4 * Mof b4_0)) = (48 : ℤ) • (([(t 9 (-1), T.c2_3_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b2_0)) * (Mof Td.c2_2_4 * Mof b4_0)) = (48 : ℤ) • (([(t 9 1, T.c3_2_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b2_1)) * (Mof Td.c2_2_4 * Mof b4_0)) = (48 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ T1 → T2. -/
theorem fac_2_3_1 :
    (12 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b3_0)) * (Mof Td.c2_3_1 * Mof b1_0)) = (48 : ℤ) • (([(t 9 1, T.c2_1_1)] :
      List (V × MV (1 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b3_0)) * (Mof Td.c2_3_1 * Mof b1_0)) = (48 : ℤ) • (([(t 9 (-1), T.c3_1_1)] :
      List (V × MV (1 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ T1 → T1. -/
theorem fac_2_3_3 :
    (12 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b3_0)) * (Mof Td.c2_3_3 * Mof b3_0)) = (48 : ℤ) • (([(t 1 (-1), T.c2_1_1)] :
      List (V × MV (1 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b3_0)) * (Mof Td.c2_3_3 * Mof b3_0)) = (48 : ℤ) • (([(t 1 (-1), T.c3_1_1)] :
      List (V × MV (1 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ A2 → E. -/
theorem fac_2_4_2 :
    (12 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b4_0)) * (Mof Td.c2_4_2 * Mof b2_0)) = (48 : ℤ) • (([(t 8 2, T.c2_0_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b4_0)) * (Mof Td.c2_4_2 * Mof b2_0)) = (48 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b4_0)) * (Mof Td.c2_4_2 * Mof b2_1)) = (48 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b4_0)) * (Mof Td.c2_4_2 * Mof b2_1)) = (48 : ℤ) • (([(t 8 (-2), T.c3_0_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T1 ⊗ A1 → T1. -/
theorem fac_3_0_3 :
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b0_0)) * (Mof Td.c3_0_3 * Mof b3_0)) = (48 : ℤ) • (([(t 0 2, T.c1_0_1)] :
      List (V × MV (3 * 1) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1 ⊗ T2 → T2. -/
theorem fac_3_1_1 :
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_0)) * (Mof Td.c3_1_1 * Mof b1_0)) = (48 : ℤ) • (([(t 0 (-2), T.c1_1_1_1)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1 ⊗ T2 → E. -/
theorem fac_3_1_2 :
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_0)) * (Mof Td.c3_1_2 * Mof b2_0)) = (48 : ℤ) • (([(t 8 (-2), T.c1_1_2)] :
      List (V × MV (3 * 3) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_0)) * (Mof Td.c3_1_2 * Mof b2_1)) = (48 : ℤ) • (([(t 8 2, T.c1_1_3)] :
      List (V × MV (3 * 3) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T1 ⊗ T2 → T1. -/
theorem fac_3_1_3 :
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_0)) * (Mof Td.c3_1_3 * Mof b3_0)) = (48 : ℤ) • (([(t 0 (-2), T.c1_1_1_0)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1 ⊗ T2 → A2. -/
theorem fac_3_1_4 :
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_0)) * (Mof Td.c3_1_4 * Mof b4_0)) = (48 : ℤ) • (([(t 0 (-2), T.c1_1_0)] :
      List (V × MV (3 * 3) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1 ⊗ E → T2. -/
theorem fac_3_2_1 :
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b2_0)) * (Mof Td.c3_2_1 * Mof b1_0)) = (48 : ℤ) • (([(t 9 1, T.c1_2_1)] :
      List (V × MV (3 * 1) 3)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b2_1)) * (Mof Td.c3_2_1 * Mof b1_0)) = (48 : ℤ) • (([(t 9 (-1), T.c1_3_1)] :
      List (V × MV (3 * 1) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T1 ⊗ E → T1. -/
theorem fac_3_2_3 :
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b2_0)) * (Mof Td.c3_2_3 * Mof b3_0)) = (48 : ℤ) • (([(t 1 (-1), T.c1_2_1)] :
      List (V × MV (3 * 1) 3)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b2_1)) * (Mof Td.c3_2_3 * Mof b3_0)) = (48 : ℤ) • (([(t 1 (-1), T.c1_3_1)] :
      List (V × MV (3 * 1) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T1 ⊗ T1 → A1. -/
theorem fac_3_3_0 :
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_0)) * (Mof Td.c3_3_0 * Mof b0_0)) = (48 : ℤ) • (([(t 0 2, T.c1_1_0)] :
      List (V × MV (3 * 3) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1 ⊗ T1 → T2. -/
theorem fac_3_3_1 :
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_0)) * (Mof Td.c3_3_1 * Mof b1_0)) = (48 : ℤ) • (([(t 0 (-2), T.c1_1_1_0)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1 ⊗ T1 → E. -/
theorem fac_3_3_2 :
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_0)) * (Mof Td.c3_3_2 * Mof b2_0)) = (48 : ℤ) • (([(t 0 (-2), T.c1_1_2)] :
      List (V × MV (3 * 3) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_0)) * (Mof Td.c3_3_2 * Mof b2_1)) = (48 : ℤ) • (([(t 0 (-2), T.c1_1_3)] :
      List (V × MV (3 * 3) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T1 ⊗ T1 → T1. -/
theorem fac_3_3_3 :
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_0)) * (Mof Td.c3_3_3 * Mof b3_0)) = (48 : ℤ) • (([(t 0 (-2), T.c1_1_1_1)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1 ⊗ A2 → T2. -/
theorem fac_3_4_1 :
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b4_0)) * (Mof Td.c3_4_1 * Mof b1_0)) = (48 : ℤ) • (([(t 0 2, T.c1_0_1)] :
      List (V × MV (3 * 1) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2 ⊗ A1 → A2. -/
theorem fac_4_0_4 :
    (12 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b0_0)) * (Mof Td.c4_0_4 * Mof b4_0)) = (48 : ℤ) • (([(t 0 2, T.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2 ⊗ T2 → T1. -/
theorem fac_4_1_3 :
    (12 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b1_0)) * (Mof Td.c4_1_3 * Mof b3_0)) = (48 : ℤ) • (([(t 0 (-2), T.c0_1_1)] :
      List (V × MV (1 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2 ⊗ E → E. -/
theorem fac_4_2_2 :
    (12 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b2_0)) * (Mof Td.c4_2_2 * Mof b2_0)) = (48 : ℤ) • (([(t 8 2, T.c0_2_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b2_1)) * (Mof Td.c4_2_2 * Mof b2_0)) = (48 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b2_0)) * (Mof Td.c4_2_2 * Mof b2_1)) = (48 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b2_1)) * (Mof Td.c4_2_2 * Mof b2_1)) = (48 : ℤ) • (([(t 8 (-2), T.c0_3_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- A2 ⊗ T1 → T2. -/
theorem fac_4_3_1 :
    (12 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b3_0)) * (Mof Td.c4_3_1 * Mof b1_0)) = (48 : ℤ) • (([(t 0 2, T.c0_1_1)] :
      List (V × MV (1 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2 ⊗ A2 → A1. -/
theorem fac_4_4_0 :
    (12 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b4_0)) * (Mof Td.c4_4_0 * Mof b0_0)) = (48 : ℤ) • (([(t 0 2, T.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)

end TabCertQ.BrTd_T
