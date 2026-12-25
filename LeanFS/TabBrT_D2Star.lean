import LeanFS.TabBranch
import LeanFS.TabTStarData
import LeanFS.TabD2StarData
import LeanFS.TabBrD4_D2Star

/-!
# The branching `T* ⊃ D2*` (table `branch_T_D2_double.json`, generated)

Written by `tools/gen_lean_branch.py`; do not edit. The numbers are those of the table: `emb h` the element of
`T*` that is the element `h` of `D2*`, `b<x>_<a>` the matrix of the branch `a` of irrep `x` times the
scale `1`. Irreps of `T*`: `0` = A, `1` = T, `2` = E(1), `3` = E(2), `4` = E1/2, `5` = E3/2(1), `6` = E3/2(2); of `D2*`: `0` = A, `1` = B1, `2` = B3, `3` = B2, `4` = E1/2.
* `emb_mul`, `emb_inj` : `emb` is an injective homomorphism;
* `br_<x>` : the branches of irrep `x` intertwine, are isometries, orthogonal to each other, and complete;
* `fac_<x>_<y>_<z>` : each coupling of the group, between the adapted bases, as a combination of the couplings of
  the subgroup; the numbers are the factors of the table times `6`.
(It imports `TabBrD4_D2Star` only so that the tables are built one after another.)
-/

namespace TabCertQ.BrT_D2Star

open TabCertQ

set_option maxRecDepth 100000

def embT : BT ℕ := BT.nd (BT.nd (BT.nd (BT.lf (0)) (BT.lf (21))) (BT.nd (BT.lf (22)) (BT.lf (12)))) (BT.nd (BT.nd (BT.lf (2)) (BT.lf (13))) (BT.nd (BT.lf (6)) (BT.lf (15))))

def emb (h : Fin 8) : Fin 24 := ⟨embT.get h % 24, Nat.mod_lt _ (by decide)⟩

theorem emb_ok : embCheck TStar.mul D2Star.mul emb = true := by decide +kernel
theorem emb_mul : ∀ g h, emb (D2Star.mul g h) = TStar.mul (emb g) (emb h) := emb_mul_of_check emb_ok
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
/-- E1/2 ⊃ E1/2. -/
def b4_0 : MV 2 2 := ![![t 0 1, V.z], ![V.z, t 0 1]]
/-- E3/2(1) ⊃ E1/2. -/
def b5_0 : MV 2 2 := ![![V.z, t 8 1], ![t 0 1, V.z]]
/-- E3/2(2) ⊃ E1/2. -/
def b6_0 : MV 2 2 := ![![V.z, t 8 (-1)], ![t 0 1, V.z]]

theorem br_0 :
    (∀ h, (2 : ℤ) • (Mof (TStar.r0 (emb h)) * Mof b0_0) = (12 : ℤ) • (Mof b0_0 * Mof (D2Star.r0 h))) ∧
    adj (Mof b0_0) * Mof b0_0 = (1 : ℤ) • 1 ∧
    Mof b0_0 * adj (Mof b0_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b0_0 (adjW b0_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_1 :
    (∀ h, (2 : ℤ) • (Mof (TStar.r1 (emb h)) * Mof b1_0) = (12 : ℤ) • (Mof b1_0 * Mof (D2Star.r1 h))) ∧
    (∀ h, (2 : ℤ) • (Mof (TStar.r1 (emb h)) * Mof b1_1) = (12 : ℤ) • (Mof b1_1 * Mof (D2Star.r2 h))) ∧
    (∀ h, (2 : ℤ) • (Mof (TStar.r1 (emb h)) * Mof b1_2) = (12 : ℤ) • (Mof b1_2 * Mof (D2Star.r3 h))) ∧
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
    (∀ h, (2 : ℤ) • (Mof (TStar.r2 (emb h)) * Mof b2_0) = (12 : ℤ) • (Mof b2_0 * Mof (D2Star.r0 h))) ∧
    adj (Mof b2_0) * Mof b2_0 = (1 : ℤ) • 1 ∧
    Mof b2_0 * adj (Mof b2_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b2_0 (adjW b2_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_3 :
    (∀ h, (2 : ℤ) • (Mof (TStar.r3 (emb h)) * Mof b3_0) = (12 : ℤ) • (Mof b3_0 * Mof (D2Star.r0 h))) ∧
    adj (Mof b3_0) * Mof b3_0 = (1 : ℤ) • 1 ∧
    Mof b3_0 * adj (Mof b3_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b3_0 (adjW b3_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_4 :
    (∀ h, (2 : ℤ) • (Mof (TStar.r4 (emb h)) * Mof b4_0) = (12 : ℤ) • (Mof b4_0 * Mof (D2Star.r4 h))) ∧
    adj (Mof b4_0) * Mof b4_0 = (1 : ℤ) • 1 ∧
    Mof b4_0 * adj (Mof b4_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b4_0 (adjW b4_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_5 :
    (∀ h, (2 : ℤ) • (Mof (TStar.r5 (emb h)) * Mof b5_0) = (12 : ℤ) • (Mof b5_0 * Mof (D2Star.r4 h))) ∧
    adj (Mof b5_0) * Mof b5_0 = (1 : ℤ) • 1 ∧
    Mof b5_0 * adj (Mof b5_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b5_0 (adjW b5_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_6 :
    (∀ h, (2 : ℤ) • (Mof (TStar.r6 (emb h)) * Mof b6_0) = (12 : ℤ) • (Mof b6_0 * Mof (D2Star.r4 h))) ∧
    adj (Mof b6_0) * Mof b6_0 = (1 : ℤ) • 1 ∧
    Mof b6_0 * adj (Mof b6_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b6_0 (adjW b6_0)) (B := scW 1 oneW) (by decide +kernel)⟩

/-- A ⊗ A → A. -/
theorem fac_0_0_0 :
    (12 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b0_0)) * (Mof TStar.c0_0_0 * Mof b0_0)) = (12 : ℤ) • (([(t 0 6, D2Star.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A ⊗ T → T. -/
theorem fac_0_1_1 :
    (12 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b1_0)) * (Mof TStar.c0_1_1 * Mof b1_0)) = (12 : ℤ) • (([(t 0 6, D2Star.c0_1_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b1_1)) * (Mof TStar.c0_1_1 * Mof b1_0)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b1_2)) * (Mof TStar.c0_1_1 * Mof b1_0)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b1_0)) * (Mof TStar.c0_1_1 * Mof b1_1)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b1_1)) * (Mof TStar.c0_1_1 * Mof b1_1)) = (12 : ℤ) • (([(t 0 6, D2Star.c0_2_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b1_2)) * (Mof TStar.c0_1_1 * Mof b1_1)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b1_0)) * (Mof TStar.c0_1_1 * Mof b1_2)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b1_1)) * (Mof TStar.c0_1_1 * Mof b1_2)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b1_2)) * (Mof TStar.c0_1_1 * Mof b1_2)) = (12 : ℤ) • (([(t 0 6, D2Star.c0_3_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- A ⊗ E(1) → E(1). -/
theorem fac_0_2_2 :
    (12 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b2_0)) * (Mof TStar.c0_2_2 * Mof b2_0)) = (12 : ℤ) • (([(t 0 6, D2Star.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A ⊗ E(2) → E(2). -/
theorem fac_0_3_3 :
    (12 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b3_0)) * (Mof TStar.c0_3_3 * Mof b3_0)) = (12 : ℤ) • (([(t 0 6, D2Star.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A ⊗ E1/2 → E1/2. -/
theorem fac_0_4_4 :
    (12 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b4_0)) * (Mof TStar.c0_4_4 * Mof b4_0)) = (12 : ℤ) • (([(t 0 6, D2Star.c0_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A ⊗ E3/2(1) → E3/2(1). -/
theorem fac_0_5_5 :
    (12 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b5_0)) * (Mof TStar.c0_5_5 * Mof b5_0)) = (12 : ℤ) • (([(t 0 6, D2Star.c0_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A ⊗ E3/2(2) → E3/2(2). -/
theorem fac_0_6_6 :
    (12 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b6_0)) * (Mof TStar.c0_6_6 * Mof b6_0)) = (12 : ℤ) • (([(t 0 6, D2Star.c0_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T ⊗ A → T. -/
theorem fac_1_0_1 :
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b0_0)) * (Mof TStar.c1_0_1 * Mof b1_0)) = (12 : ℤ) • (([(t 0 6, D2Star.c1_0_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b0_0)) * (Mof TStar.c1_0_1 * Mof b1_0)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b0_0)) * (Mof TStar.c1_0_1 * Mof b1_0)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b0_0)) * (Mof TStar.c1_0_1 * Mof b1_1)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b0_0)) * (Mof TStar.c1_0_1 * Mof b1_1)) = (12 : ℤ) • (([(t 0 6, D2Star.c2_0_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b0_0)) * (Mof TStar.c1_0_1 * Mof b1_1)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b0_0)) * (Mof TStar.c1_0_1 * Mof b1_2)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b0_0)) * (Mof TStar.c1_0_1 * Mof b1_2)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b0_0)) * (Mof TStar.c1_0_1 * Mof b1_2)) = (12 : ℤ) • (([(t 0 6, D2Star.c3_0_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T ⊗ T → A. -/
theorem fac_1_1_0 :
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof TStar.c1_1_0 * Mof b0_0)) = (12 : ℤ) • (([(t 2 2, D2Star.c1_1_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_1)) * (Mof TStar.c1_1_0 * Mof b0_0)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_2)) * (Mof TStar.c1_1_0 * Mof b0_0)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_0)) * (Mof TStar.c1_1_0 * Mof b0_0)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_1)) * (Mof TStar.c1_1_0 * Mof b0_0)) = (12 : ℤ) • (([(t 2 2, D2Star.c2_2_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_2)) * (Mof TStar.c1_1_0 * Mof b0_0)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b1_0)) * (Mof TStar.c1_1_0 * Mof b0_0)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b1_1)) * (Mof TStar.c1_1_0 * Mof b0_0)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b1_2)) * (Mof TStar.c1_1_0 * Mof b0_0)) = (12 : ℤ) • (([(t 2 2, D2Star.c3_3_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T ⊗ T → T. -/
theorem fac_1_1_1 :
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof TStar.c1_1_1_0 * Mof b1_0)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_1)) * (Mof TStar.c1_1_1_0 * Mof b1_0)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_2)) * (Mof TStar.c1_1_1_0 * Mof b1_0)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_0)) * (Mof TStar.c1_1_1_0 * Mof b1_0)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_1)) * (Mof TStar.c1_1_1_0 * Mof b1_0)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_2)) * (Mof TStar.c1_1_1_0 * Mof b1_0)) = (12 : ℤ) • (([(t 1 3, D2Star.c2_3_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b1_0)) * (Mof TStar.c1_1_1_0 * Mof b1_0)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b1_1)) * (Mof TStar.c1_1_1_0 * Mof b1_0)) = (12 : ℤ) • (([(t 1 3, D2Star.c3_2_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b1_2)) * (Mof TStar.c1_1_1_0 * Mof b1_0)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof TStar.c1_1_1_0 * Mof b1_1)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_1)) * (Mof TStar.c1_1_1_0 * Mof b1_1)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_2)) * (Mof TStar.c1_1_1_0 * Mof b1_1)) = (12 : ℤ) • (([(t 1 3, D2Star.c1_3_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_0)) * (Mof TStar.c1_1_1_0 * Mof b1_1)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_1)) * (Mof TStar.c1_1_1_0 * Mof b1_1)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_2)) * (Mof TStar.c1_1_1_0 * Mof b1_1)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b1_0)) * (Mof TStar.c1_1_1_0 * Mof b1_1)) = (12 : ℤ) • (([(t 1 3, D2Star.c3_1_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b1_1)) * (Mof TStar.c1_1_1_0 * Mof b1_1)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b1_2)) * (Mof TStar.c1_1_1_0 * Mof b1_1)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof TStar.c1_1_1_0 * Mof b1_2)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_1)) * (Mof TStar.c1_1_1_0 * Mof b1_2)) = (12 : ℤ) • (([(t 1 3, D2Star.c1_2_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_2)) * (Mof TStar.c1_1_1_0 * Mof b1_2)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_0)) * (Mof TStar.c1_1_1_0 * Mof b1_2)) = (12 : ℤ) • (([(t 1 3, D2Star.c2_1_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_1)) * (Mof TStar.c1_1_1_0 * Mof b1_2)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_2)) * (Mof TStar.c1_1_1_0 * Mof b1_2)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b1_0)) * (Mof TStar.c1_1_1_0 * Mof b1_2)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b1_1)) * (Mof TStar.c1_1_1_0 * Mof b1_2)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b1_2)) * (Mof TStar.c1_1_1_0 * Mof b1_2)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof TStar.c1_1_1_1 * Mof b1_0)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_1)) * (Mof TStar.c1_1_1_1 * Mof b1_0)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_2)) * (Mof TStar.c1_1_1_1 * Mof b1_0)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_0)) * (Mof TStar.c1_1_1_1 * Mof b1_0)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_1)) * (Mof TStar.c1_1_1_1 * Mof b1_0)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_2)) * (Mof TStar.c1_1_1_1 * Mof b1_0)) = (12 : ℤ) • (([(t 1 3, D2Star.c2_3_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b1_0)) * (Mof TStar.c1_1_1_1 * Mof b1_0)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b1_1)) * (Mof TStar.c1_1_1_1 * Mof b1_0)) = (12 : ℤ) • (([(t 1 (-3), D2Star.c3_2_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b1_2)) * (Mof TStar.c1_1_1_1 * Mof b1_0)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof TStar.c1_1_1_1 * Mof b1_1)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_1)) * (Mof TStar.c1_1_1_1 * Mof b1_1)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_2)) * (Mof TStar.c1_1_1_1 * Mof b1_1)) = (12 : ℤ) • (([(t 1 (-3), D2Star.c1_3_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_0)) * (Mof TStar.c1_1_1_1 * Mof b1_1)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_1)) * (Mof TStar.c1_1_1_1 * Mof b1_1)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_2)) * (Mof TStar.c1_1_1_1 * Mof b1_1)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b1_0)) * (Mof TStar.c1_1_1_1 * Mof b1_1)) = (12 : ℤ) • (([(t 1 3, D2Star.c3_1_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b1_1)) * (Mof TStar.c1_1_1_1 * Mof b1_1)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b1_2)) * (Mof TStar.c1_1_1_1 * Mof b1_1)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof TStar.c1_1_1_1 * Mof b1_2)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_1)) * (Mof TStar.c1_1_1_1 * Mof b1_2)) = (12 : ℤ) • (([(t 1 3, D2Star.c1_2_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_2)) * (Mof TStar.c1_1_1_1 * Mof b1_2)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_0)) * (Mof TStar.c1_1_1_1 * Mof b1_2)) = (12 : ℤ) • (([(t 1 (-3), D2Star.c2_1_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_1)) * (Mof TStar.c1_1_1_1 * Mof b1_2)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_2)) * (Mof TStar.c1_1_1_1 * Mof b1_2)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b1_0)) * (Mof TStar.c1_1_1_1 * Mof b1_2)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b1_1)) * (Mof TStar.c1_1_1_1 * Mof b1_2)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b1_2)) * (Mof TStar.c1_1_1_1 * Mof b1_2)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T ⊗ T → E(1). -/
theorem fac_1_1_2 :
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof TStar.c1_1_2 * Mof b2_0)) = (12 : ℤ) • (([(t 2 2, D2Star.c1_1_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_1)) * (Mof TStar.c1_1_2 * Mof b2_0)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_2)) * (Mof TStar.c1_1_2 * Mof b2_0)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_0)) * (Mof TStar.c1_1_2 * Mof b2_0)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_1)) * (Mof TStar.c1_1_2 * Mof b2_0)) = (12 : ℤ) • (([(ts [(2, -1), (8, -3)], D2Star.c2_2_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_2)) * (Mof TStar.c1_1_2 * Mof b2_0)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b1_0)) * (Mof TStar.c1_1_2 * Mof b2_0)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b1_1)) * (Mof TStar.c1_1_2 * Mof b2_0)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b1_2)) * (Mof TStar.c1_1_2 * Mof b2_0)) = (12 : ℤ) • (([(ts [(2, -1), (8, 3)], D2Star.c3_3_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T ⊗ T → E(2). -/
theorem fac_1_1_3 :
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof TStar.c1_1_3 * Mof b3_0)) = (12 : ℤ) • (([(t 2 2, D2Star.c1_1_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_1)) * (Mof TStar.c1_1_3 * Mof b3_0)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_2)) * (Mof TStar.c1_1_3 * Mof b3_0)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_0)) * (Mof TStar.c1_1_3 * Mof b3_0)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_1)) * (Mof TStar.c1_1_3 * Mof b3_0)) = (12 : ℤ) • (([(ts [(2, -1), (8, 3)], D2Star.c2_2_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_2)) * (Mof TStar.c1_1_3 * Mof b3_0)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b1_0)) * (Mof TStar.c1_1_3 * Mof b3_0)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b1_1)) * (Mof TStar.c1_1_3 * Mof b3_0)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b1_2)) * (Mof TStar.c1_1_3 * Mof b3_0)) = (12 : ℤ) • (([(ts [(2, -1), (8, -3)], D2Star.c3_3_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T ⊗ E(1) → T. -/
theorem fac_1_2_1 :
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b2_0)) * (Mof TStar.c1_2_1 * Mof b1_0)) = (12 : ℤ) • (([(t 0 6, D2Star.c1_0_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b2_0)) * (Mof TStar.c1_2_1 * Mof b1_0)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b2_0)) * (Mof TStar.c1_2_1 * Mof b1_0)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b2_0)) * (Mof TStar.c1_2_1 * Mof b1_1)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b2_0)) * (Mof TStar.c1_2_1 * Mof b1_1)) = (12 : ℤ) • (([(ts [(0, -3), (10, 3)], D2Star.c2_0_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b2_0)) * (Mof TStar.c1_2_1 * Mof b1_1)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b2_0)) * (Mof TStar.c1_2_1 * Mof b1_2)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b2_0)) * (Mof TStar.c1_2_1 * Mof b1_2)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b2_0)) * (Mof TStar.c1_2_1 * Mof b1_2)) = (12 : ℤ) • (([(ts [(0, -3), (10, -3)], D2Star.c3_0_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T ⊗ E(2) → T. -/
theorem fac_1_3_1 :
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b3_0)) * (Mof TStar.c1_3_1 * Mof b1_0)) = (12 : ℤ) • (([(t 0 6, D2Star.c1_0_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b3_0)) * (Mof TStar.c1_3_1 * Mof b1_0)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b3_0)) * (Mof TStar.c1_3_1 * Mof b1_0)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b3_0)) * (Mof TStar.c1_3_1 * Mof b1_1)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b3_0)) * (Mof TStar.c1_3_1 * Mof b1_1)) = (12 : ℤ) • (([(ts [(0, -3), (10, -3)], D2Star.c2_0_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b3_0)) * (Mof TStar.c1_3_1 * Mof b1_1)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b3_0)) * (Mof TStar.c1_3_1 * Mof b1_2)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b3_0)) * (Mof TStar.c1_3_1 * Mof b1_2)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b3_0)) * (Mof TStar.c1_3_1 * Mof b1_2)) = (12 : ℤ) • (([(ts [(0, -3), (10, 3)], D2Star.c3_0_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T ⊗ E1/2 → E1/2. -/
theorem fac_1_4_4 :
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b4_0)) * (Mof TStar.c1_4_4 * Mof b4_0)) = (12 : ℤ) • (([(t 2 2, D2Star.c1_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b4_0)) * (Mof TStar.c1_4_4 * Mof b4_0)) = (12 : ℤ) • (([(t 2 2, D2Star.c2_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b4_0)) * (Mof TStar.c1_4_4 * Mof b4_0)) = (12 : ℤ) • (([(t 2 (-2), D2Star.c3_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T ⊗ E1/2 → E3/2(1). -/
theorem fac_1_4_5 :
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b4_0)) * (Mof TStar.c1_4_5 * Mof b5_0)) = (12 : ℤ) • (([(t 2 (-2), D2Star.c1_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b4_0)) * (Mof TStar.c1_4_5 * Mof b5_0)) = (12 : ℤ) • (([(ts [(2, 1), (8, 3)], D2Star.c2_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b4_0)) * (Mof TStar.c1_4_5 * Mof b5_0)) = (12 : ℤ) • (([(ts [(2, -1), (8, 3)], D2Star.c3_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T ⊗ E1/2 → E3/2(2). -/
theorem fac_1_4_6 :
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b4_0)) * (Mof TStar.c1_4_6 * Mof b6_0)) = (12 : ℤ) • (([(t 2 2, D2Star.c1_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b4_0)) * (Mof TStar.c1_4_6 * Mof b6_0)) = (12 : ℤ) • (([(ts [(2, -1), (8, 3)], D2Star.c2_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b4_0)) * (Mof TStar.c1_4_6 * Mof b6_0)) = (12 : ℤ) • (([(ts [(2, 1), (8, 3)], D2Star.c3_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T ⊗ E3/2(1) → E1/2. -/
theorem fac_1_5_4 :
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b5_0)) * (Mof TStar.c1_5_4 * Mof b4_0)) = (12 : ℤ) • (([(t 10 (-2), D2Star.c1_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b5_0)) * (Mof TStar.c1_5_4 * Mof b4_0)) = (12 : ℤ) • (([(ts [(0, 3), (10, 1)], D2Star.c2_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b5_0)) * (Mof TStar.c1_5_4 * Mof b4_0)) = (12 : ℤ) • (([(ts [(0, 3), (10, -1)], D2Star.c3_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T ⊗ E3/2(1) → E3/2(1). -/
theorem fac_1_5_5 :
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b5_0)) * (Mof TStar.c1_5_5 * Mof b5_0)) = (12 : ℤ) • (([(t 10 2, D2Star.c1_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b5_0)) * (Mof TStar.c1_5_5 * Mof b5_0)) = (12 : ℤ) • (([(t 10 2, D2Star.c2_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b5_0)) * (Mof TStar.c1_5_5 * Mof b5_0)) = (12 : ℤ) • (([(t 10 (-2), D2Star.c3_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T ⊗ E3/2(1) → E3/2(2). -/
theorem fac_1_5_6 :
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b5_0)) * (Mof TStar.c1_5_6 * Mof b6_0)) = (12 : ℤ) • (([(t 10 (-2), D2Star.c1_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b5_0)) * (Mof TStar.c1_5_6 * Mof b6_0)) = (12 : ℤ) • (([(ts [(0, -3), (10, 1)], D2Star.c2_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b5_0)) * (Mof TStar.c1_5_6 * Mof b6_0)) = (12 : ℤ) • (([(ts [(0, -3), (10, -1)], D2Star.c3_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T ⊗ E3/2(2) → E1/2. -/
theorem fac_1_6_4 :
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b6_0)) * (Mof TStar.c1_6_4 * Mof b4_0)) = (12 : ℤ) • (([(t 10 (-2), D2Star.c1_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b6_0)) * (Mof TStar.c1_6_4 * Mof b4_0)) = (12 : ℤ) • (([(ts [(0, -3), (10, 1)], D2Star.c2_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b6_0)) * (Mof TStar.c1_6_4 * Mof b4_0)) = (12 : ℤ) • (([(ts [(0, -3), (10, -1)], D2Star.c3_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T ⊗ E3/2(2) → E3/2(1). -/
theorem fac_1_6_5 :
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b6_0)) * (Mof TStar.c1_6_5 * Mof b5_0)) = (12 : ℤ) • (([(t 10 (-2), D2Star.c1_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b6_0)) * (Mof TStar.c1_6_5 * Mof b5_0)) = (12 : ℤ) • (([(ts [(0, 3), (10, 1)], D2Star.c2_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b6_0)) * (Mof TStar.c1_6_5 * Mof b5_0)) = (12 : ℤ) • (([(ts [(0, 3), (10, -1)], D2Star.c3_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T ⊗ E3/2(2) → E3/2(2). -/
theorem fac_1_6_6 :
    (12 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b6_0)) * (Mof TStar.c1_6_6 * Mof b6_0)) = (12 : ℤ) • (([(t 10 2, D2Star.c1_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b6_0)) * (Mof TStar.c1_6_6 * Mof b6_0)) = (12 : ℤ) • (([(t 10 2, D2Star.c2_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b1_2)) (adj (Mof b6_0)) * (Mof TStar.c1_6_6 * Mof b6_0)) = (12 : ℤ) • (([(t 10 (-2), D2Star.c3_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E(1) ⊗ A → E(1). -/
theorem fac_2_0_2 :
    (12 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b0_0)) * (Mof TStar.c2_0_2 * Mof b2_0)) = (12 : ℤ) • (([(t 0 6, D2Star.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E(1) ⊗ T → T. -/
theorem fac_2_1_1 :
    (12 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_0)) * (Mof TStar.c2_1_1 * Mof b1_0)) = (12 : ℤ) • (([(t 0 6, D2Star.c0_1_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_1)) * (Mof TStar.c2_1_1 * Mof b1_0)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_2)) * (Mof TStar.c2_1_1 * Mof b1_0)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_0)) * (Mof TStar.c2_1_1 * Mof b1_1)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_1)) * (Mof TStar.c2_1_1 * Mof b1_1)) = (12 : ℤ) • (([(ts [(0, -3), (10, 3)], D2Star.c0_2_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_2)) * (Mof TStar.c2_1_1 * Mof b1_1)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_0)) * (Mof TStar.c2_1_1 * Mof b1_2)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_1)) * (Mof TStar.c2_1_1 * Mof b1_2)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_2)) * (Mof TStar.c2_1_1 * Mof b1_2)) = (12 : ℤ) • (([(ts [(0, -3), (10, -3)], D2Star.c0_3_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E(1) ⊗ E(1) → E(2). -/
theorem fac_2_2_3 :
    (12 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_0)) * (Mof TStar.c2_2_3 * Mof b3_0)) = (12 : ℤ) • (([(t 0 6, D2Star.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E(1) ⊗ E(2) → A. -/
theorem fac_2_3_0 :
    (12 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b3_0)) * (Mof TStar.c2_3_0 * Mof b0_0)) = (12 : ℤ) • (([(t 0 6, D2Star.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E(1) ⊗ E1/2 → E3/2(1). -/
theorem fac_2_4_5 :
    (12 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b4_0)) * (Mof TStar.c2_4_5 * Mof b5_0)) = (12 : ℤ) • (([(t 8 6, D2Star.c0_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E(1) ⊗ E3/2(1) → E3/2(2). -/
theorem fac_2_5_6 :
    (12 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b5_0)) * (Mof TStar.c2_5_6 * Mof b6_0)) = (12 : ℤ) • (([(t 0 (-6), D2Star.c0_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E(1) ⊗ E3/2(2) → E1/2. -/
theorem fac_2_6_4 :
    (12 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b6_0)) * (Mof TStar.c2_6_4 * Mof b4_0)) = (12 : ℤ) • (([(t 0 6, D2Star.c0_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E(2) ⊗ A → E(2). -/
theorem fac_3_0_3 :
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b0_0)) * (Mof TStar.c3_0_3 * Mof b3_0)) = (12 : ℤ) • (([(t 0 6, D2Star.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E(2) ⊗ T → T. -/
theorem fac_3_1_1 :
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_0)) * (Mof TStar.c3_1_1 * Mof b1_0)) = (12 : ℤ) • (([(t 0 6, D2Star.c0_1_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_1)) * (Mof TStar.c3_1_1 * Mof b1_0)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_2)) * (Mof TStar.c3_1_1 * Mof b1_0)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_0)) * (Mof TStar.c3_1_1 * Mof b1_1)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_1)) * (Mof TStar.c3_1_1 * Mof b1_1)) = (12 : ℤ) • (([(ts [(0, -3), (10, -3)], D2Star.c0_2_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_2)) * (Mof TStar.c3_1_1 * Mof b1_1)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_0)) * (Mof TStar.c3_1_1 * Mof b1_2)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_1)) * (Mof TStar.c3_1_1 * Mof b1_2)) = (12 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_2)) * (Mof TStar.c3_1_1 * Mof b1_2)) = (12 : ℤ) • (([(ts [(0, -3), (10, 3)], D2Star.c0_3_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E(2) ⊗ E(1) → A. -/
theorem fac_3_2_0 :
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b2_0)) * (Mof TStar.c3_2_0 * Mof b0_0)) = (12 : ℤ) • (([(t 0 6, D2Star.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E(2) ⊗ E(2) → E(1). -/
theorem fac_3_3_2 :
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_0)) * (Mof TStar.c3_3_2 * Mof b2_0)) = (12 : ℤ) • (([(t 0 6, D2Star.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E(2) ⊗ E1/2 → E3/2(2). -/
theorem fac_3_4_6 :
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b4_0)) * (Mof TStar.c3_4_6 * Mof b6_0)) = (12 : ℤ) • (([(t 8 (-6), D2Star.c0_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E(2) ⊗ E3/2(1) → E1/2. -/
theorem fac_3_5_4 :
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b5_0)) * (Mof TStar.c3_5_4 * Mof b4_0)) = (12 : ℤ) • (([(t 0 6, D2Star.c0_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E(2) ⊗ E3/2(2) → E3/2(1). -/
theorem fac_3_6_5 :
    (12 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b6_0)) * (Mof TStar.c3_6_5 * Mof b5_0)) = (12 : ℤ) • (([(t 0 (-6), D2Star.c0_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2 ⊗ A → E1/2. -/
theorem fac_4_0_4 :
    (12 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b0_0)) * (Mof TStar.c4_0_4 * Mof b4_0)) = (12 : ℤ) • (([(t 0 6, D2Star.c4_0_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2 ⊗ T → E1/2. -/
theorem fac_4_1_4 :
    (12 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b1_0)) * (Mof TStar.c4_1_4 * Mof b4_0)) = (12 : ℤ) • (([(t 2 2, D2Star.c4_1_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b1_1)) * (Mof TStar.c4_1_4 * Mof b4_0)) = (12 : ℤ) • (([(t 2 2, D2Star.c4_2_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b1_2)) * (Mof TStar.c4_1_4 * Mof b4_0)) = (12 : ℤ) • (([(t 2 (-2), D2Star.c4_3_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1/2 ⊗ T → E3/2(1). -/
theorem fac_4_1_5 :
    (12 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b1_0)) * (Mof TStar.c4_1_5 * Mof b5_0)) = (12 : ℤ) • (([(ts [(2, -1), (8, 3)], D2Star.c4_1_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b1_1)) * (Mof TStar.c4_1_5 * Mof b5_0)) = (12 : ℤ) • (([(t 2 2, D2Star.c4_2_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b1_2)) * (Mof TStar.c4_1_5 * Mof b5_0)) = (12 : ℤ) • (([(ts [(2, 1), (8, 3)], D2Star.c4_3_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1/2 ⊗ T → E3/2(2). -/
theorem fac_4_1_6 :
    (12 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b1_0)) * (Mof TStar.c4_1_6 * Mof b6_0)) = (12 : ℤ) • (([(ts [(2, 1), (8, 3)], D2Star.c4_1_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b1_1)) * (Mof TStar.c4_1_6 * Mof b6_0)) = (12 : ℤ) • (([(t 2 (-2), D2Star.c4_2_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b1_2)) * (Mof TStar.c4_1_6 * Mof b6_0)) = (12 : ℤ) • (([(ts [(2, -1), (8, 3)], D2Star.c4_3_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1/2 ⊗ E(1) → E3/2(1). -/
theorem fac_4_2_5 :
    (12 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b2_0)) * (Mof TStar.c4_2_5 * Mof b5_0)) = (12 : ℤ) • (([(t 8 6, D2Star.c4_0_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2 ⊗ E(2) → E3/2(2). -/
theorem fac_4_3_6 :
    (12 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b3_0)) * (Mof TStar.c4_3_6 * Mof b6_0)) = (12 : ℤ) • (([(t 8 (-6), D2Star.c4_0_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2 ⊗ E1/2 → A. -/
theorem fac_4_4_0 :
    (12 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b4_0)) * (Mof TStar.c4_4_0 * Mof b0_0)) = (12 : ℤ) • (([(t 0 6, D2Star.c4_4_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2 ⊗ E1/2 → T. -/
theorem fac_4_4_1 :
    (12 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b4_0)) * (Mof TStar.c4_4_1 * Mof b1_0)) = (12 : ℤ) • (([(t 0 6, D2Star.c4_4_1)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b4_0)) * (Mof TStar.c4_4_1 * Mof b1_1)) = (12 : ℤ) • (([(t 0 (-6), D2Star.c4_4_2)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b4_0)) * (Mof TStar.c4_4_1 * Mof b1_2)) = (12 : ℤ) • (([(t 0 (-6), D2Star.c4_4_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1/2 ⊗ E3/2(1) → T. -/
theorem fac_4_5_1 :
    (12 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b5_0)) * (Mof TStar.c4_5_1 * Mof b1_0)) = (12 : ℤ) • (([(t 0 (-6), D2Star.c4_4_1)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b5_0)) * (Mof TStar.c4_5_1 * Mof b1_1)) = (12 : ℤ) • (([(ts [(0, -3), (10, 3)], D2Star.c4_4_2)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b5_0)) * (Mof TStar.c4_5_1 * Mof b1_2)) = (12 : ℤ) • (([(ts [(0, -3), (10, -3)], D2Star.c4_4_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1/2 ⊗ E3/2(1) → E(1). -/
theorem fac_4_5_2 :
    (12 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b5_0)) * (Mof TStar.c4_5_2 * Mof b2_0)) = (12 : ℤ) • (([(t 8 (-6), D2Star.c4_4_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2 ⊗ E3/2(2) → T. -/
theorem fac_4_6_1 :
    (12 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b6_0)) * (Mof TStar.c4_6_1 * Mof b1_0)) = (12 : ℤ) • (([(t 0 6, D2Star.c4_4_1)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b6_0)) * (Mof TStar.c4_6_1 * Mof b1_1)) = (12 : ℤ) • (([(ts [(0, 3), (10, 3)], D2Star.c4_4_2)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b6_0)) * (Mof TStar.c4_6_1 * Mof b1_2)) = (12 : ℤ) • (([(ts [(0, 3), (10, -3)], D2Star.c4_4_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1/2 ⊗ E3/2(2) → E(2). -/
theorem fac_4_6_3 :
    (12 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b6_0)) * (Mof TStar.c4_6_3 * Mof b3_0)) = (12 : ℤ) • (([(t 8 6, D2Star.c4_4_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2(1) ⊗ A → E3/2(1). -/
theorem fac_5_0_5 :
    (12 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b0_0)) * (Mof TStar.c5_0_5 * Mof b5_0)) = (12 : ℤ) • (([(t 0 6, D2Star.c4_0_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2(1) ⊗ T → E1/2. -/
theorem fac_5_1_4 :
    (12 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b1_0)) * (Mof TStar.c5_1_4 * Mof b4_0)) = (12 : ℤ) • (([(ts [(2, 1), (8, 3)], D2Star.c4_1_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b1_1)) * (Mof TStar.c5_1_4 * Mof b4_0)) = (12 : ℤ) • (([(t 2 (-2), D2Star.c4_2_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b1_2)) * (Mof TStar.c5_1_4 * Mof b4_0)) = (12 : ℤ) • (([(ts [(2, -1), (8, 3)], D2Star.c4_3_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E3/2(1) ⊗ T → E3/2(1). -/
theorem fac_5_1_5 :
    (12 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b1_0)) * (Mof TStar.c5_1_5 * Mof b5_0)) = (12 : ℤ) • (([(t 10 2, D2Star.c4_1_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b1_1)) * (Mof TStar.c5_1_5 * Mof b5_0)) = (12 : ℤ) • (([(t 10 2, D2Star.c4_2_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b1_2)) * (Mof TStar.c5_1_5 * Mof b5_0)) = (12 : ℤ) • (([(t 10 (-2), D2Star.c4_3_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E3/2(1) ⊗ T → E3/2(2). -/
theorem fac_5_1_6 :
    (12 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b1_0)) * (Mof TStar.c5_1_6 * Mof b6_0)) = (12 : ℤ) • (([(t 10 (-2), D2Star.c4_1_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b1_1)) * (Mof TStar.c5_1_6 * Mof b6_0)) = (12 : ℤ) • (([(ts [(0, -3), (10, 1)], D2Star.c4_2_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b1_2)) * (Mof TStar.c5_1_6 * Mof b6_0)) = (12 : ℤ) • (([(ts [(0, -3), (10, -1)], D2Star.c4_3_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E3/2(1) ⊗ E(1) → E3/2(2). -/
theorem fac_5_2_6 :
    (12 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b2_0)) * (Mof TStar.c5_2_6 * Mof b6_0)) = (12 : ℤ) • (([(t 0 (-6), D2Star.c4_0_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2(1) ⊗ E(2) → E1/2. -/
theorem fac_5_3_4 :
    (12 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b3_0)) * (Mof TStar.c5_3_4 * Mof b4_0)) = (12 : ℤ) • (([(t 0 6, D2Star.c4_0_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2(1) ⊗ E1/2 → T. -/
theorem fac_5_4_1 :
    (12 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b4_0)) * (Mof TStar.c5_4_1 * Mof b1_0)) = (12 : ℤ) • (([(t 0 (-6), D2Star.c4_4_1)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b4_0)) * (Mof TStar.c5_4_1 * Mof b1_1)) = (12 : ℤ) • (([(ts [(0, -3), (10, 3)], D2Star.c4_4_2)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b4_0)) * (Mof TStar.c5_4_1 * Mof b1_2)) = (12 : ℤ) • (([(ts [(0, -3), (10, -3)], D2Star.c4_4_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E3/2(1) ⊗ E1/2 → E(1). -/
theorem fac_5_4_2 :
    (12 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b4_0)) * (Mof TStar.c5_4_2 * Mof b2_0)) = (12 : ℤ) • (([(t 8 6, D2Star.c4_4_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2(1) ⊗ E3/2(1) → T. -/
theorem fac_5_5_1 :
    (12 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b5_0)) * (Mof TStar.c5_5_1 * Mof b1_0)) = (12 : ℤ) • (([(t 0 (-6), D2Star.c4_4_1)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b5_0)) * (Mof TStar.c5_5_1 * Mof b1_1)) = (12 : ℤ) • (([(ts [(0, -3), (10, -3)], D2Star.c4_4_2)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b5_0)) * (Mof TStar.c5_5_1 * Mof b1_2)) = (12 : ℤ) • (([(ts [(0, -3), (10, 3)], D2Star.c4_4_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E3/2(1) ⊗ E3/2(1) → E(2). -/
theorem fac_5_5_3 :
    (12 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b5_0)) * (Mof TStar.c5_5_3 * Mof b3_0)) = (12 : ℤ) • (([(t 8 6, D2Star.c4_4_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2(1) ⊗ E3/2(2) → A. -/
theorem fac_5_6_0 :
    (12 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b6_0)) * (Mof TStar.c5_6_0 * Mof b0_0)) = (12 : ℤ) • (([(t 8 6, D2Star.c4_4_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2(1) ⊗ E3/2(2) → T. -/
theorem fac_5_6_1 :
    (12 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b6_0)) * (Mof TStar.c5_6_1 * Mof b1_0)) = (12 : ℤ) • (([(t 0 (-6), D2Star.c4_4_1)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b6_0)) * (Mof TStar.c5_6_1 * Mof b1_1)) = (12 : ℤ) • (([(t 0 6, D2Star.c4_4_2)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b6_0)) * (Mof TStar.c5_6_1 * Mof b1_2)) = (12 : ℤ) • (([(t 0 6, D2Star.c4_4_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E3/2(2) ⊗ A → E3/2(2). -/
theorem fac_6_0_6 :
    (12 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b0_0)) * (Mof TStar.c6_0_6 * Mof b6_0)) = (12 : ℤ) • (([(t 0 6, D2Star.c4_0_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2(2) ⊗ T → E1/2. -/
theorem fac_6_1_4 :
    (12 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b1_0)) * (Mof TStar.c6_1_4 * Mof b4_0)) = (12 : ℤ) • (([(ts [(2, -1), (8, 3)], D2Star.c4_1_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b1_1)) * (Mof TStar.c6_1_4 * Mof b4_0)) = (12 : ℤ) • (([(t 2 2, D2Star.c4_2_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b1_2)) * (Mof TStar.c6_1_4 * Mof b4_0)) = (12 : ℤ) • (([(ts [(2, 1), (8, 3)], D2Star.c4_3_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E3/2(2) ⊗ T → E3/2(1). -/
theorem fac_6_1_5 :
    (12 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b1_0)) * (Mof TStar.c6_1_5 * Mof b5_0)) = (12 : ℤ) • (([(t 10 (-2), D2Star.c4_1_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b1_1)) * (Mof TStar.c6_1_5 * Mof b5_0)) = (12 : ℤ) • (([(ts [(0, 3), (10, 1)], D2Star.c4_2_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b1_2)) * (Mof TStar.c6_1_5 * Mof b5_0)) = (12 : ℤ) • (([(ts [(0, 3), (10, -1)], D2Star.c4_3_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E3/2(2) ⊗ T → E3/2(2). -/
theorem fac_6_1_6 :
    (12 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b1_0)) * (Mof TStar.c6_1_6 * Mof b6_0)) = (12 : ℤ) • (([(t 10 2, D2Star.c4_1_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b1_1)) * (Mof TStar.c6_1_6 * Mof b6_0)) = (12 : ℤ) • (([(t 10 2, D2Star.c4_2_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b1_2)) * (Mof TStar.c6_1_6 * Mof b6_0)) = (12 : ℤ) • (([(t 10 (-2), D2Star.c4_3_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E3/2(2) ⊗ E(1) → E1/2. -/
theorem fac_6_2_4 :
    (12 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b2_0)) * (Mof TStar.c6_2_4 * Mof b4_0)) = (12 : ℤ) • (([(t 0 6, D2Star.c4_0_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2(2) ⊗ E(2) → E3/2(1). -/
theorem fac_6_3_5 :
    (12 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b3_0)) * (Mof TStar.c6_3_5 * Mof b5_0)) = (12 : ℤ) • (([(t 0 (-6), D2Star.c4_0_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2(2) ⊗ E1/2 → T. -/
theorem fac_6_4_1 :
    (12 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b4_0)) * (Mof TStar.c6_4_1 * Mof b1_0)) = (12 : ℤ) • (([(t 0 6, D2Star.c4_4_1)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b4_0)) * (Mof TStar.c6_4_1 * Mof b1_1)) = (12 : ℤ) • (([(ts [(0, 3), (10, 3)], D2Star.c4_4_2)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b4_0)) * (Mof TStar.c6_4_1 * Mof b1_2)) = (12 : ℤ) • (([(ts [(0, 3), (10, -3)], D2Star.c4_4_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E3/2(2) ⊗ E1/2 → E(2). -/
theorem fac_6_4_3 :
    (12 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b4_0)) * (Mof TStar.c6_4_3 * Mof b3_0)) = (12 : ℤ) • (([(t 8 (-6), D2Star.c4_4_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2(2) ⊗ E3/2(1) → A. -/
theorem fac_6_5_0 :
    (12 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b5_0)) * (Mof TStar.c6_5_0 * Mof b0_0)) = (12 : ℤ) • (([(t 8 (-6), D2Star.c4_4_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2(2) ⊗ E3/2(1) → T. -/
theorem fac_6_5_1 :
    (12 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b5_0)) * (Mof TStar.c6_5_1 * Mof b1_0)) = (12 : ℤ) • (([(t 0 6, D2Star.c4_4_1)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b5_0)) * (Mof TStar.c6_5_1 * Mof b1_1)) = (12 : ℤ) • (([(t 0 (-6), D2Star.c4_4_2)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b5_0)) * (Mof TStar.c6_5_1 * Mof b1_2)) = (12 : ℤ) • (([(t 0 (-6), D2Star.c4_4_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E3/2(2) ⊗ E3/2(2) → T. -/
theorem fac_6_6_1 :
    (12 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b6_0)) * (Mof TStar.c6_6_1 * Mof b1_0)) = (12 : ℤ) • (([(t 0 6, D2Star.c4_4_1)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b6_0)) * (Mof TStar.c6_6_1 * Mof b1_1)) = (12 : ℤ) • (([(ts [(0, 3), (10, -3)], D2Star.c4_4_2)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (12 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b6_0)) * (Mof TStar.c6_6_1 * Mof b1_2)) = (12 : ℤ) • (([(ts [(0, 3), (10, 3)], D2Star.c4_4_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E3/2(2) ⊗ E3/2(2) → E(1). -/
theorem fac_6_6_2 :
    (12 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b6_0)) * (Mof TStar.c6_6_2 * Mof b2_0)) = (12 : ℤ) • (([(t 8 (-6), D2Star.c4_4_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)

end TabCertQ.BrT_D2Star
