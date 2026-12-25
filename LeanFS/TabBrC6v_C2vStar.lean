import LeanFS.TabBranch
import LeanFS.TabC6vStarData
import LeanFS.TabC2vStarData
import LeanFS.TabBrC6v_C3vStar

/-!
# The branching `C6v* ⊃ C2v*` (table `branch_C6v_C2v_double.json`, generated)

Written by `tools/gen_lean_branch.py`; do not edit. The numbers are those of the table: `emb h` the element of
`C6v*` that is the element `h` of `C2v*`, `b<x>_<a>` the matrix of the branch `a` of irrep `x` times the
scale `1`. Irreps of `C6v*`: `0` = A1, `1` = E1, `2` = E2, `3` = B1, `4` = B2, `5` = A2, `6` = E1/2, `7` = E3/2, `8` = E5/2; of `C2v*`: `0` = A1, `1` = B1, `2` = B2, `3` = A2, `4` = E1/2.
* `emb_mul`, `emb_inj` : `emb` is an injective homomorphism;
* `br_<x>` : the branches of irrep `x` intertwine, are isometries, orthogonal to each other, and complete;
* `fac_<x>_<y>_<z>` : each coupling of the group, between the adapted bases, as a combination of the couplings of
  the subgroup; the numbers are the factors of the table times `2`.
(It imports `TabBrC6v_C3vStar` only so that the tables are built one after another.)
-/

namespace TabCertQ.BrC6v_C2vStar

open TabCertQ

set_option maxRecDepth 100000

def embT : BT ℕ := BT.nd (BT.nd (BT.nd (BT.lf (0)) (BT.lf (14))) (BT.nd (BT.lf (2)) (BT.lf (20)))) (BT.nd (BT.nd (BT.lf (7)) (BT.lf (17))) (BT.nd (BT.lf (6)) (BT.lf (12))))

def emb (h : Fin 8) : Fin 24 := ⟨embT.get h % 24, Nat.mod_lt _ (by decide)⟩

theorem emb_ok : embCheck C6vStar.mul C2vStar.mul emb = true := by decide +kernel
theorem emb_mul : ∀ g h, emb (C2vStar.mul g h) = C6vStar.mul (emb g) (emb h) := emb_mul_of_check emb_ok
theorem emb_inj : Function.Injective emb := emb_inj_of_check emb_ok

/-- A1 ⊃ A1. -/
def b0_0 : MV 1 1 := ![![t 0 1]]
/-- E1 ⊃ B1. -/
def b1_0 : MV 2 1 := ![![t 0 1], ![V.z]]
/-- E1 ⊃ B2. -/
def b1_1 : MV 2 1 := ![![V.z], ![t 0 1]]
/-- E2 ⊃ A1. -/
def b2_0 : MV 2 1 := ![![t 0 1], ![V.z]]
/-- E2 ⊃ A2. -/
def b2_1 : MV 2 1 := ![![V.z], ![t 0 1]]
/-- B1 ⊃ B1. -/
def b3_0 : MV 1 1 := ![![t 0 1]]
/-- B2 ⊃ B2. -/
def b4_0 : MV 1 1 := ![![t 0 1]]
/-- A2 ⊃ A2. -/
def b5_0 : MV 1 1 := ![![t 0 1]]
/-- E1/2 ⊃ E1/2. -/
def b6_0 : MV 2 2 := ![![t 0 1, V.z], ![V.z, t 0 1]]
/-- E3/2 ⊃ E1/2. -/
def b7_0 : MV 2 2 := ![![V.z, t 0 (-1)], ![t 0 1, V.z]]
/-- E5/2 ⊃ E1/2. -/
def b8_0 : MV 2 2 := ![![t 0 1, V.z], ![V.z, t 0 1]]

theorem br_0 :
    (∀ h, (2 : ℤ) • (Mof (C6vStar.r0 (emb h)) * Mof b0_0) = (2 : ℤ) • (Mof b0_0 * Mof (C2vStar.r0 h))) ∧
    adj (Mof b0_0) * Mof b0_0 = (1 : ℤ) • 1 ∧
    Mof b0_0 * adj (Mof b0_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b0_0 (adjW b0_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_1 :
    (∀ h, (2 : ℤ) • (Mof (C6vStar.r1 (emb h)) * Mof b1_0) = (2 : ℤ) • (Mof b1_0 * Mof (C2vStar.r1 h))) ∧
    (∀ h, (2 : ℤ) • (Mof (C6vStar.r1 (emb h)) * Mof b1_1) = (2 : ℤ) • (Mof b1_1 * Mof (C2vStar.r2 h))) ∧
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
    (∀ h, (2 : ℤ) • (Mof (C6vStar.r2 (emb h)) * Mof b2_0) = (2 : ℤ) • (Mof b2_0 * Mof (C2vStar.r0 h))) ∧
    (∀ h, (2 : ℤ) • (Mof (C6vStar.r2 (emb h)) * Mof b2_1) = (2 : ℤ) • (Mof b2_1 * Mof (C2vStar.r3 h))) ∧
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
    (∀ h, (2 : ℤ) • (Mof (C6vStar.r3 (emb h)) * Mof b3_0) = (2 : ℤ) • (Mof b3_0 * Mof (C2vStar.r1 h))) ∧
    adj (Mof b3_0) * Mof b3_0 = (1 : ℤ) • 1 ∧
    Mof b3_0 * adj (Mof b3_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b3_0 (adjW b3_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_4 :
    (∀ h, (2 : ℤ) • (Mof (C6vStar.r4 (emb h)) * Mof b4_0) = (2 : ℤ) • (Mof b4_0 * Mof (C2vStar.r2 h))) ∧
    adj (Mof b4_0) * Mof b4_0 = (1 : ℤ) • 1 ∧
    Mof b4_0 * adj (Mof b4_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b4_0 (adjW b4_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_5 :
    (∀ h, (2 : ℤ) • (Mof (C6vStar.r5 (emb h)) * Mof b5_0) = (2 : ℤ) • (Mof b5_0 * Mof (C2vStar.r3 h))) ∧
    adj (Mof b5_0) * Mof b5_0 = (1 : ℤ) • 1 ∧
    Mof b5_0 * adj (Mof b5_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b5_0 (adjW b5_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_6 :
    (∀ h, (2 : ℤ) • (Mof (C6vStar.r6 (emb h)) * Mof b6_0) = (2 : ℤ) • (Mof b6_0 * Mof (C2vStar.r4 h))) ∧
    adj (Mof b6_0) * Mof b6_0 = (1 : ℤ) • 1 ∧
    Mof b6_0 * adj (Mof b6_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b6_0 (adjW b6_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_7 :
    (∀ h, (2 : ℤ) • (Mof (C6vStar.r7 (emb h)) * Mof b7_0) = (2 : ℤ) • (Mof b7_0 * Mof (C2vStar.r4 h))) ∧
    adj (Mof b7_0) * Mof b7_0 = (1 : ℤ) • 1 ∧
    Mof b7_0 * adj (Mof b7_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b7_0 (adjW b7_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_8 :
    (∀ h, (2 : ℤ) • (Mof (C6vStar.r8 (emb h)) * Mof b8_0) = (2 : ℤ) • (Mof b8_0 * Mof (C2vStar.r4 h))) ∧
    adj (Mof b8_0) * Mof b8_0 = (1 : ℤ) • 1 ∧
    Mof b8_0 * adj (Mof b8_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b8_0 (adjW b8_0)) (B := scW 1 oneW) (by decide +kernel)⟩

/-- A1 ⊗ A1 → A1. -/
theorem fac_0_0_0 :
    (4 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b0_0)) * (Mof C6vStar.c0_0_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1 ⊗ E1 → E1. -/
theorem fac_0_1_1 :
    (4 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b1_0)) * (Mof C6vStar.c0_1_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c0_1_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b1_1)) * (Mof C6vStar.c0_1_1 * Mof b1_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b1_0)) * (Mof C6vStar.c0_1_1 * Mof b1_1)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b1_1)) * (Mof C6vStar.c0_1_1 * Mof b1_1)) = (2 : ℤ) • (([(t 0 2, C2vStar.c0_2_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- A1 ⊗ E2 → E2. -/
theorem fac_0_2_2 :
    (4 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b2_0)) * (Mof C6vStar.c0_2_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b2_1)) * (Mof C6vStar.c0_2_2 * Mof b2_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b2_0)) * (Mof C6vStar.c0_2_2 * Mof b2_1)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b2_1)) * (Mof C6vStar.c0_2_2 * Mof b2_1)) = (2 : ℤ) • (([(t 0 2, C2vStar.c0_3_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- A1 ⊗ B1 → B1. -/
theorem fac_0_3_3 :
    (4 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b3_0)) * (Mof C6vStar.c0_3_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c0_1_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1 ⊗ B2 → B2. -/
theorem fac_0_4_4 :
    (4 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b4_0)) * (Mof C6vStar.c0_4_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c0_2_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1 ⊗ A2 → A2. -/
theorem fac_0_5_5 :
    (4 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b5_0)) * (Mof C6vStar.c0_5_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c0_3_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1 ⊗ E1/2 → E1/2. -/
theorem fac_0_6_6 :
    (4 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b6_0)) * (Mof C6vStar.c0_6_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c0_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1 ⊗ E3/2 → E3/2. -/
theorem fac_0_7_7 :
    (4 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b7_0)) * (Mof C6vStar.c0_7_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c0_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1 ⊗ E5/2 → E5/2. -/
theorem fac_0_8_8 :
    (4 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b8_0)) * (Mof C6vStar.c0_8_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c0_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1 ⊗ A1 → E1. -/
theorem fac_1_0_1 :
    (4 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b0_0)) * (Mof C6vStar.c1_0_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c1_0_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b0_0)) * (Mof C6vStar.c1_0_1 * Mof b1_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b0_0)) * (Mof C6vStar.c1_0_1 * Mof b1_1)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b0_0)) * (Mof C6vStar.c1_0_1 * Mof b1_1)) = (2 : ℤ) • (([(t 0 2, C2vStar.c2_0_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1 ⊗ E1 → A1. -/
theorem fac_1_1_0 :
    (4 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof C6vStar.c1_1_0 * Mof b0_0)) = (2 : ℤ) • (([(t 1 1, C2vStar.c1_1_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_1)) * (Mof C6vStar.c1_1_0 * Mof b0_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_0)) * (Mof C6vStar.c1_1_0 * Mof b0_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_1)) * (Mof C6vStar.c1_1_0 * Mof b0_0)) = (2 : ℤ) • (([(t 1 1, C2vStar.c2_2_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1 ⊗ E1 → E2. -/
theorem fac_1_1_2 :
    (4 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof C6vStar.c1_1_2 * Mof b2_0)) = (2 : ℤ) • (([(t 1 1, C2vStar.c1_1_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_1)) * (Mof C6vStar.c1_1_2 * Mof b2_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_0)) * (Mof C6vStar.c1_1_2 * Mof b2_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_1)) * (Mof C6vStar.c1_1_2 * Mof b2_0)) = (2 : ℤ) • (([(t 1 (-1), C2vStar.c2_2_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof C6vStar.c1_1_2 * Mof b2_1)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_1)) * (Mof C6vStar.c1_1_2 * Mof b2_1)) = (2 : ℤ) • (([(t 1 1, C2vStar.c1_2_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_0)) * (Mof C6vStar.c1_1_2 * Mof b2_1)) = (2 : ℤ) • (([(t 1 1, C2vStar.c2_1_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_1)) * (Mof C6vStar.c1_1_2 * Mof b2_1)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1 ⊗ E1 → A2. -/
theorem fac_1_1_5 :
    (4 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof C6vStar.c1_1_5 * Mof b5_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_1)) * (Mof C6vStar.c1_1_5 * Mof b5_0)) = (2 : ℤ) • (([(t 1 1, C2vStar.c1_2_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_0)) * (Mof C6vStar.c1_1_5 * Mof b5_0)) = (2 : ℤ) • (([(t 1 (-1), C2vStar.c2_1_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_1)) * (Mof C6vStar.c1_1_5 * Mof b5_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1 ⊗ E2 → E1. -/
theorem fac_1_2_1 :
    (4 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b2_0)) * (Mof C6vStar.c1_2_1 * Mof b1_0)) = (2 : ℤ) • (([(t 1 1, C2vStar.c1_0_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b2_1)) * (Mof C6vStar.c1_2_1 * Mof b1_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b2_0)) * (Mof C6vStar.c1_2_1 * Mof b1_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b2_1)) * (Mof C6vStar.c1_2_1 * Mof b1_0)) = (2 : ℤ) • (([(t 1 1, C2vStar.c2_3_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b2_0)) * (Mof C6vStar.c1_2_1 * Mof b1_1)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b2_1)) * (Mof C6vStar.c1_2_1 * Mof b1_1)) = (2 : ℤ) • (([(t 1 1, C2vStar.c1_3_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b2_0)) * (Mof C6vStar.c1_2_1 * Mof b1_1)) = (2 : ℤ) • (([(t 1 (-1), C2vStar.c2_0_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b2_1)) * (Mof C6vStar.c1_2_1 * Mof b1_1)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1 ⊗ E2 → B1. -/
theorem fac_1_2_3 :
    (4 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b2_0)) * (Mof C6vStar.c1_2_3 * Mof b3_0)) = (2 : ℤ) • (([(t 1 1, C2vStar.c1_0_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b2_1)) * (Mof C6vStar.c1_2_3 * Mof b3_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b2_0)) * (Mof C6vStar.c1_2_3 * Mof b3_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b2_1)) * (Mof C6vStar.c1_2_3 * Mof b3_0)) = (2 : ℤ) • (([(t 1 (-1), C2vStar.c2_3_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1 ⊗ E2 → B2. -/
theorem fac_1_2_4 :
    (4 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b2_0)) * (Mof C6vStar.c1_2_4 * Mof b4_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b2_1)) * (Mof C6vStar.c1_2_4 * Mof b4_0)) = (2 : ℤ) • (([(t 1 1, C2vStar.c1_3_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b2_0)) * (Mof C6vStar.c1_2_4 * Mof b4_0)) = (2 : ℤ) • (([(t 1 1, C2vStar.c2_0_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b2_1)) * (Mof C6vStar.c1_2_4 * Mof b4_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1 ⊗ B1 → E2. -/
theorem fac_1_3_2 :
    (4 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b3_0)) * (Mof C6vStar.c1_3_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c1_1_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b3_0)) * (Mof C6vStar.c1_3_2 * Mof b2_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b3_0)) * (Mof C6vStar.c1_3_2 * Mof b2_1)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b3_0)) * (Mof C6vStar.c1_3_2 * Mof b2_1)) = (2 : ℤ) • (([(t 0 (-2), C2vStar.c2_1_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1 ⊗ B2 → E2. -/
theorem fac_1_4_2 :
    (4 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b4_0)) * (Mof C6vStar.c1_4_2 * Mof b2_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b4_0)) * (Mof C6vStar.c1_4_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c2_2_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b4_0)) * (Mof C6vStar.c1_4_2 * Mof b2_1)) = (2 : ℤ) • (([(t 0 2, C2vStar.c1_2_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b4_0)) * (Mof C6vStar.c1_4_2 * Mof b2_1)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1 ⊗ A2 → E1. -/
theorem fac_1_5_1 :
    (4 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b5_0)) * (Mof C6vStar.c1_5_1 * Mof b1_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b5_0)) * (Mof C6vStar.c1_5_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c2_3_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b5_0)) * (Mof C6vStar.c1_5_1 * Mof b1_1)) = (2 : ℤ) • (([(t 0 (-2), C2vStar.c1_3_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b5_0)) * (Mof C6vStar.c1_5_1 * Mof b1_1)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1 ⊗ E1/2 → E1/2. -/
theorem fac_1_6_6 :
    (4 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b6_0)) * (Mof C6vStar.c1_6_6 * Mof b6_0)) = (2 : ℤ) • (([(t 1 1, C2vStar.c1_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b6_0)) * (Mof C6vStar.c1_6_6 * Mof b6_0)) = (2 : ℤ) • (([(t 1 1, C2vStar.c2_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1 ⊗ E1/2 → E3/2. -/
theorem fac_1_6_7 :
    (4 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b6_0)) * (Mof C6vStar.c1_6_7 * Mof b7_0)) = (2 : ℤ) • (([(t 1 1, C2vStar.c1_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b6_0)) * (Mof C6vStar.c1_6_7 * Mof b7_0)) = (2 : ℤ) • (([(t 1 (-1), C2vStar.c2_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1 ⊗ E3/2 → E1/2. -/
theorem fac_1_7_6 :
    (4 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b7_0)) * (Mof C6vStar.c1_7_6 * Mof b6_0)) = (2 : ℤ) • (([(t 1 (-1), C2vStar.c1_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b7_0)) * (Mof C6vStar.c1_7_6 * Mof b6_0)) = (2 : ℤ) • (([(t 1 1, C2vStar.c2_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1 ⊗ E3/2 → E5/2. -/
theorem fac_1_7_8 :
    (4 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b7_0)) * (Mof C6vStar.c1_7_8 * Mof b8_0)) = (2 : ℤ) • (([(t 1 (-1), C2vStar.c1_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b7_0)) * (Mof C6vStar.c1_7_8 * Mof b8_0)) = (2 : ℤ) • (([(t 1 (-1), C2vStar.c2_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1 ⊗ E5/2 → E3/2. -/
theorem fac_1_8_7 :
    (4 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b8_0)) * (Mof C6vStar.c1_8_7 * Mof b7_0)) = (2 : ℤ) • (([(t 1 1, C2vStar.c1_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b8_0)) * (Mof C6vStar.c1_8_7 * Mof b7_0)) = (2 : ℤ) • (([(t 1 1, C2vStar.c2_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1 ⊗ E5/2 → E5/2. -/
theorem fac_1_8_8 :
    (4 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b8_0)) * (Mof C6vStar.c1_8_8 * Mof b8_0)) = (2 : ℤ) • (([(t 1 1, C2vStar.c1_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b8_0)) * (Mof C6vStar.c1_8_8 * Mof b8_0)) = (2 : ℤ) • (([(t 1 (-1), C2vStar.c2_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E2 ⊗ A1 → E2. -/
theorem fac_2_0_2 :
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b0_0)) * (Mof C6vStar.c2_0_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b0_0)) * (Mof C6vStar.c2_0_2 * Mof b2_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b0_0)) * (Mof C6vStar.c2_0_2 * Mof b2_1)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b0_0)) * (Mof C6vStar.c2_0_2 * Mof b2_1)) = (2 : ℤ) • (([(t 0 2, C2vStar.c3_0_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E2 ⊗ E1 → E1. -/
theorem fac_2_1_1 :
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_0)) * (Mof C6vStar.c2_1_1 * Mof b1_0)) = (2 : ℤ) • (([(t 1 1, C2vStar.c0_1_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_1)) * (Mof C6vStar.c2_1_1 * Mof b1_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b1_0)) * (Mof C6vStar.c2_1_1 * Mof b1_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b1_1)) * (Mof C6vStar.c2_1_1 * Mof b1_0)) = (2 : ℤ) • (([(t 1 1, C2vStar.c3_2_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_0)) * (Mof C6vStar.c2_1_1 * Mof b1_1)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_1)) * (Mof C6vStar.c2_1_1 * Mof b1_1)) = (2 : ℤ) • (([(t 1 (-1), C2vStar.c0_2_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b1_0)) * (Mof C6vStar.c2_1_1 * Mof b1_1)) = (2 : ℤ) • (([(t 1 1, C2vStar.c3_1_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b1_1)) * (Mof C6vStar.c2_1_1 * Mof b1_1)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E2 ⊗ E1 → B1. -/
theorem fac_2_1_3 :
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_0)) * (Mof C6vStar.c2_1_3 * Mof b3_0)) = (2 : ℤ) • (([(t 1 1, C2vStar.c0_1_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_1)) * (Mof C6vStar.c2_1_3 * Mof b3_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b1_0)) * (Mof C6vStar.c2_1_3 * Mof b3_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b1_1)) * (Mof C6vStar.c2_1_3 * Mof b3_0)) = (2 : ℤ) • (([(t 1 (-1), C2vStar.c3_2_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E2 ⊗ E1 → B2. -/
theorem fac_2_1_4 :
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_0)) * (Mof C6vStar.c2_1_4 * Mof b4_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_1)) * (Mof C6vStar.c2_1_4 * Mof b4_0)) = (2 : ℤ) • (([(t 1 1, C2vStar.c0_2_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b1_0)) * (Mof C6vStar.c2_1_4 * Mof b4_0)) = (2 : ℤ) • (([(t 1 1, C2vStar.c3_1_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b1_1)) * (Mof C6vStar.c2_1_4 * Mof b4_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E2 ⊗ E2 → A1. -/
theorem fac_2_2_0 :
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_0)) * (Mof C6vStar.c2_2_0 * Mof b0_0)) = (2 : ℤ) • (([(t 1 1, C2vStar.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_1)) * (Mof C6vStar.c2_2_0 * Mof b0_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b2_0)) * (Mof C6vStar.c2_2_0 * Mof b0_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b2_1)) * (Mof C6vStar.c2_2_0 * Mof b0_0)) = (2 : ℤ) • (([(t 1 1, C2vStar.c3_3_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E2 ⊗ E2 → E2. -/
theorem fac_2_2_2 :
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_0)) * (Mof C6vStar.c2_2_2 * Mof b2_0)) = (2 : ℤ) • (([(t 1 1, C2vStar.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_1)) * (Mof C6vStar.c2_2_2 * Mof b2_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b2_0)) * (Mof C6vStar.c2_2_2 * Mof b2_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b2_1)) * (Mof C6vStar.c2_2_2 * Mof b2_0)) = (2 : ℤ) • (([(t 1 (-1), C2vStar.c3_3_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_0)) * (Mof C6vStar.c2_2_2 * Mof b2_1)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_1)) * (Mof C6vStar.c2_2_2 * Mof b2_1)) = (2 : ℤ) • (([(t 1 (-1), C2vStar.c0_3_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b2_0)) * (Mof C6vStar.c2_2_2 * Mof b2_1)) = (2 : ℤ) • (([(t 1 (-1), C2vStar.c3_0_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b2_1)) * (Mof C6vStar.c2_2_2 * Mof b2_1)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E2 ⊗ E2 → A2. -/
theorem fac_2_2_5 :
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_0)) * (Mof C6vStar.c2_2_5 * Mof b5_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_1)) * (Mof C6vStar.c2_2_5 * Mof b5_0)) = (2 : ℤ) • (([(t 1 1, C2vStar.c0_3_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b2_0)) * (Mof C6vStar.c2_2_5 * Mof b5_0)) = (2 : ℤ) • (([(t 1 (-1), C2vStar.c3_0_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b2_1)) * (Mof C6vStar.c2_2_5 * Mof b5_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E2 ⊗ B1 → E1. -/
theorem fac_2_3_1 :
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b3_0)) * (Mof C6vStar.c2_3_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c0_1_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b3_0)) * (Mof C6vStar.c2_3_1 * Mof b1_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b3_0)) * (Mof C6vStar.c2_3_1 * Mof b1_1)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b3_0)) * (Mof C6vStar.c2_3_1 * Mof b1_1)) = (2 : ℤ) • (([(t 0 (-2), C2vStar.c3_1_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E2 ⊗ B2 → E1. -/
theorem fac_2_4_1 :
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b4_0)) * (Mof C6vStar.c2_4_1 * Mof b1_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b4_0)) * (Mof C6vStar.c2_4_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c3_2_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b4_0)) * (Mof C6vStar.c2_4_1 * Mof b1_1)) = (2 : ℤ) • (([(t 0 2, C2vStar.c0_2_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b4_0)) * (Mof C6vStar.c2_4_1 * Mof b1_1)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E2 ⊗ A2 → E2. -/
theorem fac_2_5_2 :
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b5_0)) * (Mof C6vStar.c2_5_2 * Mof b2_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b5_0)) * (Mof C6vStar.c2_5_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c3_3_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b5_0)) * (Mof C6vStar.c2_5_2 * Mof b2_1)) = (2 : ℤ) • (([(t 0 (-2), C2vStar.c0_3_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b5_0)) * (Mof C6vStar.c2_5_2 * Mof b2_1)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E2 ⊗ E1/2 → E3/2. -/
theorem fac_2_6_7 :
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b6_0)) * (Mof C6vStar.c2_6_7 * Mof b7_0)) = (2 : ℤ) • (([(t 1 (-1), C2vStar.c0_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b6_0)) * (Mof C6vStar.c2_6_7 * Mof b7_0)) = (2 : ℤ) • (([(t 1 1, C2vStar.c3_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E2 ⊗ E1/2 → E5/2. -/
theorem fac_2_6_8 :
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b6_0)) * (Mof C6vStar.c2_6_8 * Mof b8_0)) = (2 : ℤ) • (([(t 1 1, C2vStar.c0_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b6_0)) * (Mof C6vStar.c2_6_8 * Mof b8_0)) = (2 : ℤ) • (([(t 1 1, C2vStar.c3_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E2 ⊗ E3/2 → E1/2. -/
theorem fac_2_7_6 :
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b7_0)) * (Mof C6vStar.c2_7_6 * Mof b6_0)) = (2 : ℤ) • (([(t 1 1, C2vStar.c0_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b7_0)) * (Mof C6vStar.c2_7_6 * Mof b6_0)) = (2 : ℤ) • (([(t 1 1, C2vStar.c3_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E2 ⊗ E3/2 → E5/2. -/
theorem fac_2_7_8 :
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b7_0)) * (Mof C6vStar.c2_7_8 * Mof b8_0)) = (2 : ℤ) • (([(t 1 1, C2vStar.c0_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b7_0)) * (Mof C6vStar.c2_7_8 * Mof b8_0)) = (2 : ℤ) • (([(t 1 (-1), C2vStar.c3_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E2 ⊗ E5/2 → E1/2. -/
theorem fac_2_8_6 :
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b8_0)) * (Mof C6vStar.c2_8_6 * Mof b6_0)) = (2 : ℤ) • (([(t 1 1, C2vStar.c0_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b8_0)) * (Mof C6vStar.c2_8_6 * Mof b6_0)) = (2 : ℤ) • (([(t 1 (-1), C2vStar.c3_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E2 ⊗ E5/2 → E3/2. -/
theorem fac_2_8_7 :
    (4 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b8_0)) * (Mof C6vStar.c2_8_7 * Mof b7_0)) = (2 : ℤ) • (([(t 1 (-1), C2vStar.c0_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b8_0)) * (Mof C6vStar.c2_8_7 * Mof b7_0)) = (2 : ℤ) • (([(t 1 (-1), C2vStar.c3_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- B1 ⊗ A1 → B1. -/
theorem fac_3_0_3 :
    (4 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b0_0)) * (Mof C6vStar.c3_0_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c1_0_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1 ⊗ E1 → E2. -/
theorem fac_3_1_2 :
    (4 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_0)) * (Mof C6vStar.c3_1_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c1_1_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_1)) * (Mof C6vStar.c3_1_2 * Mof b2_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_0)) * (Mof C6vStar.c3_1_2 * Mof b2_1)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_1)) * (Mof C6vStar.c3_1_2 * Mof b2_1)) = (2 : ℤ) • (([(t 0 (-2), C2vStar.c1_2_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- B1 ⊗ E2 → E1. -/
theorem fac_3_2_1 :
    (4 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b2_0)) * (Mof C6vStar.c3_2_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c1_0_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b2_1)) * (Mof C6vStar.c3_2_1 * Mof b1_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b2_0)) * (Mof C6vStar.c3_2_1 * Mof b1_1)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b2_1)) * (Mof C6vStar.c3_2_1 * Mof b1_1)) = (2 : ℤ) • (([(t 0 (-2), C2vStar.c1_3_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- B1 ⊗ B1 → A1. -/
theorem fac_3_3_0 :
    (4 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_0)) * (Mof C6vStar.c3_3_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c1_1_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1 ⊗ B2 → A2. -/
theorem fac_3_4_5 :
    (4 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b4_0)) * (Mof C6vStar.c3_4_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c1_2_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1 ⊗ A2 → B2. -/
theorem fac_3_5_4 :
    (4 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b5_0)) * (Mof C6vStar.c3_5_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c1_3_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1 ⊗ E1/2 → E5/2. -/
theorem fac_3_6_8 :
    (4 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b6_0)) * (Mof C6vStar.c3_6_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c1_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1 ⊗ E3/2 → E3/2. -/
theorem fac_3_7_7 :
    (4 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b7_0)) * (Mof C6vStar.c3_7_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c1_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1 ⊗ E5/2 → E1/2. -/
theorem fac_3_8_6 :
    (4 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b8_0)) * (Mof C6vStar.c3_8_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c1_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2 ⊗ A1 → B2. -/
theorem fac_4_0_4 :
    (4 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b0_0)) * (Mof C6vStar.c4_0_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c2_0_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2 ⊗ E1 → E2. -/
theorem fac_4_1_2 :
    (4 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b1_0)) * (Mof C6vStar.c4_1_2 * Mof b2_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b1_1)) * (Mof C6vStar.c4_1_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c2_2_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b1_0)) * (Mof C6vStar.c4_1_2 * Mof b2_1)) = (2 : ℤ) • (([(t 0 2, C2vStar.c2_1_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b1_1)) * (Mof C6vStar.c4_1_2 * Mof b2_1)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- B2 ⊗ E2 → E1. -/
theorem fac_4_2_1 :
    (4 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b2_0)) * (Mof C6vStar.c4_2_1 * Mof b1_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b2_1)) * (Mof C6vStar.c4_2_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c2_3_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b2_0)) * (Mof C6vStar.c4_2_1 * Mof b1_1)) = (2 : ℤ) • (([(t 0 2, C2vStar.c2_0_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b2_1)) * (Mof C6vStar.c4_2_1 * Mof b1_1)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- B2 ⊗ B1 → A2. -/
theorem fac_4_3_5 :
    (4 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b3_0)) * (Mof C6vStar.c4_3_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c2_1_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2 ⊗ B2 → A1. -/
theorem fac_4_4_0 :
    (4 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b4_0)) * (Mof C6vStar.c4_4_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c2_2_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2 ⊗ A2 → B1. -/
theorem fac_4_5_3 :
    (4 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b5_0)) * (Mof C6vStar.c4_5_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c2_3_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2 ⊗ E1/2 → E5/2. -/
theorem fac_4_6_8 :
    (4 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b6_0)) * (Mof C6vStar.c4_6_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c2_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2 ⊗ E3/2 → E3/2. -/
theorem fac_4_7_7 :
    (4 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b7_0)) * (Mof C6vStar.c4_7_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 (-2), C2vStar.c2_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2 ⊗ E5/2 → E1/2. -/
theorem fac_4_8_6 :
    (4 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b8_0)) * (Mof C6vStar.c4_8_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c2_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2 ⊗ A1 → A2. -/
theorem fac_5_0_5 :
    (4 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b0_0)) * (Mof C6vStar.c5_0_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c3_0_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2 ⊗ E1 → E1. -/
theorem fac_5_1_1 :
    (4 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b1_0)) * (Mof C6vStar.c5_1_1 * Mof b1_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b1_1)) * (Mof C6vStar.c5_1_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c3_2_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b1_0)) * (Mof C6vStar.c5_1_1 * Mof b1_1)) = (2 : ℤ) • (([(t 0 (-2), C2vStar.c3_1_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b1_1)) * (Mof C6vStar.c5_1_1 * Mof b1_1)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- A2 ⊗ E2 → E2. -/
theorem fac_5_2_2 :
    (4 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b2_0)) * (Mof C6vStar.c5_2_2 * Mof b2_0)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b2_1)) * (Mof C6vStar.c5_2_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c3_3_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b2_0)) * (Mof C6vStar.c5_2_2 * Mof b2_1)) = (2 : ℤ) • (([(t 0 (-2), C2vStar.c3_0_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b2_1)) * (Mof C6vStar.c5_2_2 * Mof b2_1)) = (2 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- A2 ⊗ B1 → B2. -/
theorem fac_5_3_4 :
    (4 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b3_0)) * (Mof C6vStar.c5_3_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c3_1_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2 ⊗ B2 → B1. -/
theorem fac_5_4_3 :
    (4 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b4_0)) * (Mof C6vStar.c5_4_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c3_2_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2 ⊗ A2 → A1. -/
theorem fac_5_5_0 :
    (4 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b5_0)) * (Mof C6vStar.c5_5_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c3_3_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2 ⊗ E1/2 → E1/2. -/
theorem fac_5_6_6 :
    (4 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b6_0)) * (Mof C6vStar.c5_6_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c3_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2 ⊗ E3/2 → E3/2. -/
theorem fac_5_7_7 :
    (4 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b7_0)) * (Mof C6vStar.c5_7_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 (-2), C2vStar.c3_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2 ⊗ E5/2 → E5/2. -/
theorem fac_5_8_8 :
    (4 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b8_0)) * (Mof C6vStar.c5_8_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c3_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2 ⊗ A1 → E1/2. -/
theorem fac_6_0_6 :
    (4 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b0_0)) * (Mof C6vStar.c6_0_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c4_0_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2 ⊗ E1 → E1/2. -/
theorem fac_6_1_6 :
    (4 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b1_0)) * (Mof C6vStar.c6_1_6 * Mof b6_0)) = (2 : ℤ) • (([(t 1 1, C2vStar.c4_1_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b1_1)) * (Mof C6vStar.c6_1_6 * Mof b6_0)) = (2 : ℤ) • (([(t 1 1, C2vStar.c4_2_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1/2 ⊗ E1 → E3/2. -/
theorem fac_6_1_7 :
    (4 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b1_0)) * (Mof C6vStar.c6_1_7 * Mof b7_0)) = (2 : ℤ) • (([(t 1 1, C2vStar.c4_1_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b1_1)) * (Mof C6vStar.c6_1_7 * Mof b7_0)) = (2 : ℤ) • (([(t 1 (-1), C2vStar.c4_2_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1/2 ⊗ E2 → E3/2. -/
theorem fac_6_2_7 :
    (4 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b2_0)) * (Mof C6vStar.c6_2_7 * Mof b7_0)) = (2 : ℤ) • (([(t 1 (-1), C2vStar.c4_0_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b2_1)) * (Mof C6vStar.c6_2_7 * Mof b7_0)) = (2 : ℤ) • (([(t 1 1, C2vStar.c4_3_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1/2 ⊗ E2 → E5/2. -/
theorem fac_6_2_8 :
    (4 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b2_0)) * (Mof C6vStar.c6_2_8 * Mof b8_0)) = (2 : ℤ) • (([(t 1 1, C2vStar.c4_0_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b2_1)) * (Mof C6vStar.c6_2_8 * Mof b8_0)) = (2 : ℤ) • (([(t 1 1, C2vStar.c4_3_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1/2 ⊗ B1 → E5/2. -/
theorem fac_6_3_8 :
    (4 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b3_0)) * (Mof C6vStar.c6_3_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c4_1_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2 ⊗ B2 → E5/2. -/
theorem fac_6_4_8 :
    (4 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b4_0)) * (Mof C6vStar.c6_4_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c4_2_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2 ⊗ A2 → E1/2. -/
theorem fac_6_5_6 :
    (4 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b5_0)) * (Mof C6vStar.c6_5_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c4_3_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2 ⊗ E1/2 → A1. -/
theorem fac_6_6_0 :
    (4 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b6_0)) * (Mof C6vStar.c6_6_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c4_4_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2 ⊗ E1/2 → E1. -/
theorem fac_6_6_1 :
    (4 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b6_0)) * (Mof C6vStar.c6_6_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c4_4_1)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b6_0)) * (Mof C6vStar.c6_6_1 * Mof b1_1)) = (2 : ℤ) • (([(t 0 (-2), C2vStar.c4_4_2)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1/2 ⊗ E1/2 → A2. -/
theorem fac_6_6_5 :
    (4 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b6_0)) * (Mof C6vStar.c6_6_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c4_4_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2 ⊗ E3/2 → E1. -/
theorem fac_6_7_1 :
    (4 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b7_0)) * (Mof C6vStar.c6_7_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c4_4_1)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b7_0)) * (Mof C6vStar.c6_7_1 * Mof b1_1)) = (2 : ℤ) • (([(t 0 2, C2vStar.c4_4_2)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1/2 ⊗ E3/2 → E2. -/
theorem fac_6_7_2 :
    (4 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b7_0)) * (Mof C6vStar.c6_7_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 (-2), C2vStar.c4_4_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b7_0)) * (Mof C6vStar.c6_7_2 * Mof b2_1)) = (2 : ℤ) • (([(t 0 2, C2vStar.c4_4_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1/2 ⊗ E5/2 → E2. -/
theorem fac_6_8_2 :
    (4 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b8_0)) * (Mof C6vStar.c6_8_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c4_4_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b8_0)) * (Mof C6vStar.c6_8_2 * Mof b2_1)) = (2 : ℤ) • (([(t 0 2, C2vStar.c4_4_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1/2 ⊗ E5/2 → B1. -/
theorem fac_6_8_3 :
    (4 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b8_0)) * (Mof C6vStar.c6_8_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c4_4_1)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2 ⊗ E5/2 → B2. -/
theorem fac_6_8_4 :
    (4 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b8_0)) * (Mof C6vStar.c6_8_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c4_4_2)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2 ⊗ A1 → E3/2. -/
theorem fac_7_0_7 :
    (4 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b0_0)) * (Mof C6vStar.c7_0_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c4_0_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2 ⊗ E1 → E1/2. -/
theorem fac_7_1_6 :
    (4 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b1_0)) * (Mof C6vStar.c7_1_6 * Mof b6_0)) = (2 : ℤ) • (([(t 1 (-1), C2vStar.c4_1_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b1_1)) * (Mof C6vStar.c7_1_6 * Mof b6_0)) = (2 : ℤ) • (([(t 1 1, C2vStar.c4_2_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E3/2 ⊗ E1 → E5/2. -/
theorem fac_7_1_8 :
    (4 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b1_0)) * (Mof C6vStar.c7_1_8 * Mof b8_0)) = (2 : ℤ) • (([(t 1 (-1), C2vStar.c4_1_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b1_1)) * (Mof C6vStar.c7_1_8 * Mof b8_0)) = (2 : ℤ) • (([(t 1 (-1), C2vStar.c4_2_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E3/2 ⊗ E2 → E1/2. -/
theorem fac_7_2_6 :
    (4 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b2_0)) * (Mof C6vStar.c7_2_6 * Mof b6_0)) = (2 : ℤ) • (([(t 1 1, C2vStar.c4_0_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b2_1)) * (Mof C6vStar.c7_2_6 * Mof b6_0)) = (2 : ℤ) • (([(t 1 1, C2vStar.c4_3_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E3/2 ⊗ E2 → E5/2. -/
theorem fac_7_2_8 :
    (4 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b2_0)) * (Mof C6vStar.c7_2_8 * Mof b8_0)) = (2 : ℤ) • (([(t 1 1, C2vStar.c4_0_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b2_1)) * (Mof C6vStar.c7_2_8 * Mof b8_0)) = (2 : ℤ) • (([(t 1 (-1), C2vStar.c4_3_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E3/2 ⊗ B1 → E3/2. -/
theorem fac_7_3_7 :
    (4 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b3_0)) * (Mof C6vStar.c7_3_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c4_1_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2 ⊗ B2 → E3/2. -/
theorem fac_7_4_7 :
    (4 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b4_0)) * (Mof C6vStar.c7_4_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 (-2), C2vStar.c4_2_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2 ⊗ A2 → E3/2. -/
theorem fac_7_5_7 :
    (4 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b5_0)) * (Mof C6vStar.c7_5_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 (-2), C2vStar.c4_3_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2 ⊗ E1/2 → E1. -/
theorem fac_7_6_1 :
    (4 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b6_0)) * (Mof C6vStar.c7_6_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 (-2), C2vStar.c4_4_1)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b6_0)) * (Mof C6vStar.c7_6_1 * Mof b1_1)) = (2 : ℤ) • (([(t 0 (-2), C2vStar.c4_4_2)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E3/2 ⊗ E1/2 → E2. -/
theorem fac_7_6_2 :
    (4 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b6_0)) * (Mof C6vStar.c7_6_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c4_4_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b6_0)) * (Mof C6vStar.c7_6_2 * Mof b2_1)) = (2 : ℤ) • (([(t 0 2, C2vStar.c4_4_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E3/2 ⊗ E3/2 → A1. -/
theorem fac_7_7_0 :
    (4 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b7_0)) * (Mof C6vStar.c7_7_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c4_4_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2 ⊗ E3/2 → B1. -/
theorem fac_7_7_3 :
    (4 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b7_0)) * (Mof C6vStar.c7_7_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c4_4_1)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2 ⊗ E3/2 → B2. -/
theorem fac_7_7_4 :
    (4 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b7_0)) * (Mof C6vStar.c7_7_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 (-2), C2vStar.c4_4_2)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2 ⊗ E3/2 → A2. -/
theorem fac_7_7_5 :
    (4 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b7_0)) * (Mof C6vStar.c7_7_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 (-2), C2vStar.c4_4_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2 ⊗ E5/2 → E1. -/
theorem fac_7_8_1 :
    (4 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b8_0)) * (Mof C6vStar.c7_8_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 (-2), C2vStar.c4_4_1)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b8_0)) * (Mof C6vStar.c7_8_1 * Mof b1_1)) = (2 : ℤ) • (([(t 0 2, C2vStar.c4_4_2)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E3/2 ⊗ E5/2 → E2. -/
theorem fac_7_8_2 :
    (4 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b8_0)) * (Mof C6vStar.c7_8_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c4_4_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b8_0)) * (Mof C6vStar.c7_8_2 * Mof b2_1)) = (2 : ℤ) • (([(t 0 (-2), C2vStar.c4_4_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E5/2 ⊗ A1 → E5/2. -/
theorem fac_8_0_8 :
    (4 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b0_0)) * (Mof C6vStar.c8_0_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c4_0_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2 ⊗ E1 → E3/2. -/
theorem fac_8_1_7 :
    (4 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b1_0)) * (Mof C6vStar.c8_1_7 * Mof b7_0)) = (2 : ℤ) • (([(t 1 1, C2vStar.c4_1_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b1_1)) * (Mof C6vStar.c8_1_7 * Mof b7_0)) = (2 : ℤ) • (([(t 1 1, C2vStar.c4_2_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E5/2 ⊗ E1 → E5/2. -/
theorem fac_8_1_8 :
    (4 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b1_0)) * (Mof C6vStar.c8_1_8 * Mof b8_0)) = (2 : ℤ) • (([(t 1 1, C2vStar.c4_1_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b1_1)) * (Mof C6vStar.c8_1_8 * Mof b8_0)) = (2 : ℤ) • (([(t 1 (-1), C2vStar.c4_2_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E5/2 ⊗ E2 → E1/2. -/
theorem fac_8_2_6 :
    (4 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b2_0)) * (Mof C6vStar.c8_2_6 * Mof b6_0)) = (2 : ℤ) • (([(t 1 1, C2vStar.c4_0_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b2_1)) * (Mof C6vStar.c8_2_6 * Mof b6_0)) = (2 : ℤ) • (([(t 1 (-1), C2vStar.c4_3_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E5/2 ⊗ E2 → E3/2. -/
theorem fac_8_2_7 :
    (4 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b2_0)) * (Mof C6vStar.c8_2_7 * Mof b7_0)) = (2 : ℤ) • (([(t 1 (-1), C2vStar.c4_0_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b2_1)) * (Mof C6vStar.c8_2_7 * Mof b7_0)) = (2 : ℤ) • (([(t 1 (-1), C2vStar.c4_3_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E5/2 ⊗ B1 → E1/2. -/
theorem fac_8_3_6 :
    (4 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b3_0)) * (Mof C6vStar.c8_3_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c4_1_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2 ⊗ B2 → E1/2. -/
theorem fac_8_4_6 :
    (4 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b4_0)) * (Mof C6vStar.c8_4_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c4_2_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2 ⊗ A2 → E5/2. -/
theorem fac_8_5_8 :
    (4 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b5_0)) * (Mof C6vStar.c8_5_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c4_3_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2 ⊗ E1/2 → E2. -/
theorem fac_8_6_2 :
    (4 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b6_0)) * (Mof C6vStar.c8_6_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c4_4_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b6_0)) * (Mof C6vStar.c8_6_2 * Mof b2_1)) = (2 : ℤ) • (([(t 0 (-2), C2vStar.c4_4_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E5/2 ⊗ E1/2 → B1. -/
theorem fac_8_6_3 :
    (4 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b6_0)) * (Mof C6vStar.c8_6_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c4_4_1)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2 ⊗ E1/2 → B2. -/
theorem fac_8_6_4 :
    (4 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b6_0)) * (Mof C6vStar.c8_6_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c4_4_2)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2 ⊗ E3/2 → E1. -/
theorem fac_8_7_1 :
    (4 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b7_0)) * (Mof C6vStar.c8_7_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c4_4_1)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b7_0)) * (Mof C6vStar.c8_7_1 * Mof b1_1)) = (2 : ℤ) • (([(t 0 (-2), C2vStar.c4_4_2)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E5/2 ⊗ E3/2 → E2. -/
theorem fac_8_7_2 :
    (4 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b7_0)) * (Mof C6vStar.c8_7_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 (-2), C2vStar.c4_4_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b7_0)) * (Mof C6vStar.c8_7_2 * Mof b2_1)) = (2 : ℤ) • (([(t 0 (-2), C2vStar.c4_4_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E5/2 ⊗ E5/2 → A1. -/
theorem fac_8_8_0 :
    (4 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b8_0)) * (Mof C6vStar.c8_8_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c4_4_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2 ⊗ E5/2 → E1. -/
theorem fac_8_8_1 :
    (4 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b8_0)) * (Mof C6vStar.c8_8_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c4_4_1)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (4 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b8_0)) * (Mof C6vStar.c8_8_1 * Mof b1_1)) = (2 : ℤ) • (([(t 0 2, C2vStar.c4_4_2)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E5/2 ⊗ E5/2 → A2. -/
theorem fac_8_8_5 :
    (4 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b8_0)) * (Mof C6vStar.c8_8_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 2, C2vStar.c4_4_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)

end TabCertQ.BrC6v_C2vStar
