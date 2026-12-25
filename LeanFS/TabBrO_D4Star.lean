import LeanFS.TabBranch
import LeanFS.TabOStarData
import LeanFS.TabD4StarQData
import LeanFS.TabBrC2v_Cs

/-!
# The branching `O* ⊃ D4*` (table `branch_O_D4_double.json`, generated)

Written by `tools/gen_lean_branch.py`; do not edit. The numbers are those of the table: `emb h` the element of
`O*` that is the element `h` of `D4*`, `b<x>_<a>` the matrix of the branch `a` of irrep `x` times the
scale `1`. Irreps of `O*`: `0` = A1, `1` = T1, `2` = E, `3` = T2, `4` = A2, `5` = E1/2, `6` = G3/2, `7` = E5/2; of `D4*`: `0` = A1, `1` = A2, `2` = E, `3` = B1, `4` = B2, `5` = E1/2, `6` = E3/2.
* `emb_mul`, `emb_inj` : `emb` is an injective homomorphism;
* `br_<x>` : the branches of irrep `x` intertwine, are isometries, orthogonal to each other, and complete;
* `fac_<x>_<y>_<z>` : each coupling of the group, between the adapted bases, as a combination of the couplings of
  the subgroup; the numbers are the factors of the table times `60`.
(It imports `TabBrC2v_Cs` only so that the tables are built one after another.)
-/

namespace TabCertQ.BrO_D4Star

open TabCertQ

set_option maxRecDepth 100000

def embT : BT ℕ := BT.nd (BT.nd (BT.nd (BT.nd (BT.lf (0)) (BT.lf (44))) (BT.nd (BT.lf (47)) (BT.lf (36)))) (BT.nd (BT.nd (BT.lf (46)) (BT.lf (26))) (BT.nd (BT.lf (7)) (BT.lf (25))))) (BT.nd (BT.nd (BT.nd (BT.lf (2)) (BT.lf (14))) (BT.nd (BT.lf (37)) (BT.lf (24)))) (BT.nd (BT.nd (BT.lf (6)) (BT.lf (27))) (BT.nd (BT.lf (9)) (BT.lf (31)))))

def emb (h : Fin 16) : Fin 48 := ⟨embT.get h % 48, Nat.mod_lt _ (by decide)⟩

theorem emb_ok : embCheck OStar.mul D4StarQ.mul emb = true := by decide +kernel
theorem emb_mul : ∀ g h, emb (D4StarQ.mul g h) = OStar.mul (emb g) (emb h) := emb_mul_of_check emb_ok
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
/-- E1/2 ⊃ E1/2. -/
def b5_0 : MV 2 2 := ![![t 0 1, V.z], ![V.z, t 0 1]]
/-- G3/2 ⊃ E1/2. -/
def b6_0 : MV 4 2 := ![![V.z, V.z], ![t 0 1, V.z], ![V.z, t 0 (-1)], ![V.z, V.z]]
/-- G3/2 ⊃ E3/2. -/
def b6_1 : MV 4 2 := ![![t 0 1, V.z], ![V.z, V.z], ![V.z, V.z], ![V.z, t 0 1]]
/-- E5/2 ⊃ E3/2. -/
def b7_0 : MV 2 2 := ![![V.z, t 0 1], ![t 0 1, V.z]]

theorem br_0 :
    (∀ h, (2 : ℤ) • (Mof (OStar.r0 (emb h)) * Mof b0_0) = (1200 : ℤ) • (Mof b0_0 * Mof (D4StarQ.r0 h))) ∧
    adj (Mof b0_0) * Mof b0_0 = (1 : ℤ) • 1 ∧
    Mof b0_0 * adj (Mof b0_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b0_0 (adjW b0_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_1 :
    (∀ h, (2 : ℤ) • (Mof (OStar.r1 (emb h)) * Mof b1_0) = (1200 : ℤ) • (Mof b1_0 * Mof (D4StarQ.r1 h))) ∧
    (∀ h, (2 : ℤ) • (Mof (OStar.r1 (emb h)) * Mof b1_1) = (1200 : ℤ) • (Mof b1_1 * Mof (D4StarQ.r2 h))) ∧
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
    (∀ h, (2 : ℤ) • (Mof (OStar.r2 (emb h)) * Mof b2_0) = (1200 : ℤ) • (Mof b2_0 * Mof (D4StarQ.r0 h))) ∧
    (∀ h, (2 : ℤ) • (Mof (OStar.r2 (emb h)) * Mof b2_1) = (1200 : ℤ) • (Mof b2_1 * Mof (D4StarQ.r3 h))) ∧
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
    (∀ h, (2 : ℤ) • (Mof (OStar.r3 (emb h)) * Mof b3_0) = (1200 : ℤ) • (Mof b3_0 * Mof (D4StarQ.r2 h))) ∧
    (∀ h, (2 : ℤ) • (Mof (OStar.r3 (emb h)) * Mof b3_1) = (1200 : ℤ) • (Mof b3_1 * Mof (D4StarQ.r4 h))) ∧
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
    (∀ h, (2 : ℤ) • (Mof (OStar.r4 (emb h)) * Mof b4_0) = (1200 : ℤ) • (Mof b4_0 * Mof (D4StarQ.r3 h))) ∧
    adj (Mof b4_0) * Mof b4_0 = (1 : ℤ) • 1 ∧
    Mof b4_0 * adj (Mof b4_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b4_0 (adjW b4_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_5 :
    (∀ h, (2 : ℤ) • (Mof (OStar.r5 (emb h)) * Mof b5_0) = (1200 : ℤ) • (Mof b5_0 * Mof (D4StarQ.r5 h))) ∧
    adj (Mof b5_0) * Mof b5_0 = (1 : ℤ) • 1 ∧
    Mof b5_0 * adj (Mof b5_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b5_0 (adjW b5_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_6 :
    (∀ h, (2 : ℤ) • (Mof (OStar.r6 (emb h)) * Mof b6_0) = (1200 : ℤ) • (Mof b6_0 * Mof (D4StarQ.r5 h))) ∧
    (∀ h, (2 : ℤ) • (Mof (OStar.r6 (emb h)) * Mof b6_1) = (1200 : ℤ) • (Mof b6_1 * Mof (D4StarQ.r6 h))) ∧
    adj (Mof b6_0) * Mof b6_0 = (1 : ℤ) • 1 ∧
    adj (Mof b6_0) * Mof b6_1 = 0 ∧
    adj (Mof b6_1) * Mof b6_1 = (1 : ℤ) • 1 ∧
    Mof b6_0 * adj (Mof b6_0) + Mof b6_1 * adj (Mof b6_1) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    adj_mul_zero_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := addW (mmW b6_0 (adjW b6_0)) (mmW b6_1 (adjW b6_1))) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_7 :
    (∀ h, (2 : ℤ) • (Mof (OStar.r7 (emb h)) * Mof b7_0) = (1200 : ℤ) • (Mof b7_0 * Mof (D4StarQ.r6 h))) ∧
    adj (Mof b7_0) * Mof b7_0 = (1 : ℤ) • 1 ∧
    Mof b7_0 * adj (Mof b7_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b7_0 (adjW b7_0)) (B := scW 1 oneW) (by decide +kernel)⟩

/-- A1 ⊗ A1 → A1. -/
theorem fac_0_0_0 :
    (120 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b0_0)) * (Mof OStar.c0_0_0 * Mof b0_0)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1 ⊗ T1 → T1. -/
theorem fac_0_1_1 :
    (120 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b1_0)) * (Mof OStar.c0_1_1 * Mof b1_0)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c0_1_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b1_1)) * (Mof OStar.c0_1_1 * Mof b1_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b1_0)) * (Mof OStar.c0_1_1 * Mof b1_1)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b1_1)) * (Mof OStar.c0_1_1 * Mof b1_1)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c0_2_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- A1 ⊗ E → E. -/
theorem fac_0_2_2 :
    (120 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b2_0)) * (Mof OStar.c0_2_2 * Mof b2_0)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b2_1)) * (Mof OStar.c0_2_2 * Mof b2_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b2_0)) * (Mof OStar.c0_2_2 * Mof b2_1)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b2_1)) * (Mof OStar.c0_2_2 * Mof b2_1)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c0_3_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- A1 ⊗ T2 → T2. -/
theorem fac_0_3_3 :
    (120 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b3_0)) * (Mof OStar.c0_3_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c0_2_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b3_1)) * (Mof OStar.c0_3_3 * Mof b3_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b3_0)) * (Mof OStar.c0_3_3 * Mof b3_1)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b3_1)) * (Mof OStar.c0_3_3 * Mof b3_1)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c0_4_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- A1 ⊗ A2 → A2. -/
theorem fac_0_4_4 :
    (120 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b4_0)) * (Mof OStar.c0_4_4 * Mof b4_0)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c0_3_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1 ⊗ E1/2 → E1/2. -/
theorem fac_0_5_5 :
    (120 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b5_0)) * (Mof OStar.c0_5_5 * Mof b5_0)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c0_5_5)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1 ⊗ G3/2 → G3/2. -/
theorem fac_0_6_6 :
    (120 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b6_0)) * (Mof OStar.c0_6_6 * Mof b6_0)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c0_5_5)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b6_1)) * (Mof OStar.c0_6_6 * Mof b6_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b6_0)) * (Mof OStar.c0_6_6 * Mof b6_1)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b6_1)) * (Mof OStar.c0_6_6 * Mof b6_1)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c0_6_6)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- A1 ⊗ E5/2 → E5/2. -/
theorem fac_0_7_7 :
    (120 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b7_0)) * (Mof OStar.c0_7_7 * Mof b7_0)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c0_6_6)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1 ⊗ A1 → T1. -/
theorem fac_1_0_1 :
    (120 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b0_0)) * (Mof OStar.c1_0_1 * Mof b1_0)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c1_0_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b0_0)) * (Mof OStar.c1_0_1 * Mof b1_0)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b0_0)) * (Mof OStar.c1_0_1 * Mof b1_1)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b0_0)) * (Mof OStar.c1_0_1 * Mof b1_1)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c2_0_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T1 ⊗ T1 → A1. -/
theorem fac_1_1_0 :
    (120 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof OStar.c1_1_0 * Mof b0_0)) = (1200 : ℤ) • (([(t 2 20, D4StarQ.c1_1_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_1)) * (Mof OStar.c1_1_0 * Mof b0_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_0)) * (Mof OStar.c1_1_0 * Mof b0_0)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_1)) * (Mof OStar.c1_1_0 * Mof b0_0)) = (1200 : ℤ) • (([(t 3 20, D4StarQ.c2_2_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T1 ⊗ T1 → T1. -/
theorem fac_1_1_1 :
    (120 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof OStar.c1_1_1 * Mof b1_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_1)) * (Mof OStar.c1_1_1 * Mof b1_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_0)) * (Mof OStar.c1_1_1 * Mof b1_0)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_1)) * (Mof OStar.c1_1_1 * Mof b1_0)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c2_2_1)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof OStar.c1_1_1 * Mof b1_1)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_1)) * (Mof OStar.c1_1_1 * Mof b1_1)) = (1200 : ℤ) • (([(t 1 (-30), D4StarQ.c1_2_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_0)) * (Mof OStar.c1_1_1 * Mof b1_1)) = (1200 : ℤ) • (([(t 1 30, D4StarQ.c2_1_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_1)) * (Mof OStar.c1_1_1 * Mof b1_1)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T1 ⊗ T1 → E. -/
theorem fac_1_1_2 :
    (120 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof OStar.c1_1_2 * Mof b2_0)) = (1200 : ℤ) • (([(t 3 20, D4StarQ.c1_1_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_1)) * (Mof OStar.c1_1_2 * Mof b2_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_0)) * (Mof OStar.c1_1_2 * Mof b2_0)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_1)) * (Mof OStar.c1_1_2 * Mof b2_0)) = (1200 : ℤ) • (([(t 2 (-20), D4StarQ.c2_2_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof OStar.c1_1_2 * Mof b2_1)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_1)) * (Mof OStar.c1_1_2 * Mof b2_1)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_0)) * (Mof OStar.c1_1_2 * Mof b2_1)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_1)) * (Mof OStar.c1_1_2 * Mof b2_1)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c2_2_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T1 ⊗ T1 → T2. -/
theorem fac_1_1_3 :
    (120 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof OStar.c1_1_3 * Mof b3_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_1)) * (Mof OStar.c1_1_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 1 30, D4StarQ.c1_2_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_0)) * (Mof OStar.c1_1_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 1 30, D4StarQ.c2_1_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_1)) * (Mof OStar.c1_1_3 * Mof b3_0)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof OStar.c1_1_3 * Mof b3_1)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_1)) * (Mof OStar.c1_1_3 * Mof b3_1)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_0)) * (Mof OStar.c1_1_3 * Mof b3_1)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b1_1)) * (Mof OStar.c1_1_3 * Mof b3_1)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c2_2_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T1 ⊗ E → T1. -/
theorem fac_1_2_1 :
    (120 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b2_0)) * (Mof OStar.c1_2_1 * Mof b1_0)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c1_0_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b2_1)) * (Mof OStar.c1_2_1 * Mof b1_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b2_0)) * (Mof OStar.c1_2_1 * Mof b1_0)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b2_1)) * (Mof OStar.c1_2_1 * Mof b1_0)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b2_0)) * (Mof OStar.c1_2_1 * Mof b1_1)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b2_1)) * (Mof OStar.c1_2_1 * Mof b1_1)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b2_0)) * (Mof OStar.c1_2_1 * Mof b1_1)) = (1200 : ℤ) • (([(t 0 (-30), D4StarQ.c2_0_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b2_1)) * (Mof OStar.c1_2_1 * Mof b1_1)) = (1200 : ℤ) • (([(t 2 30, D4StarQ.c2_3_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T1 ⊗ E → T2. -/
theorem fac_1_2_3 :
    (120 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b2_0)) * (Mof OStar.c1_2_3 * Mof b3_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b2_1)) * (Mof OStar.c1_2_3 * Mof b3_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b2_0)) * (Mof OStar.c1_2_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 2 (-30), D4StarQ.c2_0_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b2_1)) * (Mof OStar.c1_2_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 0 (-30), D4StarQ.c2_3_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b2_0)) * (Mof OStar.c1_2_3 * Mof b3_1)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b2_1)) * (Mof OStar.c1_2_3 * Mof b3_1)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c1_3_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b2_0)) * (Mof OStar.c1_2_3 * Mof b3_1)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b2_1)) * (Mof OStar.c1_2_3 * Mof b3_1)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T1 ⊗ T2 → T1. -/
theorem fac_1_3_1 :
    (120 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b3_0)) * (Mof OStar.c1_3_1 * Mof b1_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b3_1)) * (Mof OStar.c1_3_1 * Mof b1_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b3_0)) * (Mof OStar.c1_3_1 * Mof b1_0)) = (1200 : ℤ) • (([(t 0 (-60), D4StarQ.c2_2_1)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b3_1)) * (Mof OStar.c1_3_1 * Mof b1_0)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b3_0)) * (Mof OStar.c1_3_1 * Mof b1_1)) = (1200 : ℤ) • (([(t 1 (-30), D4StarQ.c1_2_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b3_1)) * (Mof OStar.c1_3_1 * Mof b1_1)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b3_0)) * (Mof OStar.c1_3_1 * Mof b1_1)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b3_1)) * (Mof OStar.c1_3_1 * Mof b1_1)) = (1200 : ℤ) • (([(t 1 30, D4StarQ.c2_4_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T1 ⊗ T2 → E. -/
theorem fac_1_3_2 :
    (120 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b3_0)) * (Mof OStar.c1_3_2 * Mof b2_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b3_1)) * (Mof OStar.c1_3_2 * Mof b2_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b3_0)) * (Mof OStar.c1_3_2 * Mof b2_0)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c2_2_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b3_1)) * (Mof OStar.c1_3_2 * Mof b2_0)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b3_0)) * (Mof OStar.c1_3_2 * Mof b2_1)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b3_1)) * (Mof OStar.c1_3_2 * Mof b2_1)) = (1200 : ℤ) • (([(t 3 (-20), D4StarQ.c1_4_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b3_0)) * (Mof OStar.c1_3_2 * Mof b2_1)) = (1200 : ℤ) • (([(t 2 20, D4StarQ.c2_2_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b3_1)) * (Mof OStar.c1_3_2 * Mof b2_1)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T1 ⊗ T2 → T2. -/
theorem fac_1_3_3 :
    (120 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b3_0)) * (Mof OStar.c1_3_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 1 30, D4StarQ.c1_2_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b3_1)) * (Mof OStar.c1_3_3 * Mof b3_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b3_0)) * (Mof OStar.c1_3_3 * Mof b3_0)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b3_1)) * (Mof OStar.c1_3_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 1 30, D4StarQ.c2_4_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b3_0)) * (Mof OStar.c1_3_3 * Mof b3_1)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b3_1)) * (Mof OStar.c1_3_3 * Mof b3_1)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b3_0)) * (Mof OStar.c1_3_3 * Mof b3_1)) = (1200 : ℤ) • (([(t 0 (-60), D4StarQ.c2_2_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b3_1)) * (Mof OStar.c1_3_3 * Mof b3_1)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T1 ⊗ T2 → A2. -/
theorem fac_1_3_4 :
    (120 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b3_0)) * (Mof OStar.c1_3_4 * Mof b4_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b3_1)) * (Mof OStar.c1_3_4 * Mof b4_0)) = (1200 : ℤ) • (([(t 2 20, D4StarQ.c1_4_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b3_0)) * (Mof OStar.c1_3_4 * Mof b4_0)) = (1200 : ℤ) • (([(t 3 20, D4StarQ.c2_2_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b3_1)) * (Mof OStar.c1_3_4 * Mof b4_0)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T1 ⊗ A2 → T2. -/
theorem fac_1_4_3 :
    (120 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b4_0)) * (Mof OStar.c1_4_3 * Mof b3_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b4_0)) * (Mof OStar.c1_4_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c2_3_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b4_0)) * (Mof OStar.c1_4_3 * Mof b3_1)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c1_3_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b4_0)) * (Mof OStar.c1_4_3 * Mof b3_1)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T1 ⊗ E1/2 → E1/2. -/
theorem fac_1_5_5 :
    (120 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b5_0)) * (Mof OStar.c1_5_5 * Mof b5_0)) = (1200 : ℤ) • (([(t 2 20, D4StarQ.c1_5_5)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b5_0)) * (Mof OStar.c1_5_5 * Mof b5_0)) = (1200 : ℤ) • (([(t 3 20, D4StarQ.c2_5_5)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T1 ⊗ E1/2 → G3/2. -/
theorem fac_1_5_6 :
    (120 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b5_0)) * (Mof OStar.c1_5_6 * Mof b6_0)) = (1200 : ℤ) • (([(t 3 (-20), D4StarQ.c1_5_5)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b5_0)) * (Mof OStar.c1_5_6 * Mof b6_0)) = (1200 : ℤ) • (([(t 2 20, D4StarQ.c2_5_5)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b5_0)) * (Mof OStar.c1_5_6 * Mof b6_1)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b5_0)) * (Mof OStar.c1_5_6 * Mof b6_1)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c2_5_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T1 ⊗ G3/2 → E1/2. -/
theorem fac_1_6_5 :
    (120 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b6_0)) * (Mof OStar.c1_6_5 * Mof b5_0)) = (1200 : ℤ) • (([(t 2 20, D4StarQ.c1_5_5)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b6_1)) * (Mof OStar.c1_6_5 * Mof b5_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b6_0)) * (Mof OStar.c1_6_5 * Mof b5_0)) = (1200 : ℤ) • (([(t 3 (-10), D4StarQ.c2_5_5)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b6_1)) * (Mof OStar.c1_6_5 * Mof b5_0)) = (1200 : ℤ) • (([(t 1 (-30), D4StarQ.c2_6_5)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T1 ⊗ G3/2 → G3/2. -/
theorem fac_1_6_6 :
    (120 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b6_0)) * (Mof OStar.c1_6_6_0 * Mof b6_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b6_1)) * (Mof OStar.c1_6_6_0 * Mof b6_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b6_0)) * (Mof OStar.c1_6_6_0 * Mof b6_0)) = (1200 : ℤ) • (([(t 2 (-30), D4StarQ.c2_5_5)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b6_1)) * (Mof OStar.c1_6_6_0 * Mof b6_0)) = (1200 : ℤ) • (([(t 0 30, D4StarQ.c2_6_5)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b6_0)) * (Mof OStar.c1_6_6_0 * Mof b6_1)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b6_1)) * (Mof OStar.c1_6_6_0 * Mof b6_1)) = (1200 : ℤ) • (([(t 3 20, D4StarQ.c1_6_6)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b6_0)) * (Mof OStar.c1_6_6_0 * Mof b6_1)) = (1200 : ℤ) • (([(t 0 30, D4StarQ.c2_5_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b6_1)) * (Mof OStar.c1_6_6_0 * Mof b6_1)) = (1200 : ℤ) • (([(t 2 10, D4StarQ.c2_6_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b6_0)) * (Mof OStar.c1_6_6_1 * Mof b6_0)) = (1200 : ℤ) • (([(t 3 20, D4StarQ.c1_5_5)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b6_1)) * (Mof OStar.c1_6_6_1 * Mof b6_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b6_0)) * (Mof OStar.c1_6_6_1 * Mof b6_0)) = (1200 : ℤ) • (([(t 2 10, D4StarQ.c2_5_5)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b6_1)) * (Mof OStar.c1_6_6_1 * Mof b6_0)) = (1200 : ℤ) • (([(t 0 30, D4StarQ.c2_6_5)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b6_0)) * (Mof OStar.c1_6_6_1 * Mof b6_1)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b6_1)) * (Mof OStar.c1_6_6_1 * Mof b6_1)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b6_0)) * (Mof OStar.c1_6_6_1 * Mof b6_1)) = (1200 : ℤ) • (([(t 0 30, D4StarQ.c2_5_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b6_1)) * (Mof OStar.c1_6_6_1 * Mof b6_1)) = (1200 : ℤ) • (([(t 2 (-30), D4StarQ.c2_6_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T1 ⊗ G3/2 → E5/2. -/
theorem fac_1_6_7 :
    (120 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b6_0)) * (Mof OStar.c1_6_7 * Mof b7_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b6_1)) * (Mof OStar.c1_6_7 * Mof b7_0)) = (1200 : ℤ) • (([(t 2 (-20), D4StarQ.c1_6_6)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b6_0)) * (Mof OStar.c1_6_7 * Mof b7_0)) = (1200 : ℤ) • (([(t 1 30, D4StarQ.c2_5_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b6_1)) * (Mof OStar.c1_6_7 * Mof b7_0)) = (1200 : ℤ) • (([(t 3 10, D4StarQ.c2_6_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T1 ⊗ E5/2 → G3/2. -/
theorem fac_1_7_6 :
    (120 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b7_0)) * (Mof OStar.c1_7_6 * Mof b6_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b7_0)) * (Mof OStar.c1_7_6 * Mof b6_0)) = (1200 : ℤ) • (([(t 0 (-60), D4StarQ.c2_6_5)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b7_0)) * (Mof OStar.c1_7_6 * Mof b6_1)) = (1200 : ℤ) • (([(t 3 20, D4StarQ.c1_6_6)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b7_0)) * (Mof OStar.c1_7_6 * Mof b6_1)) = (1200 : ℤ) • (([(t 2 (-20), D4StarQ.c2_6_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T1 ⊗ E5/2 → E5/2. -/
theorem fac_1_7_7 :
    (120 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b7_0)) * (Mof OStar.c1_7_7 * Mof b7_0)) = (1200 : ℤ) • (([(t 2 (-20), D4StarQ.c1_6_6)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b1_1)) (adj (Mof b7_0)) * (Mof OStar.c1_7_7 * Mof b7_0)) = (1200 : ℤ) • (([(t 3 (-20), D4StarQ.c2_6_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ A1 → E. -/
theorem fac_2_0_2 :
    (120 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b0_0)) * (Mof OStar.c2_0_2 * Mof b2_0)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b0_0)) * (Mof OStar.c2_0_2 * Mof b2_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b0_0)) * (Mof OStar.c2_0_2 * Mof b2_1)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b0_0)) * (Mof OStar.c2_0_2 * Mof b2_1)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c3_0_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ T1 → T1. -/
theorem fac_2_1_1 :
    (120 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_0)) * (Mof OStar.c2_1_1 * Mof b1_0)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c0_1_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_1)) * (Mof OStar.c2_1_1 * Mof b1_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b1_0)) * (Mof OStar.c2_1_1 * Mof b1_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b1_1)) * (Mof OStar.c2_1_1 * Mof b1_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_0)) * (Mof OStar.c2_1_1 * Mof b1_1)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_1)) * (Mof OStar.c2_1_1 * Mof b1_1)) = (1200 : ℤ) • (([(t 0 (-30), D4StarQ.c0_2_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b1_0)) * (Mof OStar.c2_1_1 * Mof b1_1)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b1_1)) * (Mof OStar.c2_1_1 * Mof b1_1)) = (1200 : ℤ) • (([(t 2 30, D4StarQ.c3_2_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ T1 → T2. -/
theorem fac_2_1_3 :
    (120 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_0)) * (Mof OStar.c2_1_3 * Mof b3_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_1)) * (Mof OStar.c2_1_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 2 (-30), D4StarQ.c0_2_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b1_0)) * (Mof OStar.c2_1_3 * Mof b3_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b1_1)) * (Mof OStar.c2_1_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 0 (-30), D4StarQ.c3_2_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_0)) * (Mof OStar.c2_1_3 * Mof b3_1)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_1)) * (Mof OStar.c2_1_3 * Mof b3_1)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b1_0)) * (Mof OStar.c2_1_3 * Mof b3_1)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c3_1_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b1_1)) * (Mof OStar.c2_1_3 * Mof b3_1)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ E → A1. -/
theorem fac_2_2_0 :
    (120 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_0)) * (Mof OStar.c2_2_0 * Mof b0_0)) = (1200 : ℤ) • (([(t 1 30, D4StarQ.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_1)) * (Mof OStar.c2_2_0 * Mof b0_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b2_0)) * (Mof OStar.c2_2_0 * Mof b0_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b2_1)) * (Mof OStar.c2_2_0 * Mof b0_0)) = (1200 : ℤ) • (([(t 1 30, D4StarQ.c3_3_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ E → E. -/
theorem fac_2_2_2 :
    (120 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_0)) * (Mof OStar.c2_2_2 * Mof b2_0)) = (1200 : ℤ) • (([(t 1 30, D4StarQ.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_1)) * (Mof OStar.c2_2_2 * Mof b2_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b2_0)) * (Mof OStar.c2_2_2 * Mof b2_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b2_1)) * (Mof OStar.c2_2_2 * Mof b2_0)) = (1200 : ℤ) • (([(t 1 (-30), D4StarQ.c3_3_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_0)) * (Mof OStar.c2_2_2 * Mof b2_1)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_1)) * (Mof OStar.c2_2_2 * Mof b2_1)) = (1200 : ℤ) • (([(t 1 (-30), D4StarQ.c0_3_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b2_0)) * (Mof OStar.c2_2_2 * Mof b2_1)) = (1200 : ℤ) • (([(t 1 (-30), D4StarQ.c3_0_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b2_1)) * (Mof OStar.c2_2_2 * Mof b2_1)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ E → A2. -/
theorem fac_2_2_4 :
    (120 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_0)) * (Mof OStar.c2_2_4 * Mof b4_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_1)) * (Mof OStar.c2_2_4 * Mof b4_0)) = (1200 : ℤ) • (([(t 1 30, D4StarQ.c0_3_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b2_0)) * (Mof OStar.c2_2_4 * Mof b4_0)) = (1200 : ℤ) • (([(t 1 (-30), D4StarQ.c3_0_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b2_1)) * (Mof OStar.c2_2_4 * Mof b4_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ T2 → T1. -/
theorem fac_2_3_1 :
    (120 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b3_0)) * (Mof OStar.c2_3_1 * Mof b1_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b3_1)) * (Mof OStar.c2_3_1 * Mof b1_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b3_0)) * (Mof OStar.c2_3_1 * Mof b1_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b3_1)) * (Mof OStar.c2_3_1 * Mof b1_0)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c3_4_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b3_0)) * (Mof OStar.c2_3_1 * Mof b1_1)) = (1200 : ℤ) • (([(t 2 (-30), D4StarQ.c0_2_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b3_1)) * (Mof OStar.c2_3_1 * Mof b1_1)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b3_0)) * (Mof OStar.c2_3_1 * Mof b1_1)) = (1200 : ℤ) • (([(t 0 (-30), D4StarQ.c3_2_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b3_1)) * (Mof OStar.c2_3_1 * Mof b1_1)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ T2 → T2. -/
theorem fac_2_3_3 :
    (120 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b3_0)) * (Mof OStar.c2_3_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 0 30, D4StarQ.c0_2_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b3_1)) * (Mof OStar.c2_3_3 * Mof b3_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b3_0)) * (Mof OStar.c2_3_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 2 (-30), D4StarQ.c3_2_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b3_1)) * (Mof OStar.c2_3_3 * Mof b3_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b3_0)) * (Mof OStar.c2_3_3 * Mof b3_1)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b3_1)) * (Mof OStar.c2_3_3 * Mof b3_1)) = (1200 : ℤ) • (([(t 0 (-60), D4StarQ.c0_4_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b3_0)) * (Mof OStar.c2_3_3 * Mof b3_1)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b3_1)) * (Mof OStar.c2_3_3 * Mof b3_1)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ A2 → E. -/
theorem fac_2_4_2 :
    (120 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b4_0)) * (Mof OStar.c2_4_2 * Mof b2_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b4_0)) * (Mof OStar.c2_4_2 * Mof b2_0)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c3_3_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b4_0)) * (Mof OStar.c2_4_2 * Mof b2_1)) = (1200 : ℤ) • (([(t 0 (-60), D4StarQ.c0_3_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b4_0)) * (Mof OStar.c2_4_2 * Mof b2_1)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ E1/2 → G3/2. -/
theorem fac_2_5_6 :
    (120 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b5_0)) * (Mof OStar.c2_5_6 * Mof b6_0)) = (1200 : ℤ) • (([(t 0 (-60), D4StarQ.c0_5_5)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b5_0)) * (Mof OStar.c2_5_6 * Mof b6_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b5_0)) * (Mof OStar.c2_5_6 * Mof b6_1)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b5_0)) * (Mof OStar.c2_5_6 * Mof b6_1)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c3_5_6)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ G3/2 → E1/2. -/
theorem fac_2_6_5 :
    (120 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b6_0)) * (Mof OStar.c2_6_5 * Mof b5_0)) = (1200 : ℤ) • (([(t 1 30, D4StarQ.c0_5_5)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b6_1)) * (Mof OStar.c2_6_5 * Mof b5_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b6_0)) * (Mof OStar.c2_6_5 * Mof b5_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b6_1)) * (Mof OStar.c2_6_5 * Mof b5_0)) = (1200 : ℤ) • (([(t 1 30, D4StarQ.c3_6_5)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ G3/2 → G3/2. -/
theorem fac_2_6_6 :
    (120 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b6_0)) * (Mof OStar.c2_6_6 * Mof b6_0)) = (1200 : ℤ) • (([(t 1 (-30), D4StarQ.c0_5_5)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b6_1)) * (Mof OStar.c2_6_6 * Mof b6_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b6_0)) * (Mof OStar.c2_6_6 * Mof b6_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b6_1)) * (Mof OStar.c2_6_6 * Mof b6_0)) = (1200 : ℤ) • (([(t 1 30, D4StarQ.c3_6_5)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b6_0)) * (Mof OStar.c2_6_6 * Mof b6_1)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b6_1)) * (Mof OStar.c2_6_6 * Mof b6_1)) = (1200 : ℤ) • (([(t 1 30, D4StarQ.c0_6_6)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b6_0)) * (Mof OStar.c2_6_6 * Mof b6_1)) = (1200 : ℤ) • (([(t 1 (-30), D4StarQ.c3_5_6)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b6_1)) * (Mof OStar.c2_6_6 * Mof b6_1)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ G3/2 → E5/2. -/
theorem fac_2_6_7 :
    (120 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b6_0)) * (Mof OStar.c2_6_7 * Mof b7_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b6_1)) * (Mof OStar.c2_6_7 * Mof b7_0)) = (1200 : ℤ) • (([(t 1 30, D4StarQ.c0_6_6)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b6_0)) * (Mof OStar.c2_6_7 * Mof b7_0)) = (1200 : ℤ) • (([(t 1 30, D4StarQ.c3_5_6)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b6_1)) * (Mof OStar.c2_6_7 * Mof b7_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E ⊗ E5/2 → G3/2. -/
theorem fac_2_7_6 :
    (120 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b7_0)) * (Mof OStar.c2_7_6 * Mof b6_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b7_0)) * (Mof OStar.c2_7_6 * Mof b6_0)) = (1200 : ℤ) • (([(t 0 (-60), D4StarQ.c3_6_5)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b7_0)) * (Mof OStar.c2_7_6 * Mof b6_1)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c0_6_6)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b2_1)) (adj (Mof b7_0)) * (Mof OStar.c2_7_6 * Mof b6_1)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T2 ⊗ A1 → T2. -/
theorem fac_3_0_3 :
    (120 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b0_0)) * (Mof OStar.c3_0_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c2_0_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b0_0)) * (Mof OStar.c3_0_3 * Mof b3_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b0_0)) * (Mof OStar.c3_0_3 * Mof b3_1)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b0_0)) * (Mof OStar.c3_0_3 * Mof b3_1)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c4_0_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T2 ⊗ T1 → T1. -/
theorem fac_3_1_1 :
    (120 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_0)) * (Mof OStar.c3_1_1 * Mof b1_0)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_1)) * (Mof OStar.c3_1_1 * Mof b1_0)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c2_2_1)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b1_0)) * (Mof OStar.c3_1_1 * Mof b1_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b1_1)) * (Mof OStar.c3_1_1 * Mof b1_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_0)) * (Mof OStar.c3_1_1 * Mof b1_1)) = (1200 : ℤ) • (([(t 1 (-30), D4StarQ.c2_1_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_1)) * (Mof OStar.c3_1_1 * Mof b1_1)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b1_0)) * (Mof OStar.c3_1_1 * Mof b1_1)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b1_1)) * (Mof OStar.c3_1_1 * Mof b1_1)) = (1200 : ℤ) • (([(t 1 30, D4StarQ.c4_2_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T2 ⊗ T1 → E. -/
theorem fac_3_1_2 :
    (120 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_0)) * (Mof OStar.c3_1_2 * Mof b2_0)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_1)) * (Mof OStar.c3_1_2 * Mof b2_0)) = (1200 : ℤ) • (([(t 0 (-60), D4StarQ.c2_2_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b1_0)) * (Mof OStar.c3_1_2 * Mof b2_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b1_1)) * (Mof OStar.c3_1_2 * Mof b2_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_0)) * (Mof OStar.c3_1_2 * Mof b2_1)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_1)) * (Mof OStar.c3_1_2 * Mof b2_1)) = (1200 : ℤ) • (([(t 2 (-20), D4StarQ.c2_2_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b1_0)) * (Mof OStar.c3_1_2 * Mof b2_1)) = (1200 : ℤ) • (([(t 3 20, D4StarQ.c4_1_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b1_1)) * (Mof OStar.c3_1_2 * Mof b2_1)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T2 ⊗ T1 → T2. -/
theorem fac_3_1_3 :
    (120 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_0)) * (Mof OStar.c3_1_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 1 30, D4StarQ.c2_1_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_1)) * (Mof OStar.c3_1_3 * Mof b3_0)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b1_0)) * (Mof OStar.c3_1_3 * Mof b3_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b1_1)) * (Mof OStar.c3_1_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 1 30, D4StarQ.c4_2_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_0)) * (Mof OStar.c3_1_3 * Mof b3_1)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_1)) * (Mof OStar.c3_1_3 * Mof b3_1)) = (1200 : ℤ) • (([(t 0 (-60), D4StarQ.c2_2_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b1_0)) * (Mof OStar.c3_1_3 * Mof b3_1)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b1_1)) * (Mof OStar.c3_1_3 * Mof b3_1)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T2 ⊗ T1 → A2. -/
theorem fac_3_1_4 :
    (120 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_0)) * (Mof OStar.c3_1_4 * Mof b4_0)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_1)) * (Mof OStar.c3_1_4 * Mof b4_0)) = (1200 : ℤ) • (([(t 3 20, D4StarQ.c2_2_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b1_0)) * (Mof OStar.c3_1_4 * Mof b4_0)) = (1200 : ℤ) • (([(t 2 20, D4StarQ.c4_1_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b1_1)) * (Mof OStar.c3_1_4 * Mof b4_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T2 ⊗ E → T1. -/
theorem fac_3_2_1 :
    (120 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b2_0)) * (Mof OStar.c3_2_1 * Mof b1_0)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b2_1)) * (Mof OStar.c3_2_1 * Mof b1_0)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b2_0)) * (Mof OStar.c3_2_1 * Mof b1_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b2_1)) * (Mof OStar.c3_2_1 * Mof b1_0)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c4_3_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b2_0)) * (Mof OStar.c3_2_1 * Mof b1_1)) = (1200 : ℤ) • (([(t 2 (-30), D4StarQ.c2_0_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b2_1)) * (Mof OStar.c3_2_1 * Mof b1_1)) = (1200 : ℤ) • (([(t 0 (-30), D4StarQ.c2_3_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b2_0)) * (Mof OStar.c3_2_1 * Mof b1_1)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b2_1)) * (Mof OStar.c3_2_1 * Mof b1_1)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T2 ⊗ E → T2. -/
theorem fac_3_2_3 :
    (120 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b2_0)) * (Mof OStar.c3_2_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 0 30, D4StarQ.c2_0_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b2_1)) * (Mof OStar.c3_2_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 2 (-30), D4StarQ.c2_3_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b2_0)) * (Mof OStar.c3_2_3 * Mof b3_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b2_1)) * (Mof OStar.c3_2_3 * Mof b3_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b2_0)) * (Mof OStar.c3_2_3 * Mof b3_1)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b2_1)) * (Mof OStar.c3_2_3 * Mof b3_1)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b2_0)) * (Mof OStar.c3_2_3 * Mof b3_1)) = (1200 : ℤ) • (([(t 0 (-60), D4StarQ.c4_0_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b2_1)) * (Mof OStar.c3_2_3 * Mof b3_1)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T2 ⊗ T2 → A1. -/
theorem fac_3_3_0 :
    (120 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_0)) * (Mof OStar.c3_3_0 * Mof b0_0)) = (1200 : ℤ) • (([(t 3 20, D4StarQ.c2_2_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_1)) * (Mof OStar.c3_3_0 * Mof b0_0)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b3_0)) * (Mof OStar.c3_3_0 * Mof b0_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b3_1)) * (Mof OStar.c3_3_0 * Mof b0_0)) = (1200 : ℤ) • (([(t 2 20, D4StarQ.c4_4_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T2 ⊗ T2 → T1. -/
theorem fac_3_3_1 :
    (120 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_0)) * (Mof OStar.c3_3_1 * Mof b1_0)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c2_2_1)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_1)) * (Mof OStar.c3_3_1 * Mof b1_0)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b3_0)) * (Mof OStar.c3_3_1 * Mof b1_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b3_1)) * (Mof OStar.c3_3_1 * Mof b1_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_0)) * (Mof OStar.c3_3_1 * Mof b1_1)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_1)) * (Mof OStar.c3_3_1 * Mof b1_1)) = (1200 : ℤ) • (([(t 1 30, D4StarQ.c2_4_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b3_0)) * (Mof OStar.c3_3_1 * Mof b1_1)) = (1200 : ℤ) • (([(t 1 (-30), D4StarQ.c4_2_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b3_1)) * (Mof OStar.c3_3_1 * Mof b1_1)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T2 ⊗ T2 → E. -/
theorem fac_3_3_2 :
    (120 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_0)) * (Mof OStar.c3_3_2 * Mof b2_0)) = (1200 : ℤ) • (([(t 2 20, D4StarQ.c2_2_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_1)) * (Mof OStar.c3_3_2 * Mof b2_0)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b3_0)) * (Mof OStar.c3_3_2 * Mof b2_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b3_1)) * (Mof OStar.c3_3_2 * Mof b2_0)) = (1200 : ℤ) • (([(t 3 (-20), D4StarQ.c4_4_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_0)) * (Mof OStar.c3_3_2 * Mof b2_1)) = (1200 : ℤ) • (([(t 0 (-60), D4StarQ.c2_2_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_1)) * (Mof OStar.c3_3_2 * Mof b2_1)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b3_0)) * (Mof OStar.c3_3_2 * Mof b2_1)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b3_1)) * (Mof OStar.c3_3_2 * Mof b2_1)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T2 ⊗ T2 → T2. -/
theorem fac_3_3_3 :
    (120 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_0)) * (Mof OStar.c3_3_3 * Mof b3_0)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_1)) * (Mof OStar.c3_3_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 1 (-30), D4StarQ.c2_4_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b3_0)) * (Mof OStar.c3_3_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 1 (-30), D4StarQ.c4_2_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b3_1)) * (Mof OStar.c3_3_3 * Mof b3_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_0)) * (Mof OStar.c3_3_3 * Mof b3_1)) = (1200 : ℤ) • (([(t 0 (-60), D4StarQ.c2_2_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_1)) * (Mof OStar.c3_3_3 * Mof b3_1)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b3_0)) * (Mof OStar.c3_3_3 * Mof b3_1)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b3_1)) * (Mof OStar.c3_3_3 * Mof b3_1)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T2 ⊗ A2 → T1. -/
theorem fac_3_4_1 :
    (120 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b4_0)) * (Mof OStar.c3_4_1 * Mof b1_0)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b4_0)) * (Mof OStar.c3_4_1 * Mof b1_0)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c4_3_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b4_0)) * (Mof OStar.c3_4_1 * Mof b1_1)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c2_3_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b4_0)) * (Mof OStar.c3_4_1 * Mof b1_1)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T2 ⊗ E1/2 → G3/2. -/
theorem fac_3_5_6 :
    (120 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b5_0)) * (Mof OStar.c3_5_6 * Mof b6_0)) = (1200 : ℤ) • (([(t 0 (-60), D4StarQ.c2_5_5)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b5_0)) * (Mof OStar.c3_5_6 * Mof b6_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b5_0)) * (Mof OStar.c3_5_6 * Mof b6_1)) = (1200 : ℤ) • (([(t 2 20, D4StarQ.c2_5_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b5_0)) * (Mof OStar.c3_5_6 * Mof b6_1)) = (1200 : ℤ) • (([(t 3 20, D4StarQ.c4_5_6)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T2 ⊗ E1/2 → E5/2. -/
theorem fac_3_5_7 :
    (120 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b5_0)) * (Mof OStar.c3_5_7 * Mof b7_0)) = (1200 : ℤ) • (([(t 3 20, D4StarQ.c2_5_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b5_0)) * (Mof OStar.c3_5_7 * Mof b7_0)) = (1200 : ℤ) • (([(t 2 (-20), D4StarQ.c4_5_6)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T2 ⊗ G3/2 → E1/2. -/
theorem fac_3_6_5 :
    (120 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b6_0)) * (Mof OStar.c3_6_5 * Mof b5_0)) = (1200 : ℤ) • (([(t 1 30, D4StarQ.c2_5_5)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b6_1)) * (Mof OStar.c3_6_5 * Mof b5_0)) = (1200 : ℤ) • (([(t 3 (-10), D4StarQ.c2_6_5)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b6_0)) * (Mof OStar.c3_6_5 * Mof b5_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b6_1)) * (Mof OStar.c3_6_5 * Mof b5_0)) = (1200 : ℤ) • (([(t 2 (-20), D4StarQ.c4_6_5)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T2 ⊗ G3/2 → G3/2. -/
theorem fac_3_6_6 :
    (120 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b6_0)) * (Mof OStar.c3_6_6_0 * Mof b6_0)) = (1200 : ℤ) • (([(t 5 6, D4StarQ.c2_5_5)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b6_1)) * (Mof OStar.c3_6_6_0 * Mof b6_0)) = (1200 : ℤ) • (([(t 7 (-6), D4StarQ.c2_6_5)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b6_0)) * (Mof OStar.c3_6_6_0 * Mof b6_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b6_1)) * (Mof OStar.c3_6_6_0 * Mof b6_0)) = (1200 : ℤ) • (([(t 6 12, D4StarQ.c4_6_5)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b6_0)) * (Mof OStar.c3_6_6_0 * Mof b6_1)) = (1200 : ℤ) • (([(t 7 10, D4StarQ.c2_5_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b6_1)) * (Mof OStar.c3_6_6_0 * Mof b6_1)) = (1200 : ℤ) • (([(t 5 6, D4StarQ.c2_6_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b6_0)) * (Mof OStar.c3_6_6_0 * Mof b6_1)) = (1200 : ℤ) • (([(t 6 (-4), D4StarQ.c4_5_6)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b6_1)) * (Mof OStar.c3_6_6_0 * Mof b6_1)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b6_0)) * (Mof OStar.c3_6_6_1 * Mof b6_0)) = (1200 : ℤ) • (([(t 5 (-12), D4StarQ.c2_5_5)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b6_1)) * (Mof OStar.c3_6_6_1 * Mof b6_0)) = (1200 : ℤ) • (([(t 7 (-8), D4StarQ.c2_6_5)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b6_0)) * (Mof OStar.c3_6_6_1 * Mof b6_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b6_1)) * (Mof OStar.c3_6_6_1 * Mof b6_0)) = (1200 : ℤ) • (([(t 6 (-4), D4StarQ.c4_6_5)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b6_0)) * (Mof OStar.c3_6_6_1 * Mof b6_1)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b6_1)) * (Mof OStar.c3_6_6_1 * Mof b6_1)) = (1200 : ℤ) • (([(t 5 (-12), D4StarQ.c2_6_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b6_0)) * (Mof OStar.c3_6_6_1 * Mof b6_1)) = (1200 : ℤ) • (([(t 6 (-12), D4StarQ.c4_5_6)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b6_1)) * (Mof OStar.c3_6_6_1 * Mof b6_1)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T2 ⊗ G3/2 → E5/2. -/
theorem fac_3_6_7 :
    (120 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b6_0)) * (Mof OStar.c3_6_7 * Mof b7_0)) = (1200 : ℤ) • (([(t 3 (-10), D4StarQ.c2_5_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b6_1)) * (Mof OStar.c3_6_7 * Mof b7_0)) = (1200 : ℤ) • (([(t 1 30, D4StarQ.c2_6_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b6_0)) * (Mof OStar.c3_6_7 * Mof b7_0)) = (1200 : ℤ) • (([(t 2 (-20), D4StarQ.c4_5_6)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b6_1)) * (Mof OStar.c3_6_7 * Mof b7_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T2 ⊗ E5/2 → E1/2. -/
theorem fac_3_7_5 :
    (120 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b7_0)) * (Mof OStar.c3_7_5 * Mof b5_0)) = (1200 : ℤ) • (([(t 3 (-20), D4StarQ.c2_6_5)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b7_0)) * (Mof OStar.c3_7_5 * Mof b5_0)) = (1200 : ℤ) • (([(t 2 20, D4StarQ.c4_6_5)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T2 ⊗ E5/2 → G3/2. -/
theorem fac_3_7_6 :
    (120 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b7_0)) * (Mof OStar.c3_7_6 * Mof b6_0)) = (1200 : ℤ) • (([(t 2 20, D4StarQ.c2_6_5)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b7_0)) * (Mof OStar.c3_7_6 * Mof b6_0)) = (1200 : ℤ) • (([(t 3 20, D4StarQ.c4_6_5)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b7_0)) * (Mof OStar.c3_7_6 * Mof b6_1)) = (1200 : ℤ) • (([(t 0 (-60), D4StarQ.c2_6_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b3_1)) (adj (Mof b7_0)) * (Mof OStar.c3_7_6 * Mof b6_1)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- A2 ⊗ A1 → A2. -/
theorem fac_4_0_4 :
    (120 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b0_0)) * (Mof OStar.c4_0_4 * Mof b4_0)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c3_0_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2 ⊗ T1 → T2. -/
theorem fac_4_1_3 :
    (120 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b1_0)) * (Mof OStar.c4_1_3 * Mof b3_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b1_1)) * (Mof OStar.c4_1_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c3_2_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b1_0)) * (Mof OStar.c4_1_3 * Mof b3_1)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c3_1_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b1_1)) * (Mof OStar.c4_1_3 * Mof b3_1)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- A2 ⊗ E → E. -/
theorem fac_4_2_2 :
    (120 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b2_0)) * (Mof OStar.c4_2_2 * Mof b2_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b2_1)) * (Mof OStar.c4_2_2 * Mof b2_0)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c3_3_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b2_0)) * (Mof OStar.c4_2_2 * Mof b2_1)) = (1200 : ℤ) • (([(t 0 (-60), D4StarQ.c3_0_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b2_1)) * (Mof OStar.c4_2_2 * Mof b2_1)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- A2 ⊗ T2 → T1. -/
theorem fac_4_3_1 :
    (120 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b3_0)) * (Mof OStar.c4_3_1 * Mof b1_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b3_1)) * (Mof OStar.c4_3_1 * Mof b1_0)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c3_4_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b3_0)) * (Mof OStar.c4_3_1 * Mof b1_1)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c3_2_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b3_1)) * (Mof OStar.c4_3_1 * Mof b1_1)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- A2 ⊗ A2 → A1. -/
theorem fac_4_4_0 :
    (120 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b4_0)) * (Mof OStar.c4_4_0 * Mof b0_0)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c3_3_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2 ⊗ E1/2 → E5/2. -/
theorem fac_4_5_7 :
    (120 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b5_0)) * (Mof OStar.c4_5_7 * Mof b7_0)) = (1200 : ℤ) • (([(t 0 (-60), D4StarQ.c3_5_6)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2 ⊗ G3/2 → G3/2. -/
theorem fac_4_6_6 :
    (120 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b6_0)) * (Mof OStar.c4_6_6 * Mof b6_0)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b6_1)) * (Mof OStar.c4_6_6 * Mof b6_0)) = (1200 : ℤ) • (([(t 0 (-60), D4StarQ.c3_6_5)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b6_0)) * (Mof OStar.c4_6_6 * Mof b6_1)) = (1200 : ℤ) • (([(t 0 (-60), D4StarQ.c3_5_6)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b6_1)) * (Mof OStar.c4_6_6 * Mof b6_1)) = (1200 : ℤ) • (([] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- A2 ⊗ E5/2 → E1/2. -/
theorem fac_4_7_5 :
    (120 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b7_0)) * (Mof OStar.c4_7_5 * Mof b5_0)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c3_6_5)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2 ⊗ A1 → E1/2. -/
theorem fac_5_0_5 :
    (120 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b0_0)) * (Mof OStar.c5_0_5 * Mof b5_0)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c5_0_5)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2 ⊗ T1 → E1/2. -/
theorem fac_5_1_5 :
    (120 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b1_0)) * (Mof OStar.c5_1_5 * Mof b5_0)) = (1200 : ℤ) • (([(t 2 20, D4StarQ.c5_1_5)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b1_1)) * (Mof OStar.c5_1_5 * Mof b5_0)) = (1200 : ℤ) • (([(t 3 20, D4StarQ.c5_2_5)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1/2 ⊗ T1 → G3/2. -/
theorem fac_5_1_6 :
    (120 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b1_0)) * (Mof OStar.c5_1_6 * Mof b6_0)) = (1200 : ℤ) • (([(t 3 (-20), D4StarQ.c5_1_5)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b1_1)) * (Mof OStar.c5_1_6 * Mof b6_0)) = (1200 : ℤ) • (([(t 2 20, D4StarQ.c5_2_5)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b1_0)) * (Mof OStar.c5_1_6 * Mof b6_1)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b1_1)) * (Mof OStar.c5_1_6 * Mof b6_1)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c5_2_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1/2 ⊗ E → G3/2. -/
theorem fac_5_2_6 :
    (120 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b2_0)) * (Mof OStar.c5_2_6 * Mof b6_0)) = (1200 : ℤ) • (([(t 0 (-60), D4StarQ.c5_0_5)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b2_1)) * (Mof OStar.c5_2_6 * Mof b6_0)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b2_0)) * (Mof OStar.c5_2_6 * Mof b6_1)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b2_1)) * (Mof OStar.c5_2_6 * Mof b6_1)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c5_3_6)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1/2 ⊗ T2 → G3/2. -/
theorem fac_5_3_6 :
    (120 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b3_0)) * (Mof OStar.c5_3_6 * Mof b6_0)) = (1200 : ℤ) • (([(t 0 (-60), D4StarQ.c5_2_5)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b3_1)) * (Mof OStar.c5_3_6 * Mof b6_0)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b3_0)) * (Mof OStar.c5_3_6 * Mof b6_1)) = (1200 : ℤ) • (([(t 2 20, D4StarQ.c5_2_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b3_1)) * (Mof OStar.c5_3_6 * Mof b6_1)) = (1200 : ℤ) • (([(t 3 20, D4StarQ.c5_4_6)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1/2 ⊗ T2 → E5/2. -/
theorem fac_5_3_7 :
    (120 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b3_0)) * (Mof OStar.c5_3_7 * Mof b7_0)) = (1200 : ℤ) • (([(t 3 (-20), D4StarQ.c5_2_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b3_1)) * (Mof OStar.c5_3_7 * Mof b7_0)) = (1200 : ℤ) • (([(t 2 20, D4StarQ.c5_4_6)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1/2 ⊗ A2 → E5/2. -/
theorem fac_5_4_7 :
    (120 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b4_0)) * (Mof OStar.c5_4_7 * Mof b7_0)) = (1200 : ℤ) • (([(t 0 (-60), D4StarQ.c5_3_6)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2 ⊗ E1/2 → A1. -/
theorem fac_5_5_0 :
    (120 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b5_0)) * (Mof OStar.c5_5_0 * Mof b0_0)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c5_5_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2 ⊗ E1/2 → T1. -/
theorem fac_5_5_1 :
    (120 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b5_0)) * (Mof OStar.c5_5_1 * Mof b1_0)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c5_5_1)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b5_0)) * (Mof OStar.c5_5_1 * Mof b1_1)) = (1200 : ℤ) • (([(t 0 (-60), D4StarQ.c5_5_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1/2 ⊗ G3/2 → T1. -/
theorem fac_5_6_1 :
    (120 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b6_0)) * (Mof OStar.c5_6_1 * Mof b1_0)) = (1200 : ℤ) • (([(t 0 (-60), D4StarQ.c5_5_1)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b6_1)) * (Mof OStar.c5_6_1 * Mof b1_0)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b6_0)) * (Mof OStar.c5_6_1 * Mof b1_1)) = (1200 : ℤ) • (([(t 0 (-30), D4StarQ.c5_5_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b6_1)) * (Mof OStar.c5_6_1 * Mof b1_1)) = (1200 : ℤ) • (([(t 2 30, D4StarQ.c5_6_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1/2 ⊗ G3/2 → E. -/
theorem fac_5_6_2 :
    (120 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b6_0)) * (Mof OStar.c5_6_2 * Mof b2_0)) = (1200 : ℤ) • (([(t 0 (-60), D4StarQ.c5_5_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b6_1)) * (Mof OStar.c5_6_2 * Mof b2_0)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b6_0)) * (Mof OStar.c5_6_2 * Mof b2_1)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b6_1)) * (Mof OStar.c5_6_2 * Mof b2_1)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c5_6_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1/2 ⊗ G3/2 → T2. -/
theorem fac_5_6_3 :
    (120 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b6_0)) * (Mof OStar.c5_6_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 2 (-30), D4StarQ.c5_5_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b6_1)) * (Mof OStar.c5_6_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 0 (-30), D4StarQ.c5_6_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b6_0)) * (Mof OStar.c5_6_3 * Mof b3_1)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b6_1)) * (Mof OStar.c5_6_3 * Mof b3_1)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c5_6_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1/2 ⊗ E5/2 → T2. -/
theorem fac_5_7_3 :
    (120 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b7_0)) * (Mof OStar.c5_7_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c5_6_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b7_0)) * (Mof OStar.c5_7_3 * Mof b3_1)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c5_6_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E1/2 ⊗ E5/2 → A2. -/
theorem fac_5_7_4 :
    (120 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b7_0)) * (Mof OStar.c5_7_4 * Mof b4_0)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c5_6_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2 ⊗ A1 → G3/2. -/
theorem fac_6_0_6 :
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b0_0)) * (Mof OStar.c6_0_6 * Mof b6_0)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c5_0_5)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b0_0)) * (Mof OStar.c6_0_6 * Mof b6_0)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b0_0)) * (Mof OStar.c6_0_6 * Mof b6_1)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b0_0)) * (Mof OStar.c6_0_6 * Mof b6_1)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c6_0_6)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- G3/2 ⊗ T1 → E1/2. -/
theorem fac_6_1_5 :
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b1_0)) * (Mof OStar.c6_1_5 * Mof b5_0)) = (1200 : ℤ) • (([(t 2 (-20), D4StarQ.c5_1_5)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b1_1)) * (Mof OStar.c6_1_5 * Mof b5_0)) = (1200 : ℤ) • (([(t 3 10, D4StarQ.c5_2_5)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b1_0)) * (Mof OStar.c6_1_5 * Mof b5_0)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b1_1)) * (Mof OStar.c6_1_5 * Mof b5_0)) = (1200 : ℤ) • (([(t 1 30, D4StarQ.c6_2_5)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- G3/2 ⊗ T1 → G3/2. -/
theorem fac_6_1_6 :
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b1_0)) * (Mof OStar.c6_1_6_0 * Mof b6_0)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b1_1)) * (Mof OStar.c6_1_6_0 * Mof b6_0)) = (1200 : ℤ) • (([(t 2 (-30), D4StarQ.c5_2_5)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b1_0)) * (Mof OStar.c6_1_6_0 * Mof b6_0)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b1_1)) * (Mof OStar.c6_1_6_0 * Mof b6_0)) = (1200 : ℤ) • (([(t 0 30, D4StarQ.c6_2_5)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b1_0)) * (Mof OStar.c6_1_6_0 * Mof b6_1)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b1_1)) * (Mof OStar.c6_1_6_0 * Mof b6_1)) = (1200 : ℤ) • (([(t 0 30, D4StarQ.c5_2_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b1_0)) * (Mof OStar.c6_1_6_0 * Mof b6_1)) = (1200 : ℤ) • (([(t 3 20, D4StarQ.c6_1_6)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b1_1)) * (Mof OStar.c6_1_6_0 * Mof b6_1)) = (1200 : ℤ) • (([(t 2 10, D4StarQ.c6_2_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b1_0)) * (Mof OStar.c6_1_6_1 * Mof b6_0)) = (1200 : ℤ) • (([(t 3 20, D4StarQ.c5_1_5)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b1_1)) * (Mof OStar.c6_1_6_1 * Mof b6_0)) = (1200 : ℤ) • (([(t 2 10, D4StarQ.c5_2_5)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b1_0)) * (Mof OStar.c6_1_6_1 * Mof b6_0)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b1_1)) * (Mof OStar.c6_1_6_1 * Mof b6_0)) = (1200 : ℤ) • (([(t 0 30, D4StarQ.c6_2_5)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b1_0)) * (Mof OStar.c6_1_6_1 * Mof b6_1)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b1_1)) * (Mof OStar.c6_1_6_1 * Mof b6_1)) = (1200 : ℤ) • (([(t 0 30, D4StarQ.c5_2_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b1_0)) * (Mof OStar.c6_1_6_1 * Mof b6_1)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b1_1)) * (Mof OStar.c6_1_6_1 * Mof b6_1)) = (1200 : ℤ) • (([(t 2 (-30), D4StarQ.c6_2_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- G3/2 ⊗ T1 → E5/2. -/
theorem fac_6_1_7 :
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b1_0)) * (Mof OStar.c6_1_7 * Mof b7_0)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b1_1)) * (Mof OStar.c6_1_7 * Mof b7_0)) = (1200 : ℤ) • (([(t 1 30, D4StarQ.c5_2_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b1_0)) * (Mof OStar.c6_1_7 * Mof b7_0)) = (1200 : ℤ) • (([(t 2 (-20), D4StarQ.c6_1_6)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b1_1)) * (Mof OStar.c6_1_7 * Mof b7_0)) = (1200 : ℤ) • (([(t 3 10, D4StarQ.c6_2_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- G3/2 ⊗ E → E1/2. -/
theorem fac_6_2_5 :
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b2_0)) * (Mof OStar.c6_2_5 * Mof b5_0)) = (1200 : ℤ) • (([(t 1 30, D4StarQ.c5_0_5)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b2_1)) * (Mof OStar.c6_2_5 * Mof b5_0)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b2_0)) * (Mof OStar.c6_2_5 * Mof b5_0)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b2_1)) * (Mof OStar.c6_2_5 * Mof b5_0)) = (1200 : ℤ) • (([(t 1 30, D4StarQ.c6_3_5)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- G3/2 ⊗ E → G3/2. -/
theorem fac_6_2_6 :
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b2_0)) * (Mof OStar.c6_2_6 * Mof b6_0)) = (1200 : ℤ) • (([(t 1 (-30), D4StarQ.c5_0_5)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b2_1)) * (Mof OStar.c6_2_6 * Mof b6_0)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b2_0)) * (Mof OStar.c6_2_6 * Mof b6_0)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b2_1)) * (Mof OStar.c6_2_6 * Mof b6_0)) = (1200 : ℤ) • (([(t 1 30, D4StarQ.c6_3_5)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b2_0)) * (Mof OStar.c6_2_6 * Mof b6_1)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b2_1)) * (Mof OStar.c6_2_6 * Mof b6_1)) = (1200 : ℤ) • (([(t 1 (-30), D4StarQ.c5_3_6)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b2_0)) * (Mof OStar.c6_2_6 * Mof b6_1)) = (1200 : ℤ) • (([(t 1 30, D4StarQ.c6_0_6)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b2_1)) * (Mof OStar.c6_2_6 * Mof b6_1)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- G3/2 ⊗ E → E5/2. -/
theorem fac_6_2_7 :
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b2_0)) * (Mof OStar.c6_2_7 * Mof b7_0)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b2_1)) * (Mof OStar.c6_2_7 * Mof b7_0)) = (1200 : ℤ) • (([(t 1 (-30), D4StarQ.c5_3_6)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b2_0)) * (Mof OStar.c6_2_7 * Mof b7_0)) = (1200 : ℤ) • (([(t 1 (-30), D4StarQ.c6_0_6)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b2_1)) * (Mof OStar.c6_2_7 * Mof b7_0)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- G3/2 ⊗ T2 → E1/2. -/
theorem fac_6_3_5 :
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b3_0)) * (Mof OStar.c6_3_5 * Mof b5_0)) = (1200 : ℤ) • (([(t 1 30, D4StarQ.c5_2_5)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b3_1)) * (Mof OStar.c6_3_5 * Mof b5_0)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b3_0)) * (Mof OStar.c6_3_5 * Mof b5_0)) = (1200 : ℤ) • (([(t 3 (-10), D4StarQ.c6_2_5)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b3_1)) * (Mof OStar.c6_3_5 * Mof b5_0)) = (1200 : ℤ) • (([(t 2 (-20), D4StarQ.c6_4_5)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- G3/2 ⊗ T2 → G3/2. -/
theorem fac_6_3_6 :
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b3_0)) * (Mof OStar.c6_3_6_0 * Mof b6_0)) = (1200 : ℤ) • (([(t 5 6, D4StarQ.c5_2_5)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b3_1)) * (Mof OStar.c6_3_6_0 * Mof b6_0)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b3_0)) * (Mof OStar.c6_3_6_0 * Mof b6_0)) = (1200 : ℤ) • (([(t 7 (-6), D4StarQ.c6_2_5)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b3_1)) * (Mof OStar.c6_3_6_0 * Mof b6_0)) = (1200 : ℤ) • (([(t 6 12, D4StarQ.c6_4_5)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b3_0)) * (Mof OStar.c6_3_6_0 * Mof b6_1)) = (1200 : ℤ) • (([(t 7 10, D4StarQ.c5_2_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b3_1)) * (Mof OStar.c6_3_6_0 * Mof b6_1)) = (1200 : ℤ) • (([(t 6 (-4), D4StarQ.c5_4_6)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b3_0)) * (Mof OStar.c6_3_6_0 * Mof b6_1)) = (1200 : ℤ) • (([(t 5 6, D4StarQ.c6_2_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b3_1)) * (Mof OStar.c6_3_6_0 * Mof b6_1)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b3_0)) * (Mof OStar.c6_3_6_1 * Mof b6_0)) = (1200 : ℤ) • (([(t 5 (-12), D4StarQ.c5_2_5)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b3_1)) * (Mof OStar.c6_3_6_1 * Mof b6_0)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b3_0)) * (Mof OStar.c6_3_6_1 * Mof b6_0)) = (1200 : ℤ) • (([(t 7 (-8), D4StarQ.c6_2_5)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b3_1)) * (Mof OStar.c6_3_6_1 * Mof b6_0)) = (1200 : ℤ) • (([(t 6 (-4), D4StarQ.c6_4_5)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b3_0)) * (Mof OStar.c6_3_6_1 * Mof b6_1)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b3_1)) * (Mof OStar.c6_3_6_1 * Mof b6_1)) = (1200 : ℤ) • (([(t 6 (-12), D4StarQ.c5_4_6)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b3_0)) * (Mof OStar.c6_3_6_1 * Mof b6_1)) = (1200 : ℤ) • (([(t 5 (-12), D4StarQ.c6_2_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b3_1)) * (Mof OStar.c6_3_6_1 * Mof b6_1)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- G3/2 ⊗ T2 → E5/2. -/
theorem fac_6_3_7 :
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b3_0)) * (Mof OStar.c6_3_7 * Mof b7_0)) = (1200 : ℤ) • (([(t 3 (-10), D4StarQ.c5_2_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b3_1)) * (Mof OStar.c6_3_7 * Mof b7_0)) = (1200 : ℤ) • (([(t 2 (-20), D4StarQ.c5_4_6)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b3_0)) * (Mof OStar.c6_3_7 * Mof b7_0)) = (1200 : ℤ) • (([(t 1 30, D4StarQ.c6_2_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b3_1)) * (Mof OStar.c6_3_7 * Mof b7_0)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- G3/2 ⊗ A2 → G3/2. -/
theorem fac_6_4_6 :
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b4_0)) * (Mof OStar.c6_4_6 * Mof b6_0)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b4_0)) * (Mof OStar.c6_4_6 * Mof b6_0)) = (1200 : ℤ) • (([(t 0 (-60), D4StarQ.c6_3_5)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b4_0)) * (Mof OStar.c6_4_6 * Mof b6_1)) = (1200 : ℤ) • (([(t 0 (-60), D4StarQ.c5_3_6)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b4_0)) * (Mof OStar.c6_4_6 * Mof b6_1)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- G3/2 ⊗ E1/2 → T1. -/
theorem fac_6_5_1 :
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b5_0)) * (Mof OStar.c6_5_1 * Mof b1_0)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c5_5_1)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b5_0)) * (Mof OStar.c6_5_1 * Mof b1_0)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b5_0)) * (Mof OStar.c6_5_1 * Mof b1_1)) = (1200 : ℤ) • (([(t 0 30, D4StarQ.c5_5_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b5_0)) * (Mof OStar.c6_5_1 * Mof b1_1)) = (1200 : ℤ) • (([(t 2 (-30), D4StarQ.c6_5_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- G3/2 ⊗ E1/2 → E. -/
theorem fac_6_5_2 :
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b5_0)) * (Mof OStar.c6_5_2 * Mof b2_0)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c5_5_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b5_0)) * (Mof OStar.c6_5_2 * Mof b2_0)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b5_0)) * (Mof OStar.c6_5_2 * Mof b2_1)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b5_0)) * (Mof OStar.c6_5_2 * Mof b2_1)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c6_5_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- G3/2 ⊗ E1/2 → T2. -/
theorem fac_6_5_3 :
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b5_0)) * (Mof OStar.c6_5_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 2 (-30), D4StarQ.c5_5_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b5_0)) * (Mof OStar.c6_5_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 0 (-30), D4StarQ.c6_5_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b5_0)) * (Mof OStar.c6_5_3 * Mof b3_1)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b5_0)) * (Mof OStar.c6_5_3 * Mof b3_1)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c6_5_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- G3/2 ⊗ G3/2 → A1. -/
theorem fac_6_6_0 :
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b6_0)) * (Mof OStar.c6_6_0 * Mof b0_0)) = (1200 : ℤ) • (([(t 1 30, D4StarQ.c5_5_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b6_1)) * (Mof OStar.c6_6_0 * Mof b0_0)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b6_0)) * (Mof OStar.c6_6_0 * Mof b0_0)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b6_1)) * (Mof OStar.c6_6_0 * Mof b0_0)) = (1200 : ℤ) • (([(t 1 30, D4StarQ.c6_6_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- G3/2 ⊗ G3/2 → T1. -/
theorem fac_6_6_1 :
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b6_0)) * (Mof OStar.c6_6_1_0 * Mof b1_0)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b6_1)) * (Mof OStar.c6_6_1_0 * Mof b1_0)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b6_0)) * (Mof OStar.c6_6_1_0 * Mof b1_0)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b6_1)) * (Mof OStar.c6_6_1_0 * Mof b1_0)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c6_6_1)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b6_0)) * (Mof OStar.c6_6_1_0 * Mof b1_1)) = (1200 : ℤ) • (([(t 0 45, D4StarQ.c5_5_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b6_1)) * (Mof OStar.c6_6_1_0 * Mof b1_1)) = (1200 : ℤ) • (([(t 2 15, D4StarQ.c5_6_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b6_0)) * (Mof OStar.c6_6_1_0 * Mof b1_1)) = (1200 : ℤ) • (([(t 2 15, D4StarQ.c6_5_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b6_1)) * (Mof OStar.c6_6_1_0 * Mof b1_1)) = (1200 : ℤ) • (([(t 0 (-15), D4StarQ.c6_6_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b6_0)) * (Mof OStar.c6_6_1_1 * Mof b1_0)) = (1200 : ℤ) • (([(t 0 (-60), D4StarQ.c5_5_1)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b6_1)) * (Mof OStar.c6_6_1_1 * Mof b1_0)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b6_0)) * (Mof OStar.c6_6_1_1 * Mof b1_0)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b6_1)) * (Mof OStar.c6_6_1_1 * Mof b1_0)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b6_0)) * (Mof OStar.c6_6_1_1 * Mof b1_1)) = (1200 : ℤ) • (([(t 0 15, D4StarQ.c5_5_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b6_1)) * (Mof OStar.c6_6_1_1 * Mof b1_1)) = (1200 : ℤ) • (([(t 2 (-15), D4StarQ.c5_6_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b6_0)) * (Mof OStar.c6_6_1_1 * Mof b1_1)) = (1200 : ℤ) • (([(t 2 (-15), D4StarQ.c6_5_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b6_1)) * (Mof OStar.c6_6_1_1 * Mof b1_1)) = (1200 : ℤ) • (([(t 0 (-45), D4StarQ.c6_6_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- G3/2 ⊗ G3/2 → E. -/
theorem fac_6_6_2 :
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b6_0)) * (Mof OStar.c6_6_2 * Mof b2_0)) = (1200 : ℤ) • (([(t 1 (-30), D4StarQ.c5_5_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b6_1)) * (Mof OStar.c6_6_2 * Mof b2_0)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b6_0)) * (Mof OStar.c6_6_2 * Mof b2_0)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b6_1)) * (Mof OStar.c6_6_2 * Mof b2_0)) = (1200 : ℤ) • (([(t 1 30, D4StarQ.c6_6_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b6_0)) * (Mof OStar.c6_6_2 * Mof b2_1)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b6_1)) * (Mof OStar.c6_6_2 * Mof b2_1)) = (1200 : ℤ) • (([(t 1 (-30), D4StarQ.c5_6_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b6_0)) * (Mof OStar.c6_6_2 * Mof b2_1)) = (1200 : ℤ) • (([(t 1 30, D4StarQ.c6_5_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b6_1)) * (Mof OStar.c6_6_2 * Mof b2_1)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- G3/2 ⊗ G3/2 → T2. -/
theorem fac_6_6_3 :
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b6_0)) * (Mof OStar.c6_6_3_0 * Mof b3_0)) = (1200 : ℤ) • (([(t 3 15, D4StarQ.c5_5_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b6_1)) * (Mof OStar.c6_6_3_0 * Mof b3_0)) = (1200 : ℤ) • (([(t 1 (-15), D4StarQ.c5_6_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b6_0)) * (Mof OStar.c6_6_3_0 * Mof b3_0)) = (1200 : ℤ) • (([(t 1 (-15), D4StarQ.c6_5_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b6_1)) * (Mof OStar.c6_6_3_0 * Mof b3_0)) = (1200 : ℤ) • (([(t 3 15, D4StarQ.c6_6_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b6_0)) * (Mof OStar.c6_6_3_0 * Mof b3_1)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b6_1)) * (Mof OStar.c6_6_3_0 * Mof b3_1)) = (1200 : ℤ) • (([(t 1 30, D4StarQ.c5_6_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b6_0)) * (Mof OStar.c6_6_3_0 * Mof b3_1)) = (1200 : ℤ) • (([(t 1 30, D4StarQ.c6_5_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b6_1)) * (Mof OStar.c6_6_3_0 * Mof b3_1)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b6_0)) * (Mof OStar.c6_6_3_1 * Mof b3_0)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b6_1)) * (Mof OStar.c6_6_3_1 * Mof b3_0)) = (1200 : ℤ) • (([(t 1 (-30), D4StarQ.c5_6_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b6_0)) * (Mof OStar.c6_6_3_1 * Mof b3_0)) = (1200 : ℤ) • (([(t 1 30, D4StarQ.c6_5_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b6_1)) * (Mof OStar.c6_6_3_1 * Mof b3_0)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b6_0)) * (Mof OStar.c6_6_3_1 * Mof b3_1)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b6_1)) * (Mof OStar.c6_6_3_1 * Mof b3_1)) = (1200 : ℤ) • (([(t 1 (-30), D4StarQ.c5_6_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b6_0)) * (Mof OStar.c6_6_3_1 * Mof b3_1)) = (1200 : ℤ) • (([(t 1 30, D4StarQ.c6_5_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b6_1)) * (Mof OStar.c6_6_3_1 * Mof b3_1)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- G3/2 ⊗ G3/2 → A2. -/
theorem fac_6_6_4 :
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b6_0)) * (Mof OStar.c6_6_4 * Mof b4_0)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b6_1)) * (Mof OStar.c6_6_4 * Mof b4_0)) = (1200 : ℤ) • (([(t 1 30, D4StarQ.c5_6_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b6_0)) * (Mof OStar.c6_6_4 * Mof b4_0)) = (1200 : ℤ) • (([(t 1 30, D4StarQ.c6_5_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b6_1)) * (Mof OStar.c6_6_4 * Mof b4_0)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- G3/2 ⊗ E5/2 → T1. -/
theorem fac_6_7_1 :
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b7_0)) * (Mof OStar.c6_7_1 * Mof b1_0)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b7_0)) * (Mof OStar.c6_7_1 * Mof b1_0)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c6_6_1)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b7_0)) * (Mof OStar.c6_7_1 * Mof b1_1)) = (1200 : ℤ) • (([(t 2 (-30), D4StarQ.c5_6_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b7_0)) * (Mof OStar.c6_7_1 * Mof b1_1)) = (1200 : ℤ) • (([(t 0 30, D4StarQ.c6_6_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- G3/2 ⊗ E5/2 → E. -/
theorem fac_6_7_2 :
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b7_0)) * (Mof OStar.c6_7_2 * Mof b2_0)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b7_0)) * (Mof OStar.c6_7_2 * Mof b2_0)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c6_6_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b7_0)) * (Mof OStar.c6_7_2 * Mof b2_1)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c5_6_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b7_0)) * (Mof OStar.c6_7_2 * Mof b2_1)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- G3/2 ⊗ E5/2 → T2. -/
theorem fac_6_7_3 :
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b7_0)) * (Mof OStar.c6_7_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 0 30, D4StarQ.c5_6_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b7_0)) * (Mof OStar.c6_7_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 2 30, D4StarQ.c6_6_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b7_0)) * (Mof OStar.c6_7_3 * Mof b3_1)) = (1200 : ℤ) • (([(t 0 (-60), D4StarQ.c5_6_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b6_1)) (adj (Mof b7_0)) * (Mof OStar.c6_7_3 * Mof b3_1)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E5/2 ⊗ A1 → E5/2. -/
theorem fac_7_0_7 :
    (120 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b0_0)) * (Mof OStar.c7_0_7 * Mof b7_0)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c6_0_6)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2 ⊗ T1 → G3/2. -/
theorem fac_7_1_6 :
    (120 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b1_0)) * (Mof OStar.c7_1_6 * Mof b6_0)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b1_1)) * (Mof OStar.c7_1_6 * Mof b6_0)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c6_2_5)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b1_0)) * (Mof OStar.c7_1_6 * Mof b6_1)) = (1200 : ℤ) • (([(t 3 (-20), D4StarQ.c6_1_6)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b1_1)) * (Mof OStar.c7_1_6 * Mof b6_1)) = (1200 : ℤ) • (([(t 2 20, D4StarQ.c6_2_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E5/2 ⊗ T1 → E5/2. -/
theorem fac_7_1_7 :
    (120 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b1_0)) * (Mof OStar.c7_1_7 * Mof b7_0)) = (1200 : ℤ) • (([(t 2 (-20), D4StarQ.c6_1_6)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b1_1)) * (Mof OStar.c7_1_7 * Mof b7_0)) = (1200 : ℤ) • (([(t 3 (-20), D4StarQ.c6_2_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E5/2 ⊗ E → G3/2. -/
theorem fac_7_2_6 :
    (120 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b2_0)) * (Mof OStar.c7_2_6 * Mof b6_0)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b2_1)) * (Mof OStar.c7_2_6 * Mof b6_0)) = (1200 : ℤ) • (([(t 0 (-60), D4StarQ.c6_3_5)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b2_0)) * (Mof OStar.c7_2_6 * Mof b6_1)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c6_0_6)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b2_1)) * (Mof OStar.c7_2_6 * Mof b6_1)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E5/2 ⊗ T2 → E1/2. -/
theorem fac_7_3_5 :
    (120 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b3_0)) * (Mof OStar.c7_3_5 * Mof b5_0)) = (1200 : ℤ) • (([(t 3 (-20), D4StarQ.c6_2_5)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b3_1)) * (Mof OStar.c7_3_5 * Mof b5_0)) = (1200 : ℤ) • (([(t 2 20, D4StarQ.c6_4_5)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E5/2 ⊗ T2 → G3/2. -/
theorem fac_7_3_6 :
    (120 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b3_0)) * (Mof OStar.c7_3_6 * Mof b6_0)) = (1200 : ℤ) • (([(t 2 20, D4StarQ.c6_2_5)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b3_1)) * (Mof OStar.c7_3_6 * Mof b6_0)) = (1200 : ℤ) • (([(t 3 20, D4StarQ.c6_4_5)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b3_0)) * (Mof OStar.c7_3_6 * Mof b6_1)) = (1200 : ℤ) • (([(t 0 (-60), D4StarQ.c6_2_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b3_1)) * (Mof OStar.c7_3_6 * Mof b6_1)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E5/2 ⊗ A2 → E1/2. -/
theorem fac_7_4_5 :
    (120 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b4_0)) * (Mof OStar.c7_4_5 * Mof b5_0)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c6_3_5)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2 ⊗ E1/2 → T2. -/
theorem fac_7_5_3 :
    (120 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b5_0)) * (Mof OStar.c7_5_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c6_5_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b5_0)) * (Mof OStar.c7_5_3 * Mof b3_1)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c6_5_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E5/2 ⊗ E1/2 → A2. -/
theorem fac_7_5_4 :
    (120 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b5_0)) * (Mof OStar.c7_5_4 * Mof b4_0)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c6_5_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2 ⊗ G3/2 → T1. -/
theorem fac_7_6_1 :
    (120 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b6_0)) * (Mof OStar.c7_6_1 * Mof b1_0)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b6_1)) * (Mof OStar.c7_6_1 * Mof b1_0)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c6_6_1)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b6_0)) * (Mof OStar.c7_6_1 * Mof b1_1)) = (1200 : ℤ) • (([(t 2 (-30), D4StarQ.c6_5_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b6_1)) * (Mof OStar.c7_6_1 * Mof b1_1)) = (1200 : ℤ) • (([(t 0 30, D4StarQ.c6_6_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E5/2 ⊗ G3/2 → E. -/
theorem fac_7_6_2 :
    (120 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b6_0)) * (Mof OStar.c7_6_2 * Mof b2_0)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b6_1)) * (Mof OStar.c7_6_2 * Mof b2_0)) = (1200 : ℤ) • (([(t 0 (-60), D4StarQ.c6_6_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b6_0)) * (Mof OStar.c7_6_2 * Mof b2_1)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c6_5_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b6_1)) * (Mof OStar.c7_6_2 * Mof b2_1)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E5/2 ⊗ G3/2 → T2. -/
theorem fac_7_6_3 :
    (120 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b6_0)) * (Mof OStar.c7_6_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 0 30, D4StarQ.c6_5_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b6_1)) * (Mof OStar.c7_6_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 2 30, D4StarQ.c6_6_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b6_0)) * (Mof OStar.c7_6_3 * Mof b3_1)) = (1200 : ℤ) • (([(t 0 (-60), D4StarQ.c6_5_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b6_1)) * (Mof OStar.c7_6_3 * Mof b3_1)) = (1200 : ℤ) • (([] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- E5/2 ⊗ E5/2 → A1. -/
theorem fac_7_7_0 :
    (120 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b7_0)) * (Mof OStar.c7_7_0 * Mof b0_0)) = (1200 : ℤ) • (([(t 0 (-60), D4StarQ.c6_6_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2 ⊗ E5/2 → T1. -/
theorem fac_7_7_1 :
    (120 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b7_0)) * (Mof OStar.c7_7_1 * Mof b1_0)) = (1200 : ℤ) • (([(t 0 60, D4StarQ.c6_6_1)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum ∧
    (120 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b7_0)) * (Mof OStar.c7_7_1 * Mof b1_1)) = (1200 : ℤ) • (([(t 0 (-60), D4StarQ.c6_6_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩

end TabCertQ.BrO_D4Star
