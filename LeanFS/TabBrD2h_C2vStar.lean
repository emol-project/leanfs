import LeanFS.TabBranch
import LeanFS.TabD2hStarData
import LeanFS.TabC2vStarData
import LeanFS.TabBrD4h_D2dStar

/-!
# The branching `D2h* ⊃ C2v*` (table `branch_D2h_C2v_double.json`, generated)

Written by `tools/gen_lean_branch.py`; do not edit. The numbers are those of the table: `emb h` the element of
`D2h*` that is the element `h` of `C2v*`, `b<x>_<a>` the matrix of the branch `a` of irrep `x` times the
scale `1`. Irreps of `D2h*`: `0` = Ag, `1` = B1g, `2` = B3g, `3` = B2g, `4` = E1/2g, `5` = Au, `6` = B1u, `7` = B3u, `8` = B2u, `9` = E1/2u; of `C2v*`: `0` = A1, `1` = B1, `2` = B2, `3` = A2, `4` = E1/2.
* `emb_mul`, `emb_inj` : `emb` is an injective homomorphism;
* `br_<x>` : the branches of irrep `x` intertwine, are isometries, orthogonal to each other, and complete;
* `fac_<x>_<y>_<z>` : each coupling of the group, between the adapted bases, as a combination of the couplings of
  the subgroup; the numbers are the factors of the table times `1`.
(It imports `TabBrD4h_D2dStar` only so that the tables are built one after another.)
-/

namespace TabCertQ.BrD2h_C2vStar

open TabCertQ

set_option maxRecDepth 100000

def embT : BT ℕ := BT.nd (BT.nd (BT.nd (BT.lf (0)) (BT.lf (15))) (BT.nd (BT.lf (12)) (BT.lf (6)))) (BT.nd (BT.nd (BT.lf (1)) (BT.lf (10))) (BT.nd (BT.lf (3)) (BT.lf (13))))

def emb (h : Fin 8) : Fin 16 := ⟨embT.get h % 16, Nat.mod_lt _ (by decide)⟩

theorem emb_ok : embCheck D2hStar.mul C2vStar.mul emb = true := by decide +kernel
theorem emb_mul : ∀ g h, emb (C2vStar.mul g h) = D2hStar.mul (emb g) (emb h) := emb_mul_of_check emb_ok
theorem emb_inj : Function.Injective emb := emb_inj_of_check emb_ok

/-- Ag ⊃ A1. -/
def b0_0 : MV 1 1 := ![![t 0 1]]
/-- B1g ⊃ A2. -/
def b1_0 : MV 1 1 := ![![t 0 1]]
/-- B3g ⊃ B2. -/
def b2_0 : MV 1 1 := ![![t 0 1]]
/-- B2g ⊃ B1. -/
def b3_0 : MV 1 1 := ![![t 0 1]]
/-- E1/2g ⊃ E1/2. -/
def b4_0 : MV 2 2 := ![![t 0 1, V.z], ![V.z, t 0 1]]
/-- Au ⊃ A2. -/
def b5_0 : MV 1 1 := ![![t 0 1]]
/-- B1u ⊃ A1. -/
def b6_0 : MV 1 1 := ![![t 0 1]]
/-- B3u ⊃ B1. -/
def b7_0 : MV 1 1 := ![![t 0 1]]
/-- B2u ⊃ B2. -/
def b8_0 : MV 1 1 := ![![t 0 1]]
/-- E1/2u ⊃ E1/2. -/
def b9_0 : MV 2 2 := ![![t 8 1, V.z], ![V.z, t 8 (-1)]]

theorem br_0 :
    (∀ h, (2 : ℤ) • (Mof (D2hStar.r0 (emb h)) * Mof b0_0) = (2 : ℤ) • (Mof b0_0 * Mof (C2vStar.r0 h))) ∧
    adj (Mof b0_0) * Mof b0_0 = (1 : ℤ) • 1 ∧
    Mof b0_0 * adj (Mof b0_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b0_0 (adjW b0_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_1 :
    (∀ h, (2 : ℤ) • (Mof (D2hStar.r1 (emb h)) * Mof b1_0) = (2 : ℤ) • (Mof b1_0 * Mof (C2vStar.r3 h))) ∧
    adj (Mof b1_0) * Mof b1_0 = (1 : ℤ) • 1 ∧
    Mof b1_0 * adj (Mof b1_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b1_0 (adjW b1_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_2 :
    (∀ h, (2 : ℤ) • (Mof (D2hStar.r2 (emb h)) * Mof b2_0) = (2 : ℤ) • (Mof b2_0 * Mof (C2vStar.r2 h))) ∧
    adj (Mof b2_0) * Mof b2_0 = (1 : ℤ) • 1 ∧
    Mof b2_0 * adj (Mof b2_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b2_0 (adjW b2_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_3 :
    (∀ h, (2 : ℤ) • (Mof (D2hStar.r3 (emb h)) * Mof b3_0) = (2 : ℤ) • (Mof b3_0 * Mof (C2vStar.r1 h))) ∧
    adj (Mof b3_0) * Mof b3_0 = (1 : ℤ) • 1 ∧
    Mof b3_0 * adj (Mof b3_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b3_0 (adjW b3_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_4 :
    (∀ h, (2 : ℤ) • (Mof (D2hStar.r4 (emb h)) * Mof b4_0) = (2 : ℤ) • (Mof b4_0 * Mof (C2vStar.r4 h))) ∧
    adj (Mof b4_0) * Mof b4_0 = (1 : ℤ) • 1 ∧
    Mof b4_0 * adj (Mof b4_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b4_0 (adjW b4_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_5 :
    (∀ h, (2 : ℤ) • (Mof (D2hStar.r5 (emb h)) * Mof b5_0) = (2 : ℤ) • (Mof b5_0 * Mof (C2vStar.r3 h))) ∧
    adj (Mof b5_0) * Mof b5_0 = (1 : ℤ) • 1 ∧
    Mof b5_0 * adj (Mof b5_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b5_0 (adjW b5_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_6 :
    (∀ h, (2 : ℤ) • (Mof (D2hStar.r6 (emb h)) * Mof b6_0) = (2 : ℤ) • (Mof b6_0 * Mof (C2vStar.r0 h))) ∧
    adj (Mof b6_0) * Mof b6_0 = (1 : ℤ) • 1 ∧
    Mof b6_0 * adj (Mof b6_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b6_0 (adjW b6_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_7 :
    (∀ h, (2 : ℤ) • (Mof (D2hStar.r7 (emb h)) * Mof b7_0) = (2 : ℤ) • (Mof b7_0 * Mof (C2vStar.r1 h))) ∧
    adj (Mof b7_0) * Mof b7_0 = (1 : ℤ) • 1 ∧
    Mof b7_0 * adj (Mof b7_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b7_0 (adjW b7_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_8 :
    (∀ h, (2 : ℤ) • (Mof (D2hStar.r8 (emb h)) * Mof b8_0) = (2 : ℤ) • (Mof b8_0 * Mof (C2vStar.r2 h))) ∧
    adj (Mof b8_0) * Mof b8_0 = (1 : ℤ) • 1 ∧
    Mof b8_0 * adj (Mof b8_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b8_0 (adjW b8_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_9 :
    (∀ h, (2 : ℤ) • (Mof (D2hStar.r9 (emb h)) * Mof b9_0) = (2 : ℤ) • (Mof b9_0 * Mof (C2vStar.r4 h))) ∧
    adj (Mof b9_0) * Mof b9_0 = (1 : ℤ) • 1 ∧
    Mof b9_0 * adj (Mof b9_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b9_0 (adjW b9_0)) (B := scW 1 oneW) (by decide +kernel)⟩

/-- Ag ⊗ Ag → Ag. -/
theorem fac_0_0_0 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b0_0)) * (Mof D2hStar.c0_0_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Ag ⊗ B1g → B1g. -/
theorem fac_0_1_1 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b1_0)) * (Mof D2hStar.c0_1_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c0_3_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Ag ⊗ B3g → B3g. -/
theorem fac_0_2_2 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b2_0)) * (Mof D2hStar.c0_2_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c0_2_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Ag ⊗ B2g → B2g. -/
theorem fac_0_3_3 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b3_0)) * (Mof D2hStar.c0_3_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c0_1_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Ag ⊗ E1/2g → E1/2g. -/
theorem fac_0_4_4 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b4_0)) * (Mof D2hStar.c0_4_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c0_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Ag ⊗ Au → Au. -/
theorem fac_0_5_5 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b5_0)) * (Mof D2hStar.c0_5_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c0_3_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Ag ⊗ B1u → B1u. -/
theorem fac_0_6_6 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b6_0)) * (Mof D2hStar.c0_6_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Ag ⊗ B3u → B3u. -/
theorem fac_0_7_7 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b7_0)) * (Mof D2hStar.c0_7_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c0_1_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Ag ⊗ B2u → B2u. -/
theorem fac_0_8_8 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b8_0)) * (Mof D2hStar.c0_8_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c0_2_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Ag ⊗ E1/2u → E1/2u. -/
theorem fac_0_9_9 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b9_0)) * (Mof D2hStar.c0_9_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c0_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1g ⊗ Ag → B1g. -/
theorem fac_1_0_1 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b0_0)) * (Mof D2hStar.c1_0_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c3_0_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1g ⊗ B1g → Ag. -/
theorem fac_1_1_0 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof D2hStar.c1_1_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c3_3_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1g ⊗ B3g → B2g. -/
theorem fac_1_2_3 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b2_0)) * (Mof D2hStar.c1_2_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c3_2_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1g ⊗ B2g → B3g. -/
theorem fac_1_3_2 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b3_0)) * (Mof D2hStar.c1_3_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c3_1_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1g ⊗ E1/2g → E1/2g. -/
theorem fac_1_4_4 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b4_0)) * (Mof D2hStar.c1_4_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c3_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1g ⊗ Au → B1u. -/
theorem fac_1_5_6 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b5_0)) * (Mof D2hStar.c1_5_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c3_3_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1g ⊗ B1u → Au. -/
theorem fac_1_6_5 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b6_0)) * (Mof D2hStar.c1_6_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c3_0_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1g ⊗ B3u → B2u. -/
theorem fac_1_7_8 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b7_0)) * (Mof D2hStar.c1_7_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c3_1_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1g ⊗ B2u → B3u. -/
theorem fac_1_8_7 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b8_0)) * (Mof D2hStar.c1_8_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c3_2_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1g ⊗ E1/2u → E1/2u. -/
theorem fac_1_9_9 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b9_0)) * (Mof D2hStar.c1_9_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c3_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B3g ⊗ Ag → B3g. -/
theorem fac_2_0_2 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b0_0)) * (Mof D2hStar.c2_0_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c2_0_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B3g ⊗ B1g → B2g. -/
theorem fac_2_1_3 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_0)) * (Mof D2hStar.c2_1_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c2_3_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B3g ⊗ B3g → Ag. -/
theorem fac_2_2_0 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_0)) * (Mof D2hStar.c2_2_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c2_2_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B3g ⊗ B2g → B1g. -/
theorem fac_2_3_1 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b3_0)) * (Mof D2hStar.c2_3_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c2_1_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B3g ⊗ E1/2g → E1/2g. -/
theorem fac_2_4_4 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b4_0)) * (Mof D2hStar.c2_4_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c2_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B3g ⊗ Au → B3u. -/
theorem fac_2_5_7 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b5_0)) * (Mof D2hStar.c2_5_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c2_3_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B3g ⊗ B1u → B2u. -/
theorem fac_2_6_8 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b6_0)) * (Mof D2hStar.c2_6_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c2_0_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B3g ⊗ B3u → Au. -/
theorem fac_2_7_5 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b7_0)) * (Mof D2hStar.c2_7_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c2_1_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B3g ⊗ B2u → B1u. -/
theorem fac_2_8_6 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b8_0)) * (Mof D2hStar.c2_8_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c2_2_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B3g ⊗ E1/2u → E1/2u. -/
theorem fac_2_9_9 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b9_0)) * (Mof D2hStar.c2_9_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 (-1), C2vStar.c2_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2g ⊗ Ag → B2g. -/
theorem fac_3_0_3 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b0_0)) * (Mof D2hStar.c3_0_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c1_0_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2g ⊗ B1g → B3g. -/
theorem fac_3_1_2 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_0)) * (Mof D2hStar.c3_1_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c1_3_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2g ⊗ B3g → B1g. -/
theorem fac_3_2_1 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b2_0)) * (Mof D2hStar.c3_2_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c1_2_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2g ⊗ B2g → Ag. -/
theorem fac_3_3_0 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_0)) * (Mof D2hStar.c3_3_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c1_1_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2g ⊗ E1/2g → E1/2g. -/
theorem fac_3_4_4 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b4_0)) * (Mof D2hStar.c3_4_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c1_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2g ⊗ Au → B2u. -/
theorem fac_3_5_8 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b5_0)) * (Mof D2hStar.c3_5_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c1_3_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2g ⊗ B1u → B3u. -/
theorem fac_3_6_7 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b6_0)) * (Mof D2hStar.c3_6_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c1_0_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2g ⊗ B3u → B1u. -/
theorem fac_3_7_6 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b7_0)) * (Mof D2hStar.c3_7_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c1_1_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2g ⊗ B2u → Au. -/
theorem fac_3_8_5 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b8_0)) * (Mof D2hStar.c3_8_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c1_2_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2g ⊗ E1/2u → E1/2u. -/
theorem fac_3_9_9 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b9_0)) * (Mof D2hStar.c3_9_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 (-1), C2vStar.c1_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ Ag → E1/2g. -/
theorem fac_4_0_4 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b0_0)) * (Mof D2hStar.c4_0_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c4_0_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ B1g → E1/2g. -/
theorem fac_4_1_4 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b1_0)) * (Mof D2hStar.c4_1_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c4_3_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ B3g → E1/2g. -/
theorem fac_4_2_4 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b2_0)) * (Mof D2hStar.c4_2_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c4_2_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ B2g → E1/2g. -/
theorem fac_4_3_4 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b3_0)) * (Mof D2hStar.c4_3_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c4_1_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ E1/2g → Ag. -/
theorem fac_4_4_0 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b4_0)) * (Mof D2hStar.c4_4_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c4_4_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ E1/2g → B1g. -/
theorem fac_4_4_1 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b4_0)) * (Mof D2hStar.c4_4_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c4_4_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ E1/2g → B3g. -/
theorem fac_4_4_2 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b4_0)) * (Mof D2hStar.c4_4_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c4_4_2)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ E1/2g → B2g. -/
theorem fac_4_4_3 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b4_0)) * (Mof D2hStar.c4_4_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c4_4_1)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ Au → E1/2u. -/
theorem fac_4_5_9 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b5_0)) * (Mof D2hStar.c4_5_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c4_3_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ B1u → E1/2u. -/
theorem fac_4_6_9 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b6_0)) * (Mof D2hStar.c4_6_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 (-1), C2vStar.c4_0_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ B3u → E1/2u. -/
theorem fac_4_7_9 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b7_0)) * (Mof D2hStar.c4_7_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 (-1), C2vStar.c4_1_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ B2u → E1/2u. -/
theorem fac_4_8_9 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b8_0)) * (Mof D2hStar.c4_8_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c4_2_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ E1/2u → Au. -/
theorem fac_4_9_5 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b9_0)) * (Mof D2hStar.c4_9_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c4_4_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ E1/2u → B1u. -/
theorem fac_4_9_6 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b9_0)) * (Mof D2hStar.c4_9_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 (-1), C2vStar.c4_4_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ E1/2u → B3u. -/
theorem fac_4_9_7 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b9_0)) * (Mof D2hStar.c4_9_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c4_4_1)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ E1/2u → B2u. -/
theorem fac_4_9_8 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b9_0)) * (Mof D2hStar.c4_9_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 (-1), C2vStar.c4_4_2)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Au ⊗ Ag → Au. -/
theorem fac_5_0_5 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b0_0)) * (Mof D2hStar.c5_0_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c3_0_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Au ⊗ B1g → B1u. -/
theorem fac_5_1_6 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b1_0)) * (Mof D2hStar.c5_1_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c3_3_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Au ⊗ B3g → B3u. -/
theorem fac_5_2_7 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b2_0)) * (Mof D2hStar.c5_2_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c3_2_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Au ⊗ B2g → B2u. -/
theorem fac_5_3_8 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b3_0)) * (Mof D2hStar.c5_3_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c3_1_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Au ⊗ E1/2g → E1/2u. -/
theorem fac_5_4_9 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b4_0)) * (Mof D2hStar.c5_4_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c3_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Au ⊗ Au → Ag. -/
theorem fac_5_5_0 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b5_0)) * (Mof D2hStar.c5_5_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c3_3_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Au ⊗ B1u → B1g. -/
theorem fac_5_6_1 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b6_0)) * (Mof D2hStar.c5_6_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c3_0_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Au ⊗ B3u → B3g. -/
theorem fac_5_7_2 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b7_0)) * (Mof D2hStar.c5_7_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c3_1_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Au ⊗ B2u → B2g. -/
theorem fac_5_8_3 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b8_0)) * (Mof D2hStar.c5_8_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c3_2_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Au ⊗ E1/2u → E1/2g. -/
theorem fac_5_9_4 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b9_0)) * (Mof D2hStar.c5_9_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 (-1), C2vStar.c3_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1u ⊗ Ag → B1u. -/
theorem fac_6_0_6 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b0_0)) * (Mof D2hStar.c6_0_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1u ⊗ B1g → Au. -/
theorem fac_6_1_5 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b1_0)) * (Mof D2hStar.c6_1_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c0_3_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1u ⊗ B3g → B2u. -/
theorem fac_6_2_8 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b2_0)) * (Mof D2hStar.c6_2_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c0_2_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1u ⊗ B2g → B3u. -/
theorem fac_6_3_7 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b3_0)) * (Mof D2hStar.c6_3_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c0_1_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1u ⊗ E1/2g → E1/2u. -/
theorem fac_6_4_9 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b4_0)) * (Mof D2hStar.c6_4_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 (-1), C2vStar.c0_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1u ⊗ Au → B1g. -/
theorem fac_6_5_1 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b5_0)) * (Mof D2hStar.c6_5_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c0_3_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1u ⊗ B1u → Ag. -/
theorem fac_6_6_0 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b6_0)) * (Mof D2hStar.c6_6_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1u ⊗ B3u → B2g. -/
theorem fac_6_7_3 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b7_0)) * (Mof D2hStar.c6_7_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c0_1_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1u ⊗ B2u → B3g. -/
theorem fac_6_8_2 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b8_0)) * (Mof D2hStar.c6_8_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c0_2_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1u ⊗ E1/2u → E1/2g. -/
theorem fac_6_9_4 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b9_0)) * (Mof D2hStar.c6_9_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c0_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B3u ⊗ Ag → B3u. -/
theorem fac_7_0_7 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b0_0)) * (Mof D2hStar.c7_0_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c1_0_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B3u ⊗ B1g → B2u. -/
theorem fac_7_1_8 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b1_0)) * (Mof D2hStar.c7_1_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c1_3_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B3u ⊗ B3g → Au. -/
theorem fac_7_2_5 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b2_0)) * (Mof D2hStar.c7_2_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c1_2_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B3u ⊗ B2g → B1u. -/
theorem fac_7_3_6 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b3_0)) * (Mof D2hStar.c7_3_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c1_1_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B3u ⊗ E1/2g → E1/2u. -/
theorem fac_7_4_9 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b4_0)) * (Mof D2hStar.c7_4_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 (-1), C2vStar.c1_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B3u ⊗ Au → B3g. -/
theorem fac_7_5_2 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b5_0)) * (Mof D2hStar.c7_5_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c1_3_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B3u ⊗ B1u → B2g. -/
theorem fac_7_6_3 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b6_0)) * (Mof D2hStar.c7_6_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c1_0_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B3u ⊗ B3u → Ag. -/
theorem fac_7_7_0 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b7_0)) * (Mof D2hStar.c7_7_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c1_1_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B3u ⊗ B2u → B1g. -/
theorem fac_7_8_1 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b8_0)) * (Mof D2hStar.c7_8_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c1_2_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B3u ⊗ E1/2u → E1/2g. -/
theorem fac_7_9_4 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b9_0)) * (Mof D2hStar.c7_9_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 (-1), C2vStar.c1_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2u ⊗ Ag → B2u. -/
theorem fac_8_0_8 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b0_0)) * (Mof D2hStar.c8_0_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c2_0_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2u ⊗ B1g → B3u. -/
theorem fac_8_1_7 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b1_0)) * (Mof D2hStar.c8_1_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c2_3_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2u ⊗ B3g → B1u. -/
theorem fac_8_2_6 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b2_0)) * (Mof D2hStar.c8_2_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c2_2_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2u ⊗ B2g → Au. -/
theorem fac_8_3_5 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b3_0)) * (Mof D2hStar.c8_3_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c2_1_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2u ⊗ E1/2g → E1/2u. -/
theorem fac_8_4_9 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b4_0)) * (Mof D2hStar.c8_4_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c2_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2u ⊗ Au → B2g. -/
theorem fac_8_5_3 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b5_0)) * (Mof D2hStar.c8_5_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c2_3_1)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2u ⊗ B1u → B3g. -/
theorem fac_8_6_2 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b6_0)) * (Mof D2hStar.c8_6_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c2_0_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2u ⊗ B3u → B1g. -/
theorem fac_8_7_1 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b7_0)) * (Mof D2hStar.c8_7_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c2_1_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2u ⊗ B2u → Ag. -/
theorem fac_8_8_0 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b8_0)) * (Mof D2hStar.c8_8_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c2_2_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2u ⊗ E1/2u → E1/2g. -/
theorem fac_8_9_4 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b9_0)) * (Mof D2hStar.c8_9_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c2_4_4)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ Ag → E1/2u. -/
theorem fac_9_0_9 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b0_0)) * (Mof D2hStar.c9_0_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c4_0_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ B1g → E1/2u. -/
theorem fac_9_1_9 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b1_0)) * (Mof D2hStar.c9_1_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c4_3_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ B3g → E1/2u. -/
theorem fac_9_2_9 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b2_0)) * (Mof D2hStar.c9_2_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 (-1), C2vStar.c4_2_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ B2g → E1/2u. -/
theorem fac_9_3_9 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b3_0)) * (Mof D2hStar.c9_3_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 (-1), C2vStar.c4_1_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ E1/2g → Au. -/
theorem fac_9_4_5 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b4_0)) * (Mof D2hStar.c9_4_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 (-1), C2vStar.c4_4_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ E1/2g → B1u. -/
theorem fac_9_4_6 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b4_0)) * (Mof D2hStar.c9_4_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c4_4_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ E1/2g → B3u. -/
theorem fac_9_4_7 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b4_0)) * (Mof D2hStar.c9_4_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c4_4_1)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ E1/2g → B2u. -/
theorem fac_9_4_8 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b4_0)) * (Mof D2hStar.c9_4_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 (-1), C2vStar.c4_4_2)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ Au → E1/2g. -/
theorem fac_9_5_4 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b5_0)) * (Mof D2hStar.c9_5_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 (-1), C2vStar.c4_3_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ B1u → E1/2g. -/
theorem fac_9_6_4 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b6_0)) * (Mof D2hStar.c9_6_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c4_0_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ B3u → E1/2g. -/
theorem fac_9_7_4 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b7_0)) * (Mof D2hStar.c9_7_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 (-1), C2vStar.c4_1_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ B2u → E1/2g. -/
theorem fac_9_8_4 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b8_0)) * (Mof D2hStar.c9_8_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c4_2_4)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ E1/2u → Ag. -/
theorem fac_9_9_0 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b9_0)) * (Mof D2hStar.c9_9_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c4_4_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ E1/2u → B1g. -/
theorem fac_9_9_1 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b9_0)) * (Mof D2hStar.c9_9_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 1, C2vStar.c4_4_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ E1/2u → B3g. -/
theorem fac_9_9_2 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b9_0)) * (Mof D2hStar.c9_9_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 (-1), C2vStar.c4_4_2)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ E1/2u → B2g. -/
theorem fac_9_9_3 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b9_0)) * (Mof D2hStar.c9_9_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 (-1), C2vStar.c4_4_1)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)

end TabCertQ.BrD2h_C2vStar
