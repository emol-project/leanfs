import LeanFS.TabBranch
import LeanFS.TabD4hStarData
import LeanFS.TabC4vStarData
import LeanFS.TabBrD2d_D2Star

/-!
# The branching `D4h* ⊃ C4v*` (table `branch_D4h_C4v_double.json`, generated)

Written by `tools/gen_lean_branch.py`; do not edit. The numbers are those of the table: `emb h` the element of
`D4h*` that is the element `h` of `C4v*`, `b<x>_<a>` the matrix of the branch `a` of irrep `x` times the
scale `1`. Irreps of `D4h*`: `0` = A1g, `1` = A2g, `2` = Eg, `3` = B1g, `4` = B2g, `5` = E1/2g, `6` = E3/2g, `7` = A1u, `8` = A2u, `9` = Eu, `10` = B1u, `11` = B2u, `12` = E1/2u, `13` = E3/2u; of `C4v*`: `0` = A1, `1` = E, `2` = B1, `3` = B2, `4` = A2, `5` = E1/2, `6` = E3/2.
* `emb_mul`, `emb_inj` : `emb` is an injective homomorphism;
* `br_<x>` : the branches of irrep `x` intertwine, are isometries, orthogonal to each other, and complete;
* `fac_<x>_<y>_<z>` : each coupling of the group, between the adapted bases, as a combination of the couplings of
  the subgroup; the numbers are the factors of the table times `1`.
(It imports `TabBrD2d_D2Star` only so that the tables are built one after another.)
-/

namespace TabCertQ.BrD4h_C4vStar

open TabCertQ

set_option maxRecDepth 100000

def embT : BT ℕ := BT.nd (BT.nd (BT.nd (BT.nd (BT.lf (0)) (BT.lf (27))) (BT.nd (BT.lf (28)) (BT.lf (30)))) (BT.nd (BT.nd (BT.lf (24)) (BT.lf (18))) (BT.nd (BT.lf (6)) (BT.lf (21))))) (BT.nd (BT.nd (BT.nd (BT.lf (1)) (BT.lf (9))) (BT.nd (BT.lf (20)) (BT.lf (13)))) (BT.nd (BT.nd (BT.lf (3)) (BT.lf (26))) (BT.nd (BT.lf (7)) (BT.lf (15)))))

def emb (h : Fin 16) : Fin 32 := ⟨embT.get h % 32, Nat.mod_lt _ (by decide)⟩

theorem emb_ok : embCheck D4hStar.mul C4vStar.mul emb = true := by decide +kernel
theorem emb_mul : ∀ g h, emb (C4vStar.mul g h) = D4hStar.mul (emb g) (emb h) := emb_mul_of_check emb_ok
theorem emb_inj : Function.Injective emb := emb_inj_of_check emb_ok

/-- A1g ⊃ A1. -/
def b0_0 : MV 1 1 := ![![t 0 1]]
/-- A2g ⊃ A2. -/
def b1_0 : MV 1 1 := ![![t 0 1]]
/-- Eg ⊃ E. -/
def b2_0 : MV 2 2 := ![![V.z, t 0 (-1)], ![t 0 1, V.z]]
/-- B1g ⊃ B1. -/
def b3_0 : MV 1 1 := ![![t 0 1]]
/-- B2g ⊃ B2. -/
def b4_0 : MV 1 1 := ![![t 0 1]]
/-- E1/2g ⊃ E1/2. -/
def b5_0 : MV 2 2 := ![![t 0 1, V.z], ![V.z, t 0 1]]
/-- E3/2g ⊃ E3/2. -/
def b6_0 : MV 2 2 := ![![t 0 1, V.z], ![V.z, t 0 1]]
/-- A1u ⊃ A2. -/
def b7_0 : MV 1 1 := ![![t 0 1]]
/-- A2u ⊃ A1. -/
def b8_0 : MV 1 1 := ![![t 0 1]]
/-- Eu ⊃ E. -/
def b9_0 : MV 2 2 := ![![t 0 1, V.z], ![V.z, t 0 1]]
/-- B1u ⊃ B2. -/
def b10_0 : MV 1 1 := ![![t 0 1]]
/-- B2u ⊃ B1. -/
def b11_0 : MV 1 1 := ![![t 0 1]]
/-- E1/2u ⊃ E1/2. -/
def b12_0 : MV 2 2 := ![![t 8 1, V.z], ![V.z, t 8 (-1)]]
/-- E3/2u ⊃ E3/2. -/
def b13_0 : MV 2 2 := ![![t 8 1, V.z], ![V.z, t 8 (-1)]]

theorem br_0 :
    (∀ h, (2 : ℤ) • (Mof (D4hStar.r0 (emb h)) * Mof b0_0) = (2 : ℤ) • (Mof b0_0 * Mof (C4vStar.r0 h))) ∧
    adj (Mof b0_0) * Mof b0_0 = (1 : ℤ) • 1 ∧
    Mof b0_0 * adj (Mof b0_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b0_0 (adjW b0_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_1 :
    (∀ h, (2 : ℤ) • (Mof (D4hStar.r1 (emb h)) * Mof b1_0) = (2 : ℤ) • (Mof b1_0 * Mof (C4vStar.r4 h))) ∧
    adj (Mof b1_0) * Mof b1_0 = (1 : ℤ) • 1 ∧
    Mof b1_0 * adj (Mof b1_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b1_0 (adjW b1_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_2 :
    (∀ h, (2 : ℤ) • (Mof (D4hStar.r2 (emb h)) * Mof b2_0) = (2 : ℤ) • (Mof b2_0 * Mof (C4vStar.r1 h))) ∧
    adj (Mof b2_0) * Mof b2_0 = (1 : ℤ) • 1 ∧
    Mof b2_0 * adj (Mof b2_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b2_0 (adjW b2_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_3 :
    (∀ h, (2 : ℤ) • (Mof (D4hStar.r3 (emb h)) * Mof b3_0) = (2 : ℤ) • (Mof b3_0 * Mof (C4vStar.r2 h))) ∧
    adj (Mof b3_0) * Mof b3_0 = (1 : ℤ) • 1 ∧
    Mof b3_0 * adj (Mof b3_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b3_0 (adjW b3_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_4 :
    (∀ h, (2 : ℤ) • (Mof (D4hStar.r4 (emb h)) * Mof b4_0) = (2 : ℤ) • (Mof b4_0 * Mof (C4vStar.r3 h))) ∧
    adj (Mof b4_0) * Mof b4_0 = (1 : ℤ) • 1 ∧
    Mof b4_0 * adj (Mof b4_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b4_0 (adjW b4_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_5 :
    (∀ h, (2 : ℤ) • (Mof (D4hStar.r5 (emb h)) * Mof b5_0) = (2 : ℤ) • (Mof b5_0 * Mof (C4vStar.r5 h))) ∧
    adj (Mof b5_0) * Mof b5_0 = (1 : ℤ) • 1 ∧
    Mof b5_0 * adj (Mof b5_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b5_0 (adjW b5_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_6 :
    (∀ h, (2 : ℤ) • (Mof (D4hStar.r6 (emb h)) * Mof b6_0) = (2 : ℤ) • (Mof b6_0 * Mof (C4vStar.r6 h))) ∧
    adj (Mof b6_0) * Mof b6_0 = (1 : ℤ) • 1 ∧
    Mof b6_0 * adj (Mof b6_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b6_0 (adjW b6_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_7 :
    (∀ h, (2 : ℤ) • (Mof (D4hStar.r7 (emb h)) * Mof b7_0) = (2 : ℤ) • (Mof b7_0 * Mof (C4vStar.r4 h))) ∧
    adj (Mof b7_0) * Mof b7_0 = (1 : ℤ) • 1 ∧
    Mof b7_0 * adj (Mof b7_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b7_0 (adjW b7_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_8 :
    (∀ h, (2 : ℤ) • (Mof (D4hStar.r8 (emb h)) * Mof b8_0) = (2 : ℤ) • (Mof b8_0 * Mof (C4vStar.r0 h))) ∧
    adj (Mof b8_0) * Mof b8_0 = (1 : ℤ) • 1 ∧
    Mof b8_0 * adj (Mof b8_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b8_0 (adjW b8_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_9 :
    (∀ h, (2 : ℤ) • (Mof (D4hStar.r9 (emb h)) * Mof b9_0) = (2 : ℤ) • (Mof b9_0 * Mof (C4vStar.r1 h))) ∧
    adj (Mof b9_0) * Mof b9_0 = (1 : ℤ) • 1 ∧
    Mof b9_0 * adj (Mof b9_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b9_0 (adjW b9_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_10 :
    (∀ h, (2 : ℤ) • (Mof (D4hStar.r10 (emb h)) * Mof b10_0) = (2 : ℤ) • (Mof b10_0 * Mof (C4vStar.r3 h))) ∧
    adj (Mof b10_0) * Mof b10_0 = (1 : ℤ) • 1 ∧
    Mof b10_0 * adj (Mof b10_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b10_0 (adjW b10_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_11 :
    (∀ h, (2 : ℤ) • (Mof (D4hStar.r11 (emb h)) * Mof b11_0) = (2 : ℤ) • (Mof b11_0 * Mof (C4vStar.r2 h))) ∧
    adj (Mof b11_0) * Mof b11_0 = (1 : ℤ) • 1 ∧
    Mof b11_0 * adj (Mof b11_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b11_0 (adjW b11_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_12 :
    (∀ h, (2 : ℤ) • (Mof (D4hStar.r12 (emb h)) * Mof b12_0) = (2 : ℤ) • (Mof b12_0 * Mof (C4vStar.r5 h))) ∧
    adj (Mof b12_0) * Mof b12_0 = (1 : ℤ) • 1 ∧
    Mof b12_0 * adj (Mof b12_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b12_0 (adjW b12_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_13 :
    (∀ h, (2 : ℤ) • (Mof (D4hStar.r13 (emb h)) * Mof b13_0) = (2 : ℤ) • (Mof b13_0 * Mof (C4vStar.r6 h))) ∧
    adj (Mof b13_0) * Mof b13_0 = (1 : ℤ) • 1 ∧
    Mof b13_0 * adj (Mof b13_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b13_0 (adjW b13_0)) (B := scW 1 oneW) (by decide +kernel)⟩

/-- A1g ⊗ A1g → A1g. -/
theorem fac_0_0_0 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b0_0)) * (Mof D4hStar.c0_0_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1g ⊗ A2g → A2g. -/
theorem fac_0_1_1 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b1_0)) * (Mof D4hStar.c0_1_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c0_4_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1g ⊗ Eg → Eg. -/
theorem fac_0_2_2 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b2_0)) * (Mof D4hStar.c0_2_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c0_1_1)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1g ⊗ B1g → B1g. -/
theorem fac_0_3_3 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b3_0)) * (Mof D4hStar.c0_3_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c0_2_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1g ⊗ B2g → B2g. -/
theorem fac_0_4_4 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b4_0)) * (Mof D4hStar.c0_4_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c0_3_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1g ⊗ E1/2g → E1/2g. -/
theorem fac_0_5_5 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b5_0)) * (Mof D4hStar.c0_5_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c0_5_5)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1g ⊗ E3/2g → E3/2g. -/
theorem fac_0_6_6 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b6_0)) * (Mof D4hStar.c0_6_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c0_6_6)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1g ⊗ A1u → A1u. -/
theorem fac_0_7_7 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b7_0)) * (Mof D4hStar.c0_7_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c0_4_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1g ⊗ A2u → A2u. -/
theorem fac_0_8_8 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b8_0)) * (Mof D4hStar.c0_8_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1g ⊗ Eu → Eu. -/
theorem fac_0_9_9 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b9_0)) * (Mof D4hStar.c0_9_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c0_1_1)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1g ⊗ B1u → B1u. -/
theorem fac_0_10_10 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b10_0)) * (Mof D4hStar.c0_10_10 * Mof b10_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c0_3_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1g ⊗ B2u → B2u. -/
theorem fac_0_11_11 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b11_0)) * (Mof D4hStar.c0_11_11 * Mof b11_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c0_2_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1g ⊗ E1/2u → E1/2u. -/
theorem fac_0_12_12 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b12_0)) * (Mof D4hStar.c0_12_12 * Mof b12_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c0_5_5)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1g ⊗ E3/2u → E3/2u. -/
theorem fac_0_13_13 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b13_0)) * (Mof D4hStar.c0_13_13 * Mof b13_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c0_6_6)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ A1g → A2g. -/
theorem fac_1_0_1 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b0_0)) * (Mof D4hStar.c1_0_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c4_0_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ A2g → A1g. -/
theorem fac_1_1_0 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof D4hStar.c1_1_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c4_4_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ Eg → Eg. -/
theorem fac_1_2_2 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b2_0)) * (Mof D4hStar.c1_2_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c4_1_1)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ B1g → B2g. -/
theorem fac_1_3_4 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b3_0)) * (Mof D4hStar.c1_3_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c4_2_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ B2g → B1g. -/
theorem fac_1_4_3 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b4_0)) * (Mof D4hStar.c1_4_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c4_3_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ E1/2g → E1/2g. -/
theorem fac_1_5_5 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b5_0)) * (Mof D4hStar.c1_5_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c4_5_5)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ E3/2g → E3/2g. -/
theorem fac_1_6_6 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b6_0)) * (Mof D4hStar.c1_6_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c4_6_6)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ A1u → A2u. -/
theorem fac_1_7_8 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b7_0)) * (Mof D4hStar.c1_7_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c4_4_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ A2u → A1u. -/
theorem fac_1_8_7 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b8_0)) * (Mof D4hStar.c1_8_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c4_0_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ Eu → Eu. -/
theorem fac_1_9_9 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b9_0)) * (Mof D4hStar.c1_9_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c4_1_1)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ B1u → B2u. -/
theorem fac_1_10_11 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b10_0)) * (Mof D4hStar.c1_10_11 * Mof b11_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c4_3_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ B2u → B1u. -/
theorem fac_1_11_10 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b11_0)) * (Mof D4hStar.c1_11_10 * Mof b10_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c4_2_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ E1/2u → E1/2u. -/
theorem fac_1_12_12 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b12_0)) * (Mof D4hStar.c1_12_12 * Mof b12_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c4_5_5)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ E3/2u → E3/2u. -/
theorem fac_1_13_13 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b13_0)) * (Mof D4hStar.c1_13_13 * Mof b13_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c4_6_6)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ A1g → Eg. -/
theorem fac_2_0_2 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b0_0)) * (Mof D4hStar.c2_0_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c1_0_1)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ A2g → Eg. -/
theorem fac_2_1_2 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_0)) * (Mof D4hStar.c2_1_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c1_4_1)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ Eg → A1g. -/
theorem fac_2_2_0 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_0)) * (Mof D4hStar.c2_2_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c1_1_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ Eg → A2g. -/
theorem fac_2_2_1 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_0)) * (Mof D4hStar.c2_2_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c1_1_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ Eg → B1g. -/
theorem fac_2_2_3 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_0)) * (Mof D4hStar.c2_2_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c1_1_2)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ Eg → B2g. -/
theorem fac_2_2_4 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_0)) * (Mof D4hStar.c2_2_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c1_1_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ B1g → Eg. -/
theorem fac_2_3_2 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b3_0)) * (Mof D4hStar.c2_3_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c1_2_1)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ B2g → Eg. -/
theorem fac_2_4_2 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b4_0)) * (Mof D4hStar.c2_4_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c1_3_1)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ E1/2g → E1/2g. -/
theorem fac_2_5_5 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b5_0)) * (Mof D4hStar.c2_5_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c1_5_5)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ E1/2g → E3/2g. -/
theorem fac_2_5_6 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b5_0)) * (Mof D4hStar.c2_5_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c1_5_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ E3/2g → E1/2g. -/
theorem fac_2_6_5 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b6_0)) * (Mof D4hStar.c2_6_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c1_6_5)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ E3/2g → E3/2g. -/
theorem fac_2_6_6 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b6_0)) * (Mof D4hStar.c2_6_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c1_6_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ A1u → Eu. -/
theorem fac_2_7_9 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b7_0)) * (Mof D4hStar.c2_7_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c1_4_1)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ A2u → Eu. -/
theorem fac_2_8_9 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b8_0)) * (Mof D4hStar.c2_8_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c1_0_1)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ Eu → A1u. -/
theorem fac_2_9_7 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b9_0)) * (Mof D4hStar.c2_9_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c1_1_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ Eu → A2u. -/
theorem fac_2_9_8 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b9_0)) * (Mof D4hStar.c2_9_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c1_1_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ Eu → B1u. -/
theorem fac_2_9_10 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b9_0)) * (Mof D4hStar.c2_9_10 * Mof b10_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c1_1_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ Eu → B2u. -/
theorem fac_2_9_11 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b9_0)) * (Mof D4hStar.c2_9_11 * Mof b11_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c1_1_2)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ B1u → Eu. -/
theorem fac_2_10_9 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b10_0)) * (Mof D4hStar.c2_10_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c1_3_1)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ B2u → Eu. -/
theorem fac_2_11_9 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b11_0)) * (Mof D4hStar.c2_11_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c1_2_1)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ E1/2u → E1/2u. -/
theorem fac_2_12_12 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b12_0)) * (Mof D4hStar.c2_12_12 * Mof b12_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c1_5_5)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ E1/2u → E3/2u. -/
theorem fac_2_12_13 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b12_0)) * (Mof D4hStar.c2_12_13 * Mof b13_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c1_5_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ E3/2u → E1/2u. -/
theorem fac_2_13_12 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b13_0)) * (Mof D4hStar.c2_13_12 * Mof b12_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c1_6_5)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ E3/2u → E3/2u. -/
theorem fac_2_13_13 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b13_0)) * (Mof D4hStar.c2_13_13 * Mof b13_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c1_6_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1g ⊗ A1g → B1g. -/
theorem fac_3_0_3 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b0_0)) * (Mof D4hStar.c3_0_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c2_0_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1g ⊗ A2g → B2g. -/
theorem fac_3_1_4 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_0)) * (Mof D4hStar.c3_1_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c2_4_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1g ⊗ Eg → Eg. -/
theorem fac_3_2_2 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b2_0)) * (Mof D4hStar.c3_2_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c2_1_1)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1g ⊗ B1g → A1g. -/
theorem fac_3_3_0 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_0)) * (Mof D4hStar.c3_3_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c2_2_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1g ⊗ B2g → A2g. -/
theorem fac_3_4_1 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b4_0)) * (Mof D4hStar.c3_4_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c2_3_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1g ⊗ E1/2g → E3/2g. -/
theorem fac_3_5_6 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b5_0)) * (Mof D4hStar.c3_5_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c2_5_6)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1g ⊗ E3/2g → E1/2g. -/
theorem fac_3_6_5 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b6_0)) * (Mof D4hStar.c3_6_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c2_6_5)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1g ⊗ A1u → B1u. -/
theorem fac_3_7_10 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b7_0)) * (Mof D4hStar.c3_7_10 * Mof b10_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c2_4_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1g ⊗ A2u → B2u. -/
theorem fac_3_8_11 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b8_0)) * (Mof D4hStar.c3_8_11 * Mof b11_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c2_0_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1g ⊗ Eu → Eu. -/
theorem fac_3_9_9 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b9_0)) * (Mof D4hStar.c3_9_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c2_1_1)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1g ⊗ B1u → A1u. -/
theorem fac_3_10_7 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b10_0)) * (Mof D4hStar.c3_10_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c2_3_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1g ⊗ B2u → A2u. -/
theorem fac_3_11_8 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b11_0)) * (Mof D4hStar.c3_11_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c2_2_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1g ⊗ E1/2u → E3/2u. -/
theorem fac_3_12_13 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b12_0)) * (Mof D4hStar.c3_12_13 * Mof b13_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c2_5_6)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1g ⊗ E3/2u → E1/2u. -/
theorem fac_3_13_12 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b13_0)) * (Mof D4hStar.c3_13_12 * Mof b12_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c2_6_5)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2g ⊗ A1g → B2g. -/
theorem fac_4_0_4 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b0_0)) * (Mof D4hStar.c4_0_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c3_0_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2g ⊗ A2g → B1g. -/
theorem fac_4_1_3 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b1_0)) * (Mof D4hStar.c4_1_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c3_4_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2g ⊗ Eg → Eg. -/
theorem fac_4_2_2 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b2_0)) * (Mof D4hStar.c4_2_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c3_1_1)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2g ⊗ B1g → A2g. -/
theorem fac_4_3_1 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b3_0)) * (Mof D4hStar.c4_3_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c3_2_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2g ⊗ B2g → A1g. -/
theorem fac_4_4_0 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b4_0)) * (Mof D4hStar.c4_4_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c3_3_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2g ⊗ E1/2g → E3/2g. -/
theorem fac_4_5_6 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b5_0)) * (Mof D4hStar.c4_5_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c3_5_6)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2g ⊗ E3/2g → E1/2g. -/
theorem fac_4_6_5 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b6_0)) * (Mof D4hStar.c4_6_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c3_6_5)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2g ⊗ A1u → B2u. -/
theorem fac_4_7_11 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b7_0)) * (Mof D4hStar.c4_7_11 * Mof b11_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c3_4_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2g ⊗ A2u → B1u. -/
theorem fac_4_8_10 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b8_0)) * (Mof D4hStar.c4_8_10 * Mof b10_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c3_0_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2g ⊗ Eu → Eu. -/
theorem fac_4_9_9 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b9_0)) * (Mof D4hStar.c4_9_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c3_1_1)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2g ⊗ B1u → A2u. -/
theorem fac_4_10_8 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b10_0)) * (Mof D4hStar.c4_10_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c3_3_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2g ⊗ B2u → A1u. -/
theorem fac_4_11_7 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b11_0)) * (Mof D4hStar.c4_11_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c3_2_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2g ⊗ E1/2u → E3/2u. -/
theorem fac_4_12_13 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b12_0)) * (Mof D4hStar.c4_12_13 * Mof b13_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c3_5_6)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2g ⊗ E3/2u → E1/2u. -/
theorem fac_4_13_12 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b13_0)) * (Mof D4hStar.c4_13_12 * Mof b12_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c3_6_5)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ A1g → E1/2g. -/
theorem fac_5_0_5 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b0_0)) * (Mof D4hStar.c5_0_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c5_0_5)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ A2g → E1/2g. -/
theorem fac_5_1_5 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b1_0)) * (Mof D4hStar.c5_1_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c5_4_5)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ Eg → E1/2g. -/
theorem fac_5_2_5 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b2_0)) * (Mof D4hStar.c5_2_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c5_1_5)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ Eg → E3/2g. -/
theorem fac_5_2_6 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b2_0)) * (Mof D4hStar.c5_2_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c5_1_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ B1g → E3/2g. -/
theorem fac_5_3_6 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b3_0)) * (Mof D4hStar.c5_3_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c5_2_6)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ B2g → E3/2g. -/
theorem fac_5_4_6 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b4_0)) * (Mof D4hStar.c5_4_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c5_3_6)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ E1/2g → A1g. -/
theorem fac_5_5_0 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b5_0)) * (Mof D4hStar.c5_5_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c5_5_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ E1/2g → A2g. -/
theorem fac_5_5_1 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b5_0)) * (Mof D4hStar.c5_5_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c5_5_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ E1/2g → Eg. -/
theorem fac_5_5_2 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b5_0)) * (Mof D4hStar.c5_5_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c5_5_1)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ E3/2g → Eg. -/
theorem fac_5_6_2 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b6_0)) * (Mof D4hStar.c5_6_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c5_6_1)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ E3/2g → B1g. -/
theorem fac_5_6_3 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b6_0)) * (Mof D4hStar.c5_6_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c5_6_2)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ E3/2g → B2g. -/
theorem fac_5_6_4 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b6_0)) * (Mof D4hStar.c5_6_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c5_6_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ A1u → E1/2u. -/
theorem fac_5_7_12 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b7_0)) * (Mof D4hStar.c5_7_12 * Mof b12_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c5_4_5)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ A2u → E1/2u. -/
theorem fac_5_8_12 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b8_0)) * (Mof D4hStar.c5_8_12 * Mof b12_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c5_0_5)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ Eu → E1/2u. -/
theorem fac_5_9_12 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b9_0)) * (Mof D4hStar.c5_9_12 * Mof b12_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c5_1_5)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ Eu → E3/2u. -/
theorem fac_5_9_13 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b9_0)) * (Mof D4hStar.c5_9_13 * Mof b13_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c5_1_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ B1u → E3/2u. -/
theorem fac_5_10_13 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b10_0)) * (Mof D4hStar.c5_10_13 * Mof b13_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c5_3_6)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ B2u → E3/2u. -/
theorem fac_5_11_13 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b11_0)) * (Mof D4hStar.c5_11_13 * Mof b13_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c5_2_6)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ E1/2u → A1u. -/
theorem fac_5_12_7 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b12_0)) * (Mof D4hStar.c5_12_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c5_5_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ E1/2u → A2u. -/
theorem fac_5_12_8 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b12_0)) * (Mof D4hStar.c5_12_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c5_5_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ E1/2u → Eu. -/
theorem fac_5_12_9 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b12_0)) * (Mof D4hStar.c5_12_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c5_5_1)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ E3/2u → Eu. -/
theorem fac_5_13_9 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b13_0)) * (Mof D4hStar.c5_13_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c5_6_1)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ E3/2u → B1u. -/
theorem fac_5_13_10 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b13_0)) * (Mof D4hStar.c5_13_10 * Mof b10_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c5_6_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ E3/2u → B2u. -/
theorem fac_5_13_11 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b13_0)) * (Mof D4hStar.c5_13_11 * Mof b11_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c5_6_2)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2g ⊗ A1g → E3/2g. -/
theorem fac_6_0_6 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b0_0)) * (Mof D4hStar.c6_0_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c6_0_6)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2g ⊗ A2g → E3/2g. -/
theorem fac_6_1_6 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b1_0)) * (Mof D4hStar.c6_1_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c6_4_6)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2g ⊗ Eg → E1/2g. -/
theorem fac_6_2_5 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b2_0)) * (Mof D4hStar.c6_2_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c6_1_5)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2g ⊗ Eg → E3/2g. -/
theorem fac_6_2_6 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b2_0)) * (Mof D4hStar.c6_2_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c6_1_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2g ⊗ B1g → E1/2g. -/
theorem fac_6_3_5 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b3_0)) * (Mof D4hStar.c6_3_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c6_2_5)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2g ⊗ B2g → E1/2g. -/
theorem fac_6_4_5 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b4_0)) * (Mof D4hStar.c6_4_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c6_3_5)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2g ⊗ E1/2g → Eg. -/
theorem fac_6_5_2 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b5_0)) * (Mof D4hStar.c6_5_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c6_5_1)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2g ⊗ E1/2g → B1g. -/
theorem fac_6_5_3 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b5_0)) * (Mof D4hStar.c6_5_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c6_5_2)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2g ⊗ E1/2g → B2g. -/
theorem fac_6_5_4 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b5_0)) * (Mof D4hStar.c6_5_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c6_5_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2g ⊗ E3/2g → A1g. -/
theorem fac_6_6_0 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b6_0)) * (Mof D4hStar.c6_6_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c6_6_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2g ⊗ E3/2g → A2g. -/
theorem fac_6_6_1 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b6_0)) * (Mof D4hStar.c6_6_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c6_6_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2g ⊗ E3/2g → Eg. -/
theorem fac_6_6_2 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b6_0)) * (Mof D4hStar.c6_6_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c6_6_1)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2g ⊗ A1u → E3/2u. -/
theorem fac_6_7_13 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b7_0)) * (Mof D4hStar.c6_7_13 * Mof b13_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c6_4_6)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2g ⊗ A2u → E3/2u. -/
theorem fac_6_8_13 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b8_0)) * (Mof D4hStar.c6_8_13 * Mof b13_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c6_0_6)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2g ⊗ Eu → E1/2u. -/
theorem fac_6_9_12 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b9_0)) * (Mof D4hStar.c6_9_12 * Mof b12_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c6_1_5)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2g ⊗ Eu → E3/2u. -/
theorem fac_6_9_13 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b9_0)) * (Mof D4hStar.c6_9_13 * Mof b13_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c6_1_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2g ⊗ B1u → E1/2u. -/
theorem fac_6_10_12 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b10_0)) * (Mof D4hStar.c6_10_12 * Mof b12_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c6_3_5)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2g ⊗ B2u → E1/2u. -/
theorem fac_6_11_12 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b11_0)) * (Mof D4hStar.c6_11_12 * Mof b12_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c6_2_5)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2g ⊗ E1/2u → Eu. -/
theorem fac_6_12_9 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b12_0)) * (Mof D4hStar.c6_12_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c6_5_1)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2g ⊗ E1/2u → B1u. -/
theorem fac_6_12_10 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b12_0)) * (Mof D4hStar.c6_12_10 * Mof b10_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c6_5_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2g ⊗ E1/2u → B2u. -/
theorem fac_6_12_11 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b12_0)) * (Mof D4hStar.c6_12_11 * Mof b11_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c6_5_2)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2g ⊗ E3/2u → A1u. -/
theorem fac_6_13_7 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b13_0)) * (Mof D4hStar.c6_13_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c6_6_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2g ⊗ E3/2u → A2u. -/
theorem fac_6_13_8 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b13_0)) * (Mof D4hStar.c6_13_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c6_6_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2g ⊗ E3/2u → Eu. -/
theorem fac_6_13_9 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b13_0)) * (Mof D4hStar.c6_13_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c6_6_1)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ A1g → A1u. -/
theorem fac_7_0_7 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b0_0)) * (Mof D4hStar.c7_0_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c4_0_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ A2g → A2u. -/
theorem fac_7_1_8 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b1_0)) * (Mof D4hStar.c7_1_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c4_4_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ Eg → Eu. -/
theorem fac_7_2_9 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b2_0)) * (Mof D4hStar.c7_2_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c4_1_1)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ B1g → B1u. -/
theorem fac_7_3_10 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b3_0)) * (Mof D4hStar.c7_3_10 * Mof b10_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c4_2_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ B2g → B2u. -/
theorem fac_7_4_11 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b4_0)) * (Mof D4hStar.c7_4_11 * Mof b11_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c4_3_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ E1/2g → E1/2u. -/
theorem fac_7_5_12 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b5_0)) * (Mof D4hStar.c7_5_12 * Mof b12_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c4_5_5)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ E3/2g → E3/2u. -/
theorem fac_7_6_13 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b6_0)) * (Mof D4hStar.c7_6_13 * Mof b13_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c4_6_6)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ A1u → A1g. -/
theorem fac_7_7_0 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b7_0)) * (Mof D4hStar.c7_7_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c4_4_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ A2u → A2g. -/
theorem fac_7_8_1 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b8_0)) * (Mof D4hStar.c7_8_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c4_0_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ Eu → Eg. -/
theorem fac_7_9_2 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b9_0)) * (Mof D4hStar.c7_9_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c4_1_1)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ B1u → B1g. -/
theorem fac_7_10_3 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b10_0)) * (Mof D4hStar.c7_10_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c4_3_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ B2u → B2g. -/
theorem fac_7_11_4 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b11_0)) * (Mof D4hStar.c7_11_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c4_2_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ E1/2u → E1/2g. -/
theorem fac_7_12_5 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b12_0)) * (Mof D4hStar.c7_12_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c4_5_5)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ E3/2u → E3/2g. -/
theorem fac_7_13_6 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b13_0)) * (Mof D4hStar.c7_13_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c4_6_6)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ A1g → A2u. -/
theorem fac_8_0_8 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b0_0)) * (Mof D4hStar.c8_0_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ A2g → A1u. -/
theorem fac_8_1_7 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b1_0)) * (Mof D4hStar.c8_1_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c0_4_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ Eg → Eu. -/
theorem fac_8_2_9 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b2_0)) * (Mof D4hStar.c8_2_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c0_1_1)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ B1g → B2u. -/
theorem fac_8_3_11 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b3_0)) * (Mof D4hStar.c8_3_11 * Mof b11_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c0_2_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ B2g → B1u. -/
theorem fac_8_4_10 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b4_0)) * (Mof D4hStar.c8_4_10 * Mof b10_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c0_3_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ E1/2g → E1/2u. -/
theorem fac_8_5_12 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b5_0)) * (Mof D4hStar.c8_5_12 * Mof b12_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c0_5_5)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ E3/2g → E3/2u. -/
theorem fac_8_6_13 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b6_0)) * (Mof D4hStar.c8_6_13 * Mof b13_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c0_6_6)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ A1u → A2g. -/
theorem fac_8_7_1 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b7_0)) * (Mof D4hStar.c8_7_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c0_4_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ A2u → A1g. -/
theorem fac_8_8_0 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b8_0)) * (Mof D4hStar.c8_8_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ Eu → Eg. -/
theorem fac_8_9_2 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b9_0)) * (Mof D4hStar.c8_9_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c0_1_1)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ B1u → B2g. -/
theorem fac_8_10_4 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b10_0)) * (Mof D4hStar.c8_10_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c0_3_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ B2u → B1g. -/
theorem fac_8_11_3 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b11_0)) * (Mof D4hStar.c8_11_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c0_2_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ E1/2u → E1/2g. -/
theorem fac_8_12_5 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b12_0)) * (Mof D4hStar.c8_12_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c0_5_5)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ E3/2u → E3/2g. -/
theorem fac_8_13_6 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b13_0)) * (Mof D4hStar.c8_13_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c0_6_6)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ A1g → Eu. -/
theorem fac_9_0_9 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b0_0)) * (Mof D4hStar.c9_0_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c1_0_1)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ A2g → Eu. -/
theorem fac_9_1_9 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b1_0)) * (Mof D4hStar.c9_1_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c1_4_1)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ Eg → A1u. -/
theorem fac_9_2_7 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b2_0)) * (Mof D4hStar.c9_2_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c1_1_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ Eg → A2u. -/
theorem fac_9_2_8 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b2_0)) * (Mof D4hStar.c9_2_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c1_1_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ Eg → B1u. -/
theorem fac_9_2_10 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b2_0)) * (Mof D4hStar.c9_2_10 * Mof b10_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c1_1_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ Eg → B2u. -/
theorem fac_9_2_11 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b2_0)) * (Mof D4hStar.c9_2_11 * Mof b11_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c1_1_2)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ B1g → Eu. -/
theorem fac_9_3_9 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b3_0)) * (Mof D4hStar.c9_3_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c1_2_1)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ B2g → Eu. -/
theorem fac_9_4_9 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b4_0)) * (Mof D4hStar.c9_4_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c1_3_1)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ E1/2g → E1/2u. -/
theorem fac_9_5_12 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b5_0)) * (Mof D4hStar.c9_5_12 * Mof b12_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c1_5_5)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ E1/2g → E3/2u. -/
theorem fac_9_5_13 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b5_0)) * (Mof D4hStar.c9_5_13 * Mof b13_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c1_5_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ E3/2g → E1/2u. -/
theorem fac_9_6_12 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b6_0)) * (Mof D4hStar.c9_6_12 * Mof b12_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c1_6_5)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ E3/2g → E3/2u. -/
theorem fac_9_6_13 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b6_0)) * (Mof D4hStar.c9_6_13 * Mof b13_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c1_6_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ A1u → Eg. -/
theorem fac_9_7_2 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b7_0)) * (Mof D4hStar.c9_7_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c1_4_1)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ A2u → Eg. -/
theorem fac_9_8_2 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b8_0)) * (Mof D4hStar.c9_8_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c1_0_1)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ Eu → A1g. -/
theorem fac_9_9_0 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b9_0)) * (Mof D4hStar.c9_9_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c1_1_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ Eu → A2g. -/
theorem fac_9_9_1 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b9_0)) * (Mof D4hStar.c9_9_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c1_1_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ Eu → B1g. -/
theorem fac_9_9_3 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b9_0)) * (Mof D4hStar.c9_9_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c1_1_2)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ Eu → B2g. -/
theorem fac_9_9_4 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b9_0)) * (Mof D4hStar.c9_9_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c1_1_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ B1u → Eg. -/
theorem fac_9_10_2 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b10_0)) * (Mof D4hStar.c9_10_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c1_3_1)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ B2u → Eg. -/
theorem fac_9_11_2 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b11_0)) * (Mof D4hStar.c9_11_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c1_2_1)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ E1/2u → E1/2g. -/
theorem fac_9_12_5 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b12_0)) * (Mof D4hStar.c9_12_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c1_5_5)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ E1/2u → E3/2g. -/
theorem fac_9_12_6 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b12_0)) * (Mof D4hStar.c9_12_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c1_5_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ E3/2u → E1/2g. -/
theorem fac_9_13_5 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b13_0)) * (Mof D4hStar.c9_13_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c1_6_5)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ E3/2u → E3/2g. -/
theorem fac_9_13_6 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b13_0)) * (Mof D4hStar.c9_13_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c1_6_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1u ⊗ A1g → B1u. -/
theorem fac_10_0_10 :
    (2 : ℤ) • (kr (adj (Mof b10_0)) (adj (Mof b0_0)) * (Mof D4hStar.c10_0_10 * Mof b10_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c3_0_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1u ⊗ A2g → B2u. -/
theorem fac_10_1_11 :
    (2 : ℤ) • (kr (adj (Mof b10_0)) (adj (Mof b1_0)) * (Mof D4hStar.c10_1_11 * Mof b11_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c3_4_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1u ⊗ Eg → Eu. -/
theorem fac_10_2_9 :
    (2 : ℤ) • (kr (adj (Mof b10_0)) (adj (Mof b2_0)) * (Mof D4hStar.c10_2_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c3_1_1)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1u ⊗ B1g → A1u. -/
theorem fac_10_3_7 :
    (2 : ℤ) • (kr (adj (Mof b10_0)) (adj (Mof b3_0)) * (Mof D4hStar.c10_3_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c3_2_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1u ⊗ B2g → A2u. -/
theorem fac_10_4_8 :
    (2 : ℤ) • (kr (adj (Mof b10_0)) (adj (Mof b4_0)) * (Mof D4hStar.c10_4_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c3_3_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1u ⊗ E1/2g → E3/2u. -/
theorem fac_10_5_13 :
    (2 : ℤ) • (kr (adj (Mof b10_0)) (adj (Mof b5_0)) * (Mof D4hStar.c10_5_13 * Mof b13_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c3_5_6)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1u ⊗ E3/2g → E1/2u. -/
theorem fac_10_6_12 :
    (2 : ℤ) • (kr (adj (Mof b10_0)) (adj (Mof b6_0)) * (Mof D4hStar.c10_6_12 * Mof b12_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c3_6_5)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1u ⊗ A1u → B1g. -/
theorem fac_10_7_3 :
    (2 : ℤ) • (kr (adj (Mof b10_0)) (adj (Mof b7_0)) * (Mof D4hStar.c10_7_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c3_4_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1u ⊗ A2u → B2g. -/
theorem fac_10_8_4 :
    (2 : ℤ) • (kr (adj (Mof b10_0)) (adj (Mof b8_0)) * (Mof D4hStar.c10_8_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c3_0_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1u ⊗ Eu → Eg. -/
theorem fac_10_9_2 :
    (2 : ℤ) • (kr (adj (Mof b10_0)) (adj (Mof b9_0)) * (Mof D4hStar.c10_9_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c3_1_1)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1u ⊗ B1u → A1g. -/
theorem fac_10_10_0 :
    (2 : ℤ) • (kr (adj (Mof b10_0)) (adj (Mof b10_0)) * (Mof D4hStar.c10_10_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c3_3_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1u ⊗ B2u → A2g. -/
theorem fac_10_11_1 :
    (2 : ℤ) • (kr (adj (Mof b10_0)) (adj (Mof b11_0)) * (Mof D4hStar.c10_11_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c3_2_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1u ⊗ E1/2u → E3/2g. -/
theorem fac_10_12_6 :
    (2 : ℤ) • (kr (adj (Mof b10_0)) (adj (Mof b12_0)) * (Mof D4hStar.c10_12_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c3_5_6)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1u ⊗ E3/2u → E1/2g. -/
theorem fac_10_13_5 :
    (2 : ℤ) • (kr (adj (Mof b10_0)) (adj (Mof b13_0)) * (Mof D4hStar.c10_13_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c3_6_5)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2u ⊗ A1g → B2u. -/
theorem fac_11_0_11 :
    (2 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b0_0)) * (Mof D4hStar.c11_0_11 * Mof b11_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c2_0_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2u ⊗ A2g → B1u. -/
theorem fac_11_1_10 :
    (2 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b1_0)) * (Mof D4hStar.c11_1_10 * Mof b10_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c2_4_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2u ⊗ Eg → Eu. -/
theorem fac_11_2_9 :
    (2 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b2_0)) * (Mof D4hStar.c11_2_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c2_1_1)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2u ⊗ B1g → A2u. -/
theorem fac_11_3_8 :
    (2 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b3_0)) * (Mof D4hStar.c11_3_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c2_2_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2u ⊗ B2g → A1u. -/
theorem fac_11_4_7 :
    (2 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b4_0)) * (Mof D4hStar.c11_4_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c2_3_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2u ⊗ E1/2g → E3/2u. -/
theorem fac_11_5_13 :
    (2 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b5_0)) * (Mof D4hStar.c11_5_13 * Mof b13_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c2_5_6)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2u ⊗ E3/2g → E1/2u. -/
theorem fac_11_6_12 :
    (2 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b6_0)) * (Mof D4hStar.c11_6_12 * Mof b12_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c2_6_5)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2u ⊗ A1u → B2g. -/
theorem fac_11_7_4 :
    (2 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b7_0)) * (Mof D4hStar.c11_7_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c2_4_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2u ⊗ A2u → B1g. -/
theorem fac_11_8_3 :
    (2 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b8_0)) * (Mof D4hStar.c11_8_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c2_0_2)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2u ⊗ Eu → Eg. -/
theorem fac_11_9_2 :
    (2 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b9_0)) * (Mof D4hStar.c11_9_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c2_1_1)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2u ⊗ B1u → A2g. -/
theorem fac_11_10_1 :
    (2 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b10_0)) * (Mof D4hStar.c11_10_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c2_3_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2u ⊗ B2u → A1g. -/
theorem fac_11_11_0 :
    (2 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b11_0)) * (Mof D4hStar.c11_11_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c2_2_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2u ⊗ E1/2u → E3/2g. -/
theorem fac_11_12_6 :
    (2 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b12_0)) * (Mof D4hStar.c11_12_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c2_5_6)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2u ⊗ E3/2u → E1/2g. -/
theorem fac_11_13_5 :
    (2 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b13_0)) * (Mof D4hStar.c11_13_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c2_6_5)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ A1g → E1/2u. -/
theorem fac_12_0_12 :
    (2 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b0_0)) * (Mof D4hStar.c12_0_12 * Mof b12_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c5_0_5)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ A2g → E1/2u. -/
theorem fac_12_1_12 :
    (2 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b1_0)) * (Mof D4hStar.c12_1_12 * Mof b12_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c5_4_5)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ Eg → E1/2u. -/
theorem fac_12_2_12 :
    (2 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b2_0)) * (Mof D4hStar.c12_2_12 * Mof b12_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c5_1_5)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ Eg → E3/2u. -/
theorem fac_12_2_13 :
    (2 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b2_0)) * (Mof D4hStar.c12_2_13 * Mof b13_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c5_1_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ B1g → E3/2u. -/
theorem fac_12_3_13 :
    (2 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b3_0)) * (Mof D4hStar.c12_3_13 * Mof b13_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c5_2_6)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ B2g → E3/2u. -/
theorem fac_12_4_13 :
    (2 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b4_0)) * (Mof D4hStar.c12_4_13 * Mof b13_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c5_3_6)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ E1/2g → A1u. -/
theorem fac_12_5_7 :
    (2 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b5_0)) * (Mof D4hStar.c12_5_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c5_5_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ E1/2g → A2u. -/
theorem fac_12_5_8 :
    (2 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b5_0)) * (Mof D4hStar.c12_5_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c5_5_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ E1/2g → Eu. -/
theorem fac_12_5_9 :
    (2 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b5_0)) * (Mof D4hStar.c12_5_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c5_5_1)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ E3/2g → Eu. -/
theorem fac_12_6_9 :
    (2 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b6_0)) * (Mof D4hStar.c12_6_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c5_6_1)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ E3/2g → B1u. -/
theorem fac_12_6_10 :
    (2 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b6_0)) * (Mof D4hStar.c12_6_10 * Mof b10_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c5_6_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ E3/2g → B2u. -/
theorem fac_12_6_11 :
    (2 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b6_0)) * (Mof D4hStar.c12_6_11 * Mof b11_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c5_6_2)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ A1u → E1/2g. -/
theorem fac_12_7_5 :
    (2 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b7_0)) * (Mof D4hStar.c12_7_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c5_4_5)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ A2u → E1/2g. -/
theorem fac_12_8_5 :
    (2 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b8_0)) * (Mof D4hStar.c12_8_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c5_0_5)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ Eu → E1/2g. -/
theorem fac_12_9_5 :
    (2 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b9_0)) * (Mof D4hStar.c12_9_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c5_1_5)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ Eu → E3/2g. -/
theorem fac_12_9_6 :
    (2 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b9_0)) * (Mof D4hStar.c12_9_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c5_1_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ B1u → E3/2g. -/
theorem fac_12_10_6 :
    (2 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b10_0)) * (Mof D4hStar.c12_10_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c5_3_6)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ B2u → E3/2g. -/
theorem fac_12_11_6 :
    (2 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b11_0)) * (Mof D4hStar.c12_11_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c5_2_6)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ E1/2u → A1g. -/
theorem fac_12_12_0 :
    (2 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b12_0)) * (Mof D4hStar.c12_12_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c5_5_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ E1/2u → A2g. -/
theorem fac_12_12_1 :
    (2 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b12_0)) * (Mof D4hStar.c12_12_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c5_5_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ E1/2u → Eg. -/
theorem fac_12_12_2 :
    (2 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b12_0)) * (Mof D4hStar.c12_12_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c5_5_1)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ E3/2u → Eg. -/
theorem fac_12_13_2 :
    (2 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b13_0)) * (Mof D4hStar.c12_13_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c5_6_1)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ E3/2u → B1g. -/
theorem fac_12_13_3 :
    (2 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b13_0)) * (Mof D4hStar.c12_13_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c5_6_2)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ E3/2u → B2g. -/
theorem fac_12_13_4 :
    (2 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b13_0)) * (Mof D4hStar.c12_13_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c5_6_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2u ⊗ A1g → E3/2u. -/
theorem fac_13_0_13 :
    (2 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b0_0)) * (Mof D4hStar.c13_0_13 * Mof b13_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c6_0_6)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2u ⊗ A2g → E3/2u. -/
theorem fac_13_1_13 :
    (2 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b1_0)) * (Mof D4hStar.c13_1_13 * Mof b13_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c6_4_6)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2u ⊗ Eg → E1/2u. -/
theorem fac_13_2_12 :
    (2 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b2_0)) * (Mof D4hStar.c13_2_12 * Mof b12_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c6_1_5)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2u ⊗ Eg → E3/2u. -/
theorem fac_13_2_13 :
    (2 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b2_0)) * (Mof D4hStar.c13_2_13 * Mof b13_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c6_1_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2u ⊗ B1g → E1/2u. -/
theorem fac_13_3_12 :
    (2 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b3_0)) * (Mof D4hStar.c13_3_12 * Mof b12_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c6_2_5)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2u ⊗ B2g → E1/2u. -/
theorem fac_13_4_12 :
    (2 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b4_0)) * (Mof D4hStar.c13_4_12 * Mof b12_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c6_3_5)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2u ⊗ E1/2g → Eu. -/
theorem fac_13_5_9 :
    (2 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b5_0)) * (Mof D4hStar.c13_5_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c6_5_1)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2u ⊗ E1/2g → B1u. -/
theorem fac_13_5_10 :
    (2 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b5_0)) * (Mof D4hStar.c13_5_10 * Mof b10_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c6_5_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2u ⊗ E1/2g → B2u. -/
theorem fac_13_5_11 :
    (2 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b5_0)) * (Mof D4hStar.c13_5_11 * Mof b11_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c6_5_2)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2u ⊗ E3/2g → A1u. -/
theorem fac_13_6_7 :
    (2 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b6_0)) * (Mof D4hStar.c13_6_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c6_6_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2u ⊗ E3/2g → A2u. -/
theorem fac_13_6_8 :
    (2 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b6_0)) * (Mof D4hStar.c13_6_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c6_6_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2u ⊗ E3/2g → Eu. -/
theorem fac_13_6_9 :
    (2 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b6_0)) * (Mof D4hStar.c13_6_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c6_6_1)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2u ⊗ A1u → E3/2g. -/
theorem fac_13_7_6 :
    (2 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b7_0)) * (Mof D4hStar.c13_7_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c6_4_6)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2u ⊗ A2u → E3/2g. -/
theorem fac_13_8_6 :
    (2 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b8_0)) * (Mof D4hStar.c13_8_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c6_0_6)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2u ⊗ Eu → E1/2g. -/
theorem fac_13_9_5 :
    (2 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b9_0)) * (Mof D4hStar.c13_9_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c6_1_5)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2u ⊗ Eu → E3/2g. -/
theorem fac_13_9_6 :
    (2 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b9_0)) * (Mof D4hStar.c13_9_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c6_1_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2u ⊗ B1u → E1/2g. -/
theorem fac_13_10_5 :
    (2 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b10_0)) * (Mof D4hStar.c13_10_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c6_3_5)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2u ⊗ B2u → E1/2g. -/
theorem fac_13_11_5 :
    (2 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b11_0)) * (Mof D4hStar.c13_11_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c6_2_5)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2u ⊗ E1/2u → Eg. -/
theorem fac_13_12_2 :
    (2 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b12_0)) * (Mof D4hStar.c13_12_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c6_5_1)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2u ⊗ E1/2u → B1g. -/
theorem fac_13_12_3 :
    (2 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b12_0)) * (Mof D4hStar.c13_12_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c6_5_2)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2u ⊗ E1/2u → B2g. -/
theorem fac_13_12_4 :
    (2 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b12_0)) * (Mof D4hStar.c13_12_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 (-1), C4vStar.c6_5_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2u ⊗ E3/2u → A1g. -/
theorem fac_13_13_0 :
    (2 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b13_0)) * (Mof D4hStar.c13_13_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c6_6_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2u ⊗ E3/2u → A2g. -/
theorem fac_13_13_1 :
    (2 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b13_0)) * (Mof D4hStar.c13_13_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c6_6_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2u ⊗ E3/2u → Eg. -/
theorem fac_13_13_2 :
    (2 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b13_0)) * (Mof D4hStar.c13_13_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 1, C4vStar.c6_6_1)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)

end TabCertQ.BrD4h_C4vStar
