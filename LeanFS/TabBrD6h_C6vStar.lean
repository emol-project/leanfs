import LeanFS.TabBranch
import LeanFS.TabD6hStarData
import LeanFS.TabC6vStarData
import LeanFS.TabBrD2h_C2vStar

/-!
# The branching `D6h* ⊃ C6v*` (table `branch_D6h_C6v_double.json`, generated)

Written by `tools/gen_lean_branch.py`; do not edit. The numbers are those of the table: `emb h` the element of
`D6h*` that is the element `h` of `C6v*`, `b<x>_<a>` the matrix of the branch `a` of irrep `x` times the
scale `1`. Irreps of `D6h*`: `0` = A1g, `1` = A2g, `2` = E1g, `3` = E2g, `4` = B1g, `5` = B2g, `6` = E1/2g, `7` = E3/2g, `8` = E5/2g, `9` = A1u, `10` = A2u, `11` = E1u, `12` = E2u, `13` = B1u, `14` = B2u, `15` = E1/2u, `16` = E3/2u, `17` = E5/2u; of `C6v*`: `0` = A1, `1` = E1, `2` = E2, `3` = B1, `4` = B2, `5` = A2, `6` = E1/2, `7` = E3/2, `8` = E5/2.
* `emb_mul`, `emb_inj` : `emb` is an injective homomorphism;
* `br_<x>` : the branches of irrep `x` intertwine, are isometries, orthogonal to each other, and complete;
* `fac_<x>_<y>_<z>` : each coupling of the group, between the adapted bases, as a combination of the couplings of
  the subgroup; the numbers are the factors of the table times `1`.
(It imports `TabBrD2h_C2vStar` only so that the tables are built one after another.)
-/

namespace TabCertQ.BrD6h_C6vStar

open TabCertQ

set_option maxRecDepth 100000

def embT : BT ℕ := BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.lf (0)) (BT.lf (34))) (BT.lf (42))) (BT.nd (BT.nd (BT.lf (43)) (BT.lf (20))) (BT.lf (41)))) (BT.nd (BT.nd (BT.nd (BT.lf (38)) (BT.lf (45))) (BT.lf (28))) (BT.nd (BT.nd (BT.lf (6)) (BT.lf (22))) (BT.lf (36))))) (BT.nd (BT.nd (BT.nd (BT.nd (BT.lf (1)) (BT.lf (26))) (BT.lf (9))) (BT.nd (BT.nd (BT.lf (32)) (BT.lf (29))) (BT.lf (13)))) (BT.nd (BT.nd (BT.nd (BT.lf (3)) (BT.lf (40))) (BT.lf (11))) (BT.nd (BT.nd (BT.lf (7)) (BT.lf (23))) (BT.lf (15)))))

def emb (h : Fin 24) : Fin 48 := ⟨embT.get h % 48, Nat.mod_lt _ (by decide)⟩

theorem emb_ok : embCheck D6hStar.mul C6vStar.mul emb = true := by decide +kernel
theorem emb_mul : ∀ g h, emb (C6vStar.mul g h) = D6hStar.mul (emb g) (emb h) := emb_mul_of_check emb_ok
theorem emb_inj : Function.Injective emb := emb_inj_of_check emb_ok

/-- A1g ⊃ A1. -/
def b0_0 : MV 1 1 := ![![t 0 1]]
/-- A2g ⊃ A2. -/
def b1_0 : MV 1 1 := ![![t 0 1]]
/-- E1g ⊃ E1. -/
def b2_0 : MV 2 2 := ![![V.z, t 0 (-1)], ![t 0 1, V.z]]
/-- E2g ⊃ E2. -/
def b3_0 : MV 2 2 := ![![t 0 1, V.z], ![V.z, t 0 1]]
/-- B1g ⊃ B2. -/
def b4_0 : MV 1 1 := ![![t 0 1]]
/-- B2g ⊃ B1. -/
def b5_0 : MV 1 1 := ![![t 0 1]]
/-- E1/2g ⊃ E1/2. -/
def b6_0 : MV 2 2 := ![![t 0 1, V.z], ![V.z, t 0 1]]
/-- E3/2g ⊃ E3/2. -/
def b7_0 : MV 2 2 := ![![t 0 1, V.z], ![V.z, t 0 1]]
/-- E5/2g ⊃ E5/2. -/
def b8_0 : MV 2 2 := ![![t 0 1, V.z], ![V.z, t 0 1]]
/-- A1u ⊃ A2. -/
def b9_0 : MV 1 1 := ![![t 0 1]]
/-- A2u ⊃ A1. -/
def b10_0 : MV 1 1 := ![![t 0 1]]
/-- E1u ⊃ E1. -/
def b11_0 : MV 2 2 := ![![t 0 1, V.z], ![V.z, t 0 1]]
/-- E2u ⊃ E2. -/
def b12_0 : MV 2 2 := ![![V.z, t 0 (-1)], ![t 0 1, V.z]]
/-- B1u ⊃ B1. -/
def b13_0 : MV 1 1 := ![![t 0 1]]
/-- B2u ⊃ B2. -/
def b14_0 : MV 1 1 := ![![t 0 1]]
/-- E1/2u ⊃ E1/2. -/
def b15_0 : MV 2 2 := ![![t 8 1, V.z], ![V.z, t 8 (-1)]]
/-- E3/2u ⊃ E3/2. -/
def b16_0 : MV 2 2 := ![![t 8 1, V.z], ![V.z, t 8 (-1)]]
/-- E5/2u ⊃ E5/2. -/
def b17_0 : MV 2 2 := ![![t 8 1, V.z], ![V.z, t 8 (-1)]]

theorem br_0 :
    (∀ h, (2 : ℤ) • (Mof (D6hStar.r0 (emb h)) * Mof b0_0) = (2 : ℤ) • (Mof b0_0 * Mof (C6vStar.r0 h))) ∧
    adj (Mof b0_0) * Mof b0_0 = (1 : ℤ) • 1 ∧
    Mof b0_0 * adj (Mof b0_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b0_0 (adjW b0_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_1 :
    (∀ h, (2 : ℤ) • (Mof (D6hStar.r1 (emb h)) * Mof b1_0) = (2 : ℤ) • (Mof b1_0 * Mof (C6vStar.r5 h))) ∧
    adj (Mof b1_0) * Mof b1_0 = (1 : ℤ) • 1 ∧
    Mof b1_0 * adj (Mof b1_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b1_0 (adjW b1_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_2 :
    (∀ h, (2 : ℤ) • (Mof (D6hStar.r2 (emb h)) * Mof b2_0) = (2 : ℤ) • (Mof b2_0 * Mof (C6vStar.r1 h))) ∧
    adj (Mof b2_0) * Mof b2_0 = (1 : ℤ) • 1 ∧
    Mof b2_0 * adj (Mof b2_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b2_0 (adjW b2_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_3 :
    (∀ h, (2 : ℤ) • (Mof (D6hStar.r3 (emb h)) * Mof b3_0) = (2 : ℤ) • (Mof b3_0 * Mof (C6vStar.r2 h))) ∧
    adj (Mof b3_0) * Mof b3_0 = (1 : ℤ) • 1 ∧
    Mof b3_0 * adj (Mof b3_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b3_0 (adjW b3_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_4 :
    (∀ h, (2 : ℤ) • (Mof (D6hStar.r4 (emb h)) * Mof b4_0) = (2 : ℤ) • (Mof b4_0 * Mof (C6vStar.r4 h))) ∧
    adj (Mof b4_0) * Mof b4_0 = (1 : ℤ) • 1 ∧
    Mof b4_0 * adj (Mof b4_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b4_0 (adjW b4_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_5 :
    (∀ h, (2 : ℤ) • (Mof (D6hStar.r5 (emb h)) * Mof b5_0) = (2 : ℤ) • (Mof b5_0 * Mof (C6vStar.r3 h))) ∧
    adj (Mof b5_0) * Mof b5_0 = (1 : ℤ) • 1 ∧
    Mof b5_0 * adj (Mof b5_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b5_0 (adjW b5_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_6 :
    (∀ h, (2 : ℤ) • (Mof (D6hStar.r6 (emb h)) * Mof b6_0) = (2 : ℤ) • (Mof b6_0 * Mof (C6vStar.r6 h))) ∧
    adj (Mof b6_0) * Mof b6_0 = (1 : ℤ) • 1 ∧
    Mof b6_0 * adj (Mof b6_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b6_0 (adjW b6_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_7 :
    (∀ h, (2 : ℤ) • (Mof (D6hStar.r7 (emb h)) * Mof b7_0) = (2 : ℤ) • (Mof b7_0 * Mof (C6vStar.r7 h))) ∧
    adj (Mof b7_0) * Mof b7_0 = (1 : ℤ) • 1 ∧
    Mof b7_0 * adj (Mof b7_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b7_0 (adjW b7_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_8 :
    (∀ h, (2 : ℤ) • (Mof (D6hStar.r8 (emb h)) * Mof b8_0) = (2 : ℤ) • (Mof b8_0 * Mof (C6vStar.r8 h))) ∧
    adj (Mof b8_0) * Mof b8_0 = (1 : ℤ) • 1 ∧
    Mof b8_0 * adj (Mof b8_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b8_0 (adjW b8_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_9 :
    (∀ h, (2 : ℤ) • (Mof (D6hStar.r9 (emb h)) * Mof b9_0) = (2 : ℤ) • (Mof b9_0 * Mof (C6vStar.r5 h))) ∧
    adj (Mof b9_0) * Mof b9_0 = (1 : ℤ) • 1 ∧
    Mof b9_0 * adj (Mof b9_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b9_0 (adjW b9_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_10 :
    (∀ h, (2 : ℤ) • (Mof (D6hStar.r10 (emb h)) * Mof b10_0) = (2 : ℤ) • (Mof b10_0 * Mof (C6vStar.r0 h))) ∧
    adj (Mof b10_0) * Mof b10_0 = (1 : ℤ) • 1 ∧
    Mof b10_0 * adj (Mof b10_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b10_0 (adjW b10_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_11 :
    (∀ h, (2 : ℤ) • (Mof (D6hStar.r11 (emb h)) * Mof b11_0) = (2 : ℤ) • (Mof b11_0 * Mof (C6vStar.r1 h))) ∧
    adj (Mof b11_0) * Mof b11_0 = (1 : ℤ) • 1 ∧
    Mof b11_0 * adj (Mof b11_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b11_0 (adjW b11_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_12 :
    (∀ h, (2 : ℤ) • (Mof (D6hStar.r12 (emb h)) * Mof b12_0) = (2 : ℤ) • (Mof b12_0 * Mof (C6vStar.r2 h))) ∧
    adj (Mof b12_0) * Mof b12_0 = (1 : ℤ) • 1 ∧
    Mof b12_0 * adj (Mof b12_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b12_0 (adjW b12_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_13 :
    (∀ h, (2 : ℤ) • (Mof (D6hStar.r13 (emb h)) * Mof b13_0) = (2 : ℤ) • (Mof b13_0 * Mof (C6vStar.r3 h))) ∧
    adj (Mof b13_0) * Mof b13_0 = (1 : ℤ) • 1 ∧
    Mof b13_0 * adj (Mof b13_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b13_0 (adjW b13_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_14 :
    (∀ h, (2 : ℤ) • (Mof (D6hStar.r14 (emb h)) * Mof b14_0) = (2 : ℤ) • (Mof b14_0 * Mof (C6vStar.r4 h))) ∧
    adj (Mof b14_0) * Mof b14_0 = (1 : ℤ) • 1 ∧
    Mof b14_0 * adj (Mof b14_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b14_0 (adjW b14_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_15 :
    (∀ h, (2 : ℤ) • (Mof (D6hStar.r15 (emb h)) * Mof b15_0) = (2 : ℤ) • (Mof b15_0 * Mof (C6vStar.r6 h))) ∧
    adj (Mof b15_0) * Mof b15_0 = (1 : ℤ) • 1 ∧
    Mof b15_0 * adj (Mof b15_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b15_0 (adjW b15_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_16 :
    (∀ h, (2 : ℤ) • (Mof (D6hStar.r16 (emb h)) * Mof b16_0) = (2 : ℤ) • (Mof b16_0 * Mof (C6vStar.r7 h))) ∧
    adj (Mof b16_0) * Mof b16_0 = (1 : ℤ) • 1 ∧
    Mof b16_0 * adj (Mof b16_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b16_0 (adjW b16_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_17 :
    (∀ h, (2 : ℤ) • (Mof (D6hStar.r17 (emb h)) * Mof b17_0) = (2 : ℤ) • (Mof b17_0 * Mof (C6vStar.r8 h))) ∧
    adj (Mof b17_0) * Mof b17_0 = (1 : ℤ) • 1 ∧
    Mof b17_0 * adj (Mof b17_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b17_0 (adjW b17_0)) (B := scW 1 oneW) (by decide +kernel)⟩

/-- A1g ⊗ A1g → A1g. -/
theorem fac_0_0_0 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b0_0)) * (Mof D6hStar.c0_0_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1g ⊗ A2g → A2g. -/
theorem fac_0_1_1 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b1_0)) * (Mof D6hStar.c0_1_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c0_5_5)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1g ⊗ E1g → E1g. -/
theorem fac_0_2_2 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b2_0)) * (Mof D6hStar.c0_2_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c0_1_1)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1g ⊗ E2g → E2g. -/
theorem fac_0_3_3 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b3_0)) * (Mof D6hStar.c0_3_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c0_2_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1g ⊗ B1g → B1g. -/
theorem fac_0_4_4 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b4_0)) * (Mof D6hStar.c0_4_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c0_4_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1g ⊗ B2g → B2g. -/
theorem fac_0_5_5 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b5_0)) * (Mof D6hStar.c0_5_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c0_3_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1g ⊗ E1/2g → E1/2g. -/
theorem fac_0_6_6 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b6_0)) * (Mof D6hStar.c0_6_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c0_6_6)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1g ⊗ E3/2g → E3/2g. -/
theorem fac_0_7_7 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b7_0)) * (Mof D6hStar.c0_7_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c0_7_7)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1g ⊗ E5/2g → E5/2g. -/
theorem fac_0_8_8 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b8_0)) * (Mof D6hStar.c0_8_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c0_8_8)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1g ⊗ A1u → A1u. -/
theorem fac_0_9_9 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b9_0)) * (Mof D6hStar.c0_9_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c0_5_5)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1g ⊗ A2u → A2u. -/
theorem fac_0_10_10 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b10_0)) * (Mof D6hStar.c0_10_10 * Mof b10_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1g ⊗ E1u → E1u. -/
theorem fac_0_11_11 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b11_0)) * (Mof D6hStar.c0_11_11 * Mof b11_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c0_1_1)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1g ⊗ E2u → E2u. -/
theorem fac_0_12_12 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b12_0)) * (Mof D6hStar.c0_12_12 * Mof b12_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c0_2_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1g ⊗ B1u → B1u. -/
theorem fac_0_13_13 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b13_0)) * (Mof D6hStar.c0_13_13 * Mof b13_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c0_3_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1g ⊗ B2u → B2u. -/
theorem fac_0_14_14 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b14_0)) * (Mof D6hStar.c0_14_14 * Mof b14_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c0_4_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1g ⊗ E1/2u → E1/2u. -/
theorem fac_0_15_15 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b15_0)) * (Mof D6hStar.c0_15_15 * Mof b15_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c0_6_6)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1g ⊗ E3/2u → E3/2u. -/
theorem fac_0_16_16 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b16_0)) * (Mof D6hStar.c0_16_16 * Mof b16_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c0_7_7)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1g ⊗ E5/2u → E5/2u. -/
theorem fac_0_17_17 :
    (2 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b17_0)) * (Mof D6hStar.c0_17_17 * Mof b17_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c0_8_8)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ A1g → A2g. -/
theorem fac_1_0_1 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b0_0)) * (Mof D6hStar.c1_0_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c5_0_5)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ A2g → A1g. -/
theorem fac_1_1_0 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof D6hStar.c1_1_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c5_5_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ E1g → E1g. -/
theorem fac_1_2_2 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b2_0)) * (Mof D6hStar.c1_2_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c5_1_1)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ E2g → E2g. -/
theorem fac_1_3_3 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b3_0)) * (Mof D6hStar.c1_3_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c5_2_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ B1g → B2g. -/
theorem fac_1_4_5 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b4_0)) * (Mof D6hStar.c1_4_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c5_4_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ B2g → B1g. -/
theorem fac_1_5_4 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b5_0)) * (Mof D6hStar.c1_5_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c5_3_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ E1/2g → E1/2g. -/
theorem fac_1_6_6 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b6_0)) * (Mof D6hStar.c1_6_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c5_6_6)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ E3/2g → E3/2g. -/
theorem fac_1_7_7 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b7_0)) * (Mof D6hStar.c1_7_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c5_7_7)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ E5/2g → E5/2g. -/
theorem fac_1_8_8 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b8_0)) * (Mof D6hStar.c1_8_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c5_8_8)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ A1u → A2u. -/
theorem fac_1_9_10 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b9_0)) * (Mof D6hStar.c1_9_10 * Mof b10_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c5_5_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ A2u → A1u. -/
theorem fac_1_10_9 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b10_0)) * (Mof D6hStar.c1_10_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c5_0_5)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ E1u → E1u. -/
theorem fac_1_11_11 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b11_0)) * (Mof D6hStar.c1_11_11 * Mof b11_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c5_1_1)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ E2u → E2u. -/
theorem fac_1_12_12 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b12_0)) * (Mof D6hStar.c1_12_12 * Mof b12_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c5_2_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ B1u → B2u. -/
theorem fac_1_13_14 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b13_0)) * (Mof D6hStar.c1_13_14 * Mof b14_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c5_3_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ B2u → B1u. -/
theorem fac_1_14_13 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b14_0)) * (Mof D6hStar.c1_14_13 * Mof b13_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c5_4_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ E1/2u → E1/2u. -/
theorem fac_1_15_15 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b15_0)) * (Mof D6hStar.c1_15_15 * Mof b15_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c5_6_6)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ E3/2u → E3/2u. -/
theorem fac_1_16_16 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b16_0)) * (Mof D6hStar.c1_16_16 * Mof b16_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c5_7_7)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ E5/2u → E5/2u. -/
theorem fac_1_17_17 :
    (2 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b17_0)) * (Mof D6hStar.c1_17_17 * Mof b17_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c5_8_8)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1g ⊗ A1g → E1g. -/
theorem fac_2_0_2 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b0_0)) * (Mof D6hStar.c2_0_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c1_0_1)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1g ⊗ A2g → E1g. -/
theorem fac_2_1_2 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_0)) * (Mof D6hStar.c2_1_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c1_5_1)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1g ⊗ E1g → A1g. -/
theorem fac_2_2_0 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_0)) * (Mof D6hStar.c2_2_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c1_1_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1g ⊗ E1g → A2g. -/
theorem fac_2_2_1 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_0)) * (Mof D6hStar.c2_2_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c1_1_5)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1g ⊗ E1g → E2g. -/
theorem fac_2_2_3 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_0)) * (Mof D6hStar.c2_2_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c1_1_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1g ⊗ E2g → E1g. -/
theorem fac_2_3_2 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b3_0)) * (Mof D6hStar.c2_3_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c1_2_1)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1g ⊗ E2g → B1g. -/
theorem fac_2_3_4 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b3_0)) * (Mof D6hStar.c2_3_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c1_2_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1g ⊗ E2g → B2g. -/
theorem fac_2_3_5 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b3_0)) * (Mof D6hStar.c2_3_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c1_2_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1g ⊗ B1g → E2g. -/
theorem fac_2_4_3 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b4_0)) * (Mof D6hStar.c2_4_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c1_4_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1g ⊗ B2g → E2g. -/
theorem fac_2_5_3 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b5_0)) * (Mof D6hStar.c2_5_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c1_3_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1g ⊗ E1/2g → E1/2g. -/
theorem fac_2_6_6 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b6_0)) * (Mof D6hStar.c2_6_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c1_6_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1g ⊗ E1/2g → E3/2g. -/
theorem fac_2_6_7 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b6_0)) * (Mof D6hStar.c2_6_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c1_6_7)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1g ⊗ E3/2g → E1/2g. -/
theorem fac_2_7_6 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b7_0)) * (Mof D6hStar.c2_7_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c1_7_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1g ⊗ E3/2g → E5/2g. -/
theorem fac_2_7_8 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b7_0)) * (Mof D6hStar.c2_7_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c1_7_8)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1g ⊗ E5/2g → E3/2g. -/
theorem fac_2_8_7 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b8_0)) * (Mof D6hStar.c2_8_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c1_8_7)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1g ⊗ E5/2g → E5/2g. -/
theorem fac_2_8_8 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b8_0)) * (Mof D6hStar.c2_8_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c1_8_8)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1g ⊗ A1u → E1u. -/
theorem fac_2_9_11 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b9_0)) * (Mof D6hStar.c2_9_11 * Mof b11_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c1_5_1)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1g ⊗ A2u → E1u. -/
theorem fac_2_10_11 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b10_0)) * (Mof D6hStar.c2_10_11 * Mof b11_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c1_0_1)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1g ⊗ E1u → A1u. -/
theorem fac_2_11_9 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b11_0)) * (Mof D6hStar.c2_11_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c1_1_5)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1g ⊗ E1u → A2u. -/
theorem fac_2_11_10 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b11_0)) * (Mof D6hStar.c2_11_10 * Mof b10_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c1_1_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1g ⊗ E1u → E2u. -/
theorem fac_2_11_12 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b11_0)) * (Mof D6hStar.c2_11_12 * Mof b12_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c1_1_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1g ⊗ E2u → E1u. -/
theorem fac_2_12_11 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b12_0)) * (Mof D6hStar.c2_12_11 * Mof b11_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c1_2_1)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1g ⊗ E2u → B1u. -/
theorem fac_2_12_13 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b12_0)) * (Mof D6hStar.c2_12_13 * Mof b13_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c1_2_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1g ⊗ E2u → B2u. -/
theorem fac_2_12_14 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b12_0)) * (Mof D6hStar.c2_12_14 * Mof b14_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c1_2_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1g ⊗ B1u → E2u. -/
theorem fac_2_13_12 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b13_0)) * (Mof D6hStar.c2_13_12 * Mof b12_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c1_3_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1g ⊗ B2u → E2u. -/
theorem fac_2_14_12 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b14_0)) * (Mof D6hStar.c2_14_12 * Mof b12_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c1_4_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1g ⊗ E1/2u → E1/2u. -/
theorem fac_2_15_15 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b15_0)) * (Mof D6hStar.c2_15_15 * Mof b15_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c1_6_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1g ⊗ E1/2u → E3/2u. -/
theorem fac_2_15_16 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b15_0)) * (Mof D6hStar.c2_15_16 * Mof b16_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c1_6_7)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1g ⊗ E3/2u → E1/2u. -/
theorem fac_2_16_15 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b16_0)) * (Mof D6hStar.c2_16_15 * Mof b15_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c1_7_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1g ⊗ E3/2u → E5/2u. -/
theorem fac_2_16_17 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b16_0)) * (Mof D6hStar.c2_16_17 * Mof b17_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c1_7_8)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1g ⊗ E5/2u → E3/2u. -/
theorem fac_2_17_16 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b17_0)) * (Mof D6hStar.c2_17_16 * Mof b16_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c1_8_7)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1g ⊗ E5/2u → E5/2u. -/
theorem fac_2_17_17 :
    (2 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b17_0)) * (Mof D6hStar.c2_17_17 * Mof b17_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c1_8_8)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E2g ⊗ A1g → E2g. -/
theorem fac_3_0_3 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b0_0)) * (Mof D6hStar.c3_0_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c2_0_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E2g ⊗ A2g → E2g. -/
theorem fac_3_1_3 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_0)) * (Mof D6hStar.c3_1_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c2_5_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E2g ⊗ E1g → E1g. -/
theorem fac_3_2_2 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b2_0)) * (Mof D6hStar.c3_2_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c2_1_1)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E2g ⊗ E1g → B1g. -/
theorem fac_3_2_4 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b2_0)) * (Mof D6hStar.c3_2_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c2_1_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E2g ⊗ E1g → B2g. -/
theorem fac_3_2_5 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b2_0)) * (Mof D6hStar.c3_2_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c2_1_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E2g ⊗ E2g → A1g. -/
theorem fac_3_3_0 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_0)) * (Mof D6hStar.c3_3_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c2_2_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E2g ⊗ E2g → A2g. -/
theorem fac_3_3_1 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_0)) * (Mof D6hStar.c3_3_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c2_2_5)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E2g ⊗ E2g → E2g. -/
theorem fac_3_3_3 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_0)) * (Mof D6hStar.c3_3_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c2_2_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E2g ⊗ B1g → E1g. -/
theorem fac_3_4_2 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b4_0)) * (Mof D6hStar.c3_4_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c2_4_1)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E2g ⊗ B2g → E1g. -/
theorem fac_3_5_2 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b5_0)) * (Mof D6hStar.c3_5_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c2_3_1)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E2g ⊗ E1/2g → E3/2g. -/
theorem fac_3_6_7 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b6_0)) * (Mof D6hStar.c3_6_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c2_6_7)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E2g ⊗ E1/2g → E5/2g. -/
theorem fac_3_6_8 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b6_0)) * (Mof D6hStar.c3_6_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c2_6_8)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E2g ⊗ E3/2g → E1/2g. -/
theorem fac_3_7_6 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b7_0)) * (Mof D6hStar.c3_7_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c2_7_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E2g ⊗ E3/2g → E5/2g. -/
theorem fac_3_7_8 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b7_0)) * (Mof D6hStar.c3_7_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c2_7_8)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E2g ⊗ E5/2g → E1/2g. -/
theorem fac_3_8_6 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b8_0)) * (Mof D6hStar.c3_8_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c2_8_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E2g ⊗ E5/2g → E3/2g. -/
theorem fac_3_8_7 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b8_0)) * (Mof D6hStar.c3_8_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c2_8_7)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E2g ⊗ A1u → E2u. -/
theorem fac_3_9_12 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b9_0)) * (Mof D6hStar.c3_9_12 * Mof b12_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c2_5_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E2g ⊗ A2u → E2u. -/
theorem fac_3_10_12 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b10_0)) * (Mof D6hStar.c3_10_12 * Mof b12_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c2_0_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E2g ⊗ E1u → E1u. -/
theorem fac_3_11_11 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b11_0)) * (Mof D6hStar.c3_11_11 * Mof b11_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c2_1_1)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E2g ⊗ E1u → B1u. -/
theorem fac_3_11_13 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b11_0)) * (Mof D6hStar.c3_11_13 * Mof b13_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c2_1_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E2g ⊗ E1u → B2u. -/
theorem fac_3_11_14 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b11_0)) * (Mof D6hStar.c3_11_14 * Mof b14_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c2_1_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E2g ⊗ E2u → A1u. -/
theorem fac_3_12_9 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b12_0)) * (Mof D6hStar.c3_12_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c2_2_5)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E2g ⊗ E2u → A2u. -/
theorem fac_3_12_10 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b12_0)) * (Mof D6hStar.c3_12_10 * Mof b10_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c2_2_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E2g ⊗ E2u → E2u. -/
theorem fac_3_12_12 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b12_0)) * (Mof D6hStar.c3_12_12 * Mof b12_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c2_2_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E2g ⊗ B1u → E1u. -/
theorem fac_3_13_11 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b13_0)) * (Mof D6hStar.c3_13_11 * Mof b11_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c2_3_1)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E2g ⊗ B2u → E1u. -/
theorem fac_3_14_11 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b14_0)) * (Mof D6hStar.c3_14_11 * Mof b11_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c2_4_1)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E2g ⊗ E1/2u → E3/2u. -/
theorem fac_3_15_16 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b15_0)) * (Mof D6hStar.c3_15_16 * Mof b16_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c2_6_7)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E2g ⊗ E1/2u → E5/2u. -/
theorem fac_3_15_17 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b15_0)) * (Mof D6hStar.c3_15_17 * Mof b17_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c2_6_8)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E2g ⊗ E3/2u → E1/2u. -/
theorem fac_3_16_15 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b16_0)) * (Mof D6hStar.c3_16_15 * Mof b15_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c2_7_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E2g ⊗ E3/2u → E5/2u. -/
theorem fac_3_16_17 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b16_0)) * (Mof D6hStar.c3_16_17 * Mof b17_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c2_7_8)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E2g ⊗ E5/2u → E1/2u. -/
theorem fac_3_17_15 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b17_0)) * (Mof D6hStar.c3_17_15 * Mof b15_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c2_8_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E2g ⊗ E5/2u → E3/2u. -/
theorem fac_3_17_16 :
    (2 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b17_0)) * (Mof D6hStar.c3_17_16 * Mof b16_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c2_8_7)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1g ⊗ A1g → B1g. -/
theorem fac_4_0_4 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b0_0)) * (Mof D6hStar.c4_0_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c4_0_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1g ⊗ A2g → B2g. -/
theorem fac_4_1_5 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b1_0)) * (Mof D6hStar.c4_1_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c4_5_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1g ⊗ E1g → E2g. -/
theorem fac_4_2_3 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b2_0)) * (Mof D6hStar.c4_2_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c4_1_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1g ⊗ E2g → E1g. -/
theorem fac_4_3_2 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b3_0)) * (Mof D6hStar.c4_3_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c4_2_1)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1g ⊗ B1g → A1g. -/
theorem fac_4_4_0 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b4_0)) * (Mof D6hStar.c4_4_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c4_4_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1g ⊗ B2g → A2g. -/
theorem fac_4_5_1 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b5_0)) * (Mof D6hStar.c4_5_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c4_3_5)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1g ⊗ E1/2g → E5/2g. -/
theorem fac_4_6_8 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b6_0)) * (Mof D6hStar.c4_6_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c4_6_8)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1g ⊗ E3/2g → E3/2g. -/
theorem fac_4_7_7 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b7_0)) * (Mof D6hStar.c4_7_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c4_7_7)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1g ⊗ E5/2g → E1/2g. -/
theorem fac_4_8_6 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b8_0)) * (Mof D6hStar.c4_8_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c4_8_6)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1g ⊗ A1u → B1u. -/
theorem fac_4_9_13 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b9_0)) * (Mof D6hStar.c4_9_13 * Mof b13_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c4_5_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1g ⊗ A2u → B2u. -/
theorem fac_4_10_14 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b10_0)) * (Mof D6hStar.c4_10_14 * Mof b14_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c4_0_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1g ⊗ E1u → E2u. -/
theorem fac_4_11_12 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b11_0)) * (Mof D6hStar.c4_11_12 * Mof b12_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c4_1_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1g ⊗ E2u → E1u. -/
theorem fac_4_12_11 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b12_0)) * (Mof D6hStar.c4_12_11 * Mof b11_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c4_2_1)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1g ⊗ B1u → A1u. -/
theorem fac_4_13_9 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b13_0)) * (Mof D6hStar.c4_13_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c4_3_5)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1g ⊗ B2u → A2u. -/
theorem fac_4_14_10 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b14_0)) * (Mof D6hStar.c4_14_10 * Mof b10_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c4_4_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1g ⊗ E1/2u → E5/2u. -/
theorem fac_4_15_17 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b15_0)) * (Mof D6hStar.c4_15_17 * Mof b17_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c4_6_8)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1g ⊗ E3/2u → E3/2u. -/
theorem fac_4_16_16 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b16_0)) * (Mof D6hStar.c4_16_16 * Mof b16_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c4_7_7)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1g ⊗ E5/2u → E1/2u. -/
theorem fac_4_17_15 :
    (2 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b17_0)) * (Mof D6hStar.c4_17_15 * Mof b15_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c4_8_6)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2g ⊗ A1g → B2g. -/
theorem fac_5_0_5 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b0_0)) * (Mof D6hStar.c5_0_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c3_0_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2g ⊗ A2g → B1g. -/
theorem fac_5_1_4 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b1_0)) * (Mof D6hStar.c5_1_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c3_5_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2g ⊗ E1g → E2g. -/
theorem fac_5_2_3 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b2_0)) * (Mof D6hStar.c5_2_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c3_1_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2g ⊗ E2g → E1g. -/
theorem fac_5_3_2 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b3_0)) * (Mof D6hStar.c5_3_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c3_2_1)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2g ⊗ B1g → A2g. -/
theorem fac_5_4_1 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b4_0)) * (Mof D6hStar.c5_4_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c3_4_5)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2g ⊗ B2g → A1g. -/
theorem fac_5_5_0 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b5_0)) * (Mof D6hStar.c5_5_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c3_3_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2g ⊗ E1/2g → E5/2g. -/
theorem fac_5_6_8 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b6_0)) * (Mof D6hStar.c5_6_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c3_6_8)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2g ⊗ E3/2g → E3/2g. -/
theorem fac_5_7_7 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b7_0)) * (Mof D6hStar.c5_7_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c3_7_7)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2g ⊗ E5/2g → E1/2g. -/
theorem fac_5_8_6 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b8_0)) * (Mof D6hStar.c5_8_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c3_8_6)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2g ⊗ A1u → B2u. -/
theorem fac_5_9_14 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b9_0)) * (Mof D6hStar.c5_9_14 * Mof b14_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c3_5_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2g ⊗ A2u → B1u. -/
theorem fac_5_10_13 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b10_0)) * (Mof D6hStar.c5_10_13 * Mof b13_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c3_0_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2g ⊗ E1u → E2u. -/
theorem fac_5_11_12 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b11_0)) * (Mof D6hStar.c5_11_12 * Mof b12_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c3_1_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2g ⊗ E2u → E1u. -/
theorem fac_5_12_11 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b12_0)) * (Mof D6hStar.c5_12_11 * Mof b11_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c3_2_1)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2g ⊗ B1u → A2u. -/
theorem fac_5_13_10 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b13_0)) * (Mof D6hStar.c5_13_10 * Mof b10_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c3_3_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2g ⊗ B2u → A1u. -/
theorem fac_5_14_9 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b14_0)) * (Mof D6hStar.c5_14_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c3_4_5)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2g ⊗ E1/2u → E5/2u. -/
theorem fac_5_15_17 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b15_0)) * (Mof D6hStar.c5_15_17 * Mof b17_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c3_6_8)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2g ⊗ E3/2u → E3/2u. -/
theorem fac_5_16_16 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b16_0)) * (Mof D6hStar.c5_16_16 * Mof b16_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c3_7_7)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2g ⊗ E5/2u → E1/2u. -/
theorem fac_5_17_15 :
    (2 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b17_0)) * (Mof D6hStar.c5_17_15 * Mof b15_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c3_8_6)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ A1g → E1/2g. -/
theorem fac_6_0_6 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b0_0)) * (Mof D6hStar.c6_0_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c6_0_6)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ A2g → E1/2g. -/
theorem fac_6_1_6 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b1_0)) * (Mof D6hStar.c6_1_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c6_5_6)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ E1g → E1/2g. -/
theorem fac_6_2_6 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b2_0)) * (Mof D6hStar.c6_2_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c6_1_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ E1g → E3/2g. -/
theorem fac_6_2_7 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b2_0)) * (Mof D6hStar.c6_2_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c6_1_7)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ E2g → E3/2g. -/
theorem fac_6_3_7 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b3_0)) * (Mof D6hStar.c6_3_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c6_2_7)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ E2g → E5/2g. -/
theorem fac_6_3_8 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b3_0)) * (Mof D6hStar.c6_3_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c6_2_8)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ B1g → E5/2g. -/
theorem fac_6_4_8 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b4_0)) * (Mof D6hStar.c6_4_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c6_4_8)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ B2g → E5/2g. -/
theorem fac_6_5_8 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b5_0)) * (Mof D6hStar.c6_5_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c6_3_8)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ E1/2g → A1g. -/
theorem fac_6_6_0 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b6_0)) * (Mof D6hStar.c6_6_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c6_6_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ E1/2g → A2g. -/
theorem fac_6_6_1 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b6_0)) * (Mof D6hStar.c6_6_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c6_6_5)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ E1/2g → E1g. -/
theorem fac_6_6_2 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b6_0)) * (Mof D6hStar.c6_6_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c6_6_1)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ E3/2g → E1g. -/
theorem fac_6_7_2 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b7_0)) * (Mof D6hStar.c6_7_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c6_7_1)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ E3/2g → E2g. -/
theorem fac_6_7_3 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b7_0)) * (Mof D6hStar.c6_7_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c6_7_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ E5/2g → E2g. -/
theorem fac_6_8_3 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b8_0)) * (Mof D6hStar.c6_8_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c6_8_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ E5/2g → B1g. -/
theorem fac_6_8_4 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b8_0)) * (Mof D6hStar.c6_8_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c6_8_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ E5/2g → B2g. -/
theorem fac_6_8_5 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b8_0)) * (Mof D6hStar.c6_8_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c6_8_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ A1u → E1/2u. -/
theorem fac_6_9_15 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b9_0)) * (Mof D6hStar.c6_9_15 * Mof b15_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c6_5_6)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ A2u → E1/2u. -/
theorem fac_6_10_15 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b10_0)) * (Mof D6hStar.c6_10_15 * Mof b15_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c6_0_6)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ E1u → E1/2u. -/
theorem fac_6_11_15 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b11_0)) * (Mof D6hStar.c6_11_15 * Mof b15_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c6_1_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ E1u → E3/2u. -/
theorem fac_6_11_16 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b11_0)) * (Mof D6hStar.c6_11_16 * Mof b16_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c6_1_7)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ E2u → E3/2u. -/
theorem fac_6_12_16 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b12_0)) * (Mof D6hStar.c6_12_16 * Mof b16_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c6_2_7)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ E2u → E5/2u. -/
theorem fac_6_12_17 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b12_0)) * (Mof D6hStar.c6_12_17 * Mof b17_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c6_2_8)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ B1u → E5/2u. -/
theorem fac_6_13_17 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b13_0)) * (Mof D6hStar.c6_13_17 * Mof b17_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c6_3_8)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ B2u → E5/2u. -/
theorem fac_6_14_17 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b14_0)) * (Mof D6hStar.c6_14_17 * Mof b17_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c6_4_8)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ E1/2u → A1u. -/
theorem fac_6_15_9 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b15_0)) * (Mof D6hStar.c6_15_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c6_6_5)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ E1/2u → A2u. -/
theorem fac_6_15_10 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b15_0)) * (Mof D6hStar.c6_15_10 * Mof b10_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c6_6_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ E1/2u → E1u. -/
theorem fac_6_15_11 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b15_0)) * (Mof D6hStar.c6_15_11 * Mof b11_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c6_6_1)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ E3/2u → E1u. -/
theorem fac_6_16_11 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b16_0)) * (Mof D6hStar.c6_16_11 * Mof b11_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c6_7_1)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ E3/2u → E2u. -/
theorem fac_6_16_12 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b16_0)) * (Mof D6hStar.c6_16_12 * Mof b12_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c6_7_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ E5/2u → E2u. -/
theorem fac_6_17_12 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b17_0)) * (Mof D6hStar.c6_17_12 * Mof b12_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c6_8_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ E5/2u → B1u. -/
theorem fac_6_17_13 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b17_0)) * (Mof D6hStar.c6_17_13 * Mof b13_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c6_8_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ E5/2u → B2u. -/
theorem fac_6_17_14 :
    (2 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b17_0)) * (Mof D6hStar.c6_17_14 * Mof b14_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c6_8_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2g ⊗ A1g → E3/2g. -/
theorem fac_7_0_7 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b0_0)) * (Mof D6hStar.c7_0_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c7_0_7)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2g ⊗ A2g → E3/2g. -/
theorem fac_7_1_7 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b1_0)) * (Mof D6hStar.c7_1_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c7_5_7)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2g ⊗ E1g → E1/2g. -/
theorem fac_7_2_6 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b2_0)) * (Mof D6hStar.c7_2_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c7_1_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2g ⊗ E1g → E5/2g. -/
theorem fac_7_2_8 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b2_0)) * (Mof D6hStar.c7_2_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c7_1_8)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2g ⊗ E2g → E1/2g. -/
theorem fac_7_3_6 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b3_0)) * (Mof D6hStar.c7_3_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c7_2_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2g ⊗ E2g → E5/2g. -/
theorem fac_7_3_8 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b3_0)) * (Mof D6hStar.c7_3_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c7_2_8)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2g ⊗ B1g → E3/2g. -/
theorem fac_7_4_7 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b4_0)) * (Mof D6hStar.c7_4_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c7_4_7)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2g ⊗ B2g → E3/2g. -/
theorem fac_7_5_7 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b5_0)) * (Mof D6hStar.c7_5_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c7_3_7)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2g ⊗ E1/2g → E1g. -/
theorem fac_7_6_2 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b6_0)) * (Mof D6hStar.c7_6_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c7_6_1)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2g ⊗ E1/2g → E2g. -/
theorem fac_7_6_3 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b6_0)) * (Mof D6hStar.c7_6_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c7_6_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2g ⊗ E3/2g → A1g. -/
theorem fac_7_7_0 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b7_0)) * (Mof D6hStar.c7_7_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c7_7_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2g ⊗ E3/2g → A2g. -/
theorem fac_7_7_1 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b7_0)) * (Mof D6hStar.c7_7_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c7_7_5)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2g ⊗ E3/2g → B1g. -/
theorem fac_7_7_4 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b7_0)) * (Mof D6hStar.c7_7_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c7_7_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2g ⊗ E3/2g → B2g. -/
theorem fac_7_7_5 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b7_0)) * (Mof D6hStar.c7_7_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c7_7_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2g ⊗ E5/2g → E1g. -/
theorem fac_7_8_2 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b8_0)) * (Mof D6hStar.c7_8_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c7_8_1)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2g ⊗ E5/2g → E2g. -/
theorem fac_7_8_3 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b8_0)) * (Mof D6hStar.c7_8_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c7_8_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2g ⊗ A1u → E3/2u. -/
theorem fac_7_9_16 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b9_0)) * (Mof D6hStar.c7_9_16 * Mof b16_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c7_5_7)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2g ⊗ A2u → E3/2u. -/
theorem fac_7_10_16 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b10_0)) * (Mof D6hStar.c7_10_16 * Mof b16_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c7_0_7)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2g ⊗ E1u → E1/2u. -/
theorem fac_7_11_15 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b11_0)) * (Mof D6hStar.c7_11_15 * Mof b15_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c7_1_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2g ⊗ E1u → E5/2u. -/
theorem fac_7_11_17 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b11_0)) * (Mof D6hStar.c7_11_17 * Mof b17_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c7_1_8)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2g ⊗ E2u → E1/2u. -/
theorem fac_7_12_15 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b12_0)) * (Mof D6hStar.c7_12_15 * Mof b15_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c7_2_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2g ⊗ E2u → E5/2u. -/
theorem fac_7_12_17 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b12_0)) * (Mof D6hStar.c7_12_17 * Mof b17_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c7_2_8)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2g ⊗ B1u → E3/2u. -/
theorem fac_7_13_16 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b13_0)) * (Mof D6hStar.c7_13_16 * Mof b16_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c7_3_7)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2g ⊗ B2u → E3/2u. -/
theorem fac_7_14_16 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b14_0)) * (Mof D6hStar.c7_14_16 * Mof b16_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c7_4_7)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2g ⊗ E1/2u → E1u. -/
theorem fac_7_15_11 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b15_0)) * (Mof D6hStar.c7_15_11 * Mof b11_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c7_6_1)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2g ⊗ E1/2u → E2u. -/
theorem fac_7_15_12 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b15_0)) * (Mof D6hStar.c7_15_12 * Mof b12_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c7_6_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2g ⊗ E3/2u → A1u. -/
theorem fac_7_16_9 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b16_0)) * (Mof D6hStar.c7_16_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c7_7_5)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2g ⊗ E3/2u → A2u. -/
theorem fac_7_16_10 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b16_0)) * (Mof D6hStar.c7_16_10 * Mof b10_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c7_7_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2g ⊗ E3/2u → B1u. -/
theorem fac_7_16_13 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b16_0)) * (Mof D6hStar.c7_16_13 * Mof b13_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c7_7_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2g ⊗ E3/2u → B2u. -/
theorem fac_7_16_14 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b16_0)) * (Mof D6hStar.c7_16_14 * Mof b14_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c7_7_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2g ⊗ E5/2u → E1u. -/
theorem fac_7_17_11 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b17_0)) * (Mof D6hStar.c7_17_11 * Mof b11_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c7_8_1)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2g ⊗ E5/2u → E2u. -/
theorem fac_7_17_12 :
    (2 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b17_0)) * (Mof D6hStar.c7_17_12 * Mof b12_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c7_8_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2g ⊗ A1g → E5/2g. -/
theorem fac_8_0_8 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b0_0)) * (Mof D6hStar.c8_0_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c8_0_8)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2g ⊗ A2g → E5/2g. -/
theorem fac_8_1_8 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b1_0)) * (Mof D6hStar.c8_1_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c8_5_8)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2g ⊗ E1g → E3/2g. -/
theorem fac_8_2_7 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b2_0)) * (Mof D6hStar.c8_2_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c8_1_7)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2g ⊗ E1g → E5/2g. -/
theorem fac_8_2_8 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b2_0)) * (Mof D6hStar.c8_2_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c8_1_8)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2g ⊗ E2g → E1/2g. -/
theorem fac_8_3_6 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b3_0)) * (Mof D6hStar.c8_3_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c8_2_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2g ⊗ E2g → E3/2g. -/
theorem fac_8_3_7 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b3_0)) * (Mof D6hStar.c8_3_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c8_2_7)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2g ⊗ B1g → E1/2g. -/
theorem fac_8_4_6 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b4_0)) * (Mof D6hStar.c8_4_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c8_4_6)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2g ⊗ B2g → E1/2g. -/
theorem fac_8_5_6 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b5_0)) * (Mof D6hStar.c8_5_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c8_3_6)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2g ⊗ E1/2g → E2g. -/
theorem fac_8_6_3 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b6_0)) * (Mof D6hStar.c8_6_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c8_6_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2g ⊗ E1/2g → B1g. -/
theorem fac_8_6_4 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b6_0)) * (Mof D6hStar.c8_6_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c8_6_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2g ⊗ E1/2g → B2g. -/
theorem fac_8_6_5 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b6_0)) * (Mof D6hStar.c8_6_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c8_6_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2g ⊗ E3/2g → E1g. -/
theorem fac_8_7_2 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b7_0)) * (Mof D6hStar.c8_7_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c8_7_1)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2g ⊗ E3/2g → E2g. -/
theorem fac_8_7_3 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b7_0)) * (Mof D6hStar.c8_7_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c8_7_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2g ⊗ E5/2g → A1g. -/
theorem fac_8_8_0 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b8_0)) * (Mof D6hStar.c8_8_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c8_8_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2g ⊗ E5/2g → A2g. -/
theorem fac_8_8_1 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b8_0)) * (Mof D6hStar.c8_8_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c8_8_5)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2g ⊗ E5/2g → E1g. -/
theorem fac_8_8_2 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b8_0)) * (Mof D6hStar.c8_8_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c8_8_1)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2g ⊗ A1u → E5/2u. -/
theorem fac_8_9_17 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b9_0)) * (Mof D6hStar.c8_9_17 * Mof b17_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c8_5_8)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2g ⊗ A2u → E5/2u. -/
theorem fac_8_10_17 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b10_0)) * (Mof D6hStar.c8_10_17 * Mof b17_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c8_0_8)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2g ⊗ E1u → E3/2u. -/
theorem fac_8_11_16 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b11_0)) * (Mof D6hStar.c8_11_16 * Mof b16_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c8_1_7)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2g ⊗ E1u → E5/2u. -/
theorem fac_8_11_17 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b11_0)) * (Mof D6hStar.c8_11_17 * Mof b17_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c8_1_8)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2g ⊗ E2u → E1/2u. -/
theorem fac_8_12_15 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b12_0)) * (Mof D6hStar.c8_12_15 * Mof b15_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c8_2_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2g ⊗ E2u → E3/2u. -/
theorem fac_8_12_16 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b12_0)) * (Mof D6hStar.c8_12_16 * Mof b16_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c8_2_7)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2g ⊗ B1u → E1/2u. -/
theorem fac_8_13_15 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b13_0)) * (Mof D6hStar.c8_13_15 * Mof b15_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c8_3_6)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2g ⊗ B2u → E1/2u. -/
theorem fac_8_14_15 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b14_0)) * (Mof D6hStar.c8_14_15 * Mof b15_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c8_4_6)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2g ⊗ E1/2u → E2u. -/
theorem fac_8_15_12 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b15_0)) * (Mof D6hStar.c8_15_12 * Mof b12_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c8_6_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2g ⊗ E1/2u → B1u. -/
theorem fac_8_15_13 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b15_0)) * (Mof D6hStar.c8_15_13 * Mof b13_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c8_6_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2g ⊗ E1/2u → B2u. -/
theorem fac_8_15_14 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b15_0)) * (Mof D6hStar.c8_15_14 * Mof b14_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c8_6_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2g ⊗ E3/2u → E1u. -/
theorem fac_8_16_11 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b16_0)) * (Mof D6hStar.c8_16_11 * Mof b11_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c8_7_1)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2g ⊗ E3/2u → E2u. -/
theorem fac_8_16_12 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b16_0)) * (Mof D6hStar.c8_16_12 * Mof b12_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c8_7_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2g ⊗ E5/2u → A1u. -/
theorem fac_8_17_9 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b17_0)) * (Mof D6hStar.c8_17_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c8_8_5)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2g ⊗ E5/2u → A2u. -/
theorem fac_8_17_10 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b17_0)) * (Mof D6hStar.c8_17_10 * Mof b10_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c8_8_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2g ⊗ E5/2u → E1u. -/
theorem fac_8_17_11 :
    (2 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b17_0)) * (Mof D6hStar.c8_17_11 * Mof b11_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c8_8_1)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ A1g → A1u. -/
theorem fac_9_0_9 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b0_0)) * (Mof D6hStar.c9_0_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c5_0_5)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ A2g → A2u. -/
theorem fac_9_1_10 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b1_0)) * (Mof D6hStar.c9_1_10 * Mof b10_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c5_5_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ E1g → E1u. -/
theorem fac_9_2_11 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b2_0)) * (Mof D6hStar.c9_2_11 * Mof b11_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c5_1_1)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ E2g → E2u. -/
theorem fac_9_3_12 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b3_0)) * (Mof D6hStar.c9_3_12 * Mof b12_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c5_2_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ B1g → B1u. -/
theorem fac_9_4_13 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b4_0)) * (Mof D6hStar.c9_4_13 * Mof b13_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c5_4_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ B2g → B2u. -/
theorem fac_9_5_14 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b5_0)) * (Mof D6hStar.c9_5_14 * Mof b14_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c5_3_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ E1/2g → E1/2u. -/
theorem fac_9_6_15 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b6_0)) * (Mof D6hStar.c9_6_15 * Mof b15_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c5_6_6)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ E3/2g → E3/2u. -/
theorem fac_9_7_16 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b7_0)) * (Mof D6hStar.c9_7_16 * Mof b16_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c5_7_7)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ E5/2g → E5/2u. -/
theorem fac_9_8_17 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b8_0)) * (Mof D6hStar.c9_8_17 * Mof b17_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c5_8_8)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ A1u → A1g. -/
theorem fac_9_9_0 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b9_0)) * (Mof D6hStar.c9_9_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c5_5_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ A2u → A2g. -/
theorem fac_9_10_1 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b10_0)) * (Mof D6hStar.c9_10_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c5_0_5)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ E1u → E1g. -/
theorem fac_9_11_2 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b11_0)) * (Mof D6hStar.c9_11_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c5_1_1)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ E2u → E2g. -/
theorem fac_9_12_3 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b12_0)) * (Mof D6hStar.c9_12_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c5_2_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ B1u → B1g. -/
theorem fac_9_13_4 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b13_0)) * (Mof D6hStar.c9_13_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c5_3_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ B2u → B2g. -/
theorem fac_9_14_5 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b14_0)) * (Mof D6hStar.c9_14_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c5_4_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ E1/2u → E1/2g. -/
theorem fac_9_15_6 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b15_0)) * (Mof D6hStar.c9_15_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c5_6_6)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ E3/2u → E3/2g. -/
theorem fac_9_16_7 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b16_0)) * (Mof D6hStar.c9_16_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c5_7_7)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ E5/2u → E5/2g. -/
theorem fac_9_17_8 :
    (2 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b17_0)) * (Mof D6hStar.c9_17_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c5_8_8)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ A1g → A2u. -/
theorem fac_10_0_10 :
    (2 : ℤ) • (kr (adj (Mof b10_0)) (adj (Mof b0_0)) * (Mof D6hStar.c10_0_10 * Mof b10_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ A2g → A1u. -/
theorem fac_10_1_9 :
    (2 : ℤ) • (kr (adj (Mof b10_0)) (adj (Mof b1_0)) * (Mof D6hStar.c10_1_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c0_5_5)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ E1g → E1u. -/
theorem fac_10_2_11 :
    (2 : ℤ) • (kr (adj (Mof b10_0)) (adj (Mof b2_0)) * (Mof D6hStar.c10_2_11 * Mof b11_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c0_1_1)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ E2g → E2u. -/
theorem fac_10_3_12 :
    (2 : ℤ) • (kr (adj (Mof b10_0)) (adj (Mof b3_0)) * (Mof D6hStar.c10_3_12 * Mof b12_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c0_2_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ B1g → B2u. -/
theorem fac_10_4_14 :
    (2 : ℤ) • (kr (adj (Mof b10_0)) (adj (Mof b4_0)) * (Mof D6hStar.c10_4_14 * Mof b14_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c0_4_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ B2g → B1u. -/
theorem fac_10_5_13 :
    (2 : ℤ) • (kr (adj (Mof b10_0)) (adj (Mof b5_0)) * (Mof D6hStar.c10_5_13 * Mof b13_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c0_3_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ E1/2g → E1/2u. -/
theorem fac_10_6_15 :
    (2 : ℤ) • (kr (adj (Mof b10_0)) (adj (Mof b6_0)) * (Mof D6hStar.c10_6_15 * Mof b15_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c0_6_6)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ E3/2g → E3/2u. -/
theorem fac_10_7_16 :
    (2 : ℤ) • (kr (adj (Mof b10_0)) (adj (Mof b7_0)) * (Mof D6hStar.c10_7_16 * Mof b16_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c0_7_7)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ E5/2g → E5/2u. -/
theorem fac_10_8_17 :
    (2 : ℤ) • (kr (adj (Mof b10_0)) (adj (Mof b8_0)) * (Mof D6hStar.c10_8_17 * Mof b17_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c0_8_8)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ A1u → A2g. -/
theorem fac_10_9_1 :
    (2 : ℤ) • (kr (adj (Mof b10_0)) (adj (Mof b9_0)) * (Mof D6hStar.c10_9_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c0_5_5)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ A2u → A1g. -/
theorem fac_10_10_0 :
    (2 : ℤ) • (kr (adj (Mof b10_0)) (adj (Mof b10_0)) * (Mof D6hStar.c10_10_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ E1u → E1g. -/
theorem fac_10_11_2 :
    (2 : ℤ) • (kr (adj (Mof b10_0)) (adj (Mof b11_0)) * (Mof D6hStar.c10_11_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c0_1_1)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ E2u → E2g. -/
theorem fac_10_12_3 :
    (2 : ℤ) • (kr (adj (Mof b10_0)) (adj (Mof b12_0)) * (Mof D6hStar.c10_12_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c0_2_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ B1u → B2g. -/
theorem fac_10_13_5 :
    (2 : ℤ) • (kr (adj (Mof b10_0)) (adj (Mof b13_0)) * (Mof D6hStar.c10_13_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c0_3_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ B2u → B1g. -/
theorem fac_10_14_4 :
    (2 : ℤ) • (kr (adj (Mof b10_0)) (adj (Mof b14_0)) * (Mof D6hStar.c10_14_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c0_4_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ E1/2u → E1/2g. -/
theorem fac_10_15_6 :
    (2 : ℤ) • (kr (adj (Mof b10_0)) (adj (Mof b15_0)) * (Mof D6hStar.c10_15_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c0_6_6)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ E3/2u → E3/2g. -/
theorem fac_10_16_7 :
    (2 : ℤ) • (kr (adj (Mof b10_0)) (adj (Mof b16_0)) * (Mof D6hStar.c10_16_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c0_7_7)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ E5/2u → E5/2g. -/
theorem fac_10_17_8 :
    (2 : ℤ) • (kr (adj (Mof b10_0)) (adj (Mof b17_0)) * (Mof D6hStar.c10_17_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c0_8_8)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1u ⊗ A1g → E1u. -/
theorem fac_11_0_11 :
    (2 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b0_0)) * (Mof D6hStar.c11_0_11 * Mof b11_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c1_0_1)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1u ⊗ A2g → E1u. -/
theorem fac_11_1_11 :
    (2 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b1_0)) * (Mof D6hStar.c11_1_11 * Mof b11_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c1_5_1)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1u ⊗ E1g → A1u. -/
theorem fac_11_2_9 :
    (2 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b2_0)) * (Mof D6hStar.c11_2_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c1_1_5)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1u ⊗ E1g → A2u. -/
theorem fac_11_2_10 :
    (2 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b2_0)) * (Mof D6hStar.c11_2_10 * Mof b10_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c1_1_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1u ⊗ E1g → E2u. -/
theorem fac_11_2_12 :
    (2 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b2_0)) * (Mof D6hStar.c11_2_12 * Mof b12_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c1_1_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1u ⊗ E2g → E1u. -/
theorem fac_11_3_11 :
    (2 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b3_0)) * (Mof D6hStar.c11_3_11 * Mof b11_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c1_2_1)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1u ⊗ E2g → B1u. -/
theorem fac_11_3_13 :
    (2 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b3_0)) * (Mof D6hStar.c11_3_13 * Mof b13_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c1_2_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1u ⊗ E2g → B2u. -/
theorem fac_11_3_14 :
    (2 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b3_0)) * (Mof D6hStar.c11_3_14 * Mof b14_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c1_2_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1u ⊗ B1g → E2u. -/
theorem fac_11_4_12 :
    (2 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b4_0)) * (Mof D6hStar.c11_4_12 * Mof b12_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c1_4_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1u ⊗ B2g → E2u. -/
theorem fac_11_5_12 :
    (2 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b5_0)) * (Mof D6hStar.c11_5_12 * Mof b12_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c1_3_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1u ⊗ E1/2g → E1/2u. -/
theorem fac_11_6_15 :
    (2 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b6_0)) * (Mof D6hStar.c11_6_15 * Mof b15_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c1_6_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1u ⊗ E1/2g → E3/2u. -/
theorem fac_11_6_16 :
    (2 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b6_0)) * (Mof D6hStar.c11_6_16 * Mof b16_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c1_6_7)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1u ⊗ E3/2g → E1/2u. -/
theorem fac_11_7_15 :
    (2 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b7_0)) * (Mof D6hStar.c11_7_15 * Mof b15_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c1_7_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1u ⊗ E3/2g → E5/2u. -/
theorem fac_11_7_17 :
    (2 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b7_0)) * (Mof D6hStar.c11_7_17 * Mof b17_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c1_7_8)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1u ⊗ E5/2g → E3/2u. -/
theorem fac_11_8_16 :
    (2 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b8_0)) * (Mof D6hStar.c11_8_16 * Mof b16_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c1_8_7)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1u ⊗ E5/2g → E5/2u. -/
theorem fac_11_8_17 :
    (2 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b8_0)) * (Mof D6hStar.c11_8_17 * Mof b17_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c1_8_8)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1u ⊗ A1u → E1g. -/
theorem fac_11_9_2 :
    (2 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b9_0)) * (Mof D6hStar.c11_9_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c1_5_1)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1u ⊗ A2u → E1g. -/
theorem fac_11_10_2 :
    (2 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b10_0)) * (Mof D6hStar.c11_10_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c1_0_1)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1u ⊗ E1u → A1g. -/
theorem fac_11_11_0 :
    (2 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b11_0)) * (Mof D6hStar.c11_11_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c1_1_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1u ⊗ E1u → A2g. -/
theorem fac_11_11_1 :
    (2 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b11_0)) * (Mof D6hStar.c11_11_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c1_1_5)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1u ⊗ E1u → E2g. -/
theorem fac_11_11_3 :
    (2 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b11_0)) * (Mof D6hStar.c11_11_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c1_1_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1u ⊗ E2u → E1g. -/
theorem fac_11_12_2 :
    (2 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b12_0)) * (Mof D6hStar.c11_12_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c1_2_1)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1u ⊗ E2u → B1g. -/
theorem fac_11_12_4 :
    (2 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b12_0)) * (Mof D6hStar.c11_12_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c1_2_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1u ⊗ E2u → B2g. -/
theorem fac_11_12_5 :
    (2 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b12_0)) * (Mof D6hStar.c11_12_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c1_2_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1u ⊗ B1u → E2g. -/
theorem fac_11_13_3 :
    (2 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b13_0)) * (Mof D6hStar.c11_13_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c1_3_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1u ⊗ B2u → E2g. -/
theorem fac_11_14_3 :
    (2 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b14_0)) * (Mof D6hStar.c11_14_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c1_4_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1u ⊗ E1/2u → E1/2g. -/
theorem fac_11_15_6 :
    (2 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b15_0)) * (Mof D6hStar.c11_15_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c1_6_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1u ⊗ E1/2u → E3/2g. -/
theorem fac_11_15_7 :
    (2 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b15_0)) * (Mof D6hStar.c11_15_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c1_6_7)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1u ⊗ E3/2u → E1/2g. -/
theorem fac_11_16_6 :
    (2 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b16_0)) * (Mof D6hStar.c11_16_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c1_7_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1u ⊗ E3/2u → E5/2g. -/
theorem fac_11_16_8 :
    (2 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b16_0)) * (Mof D6hStar.c11_16_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c1_7_8)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1u ⊗ E5/2u → E3/2g. -/
theorem fac_11_17_7 :
    (2 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b17_0)) * (Mof D6hStar.c11_17_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c1_8_7)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1u ⊗ E5/2u → E5/2g. -/
theorem fac_11_17_8 :
    (2 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b17_0)) * (Mof D6hStar.c11_17_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c1_8_8)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E2u ⊗ A1g → E2u. -/
theorem fac_12_0_12 :
    (2 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b0_0)) * (Mof D6hStar.c12_0_12 * Mof b12_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c2_0_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E2u ⊗ A2g → E2u. -/
theorem fac_12_1_12 :
    (2 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b1_0)) * (Mof D6hStar.c12_1_12 * Mof b12_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c2_5_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E2u ⊗ E1g → E1u. -/
theorem fac_12_2_11 :
    (2 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b2_0)) * (Mof D6hStar.c12_2_11 * Mof b11_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c2_1_1)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E2u ⊗ E1g → B1u. -/
theorem fac_12_2_13 :
    (2 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b2_0)) * (Mof D6hStar.c12_2_13 * Mof b13_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c2_1_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E2u ⊗ E1g → B2u. -/
theorem fac_12_2_14 :
    (2 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b2_0)) * (Mof D6hStar.c12_2_14 * Mof b14_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c2_1_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E2u ⊗ E2g → A1u. -/
theorem fac_12_3_9 :
    (2 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b3_0)) * (Mof D6hStar.c12_3_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c2_2_5)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E2u ⊗ E2g → A2u. -/
theorem fac_12_3_10 :
    (2 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b3_0)) * (Mof D6hStar.c12_3_10 * Mof b10_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c2_2_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E2u ⊗ E2g → E2u. -/
theorem fac_12_3_12 :
    (2 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b3_0)) * (Mof D6hStar.c12_3_12 * Mof b12_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c2_2_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E2u ⊗ B1g → E1u. -/
theorem fac_12_4_11 :
    (2 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b4_0)) * (Mof D6hStar.c12_4_11 * Mof b11_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c2_4_1)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E2u ⊗ B2g → E1u. -/
theorem fac_12_5_11 :
    (2 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b5_0)) * (Mof D6hStar.c12_5_11 * Mof b11_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c2_3_1)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E2u ⊗ E1/2g → E3/2u. -/
theorem fac_12_6_16 :
    (2 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b6_0)) * (Mof D6hStar.c12_6_16 * Mof b16_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c2_6_7)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E2u ⊗ E1/2g → E5/2u. -/
theorem fac_12_6_17 :
    (2 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b6_0)) * (Mof D6hStar.c12_6_17 * Mof b17_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c2_6_8)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E2u ⊗ E3/2g → E1/2u. -/
theorem fac_12_7_15 :
    (2 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b7_0)) * (Mof D6hStar.c12_7_15 * Mof b15_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c2_7_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E2u ⊗ E3/2g → E5/2u. -/
theorem fac_12_7_17 :
    (2 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b7_0)) * (Mof D6hStar.c12_7_17 * Mof b17_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c2_7_8)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E2u ⊗ E5/2g → E1/2u. -/
theorem fac_12_8_15 :
    (2 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b8_0)) * (Mof D6hStar.c12_8_15 * Mof b15_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c2_8_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E2u ⊗ E5/2g → E3/2u. -/
theorem fac_12_8_16 :
    (2 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b8_0)) * (Mof D6hStar.c12_8_16 * Mof b16_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c2_8_7)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E2u ⊗ A1u → E2g. -/
theorem fac_12_9_3 :
    (2 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b9_0)) * (Mof D6hStar.c12_9_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c2_5_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E2u ⊗ A2u → E2g. -/
theorem fac_12_10_3 :
    (2 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b10_0)) * (Mof D6hStar.c12_10_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c2_0_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E2u ⊗ E1u → E1g. -/
theorem fac_12_11_2 :
    (2 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b11_0)) * (Mof D6hStar.c12_11_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c2_1_1)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E2u ⊗ E1u → B1g. -/
theorem fac_12_11_4 :
    (2 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b11_0)) * (Mof D6hStar.c12_11_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c2_1_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E2u ⊗ E1u → B2g. -/
theorem fac_12_11_5 :
    (2 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b11_0)) * (Mof D6hStar.c12_11_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c2_1_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E2u ⊗ E2u → A1g. -/
theorem fac_12_12_0 :
    (2 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b12_0)) * (Mof D6hStar.c12_12_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c2_2_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E2u ⊗ E2u → A2g. -/
theorem fac_12_12_1 :
    (2 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b12_0)) * (Mof D6hStar.c12_12_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c2_2_5)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E2u ⊗ E2u → E2g. -/
theorem fac_12_12_3 :
    (2 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b12_0)) * (Mof D6hStar.c12_12_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c2_2_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E2u ⊗ B1u → E1g. -/
theorem fac_12_13_2 :
    (2 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b13_0)) * (Mof D6hStar.c12_13_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c2_3_1)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E2u ⊗ B2u → E1g. -/
theorem fac_12_14_2 :
    (2 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b14_0)) * (Mof D6hStar.c12_14_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c2_4_1)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E2u ⊗ E1/2u → E3/2g. -/
theorem fac_12_15_7 :
    (2 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b15_0)) * (Mof D6hStar.c12_15_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c2_6_7)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E2u ⊗ E1/2u → E5/2g. -/
theorem fac_12_15_8 :
    (2 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b15_0)) * (Mof D6hStar.c12_15_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c2_6_8)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E2u ⊗ E3/2u → E1/2g. -/
theorem fac_12_16_6 :
    (2 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b16_0)) * (Mof D6hStar.c12_16_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c2_7_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E2u ⊗ E3/2u → E5/2g. -/
theorem fac_12_16_8 :
    (2 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b16_0)) * (Mof D6hStar.c12_16_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c2_7_8)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E2u ⊗ E5/2u → E1/2g. -/
theorem fac_12_17_6 :
    (2 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b17_0)) * (Mof D6hStar.c12_17_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c2_8_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E2u ⊗ E5/2u → E3/2g. -/
theorem fac_12_17_7 :
    (2 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b17_0)) * (Mof D6hStar.c12_17_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c2_8_7)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1u ⊗ A1g → B1u. -/
theorem fac_13_0_13 :
    (2 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b0_0)) * (Mof D6hStar.c13_0_13 * Mof b13_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c3_0_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1u ⊗ A2g → B2u. -/
theorem fac_13_1_14 :
    (2 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b1_0)) * (Mof D6hStar.c13_1_14 * Mof b14_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c3_5_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1u ⊗ E1g → E2u. -/
theorem fac_13_2_12 :
    (2 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b2_0)) * (Mof D6hStar.c13_2_12 * Mof b12_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c3_1_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1u ⊗ E2g → E1u. -/
theorem fac_13_3_11 :
    (2 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b3_0)) * (Mof D6hStar.c13_3_11 * Mof b11_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c3_2_1)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1u ⊗ B1g → A1u. -/
theorem fac_13_4_9 :
    (2 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b4_0)) * (Mof D6hStar.c13_4_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c3_4_5)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1u ⊗ B2g → A2u. -/
theorem fac_13_5_10 :
    (2 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b5_0)) * (Mof D6hStar.c13_5_10 * Mof b10_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c3_3_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1u ⊗ E1/2g → E5/2u. -/
theorem fac_13_6_17 :
    (2 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b6_0)) * (Mof D6hStar.c13_6_17 * Mof b17_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c3_6_8)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1u ⊗ E3/2g → E3/2u. -/
theorem fac_13_7_16 :
    (2 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b7_0)) * (Mof D6hStar.c13_7_16 * Mof b16_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c3_7_7)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1u ⊗ E5/2g → E1/2u. -/
theorem fac_13_8_15 :
    (2 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b8_0)) * (Mof D6hStar.c13_8_15 * Mof b15_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c3_8_6)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1u ⊗ A1u → B1g. -/
theorem fac_13_9_4 :
    (2 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b9_0)) * (Mof D6hStar.c13_9_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c3_5_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1u ⊗ A2u → B2g. -/
theorem fac_13_10_5 :
    (2 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b10_0)) * (Mof D6hStar.c13_10_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c3_0_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1u ⊗ E1u → E2g. -/
theorem fac_13_11_3 :
    (2 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b11_0)) * (Mof D6hStar.c13_11_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c3_1_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1u ⊗ E2u → E1g. -/
theorem fac_13_12_2 :
    (2 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b12_0)) * (Mof D6hStar.c13_12_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c3_2_1)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1u ⊗ B1u → A1g. -/
theorem fac_13_13_0 :
    (2 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b13_0)) * (Mof D6hStar.c13_13_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c3_3_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1u ⊗ B2u → A2g. -/
theorem fac_13_14_1 :
    (2 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b14_0)) * (Mof D6hStar.c13_14_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c3_4_5)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1u ⊗ E1/2u → E5/2g. -/
theorem fac_13_15_8 :
    (2 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b15_0)) * (Mof D6hStar.c13_15_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c3_6_8)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1u ⊗ E3/2u → E3/2g. -/
theorem fac_13_16_7 :
    (2 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b16_0)) * (Mof D6hStar.c13_16_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c3_7_7)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B1u ⊗ E5/2u → E1/2g. -/
theorem fac_13_17_6 :
    (2 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b17_0)) * (Mof D6hStar.c13_17_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c3_8_6)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2u ⊗ A1g → B2u. -/
theorem fac_14_0_14 :
    (2 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b0_0)) * (Mof D6hStar.c14_0_14 * Mof b14_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c4_0_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2u ⊗ A2g → B1u. -/
theorem fac_14_1_13 :
    (2 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b1_0)) * (Mof D6hStar.c14_1_13 * Mof b13_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c4_5_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2u ⊗ E1g → E2u. -/
theorem fac_14_2_12 :
    (2 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b2_0)) * (Mof D6hStar.c14_2_12 * Mof b12_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c4_1_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2u ⊗ E2g → E1u. -/
theorem fac_14_3_11 :
    (2 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b3_0)) * (Mof D6hStar.c14_3_11 * Mof b11_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c4_2_1)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2u ⊗ B1g → A2u. -/
theorem fac_14_4_10 :
    (2 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b4_0)) * (Mof D6hStar.c14_4_10 * Mof b10_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c4_4_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2u ⊗ B2g → A1u. -/
theorem fac_14_5_9 :
    (2 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b5_0)) * (Mof D6hStar.c14_5_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c4_3_5)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2u ⊗ E1/2g → E5/2u. -/
theorem fac_14_6_17 :
    (2 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b6_0)) * (Mof D6hStar.c14_6_17 * Mof b17_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c4_6_8)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2u ⊗ E3/2g → E3/2u. -/
theorem fac_14_7_16 :
    (2 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b7_0)) * (Mof D6hStar.c14_7_16 * Mof b16_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c4_7_7)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2u ⊗ E5/2g → E1/2u. -/
theorem fac_14_8_15 :
    (2 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b8_0)) * (Mof D6hStar.c14_8_15 * Mof b15_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c4_8_6)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2u ⊗ A1u → B2g. -/
theorem fac_14_9_5 :
    (2 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b9_0)) * (Mof D6hStar.c14_9_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c4_5_3)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2u ⊗ A2u → B1g. -/
theorem fac_14_10_4 :
    (2 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b10_0)) * (Mof D6hStar.c14_10_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c4_0_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2u ⊗ E1u → E2g. -/
theorem fac_14_11_3 :
    (2 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b11_0)) * (Mof D6hStar.c14_11_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c4_1_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2u ⊗ E2u → E1g. -/
theorem fac_14_12_2 :
    (2 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b12_0)) * (Mof D6hStar.c14_12_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c4_2_1)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2u ⊗ B1u → A2g. -/
theorem fac_14_13_1 :
    (2 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b13_0)) * (Mof D6hStar.c14_13_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c4_3_5)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2u ⊗ B2u → A1g. -/
theorem fac_14_14_0 :
    (2 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b14_0)) * (Mof D6hStar.c14_14_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c4_4_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2u ⊗ E1/2u → E5/2g. -/
theorem fac_14_15_8 :
    (2 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b15_0)) * (Mof D6hStar.c14_15_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c4_6_8)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2u ⊗ E3/2u → E3/2g. -/
theorem fac_14_16_7 :
    (2 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b16_0)) * (Mof D6hStar.c14_16_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c4_7_7)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- B2u ⊗ E5/2u → E1/2g. -/
theorem fac_14_17_6 :
    (2 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b17_0)) * (Mof D6hStar.c14_17_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c4_8_6)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ A1g → E1/2u. -/
theorem fac_15_0_15 :
    (2 : ℤ) • (kr (adj (Mof b15_0)) (adj (Mof b0_0)) * (Mof D6hStar.c15_0_15 * Mof b15_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c6_0_6)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ A2g → E1/2u. -/
theorem fac_15_1_15 :
    (2 : ℤ) • (kr (adj (Mof b15_0)) (adj (Mof b1_0)) * (Mof D6hStar.c15_1_15 * Mof b15_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c6_5_6)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ E1g → E1/2u. -/
theorem fac_15_2_15 :
    (2 : ℤ) • (kr (adj (Mof b15_0)) (adj (Mof b2_0)) * (Mof D6hStar.c15_2_15 * Mof b15_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c6_1_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ E1g → E3/2u. -/
theorem fac_15_2_16 :
    (2 : ℤ) • (kr (adj (Mof b15_0)) (adj (Mof b2_0)) * (Mof D6hStar.c15_2_16 * Mof b16_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c6_1_7)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ E2g → E3/2u. -/
theorem fac_15_3_16 :
    (2 : ℤ) • (kr (adj (Mof b15_0)) (adj (Mof b3_0)) * (Mof D6hStar.c15_3_16 * Mof b16_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c6_2_7)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ E2g → E5/2u. -/
theorem fac_15_3_17 :
    (2 : ℤ) • (kr (adj (Mof b15_0)) (adj (Mof b3_0)) * (Mof D6hStar.c15_3_17 * Mof b17_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c6_2_8)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ B1g → E5/2u. -/
theorem fac_15_4_17 :
    (2 : ℤ) • (kr (adj (Mof b15_0)) (adj (Mof b4_0)) * (Mof D6hStar.c15_4_17 * Mof b17_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c6_4_8)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ B2g → E5/2u. -/
theorem fac_15_5_17 :
    (2 : ℤ) • (kr (adj (Mof b15_0)) (adj (Mof b5_0)) * (Mof D6hStar.c15_5_17 * Mof b17_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c6_3_8)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ E1/2g → A1u. -/
theorem fac_15_6_9 :
    (2 : ℤ) • (kr (adj (Mof b15_0)) (adj (Mof b6_0)) * (Mof D6hStar.c15_6_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c6_6_5)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ E1/2g → A2u. -/
theorem fac_15_6_10 :
    (2 : ℤ) • (kr (adj (Mof b15_0)) (adj (Mof b6_0)) * (Mof D6hStar.c15_6_10 * Mof b10_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c6_6_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ E1/2g → E1u. -/
theorem fac_15_6_11 :
    (2 : ℤ) • (kr (adj (Mof b15_0)) (adj (Mof b6_0)) * (Mof D6hStar.c15_6_11 * Mof b11_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c6_6_1)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ E3/2g → E1u. -/
theorem fac_15_7_11 :
    (2 : ℤ) • (kr (adj (Mof b15_0)) (adj (Mof b7_0)) * (Mof D6hStar.c15_7_11 * Mof b11_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c6_7_1)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ E3/2g → E2u. -/
theorem fac_15_7_12 :
    (2 : ℤ) • (kr (adj (Mof b15_0)) (adj (Mof b7_0)) * (Mof D6hStar.c15_7_12 * Mof b12_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c6_7_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ E5/2g → E2u. -/
theorem fac_15_8_12 :
    (2 : ℤ) • (kr (adj (Mof b15_0)) (adj (Mof b8_0)) * (Mof D6hStar.c15_8_12 * Mof b12_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c6_8_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ E5/2g → B1u. -/
theorem fac_15_8_13 :
    (2 : ℤ) • (kr (adj (Mof b15_0)) (adj (Mof b8_0)) * (Mof D6hStar.c15_8_13 * Mof b13_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c6_8_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ E5/2g → B2u. -/
theorem fac_15_8_14 :
    (2 : ℤ) • (kr (adj (Mof b15_0)) (adj (Mof b8_0)) * (Mof D6hStar.c15_8_14 * Mof b14_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c6_8_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ A1u → E1/2g. -/
theorem fac_15_9_6 :
    (2 : ℤ) • (kr (adj (Mof b15_0)) (adj (Mof b9_0)) * (Mof D6hStar.c15_9_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c6_5_6)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ A2u → E1/2g. -/
theorem fac_15_10_6 :
    (2 : ℤ) • (kr (adj (Mof b15_0)) (adj (Mof b10_0)) * (Mof D6hStar.c15_10_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c6_0_6)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ E1u → E1/2g. -/
theorem fac_15_11_6 :
    (2 : ℤ) • (kr (adj (Mof b15_0)) (adj (Mof b11_0)) * (Mof D6hStar.c15_11_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c6_1_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ E1u → E3/2g. -/
theorem fac_15_11_7 :
    (2 : ℤ) • (kr (adj (Mof b15_0)) (adj (Mof b11_0)) * (Mof D6hStar.c15_11_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c6_1_7)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ E2u → E3/2g. -/
theorem fac_15_12_7 :
    (2 : ℤ) • (kr (adj (Mof b15_0)) (adj (Mof b12_0)) * (Mof D6hStar.c15_12_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c6_2_7)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ E2u → E5/2g. -/
theorem fac_15_12_8 :
    (2 : ℤ) • (kr (adj (Mof b15_0)) (adj (Mof b12_0)) * (Mof D6hStar.c15_12_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c6_2_8)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ B1u → E5/2g. -/
theorem fac_15_13_8 :
    (2 : ℤ) • (kr (adj (Mof b15_0)) (adj (Mof b13_0)) * (Mof D6hStar.c15_13_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c6_3_8)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ B2u → E5/2g. -/
theorem fac_15_14_8 :
    (2 : ℤ) • (kr (adj (Mof b15_0)) (adj (Mof b14_0)) * (Mof D6hStar.c15_14_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c6_4_8)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ E1/2u → A1g. -/
theorem fac_15_15_0 :
    (2 : ℤ) • (kr (adj (Mof b15_0)) (adj (Mof b15_0)) * (Mof D6hStar.c15_15_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c6_6_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ E1/2u → A2g. -/
theorem fac_15_15_1 :
    (2 : ℤ) • (kr (adj (Mof b15_0)) (adj (Mof b15_0)) * (Mof D6hStar.c15_15_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c6_6_5)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ E1/2u → E1g. -/
theorem fac_15_15_2 :
    (2 : ℤ) • (kr (adj (Mof b15_0)) (adj (Mof b15_0)) * (Mof D6hStar.c15_15_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c6_6_1)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ E3/2u → E1g. -/
theorem fac_15_16_2 :
    (2 : ℤ) • (kr (adj (Mof b15_0)) (adj (Mof b16_0)) * (Mof D6hStar.c15_16_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c6_7_1)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ E3/2u → E2g. -/
theorem fac_15_16_3 :
    (2 : ℤ) • (kr (adj (Mof b15_0)) (adj (Mof b16_0)) * (Mof D6hStar.c15_16_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c6_7_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ E5/2u → E2g. -/
theorem fac_15_17_3 :
    (2 : ℤ) • (kr (adj (Mof b15_0)) (adj (Mof b17_0)) * (Mof D6hStar.c15_17_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c6_8_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ E5/2u → B1g. -/
theorem fac_15_17_4 :
    (2 : ℤ) • (kr (adj (Mof b15_0)) (adj (Mof b17_0)) * (Mof D6hStar.c15_17_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c6_8_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ E5/2u → B2g. -/
theorem fac_15_17_5 :
    (2 : ℤ) • (kr (adj (Mof b15_0)) (adj (Mof b17_0)) * (Mof D6hStar.c15_17_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c6_8_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2u ⊗ A1g → E3/2u. -/
theorem fac_16_0_16 :
    (2 : ℤ) • (kr (adj (Mof b16_0)) (adj (Mof b0_0)) * (Mof D6hStar.c16_0_16 * Mof b16_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c7_0_7)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2u ⊗ A2g → E3/2u. -/
theorem fac_16_1_16 :
    (2 : ℤ) • (kr (adj (Mof b16_0)) (adj (Mof b1_0)) * (Mof D6hStar.c16_1_16 * Mof b16_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c7_5_7)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2u ⊗ E1g → E1/2u. -/
theorem fac_16_2_15 :
    (2 : ℤ) • (kr (adj (Mof b16_0)) (adj (Mof b2_0)) * (Mof D6hStar.c16_2_15 * Mof b15_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c7_1_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2u ⊗ E1g → E5/2u. -/
theorem fac_16_2_17 :
    (2 : ℤ) • (kr (adj (Mof b16_0)) (adj (Mof b2_0)) * (Mof D6hStar.c16_2_17 * Mof b17_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c7_1_8)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2u ⊗ E2g → E1/2u. -/
theorem fac_16_3_15 :
    (2 : ℤ) • (kr (adj (Mof b16_0)) (adj (Mof b3_0)) * (Mof D6hStar.c16_3_15 * Mof b15_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c7_2_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2u ⊗ E2g → E5/2u. -/
theorem fac_16_3_17 :
    (2 : ℤ) • (kr (adj (Mof b16_0)) (adj (Mof b3_0)) * (Mof D6hStar.c16_3_17 * Mof b17_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c7_2_8)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2u ⊗ B1g → E3/2u. -/
theorem fac_16_4_16 :
    (2 : ℤ) • (kr (adj (Mof b16_0)) (adj (Mof b4_0)) * (Mof D6hStar.c16_4_16 * Mof b16_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c7_4_7)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2u ⊗ B2g → E3/2u. -/
theorem fac_16_5_16 :
    (2 : ℤ) • (kr (adj (Mof b16_0)) (adj (Mof b5_0)) * (Mof D6hStar.c16_5_16 * Mof b16_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c7_3_7)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2u ⊗ E1/2g → E1u. -/
theorem fac_16_6_11 :
    (2 : ℤ) • (kr (adj (Mof b16_0)) (adj (Mof b6_0)) * (Mof D6hStar.c16_6_11 * Mof b11_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c7_6_1)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2u ⊗ E1/2g → E2u. -/
theorem fac_16_6_12 :
    (2 : ℤ) • (kr (adj (Mof b16_0)) (adj (Mof b6_0)) * (Mof D6hStar.c16_6_12 * Mof b12_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c7_6_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2u ⊗ E3/2g → A1u. -/
theorem fac_16_7_9 :
    (2 : ℤ) • (kr (adj (Mof b16_0)) (adj (Mof b7_0)) * (Mof D6hStar.c16_7_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c7_7_5)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2u ⊗ E3/2g → A2u. -/
theorem fac_16_7_10 :
    (2 : ℤ) • (kr (adj (Mof b16_0)) (adj (Mof b7_0)) * (Mof D6hStar.c16_7_10 * Mof b10_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c7_7_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2u ⊗ E3/2g → B1u. -/
theorem fac_16_7_13 :
    (2 : ℤ) • (kr (adj (Mof b16_0)) (adj (Mof b7_0)) * (Mof D6hStar.c16_7_13 * Mof b13_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c7_7_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2u ⊗ E3/2g → B2u. -/
theorem fac_16_7_14 :
    (2 : ℤ) • (kr (adj (Mof b16_0)) (adj (Mof b7_0)) * (Mof D6hStar.c16_7_14 * Mof b14_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c7_7_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2u ⊗ E5/2g → E1u. -/
theorem fac_16_8_11 :
    (2 : ℤ) • (kr (adj (Mof b16_0)) (adj (Mof b8_0)) * (Mof D6hStar.c16_8_11 * Mof b11_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c7_8_1)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2u ⊗ E5/2g → E2u. -/
theorem fac_16_8_12 :
    (2 : ℤ) • (kr (adj (Mof b16_0)) (adj (Mof b8_0)) * (Mof D6hStar.c16_8_12 * Mof b12_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c7_8_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2u ⊗ A1u → E3/2g. -/
theorem fac_16_9_7 :
    (2 : ℤ) • (kr (adj (Mof b16_0)) (adj (Mof b9_0)) * (Mof D6hStar.c16_9_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c7_5_7)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2u ⊗ A2u → E3/2g. -/
theorem fac_16_10_7 :
    (2 : ℤ) • (kr (adj (Mof b16_0)) (adj (Mof b10_0)) * (Mof D6hStar.c16_10_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c7_0_7)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2u ⊗ E1u → E1/2g. -/
theorem fac_16_11_6 :
    (2 : ℤ) • (kr (adj (Mof b16_0)) (adj (Mof b11_0)) * (Mof D6hStar.c16_11_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c7_1_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2u ⊗ E1u → E5/2g. -/
theorem fac_16_11_8 :
    (2 : ℤ) • (kr (adj (Mof b16_0)) (adj (Mof b11_0)) * (Mof D6hStar.c16_11_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c7_1_8)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2u ⊗ E2u → E1/2g. -/
theorem fac_16_12_6 :
    (2 : ℤ) • (kr (adj (Mof b16_0)) (adj (Mof b12_0)) * (Mof D6hStar.c16_12_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c7_2_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2u ⊗ E2u → E5/2g. -/
theorem fac_16_12_8 :
    (2 : ℤ) • (kr (adj (Mof b16_0)) (adj (Mof b12_0)) * (Mof D6hStar.c16_12_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c7_2_8)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2u ⊗ B1u → E3/2g. -/
theorem fac_16_13_7 :
    (2 : ℤ) • (kr (adj (Mof b16_0)) (adj (Mof b13_0)) * (Mof D6hStar.c16_13_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c7_3_7)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2u ⊗ B2u → E3/2g. -/
theorem fac_16_14_7 :
    (2 : ℤ) • (kr (adj (Mof b16_0)) (adj (Mof b14_0)) * (Mof D6hStar.c16_14_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c7_4_7)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2u ⊗ E1/2u → E1g. -/
theorem fac_16_15_2 :
    (2 : ℤ) • (kr (adj (Mof b16_0)) (adj (Mof b15_0)) * (Mof D6hStar.c16_15_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c7_6_1)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2u ⊗ E1/2u → E2g. -/
theorem fac_16_15_3 :
    (2 : ℤ) • (kr (adj (Mof b16_0)) (adj (Mof b15_0)) * (Mof D6hStar.c16_15_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c7_6_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2u ⊗ E3/2u → A1g. -/
theorem fac_16_16_0 :
    (2 : ℤ) • (kr (adj (Mof b16_0)) (adj (Mof b16_0)) * (Mof D6hStar.c16_16_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c7_7_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2u ⊗ E3/2u → A2g. -/
theorem fac_16_16_1 :
    (2 : ℤ) • (kr (adj (Mof b16_0)) (adj (Mof b16_0)) * (Mof D6hStar.c16_16_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c7_7_5)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2u ⊗ E3/2u → B1g. -/
theorem fac_16_16_4 :
    (2 : ℤ) • (kr (adj (Mof b16_0)) (adj (Mof b16_0)) * (Mof D6hStar.c16_16_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c7_7_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2u ⊗ E3/2u → B2g. -/
theorem fac_16_16_5 :
    (2 : ℤ) • (kr (adj (Mof b16_0)) (adj (Mof b16_0)) * (Mof D6hStar.c16_16_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c7_7_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2u ⊗ E5/2u → E1g. -/
theorem fac_16_17_2 :
    (2 : ℤ) • (kr (adj (Mof b16_0)) (adj (Mof b17_0)) * (Mof D6hStar.c16_17_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c7_8_1)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E3/2u ⊗ E5/2u → E2g. -/
theorem fac_16_17_3 :
    (2 : ℤ) • (kr (adj (Mof b16_0)) (adj (Mof b17_0)) * (Mof D6hStar.c16_17_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c7_8_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2u ⊗ A1g → E5/2u. -/
theorem fac_17_0_17 :
    (2 : ℤ) • (kr (adj (Mof b17_0)) (adj (Mof b0_0)) * (Mof D6hStar.c17_0_17 * Mof b17_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c8_0_8)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2u ⊗ A2g → E5/2u. -/
theorem fac_17_1_17 :
    (2 : ℤ) • (kr (adj (Mof b17_0)) (adj (Mof b1_0)) * (Mof D6hStar.c17_1_17 * Mof b17_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c8_5_8)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2u ⊗ E1g → E3/2u. -/
theorem fac_17_2_16 :
    (2 : ℤ) • (kr (adj (Mof b17_0)) (adj (Mof b2_0)) * (Mof D6hStar.c17_2_16 * Mof b16_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c8_1_7)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2u ⊗ E1g → E5/2u. -/
theorem fac_17_2_17 :
    (2 : ℤ) • (kr (adj (Mof b17_0)) (adj (Mof b2_0)) * (Mof D6hStar.c17_2_17 * Mof b17_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c8_1_8)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2u ⊗ E2g → E1/2u. -/
theorem fac_17_3_15 :
    (2 : ℤ) • (kr (adj (Mof b17_0)) (adj (Mof b3_0)) * (Mof D6hStar.c17_3_15 * Mof b15_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c8_2_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2u ⊗ E2g → E3/2u. -/
theorem fac_17_3_16 :
    (2 : ℤ) • (kr (adj (Mof b17_0)) (adj (Mof b3_0)) * (Mof D6hStar.c17_3_16 * Mof b16_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c8_2_7)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2u ⊗ B1g → E1/2u. -/
theorem fac_17_4_15 :
    (2 : ℤ) • (kr (adj (Mof b17_0)) (adj (Mof b4_0)) * (Mof D6hStar.c17_4_15 * Mof b15_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c8_4_6)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2u ⊗ B2g → E1/2u. -/
theorem fac_17_5_15 :
    (2 : ℤ) • (kr (adj (Mof b17_0)) (adj (Mof b5_0)) * (Mof D6hStar.c17_5_15 * Mof b15_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c8_3_6)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2u ⊗ E1/2g → E2u. -/
theorem fac_17_6_12 :
    (2 : ℤ) • (kr (adj (Mof b17_0)) (adj (Mof b6_0)) * (Mof D6hStar.c17_6_12 * Mof b12_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c8_6_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2u ⊗ E1/2g → B1u. -/
theorem fac_17_6_13 :
    (2 : ℤ) • (kr (adj (Mof b17_0)) (adj (Mof b6_0)) * (Mof D6hStar.c17_6_13 * Mof b13_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c8_6_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2u ⊗ E1/2g → B2u. -/
theorem fac_17_6_14 :
    (2 : ℤ) • (kr (adj (Mof b17_0)) (adj (Mof b6_0)) * (Mof D6hStar.c17_6_14 * Mof b14_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c8_6_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2u ⊗ E3/2g → E1u. -/
theorem fac_17_7_11 :
    (2 : ℤ) • (kr (adj (Mof b17_0)) (adj (Mof b7_0)) * (Mof D6hStar.c17_7_11 * Mof b11_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c8_7_1)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2u ⊗ E3/2g → E2u. -/
theorem fac_17_7_12 :
    (2 : ℤ) • (kr (adj (Mof b17_0)) (adj (Mof b7_0)) * (Mof D6hStar.c17_7_12 * Mof b12_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c8_7_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2u ⊗ E5/2g → A1u. -/
theorem fac_17_8_9 :
    (2 : ℤ) • (kr (adj (Mof b17_0)) (adj (Mof b8_0)) * (Mof D6hStar.c17_8_9 * Mof b9_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c8_8_5)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2u ⊗ E5/2g → A2u. -/
theorem fac_17_8_10 :
    (2 : ℤ) • (kr (adj (Mof b17_0)) (adj (Mof b8_0)) * (Mof D6hStar.c17_8_10 * Mof b10_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c8_8_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2u ⊗ E5/2g → E1u. -/
theorem fac_17_8_11 :
    (2 : ℤ) • (kr (adj (Mof b17_0)) (adj (Mof b8_0)) * (Mof D6hStar.c17_8_11 * Mof b11_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c8_8_1)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2u ⊗ A1u → E5/2g. -/
theorem fac_17_9_8 :
    (2 : ℤ) • (kr (adj (Mof b17_0)) (adj (Mof b9_0)) * (Mof D6hStar.c17_9_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c8_5_8)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2u ⊗ A2u → E5/2g. -/
theorem fac_17_10_8 :
    (2 : ℤ) • (kr (adj (Mof b17_0)) (adj (Mof b10_0)) * (Mof D6hStar.c17_10_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c8_0_8)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2u ⊗ E1u → E3/2g. -/
theorem fac_17_11_7 :
    (2 : ℤ) • (kr (adj (Mof b17_0)) (adj (Mof b11_0)) * (Mof D6hStar.c17_11_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c8_1_7)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2u ⊗ E1u → E5/2g. -/
theorem fac_17_11_8 :
    (2 : ℤ) • (kr (adj (Mof b17_0)) (adj (Mof b11_0)) * (Mof D6hStar.c17_11_8 * Mof b8_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c8_1_8)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2u ⊗ E2u → E1/2g. -/
theorem fac_17_12_6 :
    (2 : ℤ) • (kr (adj (Mof b17_0)) (adj (Mof b12_0)) * (Mof D6hStar.c17_12_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c8_2_6)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2u ⊗ E2u → E3/2g. -/
theorem fac_17_12_7 :
    (2 : ℤ) • (kr (adj (Mof b17_0)) (adj (Mof b12_0)) * (Mof D6hStar.c17_12_7 * Mof b7_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c8_2_7)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2u ⊗ B1u → E1/2g. -/
theorem fac_17_13_6 :
    (2 : ℤ) • (kr (adj (Mof b17_0)) (adj (Mof b13_0)) * (Mof D6hStar.c17_13_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c8_3_6)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2u ⊗ B2u → E1/2g. -/
theorem fac_17_14_6 :
    (2 : ℤ) • (kr (adj (Mof b17_0)) (adj (Mof b14_0)) * (Mof D6hStar.c17_14_6 * Mof b6_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c8_4_6)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2u ⊗ E1/2u → E2g. -/
theorem fac_17_15_3 :
    (2 : ℤ) • (kr (adj (Mof b17_0)) (adj (Mof b15_0)) * (Mof D6hStar.c17_15_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c8_6_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2u ⊗ E1/2u → B1g. -/
theorem fac_17_15_4 :
    (2 : ℤ) • (kr (adj (Mof b17_0)) (adj (Mof b15_0)) * (Mof D6hStar.c17_15_4 * Mof b4_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c8_6_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2u ⊗ E1/2u → B2g. -/
theorem fac_17_15_5 :
    (2 : ℤ) • (kr (adj (Mof b17_0)) (adj (Mof b15_0)) * (Mof D6hStar.c17_15_5 * Mof b5_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c8_6_3)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2u ⊗ E3/2u → E1g. -/
theorem fac_17_16_2 :
    (2 : ℤ) • (kr (adj (Mof b17_0)) (adj (Mof b16_0)) * (Mof D6hStar.c17_16_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c8_7_1)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2u ⊗ E3/2u → E2g. -/
theorem fac_17_16_3 :
    (2 : ℤ) • (kr (adj (Mof b17_0)) (adj (Mof b16_0)) * (Mof D6hStar.c17_16_3 * Mof b3_0)) = (2 : ℤ) • (([(t 0 (-1), C6vStar.c8_7_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2u ⊗ E5/2u → A1g. -/
theorem fac_17_17_0 :
    (2 : ℤ) • (kr (adj (Mof b17_0)) (adj (Mof b17_0)) * (Mof D6hStar.c17_17_0 * Mof b0_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c8_8_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2u ⊗ E5/2u → A2g. -/
theorem fac_17_17_1 :
    (2 : ℤ) • (kr (adj (Mof b17_0)) (adj (Mof b17_0)) * (Mof D6hStar.c17_17_1 * Mof b1_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c8_8_5)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2u ⊗ E5/2u → E1g. -/
theorem fac_17_17_2 :
    (2 : ℤ) • (kr (adj (Mof b17_0)) (adj (Mof b17_0)) * (Mof D6hStar.c17_17_2 * Mof b2_0)) = (2 : ℤ) • (([(t 0 1, C6vStar.c8_8_1)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)

end TabCertQ.BrD6h_C6vStar
