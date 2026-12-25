import LeanFS.TabBranch
import LeanFS.TabOhStarData
import LeanFS.TabTdStarData
import LeanFS.TabBrD3_C3Star

/-!
# The branching `Oh* ⊃ Td*` (table `branch_Oh_Td_double.json`, generated)

Written by `tools/gen_lean_branch.py`; do not edit. The numbers are those of the table: `emb h` the element of
`Oh*` that is the element `h` of `Td*`, `b<x>_<a>` the matrix of the branch `a` of irrep `x` times the
scale `1`. Irreps of `Oh*`: `0` = A1g, `1` = T1g, `2` = Eg, `3` = T2g, `4` = A2g, `5` = E1/2g, `6` = G3/2g, `7` = E5/2g, `8` = A1u, `9` = T1u, `10` = Eu, `11` = T2u, `12` = A2u, `13` = E1/2u, `14` = G3/2u, `15` = E5/2u; of `Td*`: `0` = A1, `1` = T2, `2` = E, `3` = T1, `4` = A2, `5` = E1/2, `6` = G3/2, `7` = E5/2.
* `emb_mul`, `emb_inj` : `emb` is an injective homomorphism;
* `br_<x>` : the branches of irrep `x` intertwine, are isometries, orthogonal to each other, and complete;
* `fac_<x>_<y>_<z>` : each coupling of the group, between the adapted bases, as a combination of the couplings of
  the subgroup; the numbers are the factors of the table times `10`.
(It imports `TabBrD3_C3Star` only so that the tables are built one after another.)
-/

namespace TabCertQ.BrOh_TdStar

open TabCertQ

set_option maxRecDepth 100000

def embT : BT ℕ := BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.lf (0)) (BT.lf (56))) (BT.lf (79))) (BT.nd (BT.nd (BT.lf (71)) (BT.lf (95))) (BT.lf (42)))) (BT.nd (BT.nd (BT.nd (BT.lf (63)) (BT.lf (20))) (BT.lf (44))) (BT.nd (BT.nd (BT.lf (38)) (BT.lf (27))) (BT.lf (87))))) (BT.nd (BT.nd (BT.nd (BT.nd (BT.lf (57)) (BT.lf (85))) (BT.lf (40))) (BT.nd (BT.nd (BT.lf (32)) (BT.lf (62))) (BT.lf (53)))) (BT.nd (BT.nd (BT.nd (BT.lf (24)) (BT.lf (59))) (BT.lf (46))) (BT.nd (BT.nd (BT.lf (50)) (BT.lf (26))) (BT.lf (6)))))) (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.lf (1)) (BT.lf (19))) (BT.lf (81))) (BT.nd (BT.nd (BT.lf (73)) (BT.lf (18))) (BT.lf (91)))) (BT.nd (BT.nd (BT.nd (BT.lf (65)) (BT.lf (84))) (BT.lf (52))) (BT.nd (BT.nd (BT.lf (34)) (BT.lf (77))) (BT.lf (89))))) (BT.nd (BT.nd (BT.nd (BT.nd (BT.lf (3)) (BT.lf (10))) (BT.lf (78))) (BT.nd (BT.nd (BT.lf (70)) (BT.lf (76))) (BT.lf (21)))) (BT.nd (BT.nd (BT.nd (BT.lf (7)) (BT.lf (16))) (BT.lf (93))) (BT.nd (BT.nd (BT.lf (13)) (BT.lf (35))) (BT.lf (12))))))

def emb (h : Fin 48) : Fin 96 := ⟨embT.get h % 96, Nat.mod_lt _ (by decide)⟩

theorem emb_ok : embCheck OhStar.mul TdStar.mul emb = true := by decide +kernel
theorem emb_mul : ∀ g h, emb (TdStar.mul g h) = OhStar.mul (emb g) (emb h) := emb_mul_of_check emb_ok
theorem emb_inj : Function.Injective emb := emb_inj_of_check emb_ok

/-- A1g ⊃ A1. -/
def b0_0 : MV 1 1 := ![![t 0 1]]
/-- T1g ⊃ T1. -/
def b1_0 : MV 3 3 := ![![V.z, V.z, t 0 (-1)], ![t 0 1, V.z, V.z], ![V.z, t 0 (-1), V.z]]
/-- Eg ⊃ E. -/
def b2_0 : MV 2 2 := ![![t 0 1, V.z], ![V.z, t 0 1]]
/-- T2g ⊃ T2. -/
def b3_0 : MV 3 3 := ![![V.z, V.z, t 0 1], ![V.z, t 0 1, V.z], ![t 0 1, V.z, V.z]]
/-- A2g ⊃ A2. -/
def b4_0 : MV 1 1 := ![![t 0 1]]
/-- E1/2g ⊃ E1/2. -/
def b5_0 : MV 2 2 := ![![t 0 1, V.z], ![V.z, t 0 1]]
/-- G3/2g ⊃ G3/2. -/
def b6_0 : MV 4 4 := ![![t 0 1, V.z, V.z, V.z], ![V.z, t 0 1, V.z, V.z], ![V.z, V.z, t 0 1, V.z], ![V.z, V.z, V.z, t 0 1]]
/-- E5/2g ⊃ E5/2. -/
def b7_0 : MV 2 2 := ![![t 0 1, V.z], ![V.z, t 0 1]]
/-- A1u ⊃ A2. -/
def b8_0 : MV 1 1 := ![![t 0 1]]
/-- T1u ⊃ T2. -/
def b9_0 : MV 3 3 := ![![t 0 1, V.z, V.z], ![V.z, t 0 1, V.z], ![V.z, V.z, t 0 1]]
/-- Eu ⊃ E. -/
def b10_0 : MV 2 2 := ![![V.z, t 0 (-1)], ![t 0 1, V.z]]
/-- T2u ⊃ T1. -/
def b11_0 : MV 3 3 := ![![V.z, t 0 (-1), V.z], ![t 0 1, V.z, V.z], ![V.z, V.z, t 0 (-1)]]
/-- A2u ⊃ A1. -/
def b12_0 : MV 1 1 := ![![t 0 1]]
/-- E1/2u ⊃ E5/2. -/
def b13_0 : MV 2 2 := ![![t 0 1, V.z], ![V.z, t 0 (-1)]]
/-- G3/2u ⊃ G3/2. -/
def b14_0 : MV 4 4 := ![![V.z, V.z, t 0 (-1), V.z], ![V.z, V.z, V.z, t 0 1], ![t 0 1, V.z, V.z, V.z], ![V.z, t 0 (-1), V.z, V.z]]
/-- E5/2u ⊃ E1/2. -/
def b15_0 : MV 2 2 := ![![t 0 1, V.z], ![V.z, t 0 (-1)]]

theorem br_0 :
    (∀ h, (600 : ℤ) • (Mof (OhStar.r0 (emb h)) * Mof b0_0) = (1200 : ℤ) • (Mof b0_0 * Mof (TdStar.r0 h))) ∧
    adj (Mof b0_0) * Mof b0_0 = (1 : ℤ) • 1 ∧
    Mof b0_0 * adj (Mof b0_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b0_0 (adjW b0_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_1 :
    (∀ h, (600 : ℤ) • (Mof (OhStar.r1 (emb h)) * Mof b1_0) = (1200 : ℤ) • (Mof b1_0 * Mof (TdStar.r3 h))) ∧
    adj (Mof b1_0) * Mof b1_0 = (1 : ℤ) • 1 ∧
    Mof b1_0 * adj (Mof b1_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b1_0 (adjW b1_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_2 :
    (∀ h, (600 : ℤ) • (Mof (OhStar.r2 (emb h)) * Mof b2_0) = (1200 : ℤ) • (Mof b2_0 * Mof (TdStar.r2 h))) ∧
    adj (Mof b2_0) * Mof b2_0 = (1 : ℤ) • 1 ∧
    Mof b2_0 * adj (Mof b2_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b2_0 (adjW b2_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_3 :
    (∀ h, (600 : ℤ) • (Mof (OhStar.r3 (emb h)) * Mof b3_0) = (1200 : ℤ) • (Mof b3_0 * Mof (TdStar.r1 h))) ∧
    adj (Mof b3_0) * Mof b3_0 = (1 : ℤ) • 1 ∧
    Mof b3_0 * adj (Mof b3_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b3_0 (adjW b3_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_4 :
    (∀ h, (600 : ℤ) • (Mof (OhStar.r4 (emb h)) * Mof b4_0) = (1200 : ℤ) • (Mof b4_0 * Mof (TdStar.r4 h))) ∧
    adj (Mof b4_0) * Mof b4_0 = (1 : ℤ) • 1 ∧
    Mof b4_0 * adj (Mof b4_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b4_0 (adjW b4_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_5 :
    (∀ h, (600 : ℤ) • (Mof (OhStar.r5 (emb h)) * Mof b5_0) = (1200 : ℤ) • (Mof b5_0 * Mof (TdStar.r5 h))) ∧
    adj (Mof b5_0) * Mof b5_0 = (1 : ℤ) • 1 ∧
    Mof b5_0 * adj (Mof b5_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b5_0 (adjW b5_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_6 :
    (∀ h, (600 : ℤ) • (Mof (OhStar.r6 (emb h)) * Mof b6_0) = (1200 : ℤ) • (Mof b6_0 * Mof (TdStar.r6 h))) ∧
    adj (Mof b6_0) * Mof b6_0 = (1 : ℤ) • 1 ∧
    Mof b6_0 * adj (Mof b6_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b6_0 (adjW b6_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_7 :
    (∀ h, (600 : ℤ) • (Mof (OhStar.r7 (emb h)) * Mof b7_0) = (1200 : ℤ) • (Mof b7_0 * Mof (TdStar.r7 h))) ∧
    adj (Mof b7_0) * Mof b7_0 = (1 : ℤ) • 1 ∧
    Mof b7_0 * adj (Mof b7_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b7_0 (adjW b7_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_8 :
    (∀ h, (600 : ℤ) • (Mof (OhStar.r8 (emb h)) * Mof b8_0) = (1200 : ℤ) • (Mof b8_0 * Mof (TdStar.r4 h))) ∧
    adj (Mof b8_0) * Mof b8_0 = (1 : ℤ) • 1 ∧
    Mof b8_0 * adj (Mof b8_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b8_0 (adjW b8_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_9 :
    (∀ h, (600 : ℤ) • (Mof (OhStar.r9 (emb h)) * Mof b9_0) = (1200 : ℤ) • (Mof b9_0 * Mof (TdStar.r1 h))) ∧
    adj (Mof b9_0) * Mof b9_0 = (1 : ℤ) • 1 ∧
    Mof b9_0 * adj (Mof b9_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b9_0 (adjW b9_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_10 :
    (∀ h, (600 : ℤ) • (Mof (OhStar.r10 (emb h)) * Mof b10_0) = (1200 : ℤ) • (Mof b10_0 * Mof (TdStar.r2 h))) ∧
    adj (Mof b10_0) * Mof b10_0 = (1 : ℤ) • 1 ∧
    Mof b10_0 * adj (Mof b10_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b10_0 (adjW b10_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_11 :
    (∀ h, (600 : ℤ) • (Mof (OhStar.r11 (emb h)) * Mof b11_0) = (1200 : ℤ) • (Mof b11_0 * Mof (TdStar.r3 h))) ∧
    adj (Mof b11_0) * Mof b11_0 = (1 : ℤ) • 1 ∧
    Mof b11_0 * adj (Mof b11_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b11_0 (adjW b11_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_12 :
    (∀ h, (600 : ℤ) • (Mof (OhStar.r12 (emb h)) * Mof b12_0) = (1200 : ℤ) • (Mof b12_0 * Mof (TdStar.r0 h))) ∧
    adj (Mof b12_0) * Mof b12_0 = (1 : ℤ) • 1 ∧
    Mof b12_0 * adj (Mof b12_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b12_0 (adjW b12_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_13 :
    (∀ h, (600 : ℤ) • (Mof (OhStar.r13 (emb h)) * Mof b13_0) = (1200 : ℤ) • (Mof b13_0 * Mof (TdStar.r7 h))) ∧
    adj (Mof b13_0) * Mof b13_0 = (1 : ℤ) • 1 ∧
    Mof b13_0 * adj (Mof b13_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b13_0 (adjW b13_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_14 :
    (∀ h, (600 : ℤ) • (Mof (OhStar.r14 (emb h)) * Mof b14_0) = (1200 : ℤ) • (Mof b14_0 * Mof (TdStar.r6 h))) ∧
    adj (Mof b14_0) * Mof b14_0 = (1 : ℤ) • 1 ∧
    Mof b14_0 * adj (Mof b14_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b14_0 (adjW b14_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_15 :
    (∀ h, (600 : ℤ) • (Mof (OhStar.r15 (emb h)) * Mof b15_0) = (1200 : ℤ) • (Mof b15_0 * Mof (TdStar.r5 h))) ∧
    adj (Mof b15_0) * Mof b15_0 = (1 : ℤ) • 1 ∧
    Mof b15_0 * adj (Mof b15_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b15_0 (adjW b15_0)) (B := scW 1 oneW) (by decide +kernel)⟩

/-- A1g ⊗ A1g → A1g. -/
theorem fac_0_0_0 :
    (6000 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b0_0)) * (Mof OhStar.c0_0_0 * Mof b0_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1g ⊗ T1g → T1g. -/
theorem fac_0_1_1 :
    (6000 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b1_0)) * (Mof OhStar.c0_1_1 * Mof b1_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c0_3_3)] :
      List (V × MV (1 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1g ⊗ Eg → Eg. -/
theorem fac_0_2_2 :
    (6000 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b2_0)) * (Mof OhStar.c0_2_2 * Mof b2_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c0_2_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1g ⊗ T2g → T2g. -/
theorem fac_0_3_3 :
    (6000 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b3_0)) * (Mof OhStar.c0_3_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c0_1_1)] :
      List (V × MV (1 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1g ⊗ A2g → A2g. -/
theorem fac_0_4_4 :
    (6000 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b4_0)) * (Mof OhStar.c0_4_4 * Mof b4_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c0_4_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1g ⊗ E1/2g → E1/2g. -/
theorem fac_0_5_5 :
    (6000 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b5_0)) * (Mof OhStar.c0_5_5 * Mof b5_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c0_5_5)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1g ⊗ G3/2g → G3/2g. -/
theorem fac_0_6_6 :
    (6000 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b6_0)) * (Mof OhStar.c0_6_6 * Mof b6_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c0_6_6)] :
      List (V × MV (1 * 4) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1g ⊗ E5/2g → E5/2g. -/
theorem fac_0_7_7 :
    (6000 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b7_0)) * (Mof OhStar.c0_7_7 * Mof b7_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c0_7_7)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1g ⊗ A1u → A1u. -/
theorem fac_0_8_8 :
    (6000 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b8_0)) * (Mof OhStar.c0_8_8 * Mof b8_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c0_4_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1g ⊗ T1u → T1u. -/
theorem fac_0_9_9 :
    (6000 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b9_0)) * (Mof OhStar.c0_9_9 * Mof b9_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c0_1_1)] :
      List (V × MV (1 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1g ⊗ Eu → Eu. -/
theorem fac_0_10_10 :
    (6000 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b10_0)) * (Mof OhStar.c0_10_10 * Mof b10_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c0_2_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1g ⊗ T2u → T2u. -/
theorem fac_0_11_11 :
    (6000 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b11_0)) * (Mof OhStar.c0_11_11 * Mof b11_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c0_3_3)] :
      List (V × MV (1 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1g ⊗ A2u → A2u. -/
theorem fac_0_12_12 :
    (6000 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b12_0)) * (Mof OhStar.c0_12_12 * Mof b12_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1g ⊗ E1/2u → E1/2u. -/
theorem fac_0_13_13 :
    (6000 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b13_0)) * (Mof OhStar.c0_13_13 * Mof b13_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c0_7_7)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1g ⊗ G3/2u → G3/2u. -/
theorem fac_0_14_14 :
    (6000 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b14_0)) * (Mof OhStar.c0_14_14 * Mof b14_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c0_6_6)] :
      List (V × MV (1 * 4) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1g ⊗ E5/2u → E5/2u. -/
theorem fac_0_15_15 :
    (6000 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b15_0)) * (Mof OhStar.c0_15_15 * Mof b15_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c0_5_5)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1g ⊗ A1g → T1g. -/
theorem fac_1_0_1 :
    (6000 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b0_0)) * (Mof OhStar.c1_0_1 * Mof b1_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c3_0_3)] :
      List (V × MV (3 * 1) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1g ⊗ T1g → A1g. -/
theorem fac_1_1_0 :
    (6000 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof OhStar.c1_1_0 * Mof b0_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c3_3_0)] :
      List (V × MV (3 * 3) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1g ⊗ T1g → T1g. -/
theorem fac_1_1_1 :
    (6000 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof OhStar.c1_1_1 * Mof b1_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c3_3_3)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1g ⊗ T1g → Eg. -/
theorem fac_1_1_2 :
    (6000 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof OhStar.c1_1_2 * Mof b2_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c3_3_2)] :
      List (V × MV (3 * 3) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1g ⊗ T1g → T2g. -/
theorem fac_1_1_3 :
    (6000 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof OhStar.c1_1_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c3_3_1)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1g ⊗ Eg → T1g. -/
theorem fac_1_2_1 :
    (6000 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b2_0)) * (Mof OhStar.c1_2_1 * Mof b1_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c3_2_3)] :
      List (V × MV (3 * 2) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1g ⊗ Eg → T2g. -/
theorem fac_1_2_3 :
    (6000 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b2_0)) * (Mof OhStar.c1_2_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c3_2_1)] :
      List (V × MV (3 * 2) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1g ⊗ T2g → T1g. -/
theorem fac_1_3_1 :
    (6000 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b3_0)) * (Mof OhStar.c1_3_1 * Mof b1_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c3_1_3)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1g ⊗ T2g → Eg. -/
theorem fac_1_3_2 :
    (6000 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b3_0)) * (Mof OhStar.c1_3_2 * Mof b2_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c3_1_2)] :
      List (V × MV (3 * 3) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1g ⊗ T2g → T2g. -/
theorem fac_1_3_3 :
    (6000 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b3_0)) * (Mof OhStar.c1_3_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c3_1_1)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1g ⊗ T2g → A2g. -/
theorem fac_1_3_4 :
    (6000 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b3_0)) * (Mof OhStar.c1_3_4 * Mof b4_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c3_1_4)] :
      List (V × MV (3 * 3) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1g ⊗ A2g → T2g. -/
theorem fac_1_4_3 :
    (6000 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b4_0)) * (Mof OhStar.c1_4_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c3_4_1)] :
      List (V × MV (3 * 1) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1g ⊗ E1/2g → E1/2g. -/
theorem fac_1_5_5 :
    (6000 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b5_0)) * (Mof OhStar.c1_5_5 * Mof b5_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c3_5_5)] :
      List (V × MV (3 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1g ⊗ E1/2g → G3/2g. -/
theorem fac_1_5_6 :
    (6000 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b5_0)) * (Mof OhStar.c1_5_6 * Mof b6_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c3_5_6)] :
      List (V × MV (3 * 2) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1g ⊗ G3/2g → E1/2g. -/
theorem fac_1_6_5 :
    (6000 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b6_0)) * (Mof OhStar.c1_6_5 * Mof b5_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c3_6_5)] :
      List (V × MV (3 * 4) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1g ⊗ G3/2g → G3/2g. -/
theorem fac_1_6_6 :
    (6000 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b6_0)) * (Mof OhStar.c1_6_6_0 * Mof b6_0)) = (1200 : ℤ) • (([(t 1 5, TdStar.c3_6_6_0), (t 1 5, TdStar.c3_6_6_1)] :
      List (V × MV (3 * 4) 4)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6000 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b6_0)) * (Mof OhStar.c1_6_6_1 * Mof b6_0)) = (1200 : ℤ) • (([(t 1 5, TdStar.c3_6_6_0), (t 1 (-5), TdStar.c3_6_6_1)] :
      List (V × MV (3 * 4) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T1g ⊗ G3/2g → E5/2g. -/
theorem fac_1_6_7 :
    (6000 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b6_0)) * (Mof OhStar.c1_6_7 * Mof b7_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c3_6_7)] :
      List (V × MV (3 * 4) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1g ⊗ E5/2g → G3/2g. -/
theorem fac_1_7_6 :
    (6000 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b7_0)) * (Mof OhStar.c1_7_6 * Mof b6_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c3_7_6)] :
      List (V × MV (3 * 2) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1g ⊗ E5/2g → E5/2g. -/
theorem fac_1_7_7 :
    (6000 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b7_0)) * (Mof OhStar.c1_7_7 * Mof b7_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c3_7_7)] :
      List (V × MV (3 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1g ⊗ A1u → T1u. -/
theorem fac_1_8_9 :
    (6000 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b8_0)) * (Mof OhStar.c1_8_9 * Mof b9_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c3_4_1)] :
      List (V × MV (3 * 1) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1g ⊗ T1u → A1u. -/
theorem fac_1_9_8 :
    (6000 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b9_0)) * (Mof OhStar.c1_9_8 * Mof b8_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c3_1_4)] :
      List (V × MV (3 * 3) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1g ⊗ T1u → T1u. -/
theorem fac_1_9_9 :
    (6000 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b9_0)) * (Mof OhStar.c1_9_9 * Mof b9_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c3_1_1)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1g ⊗ T1u → Eu. -/
theorem fac_1_9_10 :
    (6000 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b9_0)) * (Mof OhStar.c1_9_10 * Mof b10_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c3_1_2)] :
      List (V × MV (3 * 3) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1g ⊗ T1u → T2u. -/
theorem fac_1_9_11 :
    (6000 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b9_0)) * (Mof OhStar.c1_9_11 * Mof b11_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c3_1_3)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1g ⊗ Eu → T1u. -/
theorem fac_1_10_9 :
    (6000 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b10_0)) * (Mof OhStar.c1_10_9 * Mof b9_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c3_2_1)] :
      List (V × MV (3 * 2) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1g ⊗ Eu → T2u. -/
theorem fac_1_10_11 :
    (6000 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b10_0)) * (Mof OhStar.c1_10_11 * Mof b11_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c3_2_3)] :
      List (V × MV (3 * 2) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1g ⊗ T2u → T1u. -/
theorem fac_1_11_9 :
    (6000 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b11_0)) * (Mof OhStar.c1_11_9 * Mof b9_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c3_3_1)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1g ⊗ T2u → Eu. -/
theorem fac_1_11_10 :
    (6000 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b11_0)) * (Mof OhStar.c1_11_10 * Mof b10_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c3_3_2)] :
      List (V × MV (3 * 3) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1g ⊗ T2u → T2u. -/
theorem fac_1_11_11 :
    (6000 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b11_0)) * (Mof OhStar.c1_11_11 * Mof b11_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c3_3_3)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1g ⊗ T2u → A2u. -/
theorem fac_1_11_12 :
    (6000 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b11_0)) * (Mof OhStar.c1_11_12 * Mof b12_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c3_3_0)] :
      List (V × MV (3 * 3) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1g ⊗ A2u → T2u. -/
theorem fac_1_12_11 :
    (6000 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b12_0)) * (Mof OhStar.c1_12_11 * Mof b11_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c3_0_3)] :
      List (V × MV (3 * 1) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1g ⊗ E1/2u → E1/2u. -/
theorem fac_1_13_13 :
    (6000 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b13_0)) * (Mof OhStar.c1_13_13 * Mof b13_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c3_7_7)] :
      List (V × MV (3 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1g ⊗ E1/2u → G3/2u. -/
theorem fac_1_13_14 :
    (6000 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b13_0)) * (Mof OhStar.c1_13_14 * Mof b14_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c3_7_6)] :
      List (V × MV (3 * 2) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1g ⊗ G3/2u → E1/2u. -/
theorem fac_1_14_13 :
    (6000 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b14_0)) * (Mof OhStar.c1_14_13 * Mof b13_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c3_6_7)] :
      List (V × MV (3 * 4) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1g ⊗ G3/2u → G3/2u. -/
theorem fac_1_14_14 :
    (6000 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b14_0)) * (Mof OhStar.c1_14_14_0 * Mof b14_0)) = (1200 : ℤ) • (([(t 1 (-5), TdStar.c3_6_6_0), (t 1 5, TdStar.c3_6_6_1)] :
      List (V × MV (3 * 4) 4)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6000 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b14_0)) * (Mof OhStar.c1_14_14_1 * Mof b14_0)) = (1200 : ℤ) • (([(t 1 (-5), TdStar.c3_6_6_0), (t 1 (-5), TdStar.c3_6_6_1)] :
      List (V × MV (3 * 4) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T1g ⊗ G3/2u → E5/2u. -/
theorem fac_1_14_15 :
    (6000 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b14_0)) * (Mof OhStar.c1_14_15 * Mof b15_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c3_6_5)] :
      List (V × MV (3 * 4) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1g ⊗ E5/2u → G3/2u. -/
theorem fac_1_15_14 :
    (6000 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b15_0)) * (Mof OhStar.c1_15_14 * Mof b14_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c3_5_6)] :
      List (V × MV (3 * 2) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1g ⊗ E5/2u → E5/2u. -/
theorem fac_1_15_15 :
    (6000 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b15_0)) * (Mof OhStar.c1_15_15 * Mof b15_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c3_5_5)] :
      List (V × MV (3 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ A1g → Eg. -/
theorem fac_2_0_2 :
    (6000 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b0_0)) * (Mof OhStar.c2_0_2 * Mof b2_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c2_0_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ T1g → T1g. -/
theorem fac_2_1_1 :
    (6000 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_0)) * (Mof OhStar.c2_1_1 * Mof b1_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c2_3_3)] :
      List (V × MV (2 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ T1g → T2g. -/
theorem fac_2_1_3 :
    (6000 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_0)) * (Mof OhStar.c2_1_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c2_3_1)] :
      List (V × MV (2 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ Eg → A1g. -/
theorem fac_2_2_0 :
    (6000 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_0)) * (Mof OhStar.c2_2_0 * Mof b0_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c2_2_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ Eg → Eg. -/
theorem fac_2_2_2 :
    (6000 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_0)) * (Mof OhStar.c2_2_2 * Mof b2_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c2_2_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ Eg → A2g. -/
theorem fac_2_2_4 :
    (6000 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_0)) * (Mof OhStar.c2_2_4 * Mof b4_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c2_2_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ T2g → T1g. -/
theorem fac_2_3_1 :
    (6000 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b3_0)) * (Mof OhStar.c2_3_1 * Mof b1_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c2_1_3)] :
      List (V × MV (2 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ T2g → T2g. -/
theorem fac_2_3_3 :
    (6000 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b3_0)) * (Mof OhStar.c2_3_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c2_1_1)] :
      List (V × MV (2 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ A2g → Eg. -/
theorem fac_2_4_2 :
    (6000 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b4_0)) * (Mof OhStar.c2_4_2 * Mof b2_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c2_4_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ E1/2g → G3/2g. -/
theorem fac_2_5_6 :
    (6000 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b5_0)) * (Mof OhStar.c2_5_6 * Mof b6_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c2_5_6)] :
      List (V × MV (2 * 2) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ G3/2g → E1/2g. -/
theorem fac_2_6_5 :
    (6000 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b6_0)) * (Mof OhStar.c2_6_5 * Mof b5_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c2_6_5)] :
      List (V × MV (2 * 4) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ G3/2g → G3/2g. -/
theorem fac_2_6_6 :
    (6000 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b6_0)) * (Mof OhStar.c2_6_6 * Mof b6_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c2_6_6)] :
      List (V × MV (2 * 4) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ G3/2g → E5/2g. -/
theorem fac_2_6_7 :
    (6000 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b6_0)) * (Mof OhStar.c2_6_7 * Mof b7_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c2_6_7)] :
      List (V × MV (2 * 4) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ E5/2g → G3/2g. -/
theorem fac_2_7_6 :
    (6000 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b7_0)) * (Mof OhStar.c2_7_6 * Mof b6_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c2_7_6)] :
      List (V × MV (2 * 2) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ A1u → Eu. -/
theorem fac_2_8_10 :
    (6000 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b8_0)) * (Mof OhStar.c2_8_10 * Mof b10_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c2_4_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ T1u → T1u. -/
theorem fac_2_9_9 :
    (6000 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b9_0)) * (Mof OhStar.c2_9_9 * Mof b9_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c2_1_1)] :
      List (V × MV (2 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ T1u → T2u. -/
theorem fac_2_9_11 :
    (6000 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b9_0)) * (Mof OhStar.c2_9_11 * Mof b11_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c2_1_3)] :
      List (V × MV (2 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ Eu → A1u. -/
theorem fac_2_10_8 :
    (6000 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b10_0)) * (Mof OhStar.c2_10_8 * Mof b8_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c2_2_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ Eu → Eu. -/
theorem fac_2_10_10 :
    (6000 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b10_0)) * (Mof OhStar.c2_10_10 * Mof b10_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c2_2_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ Eu → A2u. -/
theorem fac_2_10_12 :
    (6000 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b10_0)) * (Mof OhStar.c2_10_12 * Mof b12_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c2_2_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ T2u → T1u. -/
theorem fac_2_11_9 :
    (6000 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b11_0)) * (Mof OhStar.c2_11_9 * Mof b9_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c2_3_1)] :
      List (V × MV (2 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ T2u → T2u. -/
theorem fac_2_11_11 :
    (6000 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b11_0)) * (Mof OhStar.c2_11_11 * Mof b11_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c2_3_3)] :
      List (V × MV (2 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ A2u → Eu. -/
theorem fac_2_12_10 :
    (6000 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b12_0)) * (Mof OhStar.c2_12_10 * Mof b10_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c2_0_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ E1/2u → G3/2u. -/
theorem fac_2_13_14 :
    (6000 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b13_0)) * (Mof OhStar.c2_13_14 * Mof b14_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c2_7_6)] :
      List (V × MV (2 * 2) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ G3/2u → E1/2u. -/
theorem fac_2_14_13 :
    (6000 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b14_0)) * (Mof OhStar.c2_14_13 * Mof b13_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c2_6_7)] :
      List (V × MV (2 * 4) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ G3/2u → G3/2u. -/
theorem fac_2_14_14 :
    (6000 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b14_0)) * (Mof OhStar.c2_14_14 * Mof b14_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c2_6_6)] :
      List (V × MV (2 * 4) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ G3/2u → E5/2u. -/
theorem fac_2_14_15 :
    (6000 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b14_0)) * (Mof OhStar.c2_14_15 * Mof b15_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c2_6_5)] :
      List (V × MV (2 * 4) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ E5/2u → G3/2u. -/
theorem fac_2_15_14 :
    (6000 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b15_0)) * (Mof OhStar.c2_15_14 * Mof b14_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c2_5_6)] :
      List (V × MV (2 * 2) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2g ⊗ A1g → T2g. -/
theorem fac_3_0_3 :
    (6000 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b0_0)) * (Mof OhStar.c3_0_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c1_0_1)] :
      List (V × MV (3 * 1) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2g ⊗ T1g → T1g. -/
theorem fac_3_1_1 :
    (6000 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_0)) * (Mof OhStar.c3_1_1 * Mof b1_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c1_3_3)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2g ⊗ T1g → Eg. -/
theorem fac_3_1_2 :
    (6000 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_0)) * (Mof OhStar.c3_1_2 * Mof b2_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c1_3_2)] :
      List (V × MV (3 * 3) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2g ⊗ T1g → T2g. -/
theorem fac_3_1_3 :
    (6000 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_0)) * (Mof OhStar.c3_1_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c1_3_1)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2g ⊗ T1g → A2g. -/
theorem fac_3_1_4 :
    (6000 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_0)) * (Mof OhStar.c3_1_4 * Mof b4_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c1_3_4)] :
      List (V × MV (3 * 3) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2g ⊗ Eg → T1g. -/
theorem fac_3_2_1 :
    (6000 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b2_0)) * (Mof OhStar.c3_2_1 * Mof b1_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c1_2_3)] :
      List (V × MV (3 * 2) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2g ⊗ Eg → T2g. -/
theorem fac_3_2_3 :
    (6000 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b2_0)) * (Mof OhStar.c3_2_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c1_2_1)] :
      List (V × MV (3 * 2) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2g ⊗ T2g → A1g. -/
theorem fac_3_3_0 :
    (6000 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_0)) * (Mof OhStar.c3_3_0 * Mof b0_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c1_1_0)] :
      List (V × MV (3 * 3) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2g ⊗ T2g → T1g. -/
theorem fac_3_3_1 :
    (6000 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_0)) * (Mof OhStar.c3_3_1 * Mof b1_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c1_1_3)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2g ⊗ T2g → Eg. -/
theorem fac_3_3_2 :
    (6000 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_0)) * (Mof OhStar.c3_3_2 * Mof b2_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c1_1_2)] :
      List (V × MV (3 * 3) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2g ⊗ T2g → T2g. -/
theorem fac_3_3_3 :
    (6000 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_0)) * (Mof OhStar.c3_3_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c1_1_1)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2g ⊗ A2g → T1g. -/
theorem fac_3_4_1 :
    (6000 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b4_0)) * (Mof OhStar.c3_4_1 * Mof b1_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c1_4_3)] :
      List (V × MV (3 * 1) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2g ⊗ E1/2g → G3/2g. -/
theorem fac_3_5_6 :
    (6000 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b5_0)) * (Mof OhStar.c3_5_6 * Mof b6_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c1_5_6)] :
      List (V × MV (3 * 2) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2g ⊗ E1/2g → E5/2g. -/
theorem fac_3_5_7 :
    (6000 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b5_0)) * (Mof OhStar.c3_5_7 * Mof b7_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c1_5_7)] :
      List (V × MV (3 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2g ⊗ G3/2g → E1/2g. -/
theorem fac_3_6_5 :
    (6000 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b6_0)) * (Mof OhStar.c3_6_5 * Mof b5_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c1_6_5)] :
      List (V × MV (3 * 4) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2g ⊗ G3/2g → G3/2g. -/
theorem fac_3_6_6 :
    (6000 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b6_0)) * (Mof OhStar.c3_6_6_0 * Mof b6_0)) = (1200 : ℤ) • (([(t 5 1, TdStar.c1_6_6_0), (t 5 3, TdStar.c1_6_6_1)] :
      List (V × MV (3 * 4) 4)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6000 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b6_0)) * (Mof OhStar.c3_6_6_1 * Mof b6_0)) = (1200 : ℤ) • (([(t 5 3, TdStar.c1_6_6_0), (t 5 (-1), TdStar.c1_6_6_1)] :
      List (V × MV (3 * 4) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T2g ⊗ G3/2g → E5/2g. -/
theorem fac_3_6_7 :
    (6000 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b6_0)) * (Mof OhStar.c3_6_7 * Mof b7_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c1_6_7)] :
      List (V × MV (3 * 4) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2g ⊗ E5/2g → E1/2g. -/
theorem fac_3_7_5 :
    (6000 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b7_0)) * (Mof OhStar.c3_7_5 * Mof b5_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c1_7_5)] :
      List (V × MV (3 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2g ⊗ E5/2g → G3/2g. -/
theorem fac_3_7_6 :
    (6000 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b7_0)) * (Mof OhStar.c3_7_6 * Mof b6_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c1_7_6)] :
      List (V × MV (3 * 2) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2g ⊗ A1u → T2u. -/
theorem fac_3_8_11 :
    (6000 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b8_0)) * (Mof OhStar.c3_8_11 * Mof b11_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c1_4_3)] :
      List (V × MV (3 * 1) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2g ⊗ T1u → T1u. -/
theorem fac_3_9_9 :
    (6000 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b9_0)) * (Mof OhStar.c3_9_9 * Mof b9_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c1_1_1)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2g ⊗ T1u → Eu. -/
theorem fac_3_9_10 :
    (6000 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b9_0)) * (Mof OhStar.c3_9_10 * Mof b10_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c1_1_2)] :
      List (V × MV (3 * 3) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2g ⊗ T1u → T2u. -/
theorem fac_3_9_11 :
    (6000 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b9_0)) * (Mof OhStar.c3_9_11 * Mof b11_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c1_1_3)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2g ⊗ T1u → A2u. -/
theorem fac_3_9_12 :
    (6000 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b9_0)) * (Mof OhStar.c3_9_12 * Mof b12_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c1_1_0)] :
      List (V × MV (3 * 3) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2g ⊗ Eu → T1u. -/
theorem fac_3_10_9 :
    (6000 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b10_0)) * (Mof OhStar.c3_10_9 * Mof b9_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c1_2_1)] :
      List (V × MV (3 * 2) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2g ⊗ Eu → T2u. -/
theorem fac_3_10_11 :
    (6000 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b10_0)) * (Mof OhStar.c3_10_11 * Mof b11_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c1_2_3)] :
      List (V × MV (3 * 2) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2g ⊗ T2u → A1u. -/
theorem fac_3_11_8 :
    (6000 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b11_0)) * (Mof OhStar.c3_11_8 * Mof b8_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c1_3_4)] :
      List (V × MV (3 * 3) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2g ⊗ T2u → T1u. -/
theorem fac_3_11_9 :
    (6000 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b11_0)) * (Mof OhStar.c3_11_9 * Mof b9_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c1_3_1)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2g ⊗ T2u → Eu. -/
theorem fac_3_11_10 :
    (6000 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b11_0)) * (Mof OhStar.c3_11_10 * Mof b10_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c1_3_2)] :
      List (V × MV (3 * 3) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2g ⊗ T2u → T2u. -/
theorem fac_3_11_11 :
    (6000 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b11_0)) * (Mof OhStar.c3_11_11 * Mof b11_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c1_3_3)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2g ⊗ A2u → T1u. -/
theorem fac_3_12_9 :
    (6000 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b12_0)) * (Mof OhStar.c3_12_9 * Mof b9_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c1_0_1)] :
      List (V × MV (3 * 1) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2g ⊗ E1/2u → G3/2u. -/
theorem fac_3_13_14 :
    (6000 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b13_0)) * (Mof OhStar.c3_13_14 * Mof b14_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c1_7_6)] :
      List (V × MV (3 * 2) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2g ⊗ E1/2u → E5/2u. -/
theorem fac_3_13_15 :
    (6000 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b13_0)) * (Mof OhStar.c3_13_15 * Mof b15_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c1_7_5)] :
      List (V × MV (3 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2g ⊗ G3/2u → E1/2u. -/
theorem fac_3_14_13 :
    (6000 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b14_0)) * (Mof OhStar.c3_14_13 * Mof b13_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c1_6_7)] :
      List (V × MV (3 * 4) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2g ⊗ G3/2u → G3/2u. -/
theorem fac_3_14_14 :
    (6000 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b14_0)) * (Mof OhStar.c3_14_14_0 * Mof b14_0)) = (1200 : ℤ) • (([(t 5 3, TdStar.c1_6_6_0), (t 5 1, TdStar.c1_6_6_1)] :
      List (V × MV (3 * 4) 4)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6000 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b14_0)) * (Mof OhStar.c3_14_14_1 * Mof b14_0)) = (1200 : ℤ) • (([(t 5 (-1), TdStar.c1_6_6_0), (t 5 3, TdStar.c1_6_6_1)] :
      List (V × MV (3 * 4) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T2g ⊗ G3/2u → E5/2u. -/
theorem fac_3_14_15 :
    (6000 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b14_0)) * (Mof OhStar.c3_14_15 * Mof b15_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c1_6_5)] :
      List (V × MV (3 * 4) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2g ⊗ E5/2u → E1/2u. -/
theorem fac_3_15_13 :
    (6000 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b15_0)) * (Mof OhStar.c3_15_13 * Mof b13_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c1_5_7)] :
      List (V × MV (3 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2g ⊗ E5/2u → G3/2u. -/
theorem fac_3_15_14 :
    (6000 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b15_0)) * (Mof OhStar.c3_15_14 * Mof b14_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c1_5_6)] :
      List (V × MV (3 * 2) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ A1g → A2g. -/
theorem fac_4_0_4 :
    (6000 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b0_0)) * (Mof OhStar.c4_0_4 * Mof b4_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c4_0_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ T1g → T2g. -/
theorem fac_4_1_3 :
    (6000 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b1_0)) * (Mof OhStar.c4_1_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c4_3_1)] :
      List (V × MV (1 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ Eg → Eg. -/
theorem fac_4_2_2 :
    (6000 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b2_0)) * (Mof OhStar.c4_2_2 * Mof b2_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c4_2_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ T2g → T1g. -/
theorem fac_4_3_1 :
    (6000 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b3_0)) * (Mof OhStar.c4_3_1 * Mof b1_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c4_1_3)] :
      List (V × MV (1 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ A2g → A1g. -/
theorem fac_4_4_0 :
    (6000 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b4_0)) * (Mof OhStar.c4_4_0 * Mof b0_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c4_4_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ E1/2g → E5/2g. -/
theorem fac_4_5_7 :
    (6000 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b5_0)) * (Mof OhStar.c4_5_7 * Mof b7_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c4_5_7)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ G3/2g → G3/2g. -/
theorem fac_4_6_6 :
    (6000 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b6_0)) * (Mof OhStar.c4_6_6 * Mof b6_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c4_6_6)] :
      List (V × MV (1 * 4) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ E5/2g → E1/2g. -/
theorem fac_4_7_5 :
    (6000 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b7_0)) * (Mof OhStar.c4_7_5 * Mof b5_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c4_7_5)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ A1u → A2u. -/
theorem fac_4_8_12 :
    (6000 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b8_0)) * (Mof OhStar.c4_8_12 * Mof b12_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c4_4_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ T1u → T2u. -/
theorem fac_4_9_11 :
    (6000 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b9_0)) * (Mof OhStar.c4_9_11 * Mof b11_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c4_1_3)] :
      List (V × MV (1 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ Eu → Eu. -/
theorem fac_4_10_10 :
    (6000 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b10_0)) * (Mof OhStar.c4_10_10 * Mof b10_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c4_2_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ T2u → T1u. -/
theorem fac_4_11_9 :
    (6000 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b11_0)) * (Mof OhStar.c4_11_9 * Mof b9_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c4_3_1)] :
      List (V × MV (1 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ A2u → A1u. -/
theorem fac_4_12_8 :
    (6000 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b12_0)) * (Mof OhStar.c4_12_8 * Mof b8_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c4_0_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ E1/2u → E5/2u. -/
theorem fac_4_13_15 :
    (6000 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b13_0)) * (Mof OhStar.c4_13_15 * Mof b15_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c4_7_5)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ G3/2u → G3/2u. -/
theorem fac_4_14_14 :
    (6000 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b14_0)) * (Mof OhStar.c4_14_14 * Mof b14_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c4_6_6)] :
      List (V × MV (1 * 4) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ E5/2u → E1/2u. -/
theorem fac_4_15_13 :
    (6000 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b15_0)) * (Mof OhStar.c4_15_13 * Mof b13_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c4_5_7)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ A1g → E1/2g. -/
theorem fac_5_0_5 :
    (6000 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b0_0)) * (Mof OhStar.c5_0_5 * Mof b5_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c5_0_5)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ T1g → E1/2g. -/
theorem fac_5_1_5 :
    (6000 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b1_0)) * (Mof OhStar.c5_1_5 * Mof b5_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c5_3_5)] :
      List (V × MV (2 * 3) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ T1g → G3/2g. -/
theorem fac_5_1_6 :
    (6000 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b1_0)) * (Mof OhStar.c5_1_6 * Mof b6_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c5_3_6)] :
      List (V × MV (2 * 3) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ Eg → G3/2g. -/
theorem fac_5_2_6 :
    (6000 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b2_0)) * (Mof OhStar.c5_2_6 * Mof b6_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c5_2_6)] :
      List (V × MV (2 * 2) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ T2g → G3/2g. -/
theorem fac_5_3_6 :
    (6000 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b3_0)) * (Mof OhStar.c5_3_6 * Mof b6_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c5_1_6)] :
      List (V × MV (2 * 3) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ T2g → E5/2g. -/
theorem fac_5_3_7 :
    (6000 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b3_0)) * (Mof OhStar.c5_3_7 * Mof b7_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c5_1_7)] :
      List (V × MV (2 * 3) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ A2g → E5/2g. -/
theorem fac_5_4_7 :
    (6000 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b4_0)) * (Mof OhStar.c5_4_7 * Mof b7_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c5_4_7)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ E1/2g → A1g. -/
theorem fac_5_5_0 :
    (6000 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b5_0)) * (Mof OhStar.c5_5_0 * Mof b0_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c5_5_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ E1/2g → T1g. -/
theorem fac_5_5_1 :
    (6000 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b5_0)) * (Mof OhStar.c5_5_1 * Mof b1_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c5_5_3)] :
      List (V × MV (2 * 2) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ G3/2g → T1g. -/
theorem fac_5_6_1 :
    (6000 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b6_0)) * (Mof OhStar.c5_6_1 * Mof b1_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c5_6_3)] :
      List (V × MV (2 * 4) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ G3/2g → Eg. -/
theorem fac_5_6_2 :
    (6000 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b6_0)) * (Mof OhStar.c5_6_2 * Mof b2_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c5_6_2)] :
      List (V × MV (2 * 4) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ G3/2g → T2g. -/
theorem fac_5_6_3 :
    (6000 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b6_0)) * (Mof OhStar.c5_6_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c5_6_1)] :
      List (V × MV (2 * 4) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ E5/2g → T2g. -/
theorem fac_5_7_3 :
    (6000 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b7_0)) * (Mof OhStar.c5_7_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c5_7_1)] :
      List (V × MV (2 * 2) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ E5/2g → A2g. -/
theorem fac_5_7_4 :
    (6000 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b7_0)) * (Mof OhStar.c5_7_4 * Mof b4_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c5_7_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ A1u → E1/2u. -/
theorem fac_5_8_13 :
    (6000 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b8_0)) * (Mof OhStar.c5_8_13 * Mof b13_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c5_4_7)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ T1u → E1/2u. -/
theorem fac_5_9_13 :
    (6000 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b9_0)) * (Mof OhStar.c5_9_13 * Mof b13_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c5_1_7)] :
      List (V × MV (2 * 3) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ T1u → G3/2u. -/
theorem fac_5_9_14 :
    (6000 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b9_0)) * (Mof OhStar.c5_9_14 * Mof b14_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c5_1_6)] :
      List (V × MV (2 * 3) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ Eu → G3/2u. -/
theorem fac_5_10_14 :
    (6000 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b10_0)) * (Mof OhStar.c5_10_14 * Mof b14_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c5_2_6)] :
      List (V × MV (2 * 2) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ T2u → G3/2u. -/
theorem fac_5_11_14 :
    (6000 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b11_0)) * (Mof OhStar.c5_11_14 * Mof b14_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c5_3_6)] :
      List (V × MV (2 * 3) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ T2u → E5/2u. -/
theorem fac_5_11_15 :
    (6000 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b11_0)) * (Mof OhStar.c5_11_15 * Mof b15_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c5_3_5)] :
      List (V × MV (2 * 3) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ A2u → E5/2u. -/
theorem fac_5_12_15 :
    (6000 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b12_0)) * (Mof OhStar.c5_12_15 * Mof b15_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c5_0_5)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ E1/2u → A1u. -/
theorem fac_5_13_8 :
    (6000 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b13_0)) * (Mof OhStar.c5_13_8 * Mof b8_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c5_7_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ E1/2u → T1u. -/
theorem fac_5_13_9 :
    (6000 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b13_0)) * (Mof OhStar.c5_13_9 * Mof b9_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c5_7_1)] :
      List (V × MV (2 * 2) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ G3/2u → T1u. -/
theorem fac_5_14_9 :
    (6000 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b14_0)) * (Mof OhStar.c5_14_9 * Mof b9_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c5_6_1)] :
      List (V × MV (2 * 4) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ G3/2u → Eu. -/
theorem fac_5_14_10 :
    (6000 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b14_0)) * (Mof OhStar.c5_14_10 * Mof b10_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c5_6_2)] :
      List (V × MV (2 * 4) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ G3/2u → T2u. -/
theorem fac_5_14_11 :
    (6000 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b14_0)) * (Mof OhStar.c5_14_11 * Mof b11_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c5_6_3)] :
      List (V × MV (2 * 4) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ E5/2u → T2u. -/
theorem fac_5_15_11 :
    (6000 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b15_0)) * (Mof OhStar.c5_15_11 * Mof b11_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c5_5_3)] :
      List (V × MV (2 * 2) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2g ⊗ E5/2u → A2u. -/
theorem fac_5_15_12 :
    (6000 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b15_0)) * (Mof OhStar.c5_15_12 * Mof b12_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c5_5_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2g ⊗ A1g → G3/2g. -/
theorem fac_6_0_6 :
    (6000 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b0_0)) * (Mof OhStar.c6_0_6 * Mof b6_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c6_0_6)] :
      List (V × MV (4 * 1) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2g ⊗ T1g → E1/2g. -/
theorem fac_6_1_5 :
    (6000 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b1_0)) * (Mof OhStar.c6_1_5 * Mof b5_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c6_3_5)] :
      List (V × MV (4 * 3) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2g ⊗ T1g → G3/2g. -/
theorem fac_6_1_6 :
    (6000 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b1_0)) * (Mof OhStar.c6_1_6_0 * Mof b6_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c6_3_6_0)] :
      List (V × MV (4 * 3) 4)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6000 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b1_0)) * (Mof OhStar.c6_1_6_1 * Mof b6_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c6_3_6_1)] :
      List (V × MV (4 * 3) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- G3/2g ⊗ T1g → E5/2g. -/
theorem fac_6_1_7 :
    (6000 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b1_0)) * (Mof OhStar.c6_1_7 * Mof b7_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c6_3_7)] :
      List (V × MV (4 * 3) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2g ⊗ Eg → E1/2g. -/
theorem fac_6_2_5 :
    (6000 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b2_0)) * (Mof OhStar.c6_2_5 * Mof b5_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c6_2_5)] :
      List (V × MV (4 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2g ⊗ Eg → G3/2g. -/
theorem fac_6_2_6 :
    (6000 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b2_0)) * (Mof OhStar.c6_2_6 * Mof b6_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c6_2_6)] :
      List (V × MV (4 * 2) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2g ⊗ Eg → E5/2g. -/
theorem fac_6_2_7 :
    (6000 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b2_0)) * (Mof OhStar.c6_2_7 * Mof b7_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c6_2_7)] :
      List (V × MV (4 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2g ⊗ T2g → E1/2g. -/
theorem fac_6_3_5 :
    (6000 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b3_0)) * (Mof OhStar.c6_3_5 * Mof b5_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c6_1_5)] :
      List (V × MV (4 * 3) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2g ⊗ T2g → G3/2g. -/
theorem fac_6_3_6 :
    (6000 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b3_0)) * (Mof OhStar.c6_3_6_0 * Mof b6_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c6_1_6_0)] :
      List (V × MV (4 * 3) 4)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6000 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b3_0)) * (Mof OhStar.c6_3_6_1 * Mof b6_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c6_1_6_1)] :
      List (V × MV (4 * 3) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- G3/2g ⊗ T2g → E5/2g. -/
theorem fac_6_3_7 :
    (6000 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b3_0)) * (Mof OhStar.c6_3_7 * Mof b7_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c6_1_7)] :
      List (V × MV (4 * 3) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2g ⊗ A2g → G3/2g. -/
theorem fac_6_4_6 :
    (6000 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b4_0)) * (Mof OhStar.c6_4_6 * Mof b6_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c6_4_6)] :
      List (V × MV (4 * 1) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2g ⊗ E1/2g → T1g. -/
theorem fac_6_5_1 :
    (6000 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b5_0)) * (Mof OhStar.c6_5_1 * Mof b1_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c6_5_3)] :
      List (V × MV (4 * 2) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2g ⊗ E1/2g → Eg. -/
theorem fac_6_5_2 :
    (6000 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b5_0)) * (Mof OhStar.c6_5_2 * Mof b2_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c6_5_2)] :
      List (V × MV (4 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2g ⊗ E1/2g → T2g. -/
theorem fac_6_5_3 :
    (6000 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b5_0)) * (Mof OhStar.c6_5_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c6_5_1)] :
      List (V × MV (4 * 2) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2g ⊗ G3/2g → A1g. -/
theorem fac_6_6_0 :
    (6000 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b6_0)) * (Mof OhStar.c6_6_0 * Mof b0_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c6_6_0)] :
      List (V × MV (4 * 4) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2g ⊗ G3/2g → T1g. -/
theorem fac_6_6_1 :
    (6000 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b6_0)) * (Mof OhStar.c6_6_1_0 * Mof b1_0)) = (1200 : ℤ) • (([(t 5 (-1), TdStar.c6_6_3_0), (t 5 (-3), TdStar.c6_6_3_1)] :
      List (V × MV (4 * 4) 3)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6000 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b6_0)) * (Mof OhStar.c6_6_1_1 * Mof b1_0)) = (1200 : ℤ) • (([(t 5 (-3), TdStar.c6_6_3_0), (t 5 1, TdStar.c6_6_3_1)] :
      List (V × MV (4 * 4) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- G3/2g ⊗ G3/2g → Eg. -/
theorem fac_6_6_2 :
    (6000 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b6_0)) * (Mof OhStar.c6_6_2 * Mof b2_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c6_6_2)] :
      List (V × MV (4 * 4) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2g ⊗ G3/2g → T2g. -/
theorem fac_6_6_3 :
    (6000 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b6_0)) * (Mof OhStar.c6_6_3_0 * Mof b3_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c6_6_1_0)] :
      List (V × MV (4 * 4) 3)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6000 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b6_0)) * (Mof OhStar.c6_6_3_1 * Mof b3_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c6_6_1_1)] :
      List (V × MV (4 * 4) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- G3/2g ⊗ G3/2g → A2g. -/
theorem fac_6_6_4 :
    (6000 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b6_0)) * (Mof OhStar.c6_6_4 * Mof b4_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c6_6_4)] :
      List (V × MV (4 * 4) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2g ⊗ E5/2g → T1g. -/
theorem fac_6_7_1 :
    (6000 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b7_0)) * (Mof OhStar.c6_7_1 * Mof b1_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c6_7_3)] :
      List (V × MV (4 * 2) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2g ⊗ E5/2g → Eg. -/
theorem fac_6_7_2 :
    (6000 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b7_0)) * (Mof OhStar.c6_7_2 * Mof b2_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c6_7_2)] :
      List (V × MV (4 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2g ⊗ E5/2g → T2g. -/
theorem fac_6_7_3 :
    (6000 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b7_0)) * (Mof OhStar.c6_7_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c6_7_1)] :
      List (V × MV (4 * 2) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2g ⊗ A1u → G3/2u. -/
theorem fac_6_8_14 :
    (6000 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b8_0)) * (Mof OhStar.c6_8_14 * Mof b14_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c6_4_6)] :
      List (V × MV (4 * 1) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2g ⊗ T1u → E1/2u. -/
theorem fac_6_9_13 :
    (6000 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b9_0)) * (Mof OhStar.c6_9_13 * Mof b13_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c6_1_7)] :
      List (V × MV (4 * 3) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2g ⊗ T1u → G3/2u. -/
theorem fac_6_9_14 :
    (6000 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b9_0)) * (Mof OhStar.c6_9_14_0 * Mof b14_0)) = (1200 : ℤ) • (([(t 5 3, TdStar.c6_1_6_0), (t 5 (-1), TdStar.c6_1_6_1)] :
      List (V × MV (4 * 3) 4)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6000 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b9_0)) * (Mof OhStar.c6_9_14_1 * Mof b14_0)) = (1200 : ℤ) • (([(t 5 (-1), TdStar.c6_1_6_0), (t 5 (-3), TdStar.c6_1_6_1)] :
      List (V × MV (4 * 3) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- G3/2g ⊗ T1u → E5/2u. -/
theorem fac_6_9_15 :
    (6000 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b9_0)) * (Mof OhStar.c6_9_15 * Mof b15_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c6_1_5)] :
      List (V × MV (4 * 3) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2g ⊗ Eu → E1/2u. -/
theorem fac_6_10_13 :
    (6000 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b10_0)) * (Mof OhStar.c6_10_13 * Mof b13_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c6_2_7)] :
      List (V × MV (4 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2g ⊗ Eu → G3/2u. -/
theorem fac_6_10_14 :
    (6000 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b10_0)) * (Mof OhStar.c6_10_14 * Mof b14_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c6_2_6)] :
      List (V × MV (4 * 2) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2g ⊗ Eu → E5/2u. -/
theorem fac_6_10_15 :
    (6000 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b10_0)) * (Mof OhStar.c6_10_15 * Mof b15_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c6_2_5)] :
      List (V × MV (4 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2g ⊗ T2u → E1/2u. -/
theorem fac_6_11_13 :
    (6000 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b11_0)) * (Mof OhStar.c6_11_13 * Mof b13_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c6_3_7)] :
      List (V × MV (4 * 3) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2g ⊗ T2u → G3/2u. -/
theorem fac_6_11_14 :
    (6000 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b11_0)) * (Mof OhStar.c6_11_14_0 * Mof b14_0)) = (1200 : ℤ) • (([(t 5 3, TdStar.c6_3_6_0), (t 5 1, TdStar.c6_3_6_1)] :
      List (V × MV (4 * 3) 4)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6000 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b11_0)) * (Mof OhStar.c6_11_14_1 * Mof b14_0)) = (1200 : ℤ) • (([(t 5 (-1), TdStar.c6_3_6_0), (t 5 3, TdStar.c6_3_6_1)] :
      List (V × MV (4 * 3) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- G3/2g ⊗ T2u → E5/2u. -/
theorem fac_6_11_15 :
    (6000 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b11_0)) * (Mof OhStar.c6_11_15 * Mof b15_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c6_3_5)] :
      List (V × MV (4 * 3) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2g ⊗ A2u → G3/2u. -/
theorem fac_6_12_14 :
    (6000 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b12_0)) * (Mof OhStar.c6_12_14 * Mof b14_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c6_0_6)] :
      List (V × MV (4 * 1) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2g ⊗ E1/2u → T1u. -/
theorem fac_6_13_9 :
    (6000 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b13_0)) * (Mof OhStar.c6_13_9 * Mof b9_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c6_7_1)] :
      List (V × MV (4 * 2) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2g ⊗ E1/2u → Eu. -/
theorem fac_6_13_10 :
    (6000 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b13_0)) * (Mof OhStar.c6_13_10 * Mof b10_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c6_7_2)] :
      List (V × MV (4 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2g ⊗ E1/2u → T2u. -/
theorem fac_6_13_11 :
    (6000 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b13_0)) * (Mof OhStar.c6_13_11 * Mof b11_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c6_7_3)] :
      List (V × MV (4 * 2) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2g ⊗ G3/2u → A1u. -/
theorem fac_6_14_8 :
    (6000 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b14_0)) * (Mof OhStar.c6_14_8 * Mof b8_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c6_6_4)] :
      List (V × MV (4 * 4) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2g ⊗ G3/2u → T1u. -/
theorem fac_6_14_9 :
    (6000 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b14_0)) * (Mof OhStar.c6_14_9_0 * Mof b9_0)) = (1200 : ℤ) • (([(t 1 (-5), TdStar.c6_6_1_0), (t 1 (-5), TdStar.c6_6_1_1)] :
      List (V × MV (4 * 4) 3)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6000 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b14_0)) * (Mof OhStar.c6_14_9_1 * Mof b9_0)) = (1200 : ℤ) • (([(t 1 5, TdStar.c6_6_1_0), (t 1 (-5), TdStar.c6_6_1_1)] :
      List (V × MV (4 * 4) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- G3/2g ⊗ G3/2u → Eu. -/
theorem fac_6_14_10 :
    (6000 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b14_0)) * (Mof OhStar.c6_14_10 * Mof b10_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c6_6_2)] :
      List (V × MV (4 * 4) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2g ⊗ G3/2u → T2u. -/
theorem fac_6_14_11 :
    (6000 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b14_0)) * (Mof OhStar.c6_14_11_0 * Mof b11_0)) = (1200 : ℤ) • (([(t 4 2, TdStar.c6_6_3_0), (t 4 (-4), TdStar.c6_6_3_1)] :
      List (V × MV (4 * 4) 3)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6000 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b14_0)) * (Mof OhStar.c6_14_11_1 * Mof b11_0)) = (1200 : ℤ) • (([(t 4 (-4), TdStar.c6_6_3_0), (t 4 (-2), TdStar.c6_6_3_1)] :
      List (V × MV (4 * 4) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- G3/2g ⊗ G3/2u → A2u. -/
theorem fac_6_14_12 :
    (6000 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b14_0)) * (Mof OhStar.c6_14_12 * Mof b12_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c6_6_0)] :
      List (V × MV (4 * 4) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2g ⊗ E5/2u → T1u. -/
theorem fac_6_15_9 :
    (6000 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b15_0)) * (Mof OhStar.c6_15_9 * Mof b9_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c6_5_1)] :
      List (V × MV (4 * 2) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2g ⊗ E5/2u → Eu. -/
theorem fac_6_15_10 :
    (6000 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b15_0)) * (Mof OhStar.c6_15_10 * Mof b10_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c6_5_2)] :
      List (V × MV (4 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2g ⊗ E5/2u → T2u. -/
theorem fac_6_15_11 :
    (6000 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b15_0)) * (Mof OhStar.c6_15_11 * Mof b11_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c6_5_3)] :
      List (V × MV (4 * 2) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2g ⊗ A1g → E5/2g. -/
theorem fac_7_0_7 :
    (6000 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b0_0)) * (Mof OhStar.c7_0_7 * Mof b7_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c7_0_7)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2g ⊗ T1g → G3/2g. -/
theorem fac_7_1_6 :
    (6000 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b1_0)) * (Mof OhStar.c7_1_6 * Mof b6_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c7_3_6)] :
      List (V × MV (2 * 3) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2g ⊗ T1g → E5/2g. -/
theorem fac_7_1_7 :
    (6000 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b1_0)) * (Mof OhStar.c7_1_7 * Mof b7_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c7_3_7)] :
      List (V × MV (2 * 3) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2g ⊗ Eg → G3/2g. -/
theorem fac_7_2_6 :
    (6000 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b2_0)) * (Mof OhStar.c7_2_6 * Mof b6_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c7_2_6)] :
      List (V × MV (2 * 2) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2g ⊗ T2g → E1/2g. -/
theorem fac_7_3_5 :
    (6000 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b3_0)) * (Mof OhStar.c7_3_5 * Mof b5_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c7_1_5)] :
      List (V × MV (2 * 3) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2g ⊗ T2g → G3/2g. -/
theorem fac_7_3_6 :
    (6000 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b3_0)) * (Mof OhStar.c7_3_6 * Mof b6_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c7_1_6)] :
      List (V × MV (2 * 3) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2g ⊗ A2g → E1/2g. -/
theorem fac_7_4_5 :
    (6000 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b4_0)) * (Mof OhStar.c7_4_5 * Mof b5_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c7_4_5)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2g ⊗ E1/2g → T2g. -/
theorem fac_7_5_3 :
    (6000 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b5_0)) * (Mof OhStar.c7_5_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c7_5_1)] :
      List (V × MV (2 * 2) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2g ⊗ E1/2g → A2g. -/
theorem fac_7_5_4 :
    (6000 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b5_0)) * (Mof OhStar.c7_5_4 * Mof b4_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c7_5_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2g ⊗ G3/2g → T1g. -/
theorem fac_7_6_1 :
    (6000 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b6_0)) * (Mof OhStar.c7_6_1 * Mof b1_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c7_6_3)] :
      List (V × MV (2 * 4) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2g ⊗ G3/2g → Eg. -/
theorem fac_7_6_2 :
    (6000 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b6_0)) * (Mof OhStar.c7_6_2 * Mof b2_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c7_6_2)] :
      List (V × MV (2 * 4) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2g ⊗ G3/2g → T2g. -/
theorem fac_7_6_3 :
    (6000 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b6_0)) * (Mof OhStar.c7_6_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c7_6_1)] :
      List (V × MV (2 * 4) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2g ⊗ E5/2g → A1g. -/
theorem fac_7_7_0 :
    (6000 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b7_0)) * (Mof OhStar.c7_7_0 * Mof b0_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c7_7_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2g ⊗ E5/2g → T1g. -/
theorem fac_7_7_1 :
    (6000 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b7_0)) * (Mof OhStar.c7_7_1 * Mof b1_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c7_7_3)] :
      List (V × MV (2 * 2) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2g ⊗ A1u → E5/2u. -/
theorem fac_7_8_15 :
    (6000 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b8_0)) * (Mof OhStar.c7_8_15 * Mof b15_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c7_4_5)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2g ⊗ T1u → G3/2u. -/
theorem fac_7_9_14 :
    (6000 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b9_0)) * (Mof OhStar.c7_9_14 * Mof b14_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c7_1_6)] :
      List (V × MV (2 * 3) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2g ⊗ T1u → E5/2u. -/
theorem fac_7_9_15 :
    (6000 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b9_0)) * (Mof OhStar.c7_9_15 * Mof b15_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c7_1_5)] :
      List (V × MV (2 * 3) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2g ⊗ Eu → G3/2u. -/
theorem fac_7_10_14 :
    (6000 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b10_0)) * (Mof OhStar.c7_10_14 * Mof b14_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c7_2_6)] :
      List (V × MV (2 * 2) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2g ⊗ T2u → E1/2u. -/
theorem fac_7_11_13 :
    (6000 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b11_0)) * (Mof OhStar.c7_11_13 * Mof b13_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c7_3_7)] :
      List (V × MV (2 * 3) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2g ⊗ T2u → G3/2u. -/
theorem fac_7_11_14 :
    (6000 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b11_0)) * (Mof OhStar.c7_11_14 * Mof b14_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c7_3_6)] :
      List (V × MV (2 * 3) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2g ⊗ A2u → E1/2u. -/
theorem fac_7_12_13 :
    (6000 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b12_0)) * (Mof OhStar.c7_12_13 * Mof b13_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c7_0_7)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2g ⊗ E1/2u → T2u. -/
theorem fac_7_13_11 :
    (6000 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b13_0)) * (Mof OhStar.c7_13_11 * Mof b11_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c7_7_3)] :
      List (V × MV (2 * 2) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2g ⊗ E1/2u → A2u. -/
theorem fac_7_13_12 :
    (6000 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b13_0)) * (Mof OhStar.c7_13_12 * Mof b12_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c7_7_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2g ⊗ G3/2u → T1u. -/
theorem fac_7_14_9 :
    (6000 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b14_0)) * (Mof OhStar.c7_14_9 * Mof b9_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c7_6_1)] :
      List (V × MV (2 * 4) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2g ⊗ G3/2u → Eu. -/
theorem fac_7_14_10 :
    (6000 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b14_0)) * (Mof OhStar.c7_14_10 * Mof b10_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c7_6_2)] :
      List (V × MV (2 * 4) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2g ⊗ G3/2u → T2u. -/
theorem fac_7_14_11 :
    (6000 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b14_0)) * (Mof OhStar.c7_14_11 * Mof b11_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c7_6_3)] :
      List (V × MV (2 * 4) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2g ⊗ E5/2u → A1u. -/
theorem fac_7_15_8 :
    (6000 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b15_0)) * (Mof OhStar.c7_15_8 * Mof b8_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c7_5_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2g ⊗ E5/2u → T1u. -/
theorem fac_7_15_9 :
    (6000 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b15_0)) * (Mof OhStar.c7_15_9 * Mof b9_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c7_5_1)] :
      List (V × MV (2 * 2) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ A1g → A1u. -/
theorem fac_8_0_8 :
    (6000 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b0_0)) * (Mof OhStar.c8_0_8 * Mof b8_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c4_0_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ T1g → T1u. -/
theorem fac_8_1_9 :
    (6000 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b1_0)) * (Mof OhStar.c8_1_9 * Mof b9_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c4_3_1)] :
      List (V × MV (1 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ Eg → Eu. -/
theorem fac_8_2_10 :
    (6000 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b2_0)) * (Mof OhStar.c8_2_10 * Mof b10_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c4_2_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ T2g → T2u. -/
theorem fac_8_3_11 :
    (6000 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b3_0)) * (Mof OhStar.c8_3_11 * Mof b11_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c4_1_3)] :
      List (V × MV (1 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ A2g → A2u. -/
theorem fac_8_4_12 :
    (6000 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b4_0)) * (Mof OhStar.c8_4_12 * Mof b12_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c4_4_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ E1/2g → E1/2u. -/
theorem fac_8_5_13 :
    (6000 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b5_0)) * (Mof OhStar.c8_5_13 * Mof b13_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c4_5_7)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ G3/2g → G3/2u. -/
theorem fac_8_6_14 :
    (6000 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b6_0)) * (Mof OhStar.c8_6_14 * Mof b14_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c4_6_6)] :
      List (V × MV (1 * 4) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ E5/2g → E5/2u. -/
theorem fac_8_7_15 :
    (6000 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b7_0)) * (Mof OhStar.c8_7_15 * Mof b15_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c4_7_5)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ A1u → A1g. -/
theorem fac_8_8_0 :
    (6000 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b8_0)) * (Mof OhStar.c8_8_0 * Mof b0_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c4_4_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ T1u → T1g. -/
theorem fac_8_9_1 :
    (6000 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b9_0)) * (Mof OhStar.c8_9_1 * Mof b1_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c4_1_3)] :
      List (V × MV (1 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ Eu → Eg. -/
theorem fac_8_10_2 :
    (6000 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b10_0)) * (Mof OhStar.c8_10_2 * Mof b2_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c4_2_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ T2u → T2g. -/
theorem fac_8_11_3 :
    (6000 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b11_0)) * (Mof OhStar.c8_11_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c4_3_1)] :
      List (V × MV (1 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ A2u → A2g. -/
theorem fac_8_12_4 :
    (6000 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b12_0)) * (Mof OhStar.c8_12_4 * Mof b4_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c4_0_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ E1/2u → E1/2g. -/
theorem fac_8_13_5 :
    (6000 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b13_0)) * (Mof OhStar.c8_13_5 * Mof b5_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c4_7_5)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ G3/2u → G3/2g. -/
theorem fac_8_14_6 :
    (6000 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b14_0)) * (Mof OhStar.c8_14_6 * Mof b6_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c4_6_6)] :
      List (V × MV (1 * 4) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ E5/2u → E5/2g. -/
theorem fac_8_15_7 :
    (6000 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b15_0)) * (Mof OhStar.c8_15_7 * Mof b7_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c4_5_7)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1u ⊗ A1g → T1u. -/
theorem fac_9_0_9 :
    (6000 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b0_0)) * (Mof OhStar.c9_0_9 * Mof b9_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c1_0_1)] :
      List (V × MV (3 * 1) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1u ⊗ T1g → A1u. -/
theorem fac_9_1_8 :
    (6000 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b1_0)) * (Mof OhStar.c9_1_8 * Mof b8_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c1_3_4)] :
      List (V × MV (3 * 3) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1u ⊗ T1g → T1u. -/
theorem fac_9_1_9 :
    (6000 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b1_0)) * (Mof OhStar.c9_1_9 * Mof b9_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c1_3_1)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1u ⊗ T1g → Eu. -/
theorem fac_9_1_10 :
    (6000 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b1_0)) * (Mof OhStar.c9_1_10 * Mof b10_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c1_3_2)] :
      List (V × MV (3 * 3) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1u ⊗ T1g → T2u. -/
theorem fac_9_1_11 :
    (6000 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b1_0)) * (Mof OhStar.c9_1_11 * Mof b11_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c1_3_3)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1u ⊗ Eg → T1u. -/
theorem fac_9_2_9 :
    (6000 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b2_0)) * (Mof OhStar.c9_2_9 * Mof b9_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c1_2_1)] :
      List (V × MV (3 * 2) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1u ⊗ Eg → T2u. -/
theorem fac_9_2_11 :
    (6000 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b2_0)) * (Mof OhStar.c9_2_11 * Mof b11_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c1_2_3)] :
      List (V × MV (3 * 2) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1u ⊗ T2g → T1u. -/
theorem fac_9_3_9 :
    (6000 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b3_0)) * (Mof OhStar.c9_3_9 * Mof b9_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c1_1_1)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1u ⊗ T2g → Eu. -/
theorem fac_9_3_10 :
    (6000 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b3_0)) * (Mof OhStar.c9_3_10 * Mof b10_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c1_1_2)] :
      List (V × MV (3 * 3) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1u ⊗ T2g → T2u. -/
theorem fac_9_3_11 :
    (6000 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b3_0)) * (Mof OhStar.c9_3_11 * Mof b11_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c1_1_3)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1u ⊗ T2g → A2u. -/
theorem fac_9_3_12 :
    (6000 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b3_0)) * (Mof OhStar.c9_3_12 * Mof b12_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c1_1_0)] :
      List (V × MV (3 * 3) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1u ⊗ A2g → T2u. -/
theorem fac_9_4_11 :
    (6000 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b4_0)) * (Mof OhStar.c9_4_11 * Mof b11_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c1_4_3)] :
      List (V × MV (3 * 1) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1u ⊗ E1/2g → E1/2u. -/
theorem fac_9_5_13 :
    (6000 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b5_0)) * (Mof OhStar.c9_5_13 * Mof b13_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c1_5_7)] :
      List (V × MV (3 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1u ⊗ E1/2g → G3/2u. -/
theorem fac_9_5_14 :
    (6000 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b5_0)) * (Mof OhStar.c9_5_14 * Mof b14_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c1_5_6)] :
      List (V × MV (3 * 2) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1u ⊗ G3/2g → E1/2u. -/
theorem fac_9_6_13 :
    (6000 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b6_0)) * (Mof OhStar.c9_6_13 * Mof b13_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c1_6_7)] :
      List (V × MV (3 * 4) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1u ⊗ G3/2g → G3/2u. -/
theorem fac_9_6_14 :
    (6000 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b6_0)) * (Mof OhStar.c9_6_14_0 * Mof b14_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c1_6_6_1)] :
      List (V × MV (3 * 4) 4)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6000 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b6_0)) * (Mof OhStar.c9_6_14_1 * Mof b14_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c1_6_6_0)] :
      List (V × MV (3 * 4) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T1u ⊗ G3/2g → E5/2u. -/
theorem fac_9_6_15 :
    (6000 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b6_0)) * (Mof OhStar.c9_6_15 * Mof b15_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c1_6_5)] :
      List (V × MV (3 * 4) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1u ⊗ E5/2g → G3/2u. -/
theorem fac_9_7_14 :
    (6000 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b7_0)) * (Mof OhStar.c9_7_14 * Mof b14_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c1_7_6)] :
      List (V × MV (3 * 2) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1u ⊗ E5/2g → E5/2u. -/
theorem fac_9_7_15 :
    (6000 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b7_0)) * (Mof OhStar.c9_7_15 * Mof b15_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c1_7_5)] :
      List (V × MV (3 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1u ⊗ A1u → T1g. -/
theorem fac_9_8_1 :
    (6000 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b8_0)) * (Mof OhStar.c9_8_1 * Mof b1_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c1_4_3)] :
      List (V × MV (3 * 1) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1u ⊗ T1u → A1g. -/
theorem fac_9_9_0 :
    (6000 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b9_0)) * (Mof OhStar.c9_9_0 * Mof b0_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c1_1_0)] :
      List (V × MV (3 * 3) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1u ⊗ T1u → T1g. -/
theorem fac_9_9_1 :
    (6000 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b9_0)) * (Mof OhStar.c9_9_1 * Mof b1_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c1_1_3)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1u ⊗ T1u → Eg. -/
theorem fac_9_9_2 :
    (6000 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b9_0)) * (Mof OhStar.c9_9_2 * Mof b2_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c1_1_2)] :
      List (V × MV (3 * 3) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1u ⊗ T1u → T2g. -/
theorem fac_9_9_3 :
    (6000 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b9_0)) * (Mof OhStar.c9_9_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c1_1_1)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1u ⊗ Eu → T1g. -/
theorem fac_9_10_1 :
    (6000 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b10_0)) * (Mof OhStar.c9_10_1 * Mof b1_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c1_2_3)] :
      List (V × MV (3 * 2) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1u ⊗ Eu → T2g. -/
theorem fac_9_10_3 :
    (6000 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b10_0)) * (Mof OhStar.c9_10_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c1_2_1)] :
      List (V × MV (3 * 2) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1u ⊗ T2u → T1g. -/
theorem fac_9_11_1 :
    (6000 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b11_0)) * (Mof OhStar.c9_11_1 * Mof b1_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c1_3_3)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1u ⊗ T2u → Eg. -/
theorem fac_9_11_2 :
    (6000 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b11_0)) * (Mof OhStar.c9_11_2 * Mof b2_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c1_3_2)] :
      List (V × MV (3 * 3) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1u ⊗ T2u → T2g. -/
theorem fac_9_11_3 :
    (6000 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b11_0)) * (Mof OhStar.c9_11_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c1_3_1)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1u ⊗ T2u → A2g. -/
theorem fac_9_11_4 :
    (6000 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b11_0)) * (Mof OhStar.c9_11_4 * Mof b4_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c1_3_4)] :
      List (V × MV (3 * 3) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1u ⊗ A2u → T2g. -/
theorem fac_9_12_3 :
    (6000 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b12_0)) * (Mof OhStar.c9_12_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c1_0_1)] :
      List (V × MV (3 * 1) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1u ⊗ E1/2u → E1/2g. -/
theorem fac_9_13_5 :
    (6000 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b13_0)) * (Mof OhStar.c9_13_5 * Mof b5_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c1_7_5)] :
      List (V × MV (3 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1u ⊗ E1/2u → G3/2g. -/
theorem fac_9_13_6 :
    (6000 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b13_0)) * (Mof OhStar.c9_13_6 * Mof b6_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c1_7_6)] :
      List (V × MV (3 * 2) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1u ⊗ G3/2u → E1/2g. -/
theorem fac_9_14_5 :
    (6000 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b14_0)) * (Mof OhStar.c9_14_5 * Mof b5_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c1_6_5)] :
      List (V × MV (3 * 4) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1u ⊗ G3/2u → G3/2g. -/
theorem fac_9_14_6 :
    (6000 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b14_0)) * (Mof OhStar.c9_14_6_0 * Mof b6_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c1_6_6_0)] :
      List (V × MV (3 * 4) 4)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6000 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b14_0)) * (Mof OhStar.c9_14_6_1 * Mof b6_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c1_6_6_1)] :
      List (V × MV (3 * 4) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T1u ⊗ G3/2u → E5/2g. -/
theorem fac_9_14_7 :
    (6000 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b14_0)) * (Mof OhStar.c9_14_7 * Mof b7_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c1_6_7)] :
      List (V × MV (3 * 4) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1u ⊗ E5/2u → G3/2g. -/
theorem fac_9_15_6 :
    (6000 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b15_0)) * (Mof OhStar.c9_15_6 * Mof b6_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c1_5_6)] :
      List (V × MV (3 * 2) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1u ⊗ E5/2u → E5/2g. -/
theorem fac_9_15_7 :
    (6000 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b15_0)) * (Mof OhStar.c9_15_7 * Mof b7_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c1_5_7)] :
      List (V × MV (3 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ A1g → Eu. -/
theorem fac_10_0_10 :
    (6000 : ℤ) • (kr (adj (Mof b10_0)) (adj (Mof b0_0)) * (Mof OhStar.c10_0_10 * Mof b10_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c2_0_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ T1g → T1u. -/
theorem fac_10_1_9 :
    (6000 : ℤ) • (kr (adj (Mof b10_0)) (adj (Mof b1_0)) * (Mof OhStar.c10_1_9 * Mof b9_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c2_3_1)] :
      List (V × MV (2 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ T1g → T2u. -/
theorem fac_10_1_11 :
    (6000 : ℤ) • (kr (adj (Mof b10_0)) (adj (Mof b1_0)) * (Mof OhStar.c10_1_11 * Mof b11_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c2_3_3)] :
      List (V × MV (2 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ Eg → A1u. -/
theorem fac_10_2_8 :
    (6000 : ℤ) • (kr (adj (Mof b10_0)) (adj (Mof b2_0)) * (Mof OhStar.c10_2_8 * Mof b8_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c2_2_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ Eg → Eu. -/
theorem fac_10_2_10 :
    (6000 : ℤ) • (kr (adj (Mof b10_0)) (adj (Mof b2_0)) * (Mof OhStar.c10_2_10 * Mof b10_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c2_2_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ Eg → A2u. -/
theorem fac_10_2_12 :
    (6000 : ℤ) • (kr (adj (Mof b10_0)) (adj (Mof b2_0)) * (Mof OhStar.c10_2_12 * Mof b12_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c2_2_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ T2g → T1u. -/
theorem fac_10_3_9 :
    (6000 : ℤ) • (kr (adj (Mof b10_0)) (adj (Mof b3_0)) * (Mof OhStar.c10_3_9 * Mof b9_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c2_1_1)] :
      List (V × MV (2 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ T2g → T2u. -/
theorem fac_10_3_11 :
    (6000 : ℤ) • (kr (adj (Mof b10_0)) (adj (Mof b3_0)) * (Mof OhStar.c10_3_11 * Mof b11_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c2_1_3)] :
      List (V × MV (2 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ A2g → Eu. -/
theorem fac_10_4_10 :
    (6000 : ℤ) • (kr (adj (Mof b10_0)) (adj (Mof b4_0)) * (Mof OhStar.c10_4_10 * Mof b10_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c2_4_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ E1/2g → G3/2u. -/
theorem fac_10_5_14 :
    (6000 : ℤ) • (kr (adj (Mof b10_0)) (adj (Mof b5_0)) * (Mof OhStar.c10_5_14 * Mof b14_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c2_5_6)] :
      List (V × MV (2 * 2) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ G3/2g → E1/2u. -/
theorem fac_10_6_13 :
    (6000 : ℤ) • (kr (adj (Mof b10_0)) (adj (Mof b6_0)) * (Mof OhStar.c10_6_13 * Mof b13_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c2_6_7)] :
      List (V × MV (2 * 4) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ G3/2g → G3/2u. -/
theorem fac_10_6_14 :
    (6000 : ℤ) • (kr (adj (Mof b10_0)) (adj (Mof b6_0)) * (Mof OhStar.c10_6_14 * Mof b14_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c2_6_6)] :
      List (V × MV (2 * 4) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ G3/2g → E5/2u. -/
theorem fac_10_6_15 :
    (6000 : ℤ) • (kr (adj (Mof b10_0)) (adj (Mof b6_0)) * (Mof OhStar.c10_6_15 * Mof b15_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c2_6_5)] :
      List (V × MV (2 * 4) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ E5/2g → G3/2u. -/
theorem fac_10_7_14 :
    (6000 : ℤ) • (kr (adj (Mof b10_0)) (adj (Mof b7_0)) * (Mof OhStar.c10_7_14 * Mof b14_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c2_7_6)] :
      List (V × MV (2 * 2) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ A1u → Eg. -/
theorem fac_10_8_2 :
    (6000 : ℤ) • (kr (adj (Mof b10_0)) (adj (Mof b8_0)) * (Mof OhStar.c10_8_2 * Mof b2_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c2_4_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ T1u → T1g. -/
theorem fac_10_9_1 :
    (6000 : ℤ) • (kr (adj (Mof b10_0)) (adj (Mof b9_0)) * (Mof OhStar.c10_9_1 * Mof b1_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c2_1_3)] :
      List (V × MV (2 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ T1u → T2g. -/
theorem fac_10_9_3 :
    (6000 : ℤ) • (kr (adj (Mof b10_0)) (adj (Mof b9_0)) * (Mof OhStar.c10_9_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c2_1_1)] :
      List (V × MV (2 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ Eu → A1g. -/
theorem fac_10_10_0 :
    (6000 : ℤ) • (kr (adj (Mof b10_0)) (adj (Mof b10_0)) * (Mof OhStar.c10_10_0 * Mof b0_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c2_2_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ Eu → Eg. -/
theorem fac_10_10_2 :
    (6000 : ℤ) • (kr (adj (Mof b10_0)) (adj (Mof b10_0)) * (Mof OhStar.c10_10_2 * Mof b2_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c2_2_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ Eu → A2g. -/
theorem fac_10_10_4 :
    (6000 : ℤ) • (kr (adj (Mof b10_0)) (adj (Mof b10_0)) * (Mof OhStar.c10_10_4 * Mof b4_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c2_2_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ T2u → T1g. -/
theorem fac_10_11_1 :
    (6000 : ℤ) • (kr (adj (Mof b10_0)) (adj (Mof b11_0)) * (Mof OhStar.c10_11_1 * Mof b1_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c2_3_3)] :
      List (V × MV (2 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ T2u → T2g. -/
theorem fac_10_11_3 :
    (6000 : ℤ) • (kr (adj (Mof b10_0)) (adj (Mof b11_0)) * (Mof OhStar.c10_11_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c2_3_1)] :
      List (V × MV (2 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ A2u → Eg. -/
theorem fac_10_12_2 :
    (6000 : ℤ) • (kr (adj (Mof b10_0)) (adj (Mof b12_0)) * (Mof OhStar.c10_12_2 * Mof b2_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c2_0_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ E1/2u → G3/2g. -/
theorem fac_10_13_6 :
    (6000 : ℤ) • (kr (adj (Mof b10_0)) (adj (Mof b13_0)) * (Mof OhStar.c10_13_6 * Mof b6_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c2_7_6)] :
      List (V × MV (2 * 2) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ G3/2u → E1/2g. -/
theorem fac_10_14_5 :
    (6000 : ℤ) • (kr (adj (Mof b10_0)) (adj (Mof b14_0)) * (Mof OhStar.c10_14_5 * Mof b5_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c2_6_5)] :
      List (V × MV (2 * 4) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ G3/2u → G3/2g. -/
theorem fac_10_14_6 :
    (6000 : ℤ) • (kr (adj (Mof b10_0)) (adj (Mof b14_0)) * (Mof OhStar.c10_14_6 * Mof b6_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c2_6_6)] :
      List (V × MV (2 * 4) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ G3/2u → E5/2g. -/
theorem fac_10_14_7 :
    (6000 : ℤ) • (kr (adj (Mof b10_0)) (adj (Mof b14_0)) * (Mof OhStar.c10_14_7 * Mof b7_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c2_6_7)] :
      List (V × MV (2 * 4) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ E5/2u → G3/2g. -/
theorem fac_10_15_6 :
    (6000 : ℤ) • (kr (adj (Mof b10_0)) (adj (Mof b15_0)) * (Mof OhStar.c10_15_6 * Mof b6_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c2_5_6)] :
      List (V × MV (2 * 2) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2u ⊗ A1g → T2u. -/
theorem fac_11_0_11 :
    (6000 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b0_0)) * (Mof OhStar.c11_0_11 * Mof b11_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c3_0_3)] :
      List (V × MV (3 * 1) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2u ⊗ T1g → T1u. -/
theorem fac_11_1_9 :
    (6000 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b1_0)) * (Mof OhStar.c11_1_9 * Mof b9_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c3_3_1)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2u ⊗ T1g → Eu. -/
theorem fac_11_1_10 :
    (6000 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b1_0)) * (Mof OhStar.c11_1_10 * Mof b10_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c3_3_2)] :
      List (V × MV (3 * 3) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2u ⊗ T1g → T2u. -/
theorem fac_11_1_11 :
    (6000 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b1_0)) * (Mof OhStar.c11_1_11 * Mof b11_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c3_3_3)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2u ⊗ T1g → A2u. -/
theorem fac_11_1_12 :
    (6000 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b1_0)) * (Mof OhStar.c11_1_12 * Mof b12_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c3_3_0)] :
      List (V × MV (3 * 3) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2u ⊗ Eg → T1u. -/
theorem fac_11_2_9 :
    (6000 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b2_0)) * (Mof OhStar.c11_2_9 * Mof b9_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c3_2_1)] :
      List (V × MV (3 * 2) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2u ⊗ Eg → T2u. -/
theorem fac_11_2_11 :
    (6000 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b2_0)) * (Mof OhStar.c11_2_11 * Mof b11_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c3_2_3)] :
      List (V × MV (3 * 2) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2u ⊗ T2g → A1u. -/
theorem fac_11_3_8 :
    (6000 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b3_0)) * (Mof OhStar.c11_3_8 * Mof b8_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c3_1_4)] :
      List (V × MV (3 * 3) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2u ⊗ T2g → T1u. -/
theorem fac_11_3_9 :
    (6000 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b3_0)) * (Mof OhStar.c11_3_9 * Mof b9_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c3_1_1)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2u ⊗ T2g → Eu. -/
theorem fac_11_3_10 :
    (6000 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b3_0)) * (Mof OhStar.c11_3_10 * Mof b10_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c3_1_2)] :
      List (V × MV (3 * 3) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2u ⊗ T2g → T2u. -/
theorem fac_11_3_11 :
    (6000 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b3_0)) * (Mof OhStar.c11_3_11 * Mof b11_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c3_1_3)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2u ⊗ A2g → T1u. -/
theorem fac_11_4_9 :
    (6000 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b4_0)) * (Mof OhStar.c11_4_9 * Mof b9_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c3_4_1)] :
      List (V × MV (3 * 1) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2u ⊗ E1/2g → G3/2u. -/
theorem fac_11_5_14 :
    (6000 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b5_0)) * (Mof OhStar.c11_5_14 * Mof b14_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c3_5_6)] :
      List (V × MV (3 * 2) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2u ⊗ E1/2g → E5/2u. -/
theorem fac_11_5_15 :
    (6000 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b5_0)) * (Mof OhStar.c11_5_15 * Mof b15_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c3_5_5)] :
      List (V × MV (3 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2u ⊗ G3/2g → E1/2u. -/
theorem fac_11_6_13 :
    (6000 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b6_0)) * (Mof OhStar.c11_6_13 * Mof b13_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c3_6_7)] :
      List (V × MV (3 * 4) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2u ⊗ G3/2g → G3/2u. -/
theorem fac_11_6_14 :
    (6000 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b6_0)) * (Mof OhStar.c11_6_14_0 * Mof b14_0)) = (1200 : ℤ) • (([(t 4 (-2), TdStar.c3_6_6_0), (t 4 (-4), TdStar.c3_6_6_1)] :
      List (V × MV (3 * 4) 4)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6000 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b6_0)) * (Mof OhStar.c11_6_14_1 * Mof b14_0)) = (1200 : ℤ) • (([(t 4 4, TdStar.c3_6_6_0), (t 4 (-2), TdStar.c3_6_6_1)] :
      List (V × MV (3 * 4) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T2u ⊗ G3/2g → E5/2u. -/
theorem fac_11_6_15 :
    (6000 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b6_0)) * (Mof OhStar.c11_6_15 * Mof b15_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c3_6_5)] :
      List (V × MV (3 * 4) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2u ⊗ E5/2g → E1/2u. -/
theorem fac_11_7_13 :
    (6000 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b7_0)) * (Mof OhStar.c11_7_13 * Mof b13_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c3_7_7)] :
      List (V × MV (3 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2u ⊗ E5/2g → G3/2u. -/
theorem fac_11_7_14 :
    (6000 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b7_0)) * (Mof OhStar.c11_7_14 * Mof b14_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c3_7_6)] :
      List (V × MV (3 * 2) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2u ⊗ A1u → T2g. -/
theorem fac_11_8_3 :
    (6000 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b8_0)) * (Mof OhStar.c11_8_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c3_4_1)] :
      List (V × MV (3 * 1) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2u ⊗ T1u → T1g. -/
theorem fac_11_9_1 :
    (6000 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b9_0)) * (Mof OhStar.c11_9_1 * Mof b1_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c3_1_3)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2u ⊗ T1u → Eg. -/
theorem fac_11_9_2 :
    (6000 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b9_0)) * (Mof OhStar.c11_9_2 * Mof b2_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c3_1_2)] :
      List (V × MV (3 * 3) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2u ⊗ T1u → T2g. -/
theorem fac_11_9_3 :
    (6000 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b9_0)) * (Mof OhStar.c11_9_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c3_1_1)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2u ⊗ T1u → A2g. -/
theorem fac_11_9_4 :
    (6000 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b9_0)) * (Mof OhStar.c11_9_4 * Mof b4_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c3_1_4)] :
      List (V × MV (3 * 3) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2u ⊗ Eu → T1g. -/
theorem fac_11_10_1 :
    (6000 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b10_0)) * (Mof OhStar.c11_10_1 * Mof b1_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c3_2_3)] :
      List (V × MV (3 * 2) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2u ⊗ Eu → T2g. -/
theorem fac_11_10_3 :
    (6000 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b10_0)) * (Mof OhStar.c11_10_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c3_2_1)] :
      List (V × MV (3 * 2) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2u ⊗ T2u → A1g. -/
theorem fac_11_11_0 :
    (6000 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b11_0)) * (Mof OhStar.c11_11_0 * Mof b0_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c3_3_0)] :
      List (V × MV (3 * 3) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2u ⊗ T2u → T1g. -/
theorem fac_11_11_1 :
    (6000 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b11_0)) * (Mof OhStar.c11_11_1 * Mof b1_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c3_3_3)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2u ⊗ T2u → Eg. -/
theorem fac_11_11_2 :
    (6000 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b11_0)) * (Mof OhStar.c11_11_2 * Mof b2_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c3_3_2)] :
      List (V × MV (3 * 3) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2u ⊗ T2u → T2g. -/
theorem fac_11_11_3 :
    (6000 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b11_0)) * (Mof OhStar.c11_11_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c3_3_1)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2u ⊗ A2u → T1g. -/
theorem fac_11_12_1 :
    (6000 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b12_0)) * (Mof OhStar.c11_12_1 * Mof b1_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c3_0_3)] :
      List (V × MV (3 * 1) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2u ⊗ E1/2u → G3/2g. -/
theorem fac_11_13_6 :
    (6000 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b13_0)) * (Mof OhStar.c11_13_6 * Mof b6_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c3_7_6)] :
      List (V × MV (3 * 2) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2u ⊗ E1/2u → E5/2g. -/
theorem fac_11_13_7 :
    (6000 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b13_0)) * (Mof OhStar.c11_13_7 * Mof b7_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c3_7_7)] :
      List (V × MV (3 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2u ⊗ G3/2u → E1/2g. -/
theorem fac_11_14_5 :
    (6000 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b14_0)) * (Mof OhStar.c11_14_5 * Mof b5_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c3_6_5)] :
      List (V × MV (3 * 4) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2u ⊗ G3/2u → G3/2g. -/
theorem fac_11_14_6 :
    (6000 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b14_0)) * (Mof OhStar.c11_14_6_0 * Mof b6_0)) = (1200 : ℤ) • (([(t 4 (-2), TdStar.c3_6_6_0), (t 4 4, TdStar.c3_6_6_1)] :
      List (V × MV (3 * 4) 4)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6000 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b14_0)) * (Mof OhStar.c11_14_6_1 * Mof b6_0)) = (1200 : ℤ) • (([(t 4 4, TdStar.c3_6_6_0), (t 4 2, TdStar.c3_6_6_1)] :
      List (V × MV (3 * 4) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- T2u ⊗ G3/2u → E5/2g. -/
theorem fac_11_14_7 :
    (6000 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b14_0)) * (Mof OhStar.c11_14_7 * Mof b7_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c3_6_7)] :
      List (V × MV (3 * 4) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2u ⊗ E5/2u → E1/2g. -/
theorem fac_11_15_5 :
    (6000 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b15_0)) * (Mof OhStar.c11_15_5 * Mof b5_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c3_5_5)] :
      List (V × MV (3 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2u ⊗ E5/2u → G3/2g. -/
theorem fac_11_15_6 :
    (6000 : ℤ) • (kr (adj (Mof b11_0)) (adj (Mof b15_0)) * (Mof OhStar.c11_15_6 * Mof b6_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c3_5_6)] :
      List (V × MV (3 * 2) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ A1g → A2u. -/
theorem fac_12_0_12 :
    (6000 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b0_0)) * (Mof OhStar.c12_0_12 * Mof b12_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ T1g → T2u. -/
theorem fac_12_1_11 :
    (6000 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b1_0)) * (Mof OhStar.c12_1_11 * Mof b11_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c0_3_3)] :
      List (V × MV (1 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ Eg → Eu. -/
theorem fac_12_2_10 :
    (6000 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b2_0)) * (Mof OhStar.c12_2_10 * Mof b10_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c0_2_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ T2g → T1u. -/
theorem fac_12_3_9 :
    (6000 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b3_0)) * (Mof OhStar.c12_3_9 * Mof b9_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c0_1_1)] :
      List (V × MV (1 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ A2g → A1u. -/
theorem fac_12_4_8 :
    (6000 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b4_0)) * (Mof OhStar.c12_4_8 * Mof b8_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c0_4_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ E1/2g → E5/2u. -/
theorem fac_12_5_15 :
    (6000 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b5_0)) * (Mof OhStar.c12_5_15 * Mof b15_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c0_5_5)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ G3/2g → G3/2u. -/
theorem fac_12_6_14 :
    (6000 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b6_0)) * (Mof OhStar.c12_6_14 * Mof b14_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c0_6_6)] :
      List (V × MV (1 * 4) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ E5/2g → E1/2u. -/
theorem fac_12_7_13 :
    (6000 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b7_0)) * (Mof OhStar.c12_7_13 * Mof b13_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c0_7_7)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ A1u → A2g. -/
theorem fac_12_8_4 :
    (6000 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b8_0)) * (Mof OhStar.c12_8_4 * Mof b4_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c0_4_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ T1u → T2g. -/
theorem fac_12_9_3 :
    (6000 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b9_0)) * (Mof OhStar.c12_9_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c0_1_1)] :
      List (V × MV (1 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ Eu → Eg. -/
theorem fac_12_10_2 :
    (6000 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b10_0)) * (Mof OhStar.c12_10_2 * Mof b2_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c0_2_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ T2u → T1g. -/
theorem fac_12_11_1 :
    (6000 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b11_0)) * (Mof OhStar.c12_11_1 * Mof b1_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c0_3_3)] :
      List (V × MV (1 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ A2u → A1g. -/
theorem fac_12_12_0 :
    (6000 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b12_0)) * (Mof OhStar.c12_12_0 * Mof b0_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ E1/2u → E5/2g. -/
theorem fac_12_13_7 :
    (6000 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b13_0)) * (Mof OhStar.c12_13_7 * Mof b7_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c0_7_7)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ G3/2u → G3/2g. -/
theorem fac_12_14_6 :
    (6000 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b14_0)) * (Mof OhStar.c12_14_6 * Mof b6_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c0_6_6)] :
      List (V × MV (1 * 4) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ E5/2u → E1/2g. -/
theorem fac_12_15_5 :
    (6000 : ℤ) • (kr (adj (Mof b12_0)) (adj (Mof b15_0)) * (Mof OhStar.c12_15_5 * Mof b5_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c0_5_5)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ A1g → E1/2u. -/
theorem fac_13_0_13 :
    (6000 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b0_0)) * (Mof OhStar.c13_0_13 * Mof b13_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c7_0_7)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ T1g → E1/2u. -/
theorem fac_13_1_13 :
    (6000 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b1_0)) * (Mof OhStar.c13_1_13 * Mof b13_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c7_3_7)] :
      List (V × MV (2 * 3) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ T1g → G3/2u. -/
theorem fac_13_1_14 :
    (6000 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b1_0)) * (Mof OhStar.c13_1_14 * Mof b14_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c7_3_6)] :
      List (V × MV (2 * 3) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ Eg → G3/2u. -/
theorem fac_13_2_14 :
    (6000 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b2_0)) * (Mof OhStar.c13_2_14 * Mof b14_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c7_2_6)] :
      List (V × MV (2 * 2) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ T2g → G3/2u. -/
theorem fac_13_3_14 :
    (6000 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b3_0)) * (Mof OhStar.c13_3_14 * Mof b14_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c7_1_6)] :
      List (V × MV (2 * 3) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ T2g → E5/2u. -/
theorem fac_13_3_15 :
    (6000 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b3_0)) * (Mof OhStar.c13_3_15 * Mof b15_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c7_1_5)] :
      List (V × MV (2 * 3) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ A2g → E5/2u. -/
theorem fac_13_4_15 :
    (6000 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b4_0)) * (Mof OhStar.c13_4_15 * Mof b15_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c7_4_5)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ E1/2g → A1u. -/
theorem fac_13_5_8 :
    (6000 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b5_0)) * (Mof OhStar.c13_5_8 * Mof b8_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c7_5_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ E1/2g → T1u. -/
theorem fac_13_5_9 :
    (6000 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b5_0)) * (Mof OhStar.c13_5_9 * Mof b9_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c7_5_1)] :
      List (V × MV (2 * 2) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ G3/2g → T1u. -/
theorem fac_13_6_9 :
    (6000 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b6_0)) * (Mof OhStar.c13_6_9 * Mof b9_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c7_6_1)] :
      List (V × MV (2 * 4) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ G3/2g → Eu. -/
theorem fac_13_6_10 :
    (6000 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b6_0)) * (Mof OhStar.c13_6_10 * Mof b10_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c7_6_2)] :
      List (V × MV (2 * 4) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ G3/2g → T2u. -/
theorem fac_13_6_11 :
    (6000 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b6_0)) * (Mof OhStar.c13_6_11 * Mof b11_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c7_6_3)] :
      List (V × MV (2 * 4) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ E5/2g → T2u. -/
theorem fac_13_7_11 :
    (6000 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b7_0)) * (Mof OhStar.c13_7_11 * Mof b11_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c7_7_3)] :
      List (V × MV (2 * 2) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ E5/2g → A2u. -/
theorem fac_13_7_12 :
    (6000 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b7_0)) * (Mof OhStar.c13_7_12 * Mof b12_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c7_7_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ A1u → E1/2g. -/
theorem fac_13_8_5 :
    (6000 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b8_0)) * (Mof OhStar.c13_8_5 * Mof b5_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c7_4_5)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ T1u → E1/2g. -/
theorem fac_13_9_5 :
    (6000 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b9_0)) * (Mof OhStar.c13_9_5 * Mof b5_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c7_1_5)] :
      List (V × MV (2 * 3) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ T1u → G3/2g. -/
theorem fac_13_9_6 :
    (6000 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b9_0)) * (Mof OhStar.c13_9_6 * Mof b6_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c7_1_6)] :
      List (V × MV (2 * 3) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ Eu → G3/2g. -/
theorem fac_13_10_6 :
    (6000 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b10_0)) * (Mof OhStar.c13_10_6 * Mof b6_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c7_2_6)] :
      List (V × MV (2 * 2) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ T2u → G3/2g. -/
theorem fac_13_11_6 :
    (6000 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b11_0)) * (Mof OhStar.c13_11_6 * Mof b6_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c7_3_6)] :
      List (V × MV (2 * 3) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ T2u → E5/2g. -/
theorem fac_13_11_7 :
    (6000 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b11_0)) * (Mof OhStar.c13_11_7 * Mof b7_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c7_3_7)] :
      List (V × MV (2 * 3) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ A2u → E5/2g. -/
theorem fac_13_12_7 :
    (6000 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b12_0)) * (Mof OhStar.c13_12_7 * Mof b7_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c7_0_7)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ E1/2u → A1g. -/
theorem fac_13_13_0 :
    (6000 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b13_0)) * (Mof OhStar.c13_13_0 * Mof b0_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c7_7_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ E1/2u → T1g. -/
theorem fac_13_13_1 :
    (6000 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b13_0)) * (Mof OhStar.c13_13_1 * Mof b1_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c7_7_3)] :
      List (V × MV (2 * 2) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ G3/2u → T1g. -/
theorem fac_13_14_1 :
    (6000 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b14_0)) * (Mof OhStar.c13_14_1 * Mof b1_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c7_6_3)] :
      List (V × MV (2 * 4) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ G3/2u → Eg. -/
theorem fac_13_14_2 :
    (6000 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b14_0)) * (Mof OhStar.c13_14_2 * Mof b2_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c7_6_2)] :
      List (V × MV (2 * 4) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ G3/2u → T2g. -/
theorem fac_13_14_3 :
    (6000 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b14_0)) * (Mof OhStar.c13_14_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c7_6_1)] :
      List (V × MV (2 * 4) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ E5/2u → T2g. -/
theorem fac_13_15_3 :
    (6000 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b15_0)) * (Mof OhStar.c13_15_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c7_5_1)] :
      List (V × MV (2 * 2) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E1/2u ⊗ E5/2u → A2g. -/
theorem fac_13_15_4 :
    (6000 : ℤ) • (kr (adj (Mof b13_0)) (adj (Mof b15_0)) * (Mof OhStar.c13_15_4 * Mof b4_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c7_5_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2u ⊗ A1g → G3/2u. -/
theorem fac_14_0_14 :
    (6000 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b0_0)) * (Mof OhStar.c14_0_14 * Mof b14_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c6_0_6)] :
      List (V × MV (4 * 1) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2u ⊗ T1g → E1/2u. -/
theorem fac_14_1_13 :
    (6000 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b1_0)) * (Mof OhStar.c14_1_13 * Mof b13_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c6_3_7)] :
      List (V × MV (4 * 3) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2u ⊗ T1g → G3/2u. -/
theorem fac_14_1_14 :
    (6000 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b1_0)) * (Mof OhStar.c14_1_14_0 * Mof b14_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c6_3_6_1)] :
      List (V × MV (4 * 3) 4)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6000 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b1_0)) * (Mof OhStar.c14_1_14_1 * Mof b14_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c6_3_6_0)] :
      List (V × MV (4 * 3) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- G3/2u ⊗ T1g → E5/2u. -/
theorem fac_14_1_15 :
    (6000 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b1_0)) * (Mof OhStar.c14_1_15 * Mof b15_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c6_3_5)] :
      List (V × MV (4 * 3) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2u ⊗ Eg → E1/2u. -/
theorem fac_14_2_13 :
    (6000 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b2_0)) * (Mof OhStar.c14_2_13 * Mof b13_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c6_2_7)] :
      List (V × MV (4 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2u ⊗ Eg → G3/2u. -/
theorem fac_14_2_14 :
    (6000 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b2_0)) * (Mof OhStar.c14_2_14 * Mof b14_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c6_2_6)] :
      List (V × MV (4 * 2) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2u ⊗ Eg → E5/2u. -/
theorem fac_14_2_15 :
    (6000 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b2_0)) * (Mof OhStar.c14_2_15 * Mof b15_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c6_2_5)] :
      List (V × MV (4 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2u ⊗ T2g → E1/2u. -/
theorem fac_14_3_13 :
    (6000 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b3_0)) * (Mof OhStar.c14_3_13 * Mof b13_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c6_1_7)] :
      List (V × MV (4 * 3) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2u ⊗ T2g → G3/2u. -/
theorem fac_14_3_14 :
    (6000 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b3_0)) * (Mof OhStar.c14_3_14_0 * Mof b14_0)) = (1200 : ℤ) • (([(t 0 6, TdStar.c6_1_6_0), (t 0 8, TdStar.c6_1_6_1)] :
      List (V × MV (4 * 3) 4)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6000 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b3_0)) * (Mof OhStar.c14_3_14_1 * Mof b14_0)) = (1200 : ℤ) • (([(t 0 8, TdStar.c6_1_6_0), (t 0 (-6), TdStar.c6_1_6_1)] :
      List (V × MV (4 * 3) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- G3/2u ⊗ T2g → E5/2u. -/
theorem fac_14_3_15 :
    (6000 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b3_0)) * (Mof OhStar.c14_3_15 * Mof b15_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c6_1_5)] :
      List (V × MV (4 * 3) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2u ⊗ A2g → G3/2u. -/
theorem fac_14_4_14 :
    (6000 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b4_0)) * (Mof OhStar.c14_4_14 * Mof b14_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c6_4_6)] :
      List (V × MV (4 * 1) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2u ⊗ E1/2g → T1u. -/
theorem fac_14_5_9 :
    (6000 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b5_0)) * (Mof OhStar.c14_5_9 * Mof b9_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c6_5_1)] :
      List (V × MV (4 * 2) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2u ⊗ E1/2g → Eu. -/
theorem fac_14_5_10 :
    (6000 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b5_0)) * (Mof OhStar.c14_5_10 * Mof b10_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c6_5_2)] :
      List (V × MV (4 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2u ⊗ E1/2g → T2u. -/
theorem fac_14_5_11 :
    (6000 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b5_0)) * (Mof OhStar.c14_5_11 * Mof b11_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c6_5_3)] :
      List (V × MV (4 * 2) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2u ⊗ G3/2g → A1u. -/
theorem fac_14_6_8 :
    (6000 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b6_0)) * (Mof OhStar.c14_6_8 * Mof b8_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c6_6_4)] :
      List (V × MV (4 * 4) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2u ⊗ G3/2g → T1u. -/
theorem fac_14_6_9 :
    (6000 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b6_0)) * (Mof OhStar.c14_6_9_0 * Mof b9_0)) = (1200 : ℤ) • (([(t 1 (-5), TdStar.c6_6_1_0), (t 1 5, TdStar.c6_6_1_1)] :
      List (V × MV (4 * 4) 3)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6000 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b6_0)) * (Mof OhStar.c14_6_9_1 * Mof b9_0)) = (1200 : ℤ) • (([(t 1 5, TdStar.c6_6_1_0), (t 1 5, TdStar.c6_6_1_1)] :
      List (V × MV (4 * 4) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- G3/2u ⊗ G3/2g → Eu. -/
theorem fac_14_6_10 :
    (6000 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b6_0)) * (Mof OhStar.c14_6_10 * Mof b10_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c6_6_2)] :
      List (V × MV (4 * 4) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2u ⊗ G3/2g → T2u. -/
theorem fac_14_6_11 :
    (6000 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b6_0)) * (Mof OhStar.c14_6_11_0 * Mof b11_0)) = (1200 : ℤ) • (([(t 4 2, TdStar.c6_6_3_0), (t 4 (-4), TdStar.c6_6_3_1)] :
      List (V × MV (4 * 4) 3)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6000 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b6_0)) * (Mof OhStar.c14_6_11_1 * Mof b11_0)) = (1200 : ℤ) • (([(t 4 4, TdStar.c6_6_3_0), (t 4 2, TdStar.c6_6_3_1)] :
      List (V × MV (4 * 4) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- G3/2u ⊗ G3/2g → A2u. -/
theorem fac_14_6_12 :
    (6000 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b6_0)) * (Mof OhStar.c14_6_12 * Mof b12_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c6_6_0)] :
      List (V × MV (4 * 4) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2u ⊗ E5/2g → T1u. -/
theorem fac_14_7_9 :
    (6000 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b7_0)) * (Mof OhStar.c14_7_9 * Mof b9_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c6_7_1)] :
      List (V × MV (4 * 2) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2u ⊗ E5/2g → Eu. -/
theorem fac_14_7_10 :
    (6000 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b7_0)) * (Mof OhStar.c14_7_10 * Mof b10_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c6_7_2)] :
      List (V × MV (4 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2u ⊗ E5/2g → T2u. -/
theorem fac_14_7_11 :
    (6000 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b7_0)) * (Mof OhStar.c14_7_11 * Mof b11_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c6_7_3)] :
      List (V × MV (4 * 2) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2u ⊗ A1u → G3/2g. -/
theorem fac_14_8_6 :
    (6000 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b8_0)) * (Mof OhStar.c14_8_6 * Mof b6_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c6_4_6)] :
      List (V × MV (4 * 1) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2u ⊗ T1u → E1/2g. -/
theorem fac_14_9_5 :
    (6000 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b9_0)) * (Mof OhStar.c14_9_5 * Mof b5_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c6_1_5)] :
      List (V × MV (4 * 3) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2u ⊗ T1u → G3/2g. -/
theorem fac_14_9_6 :
    (6000 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b9_0)) * (Mof OhStar.c14_9_6_0 * Mof b6_0)) = (1200 : ℤ) • (([(t 5 (-1), TdStar.c6_1_6_0), (t 5 (-3), TdStar.c6_1_6_1)] :
      List (V × MV (4 * 3) 4)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6000 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b9_0)) * (Mof OhStar.c14_9_6_1 * Mof b6_0)) = (1200 : ℤ) • (([(t 5 3, TdStar.c6_1_6_0), (t 5 (-1), TdStar.c6_1_6_1)] :
      List (V × MV (4 * 3) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- G3/2u ⊗ T1u → E5/2g. -/
theorem fac_14_9_7 :
    (6000 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b9_0)) * (Mof OhStar.c14_9_7 * Mof b7_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c6_1_7)] :
      List (V × MV (4 * 3) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2u ⊗ Eu → E1/2g. -/
theorem fac_14_10_5 :
    (6000 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b10_0)) * (Mof OhStar.c14_10_5 * Mof b5_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c6_2_5)] :
      List (V × MV (4 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2u ⊗ Eu → G3/2g. -/
theorem fac_14_10_6 :
    (6000 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b10_0)) * (Mof OhStar.c14_10_6 * Mof b6_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c6_2_6)] :
      List (V × MV (4 * 2) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2u ⊗ Eu → E5/2g. -/
theorem fac_14_10_7 :
    (6000 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b10_0)) * (Mof OhStar.c14_10_7 * Mof b7_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c6_2_7)] :
      List (V × MV (4 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2u ⊗ T2u → E1/2g. -/
theorem fac_14_11_5 :
    (6000 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b11_0)) * (Mof OhStar.c14_11_5 * Mof b5_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c6_3_5)] :
      List (V × MV (4 * 3) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2u ⊗ T2u → G3/2g. -/
theorem fac_14_11_6 :
    (6000 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b11_0)) * (Mof OhStar.c14_11_6_0 * Mof b6_0)) = (1200 : ℤ) • (([(t 5 (-1), TdStar.c6_3_6_0), (t 5 (-3), TdStar.c6_3_6_1)] :
      List (V × MV (4 * 3) 4)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6000 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b11_0)) * (Mof OhStar.c14_11_6_1 * Mof b6_0)) = (1200 : ℤ) • (([(t 5 (-3), TdStar.c6_3_6_0), (t 5 1, TdStar.c6_3_6_1)] :
      List (V × MV (4 * 3) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- G3/2u ⊗ T2u → E5/2g. -/
theorem fac_14_11_7 :
    (6000 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b11_0)) * (Mof OhStar.c14_11_7 * Mof b7_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c6_3_7)] :
      List (V × MV (4 * 3) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2u ⊗ A2u → G3/2g. -/
theorem fac_14_12_6 :
    (6000 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b12_0)) * (Mof OhStar.c14_12_6 * Mof b6_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c6_0_6)] :
      List (V × MV (4 * 1) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2u ⊗ E1/2u → T1g. -/
theorem fac_14_13_1 :
    (6000 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b13_0)) * (Mof OhStar.c14_13_1 * Mof b1_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c6_7_3)] :
      List (V × MV (4 * 2) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2u ⊗ E1/2u → Eg. -/
theorem fac_14_13_2 :
    (6000 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b13_0)) * (Mof OhStar.c14_13_2 * Mof b2_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c6_7_2)] :
      List (V × MV (4 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2u ⊗ E1/2u → T2g. -/
theorem fac_14_13_3 :
    (6000 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b13_0)) * (Mof OhStar.c14_13_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c6_7_1)] :
      List (V × MV (4 * 2) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2u ⊗ G3/2u → A1g. -/
theorem fac_14_14_0 :
    (6000 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b14_0)) * (Mof OhStar.c14_14_0 * Mof b0_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c6_6_0)] :
      List (V × MV (4 * 4) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2u ⊗ G3/2u → T1g. -/
theorem fac_14_14_1 :
    (6000 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b14_0)) * (Mof OhStar.c14_14_1_0 * Mof b1_0)) = (1200 : ℤ) • (([(t 5 (-3), TdStar.c6_6_3_0), (t 5 1, TdStar.c6_6_3_1)] :
      List (V × MV (4 * 4) 3)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6000 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b14_0)) * (Mof OhStar.c14_14_1_1 * Mof b1_0)) = (1200 : ℤ) • (([(t 5 (-1), TdStar.c6_6_3_0), (t 5 (-3), TdStar.c6_6_3_1)] :
      List (V × MV (4 * 4) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- G3/2u ⊗ G3/2u → Eg. -/
theorem fac_14_14_2 :
    (6000 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b14_0)) * (Mof OhStar.c14_14_2 * Mof b2_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c6_6_2)] :
      List (V × MV (4 * 4) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2u ⊗ G3/2u → T2g. -/
theorem fac_14_14_3 :
    (6000 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b14_0)) * (Mof OhStar.c14_14_3_0 * Mof b3_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c6_6_1_0)] :
      List (V × MV (4 * 4) 3)).map fun x => dq x.1 • Mof x.2).sum ∧
    (6000 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b14_0)) * (Mof OhStar.c14_14_3_1 * Mof b3_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c6_6_1_1)] :
      List (V × MV (4 * 4) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  ⟨fac_of_check (by decide +kernel), fac_of_check (by decide +kernel)⟩
/-- G3/2u ⊗ G3/2u → A2g. -/
theorem fac_14_14_4 :
    (6000 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b14_0)) * (Mof OhStar.c14_14_4 * Mof b4_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c6_6_4)] :
      List (V × MV (4 * 4) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2u ⊗ E5/2u → T1g. -/
theorem fac_14_15_1 :
    (6000 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b15_0)) * (Mof OhStar.c14_15_1 * Mof b1_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c6_5_3)] :
      List (V × MV (4 * 2) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2u ⊗ E5/2u → Eg. -/
theorem fac_14_15_2 :
    (6000 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b15_0)) * (Mof OhStar.c14_15_2 * Mof b2_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c6_5_2)] :
      List (V × MV (4 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- G3/2u ⊗ E5/2u → T2g. -/
theorem fac_14_15_3 :
    (6000 : ℤ) • (kr (adj (Mof b14_0)) (adj (Mof b15_0)) * (Mof OhStar.c14_15_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c6_5_1)] :
      List (V × MV (4 * 2) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2u ⊗ A1g → E5/2u. -/
theorem fac_15_0_15 :
    (6000 : ℤ) • (kr (adj (Mof b15_0)) (adj (Mof b0_0)) * (Mof OhStar.c15_0_15 * Mof b15_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c5_0_5)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2u ⊗ T1g → G3/2u. -/
theorem fac_15_1_14 :
    (6000 : ℤ) • (kr (adj (Mof b15_0)) (adj (Mof b1_0)) * (Mof OhStar.c15_1_14 * Mof b14_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c5_3_6)] :
      List (V × MV (2 * 3) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2u ⊗ T1g → E5/2u. -/
theorem fac_15_1_15 :
    (6000 : ℤ) • (kr (adj (Mof b15_0)) (adj (Mof b1_0)) * (Mof OhStar.c15_1_15 * Mof b15_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c5_3_5)] :
      List (V × MV (2 * 3) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2u ⊗ Eg → G3/2u. -/
theorem fac_15_2_14 :
    (6000 : ℤ) • (kr (adj (Mof b15_0)) (adj (Mof b2_0)) * (Mof OhStar.c15_2_14 * Mof b14_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c5_2_6)] :
      List (V × MV (2 * 2) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2u ⊗ T2g → E1/2u. -/
theorem fac_15_3_13 :
    (6000 : ℤ) • (kr (adj (Mof b15_0)) (adj (Mof b3_0)) * (Mof OhStar.c15_3_13 * Mof b13_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c5_1_7)] :
      List (V × MV (2 * 3) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2u ⊗ T2g → G3/2u. -/
theorem fac_15_3_14 :
    (6000 : ℤ) • (kr (adj (Mof b15_0)) (adj (Mof b3_0)) * (Mof OhStar.c15_3_14 * Mof b14_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c5_1_6)] :
      List (V × MV (2 * 3) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2u ⊗ A2g → E1/2u. -/
theorem fac_15_4_13 :
    (6000 : ℤ) • (kr (adj (Mof b15_0)) (adj (Mof b4_0)) * (Mof OhStar.c15_4_13 * Mof b13_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c5_4_7)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2u ⊗ E1/2g → T2u. -/
theorem fac_15_5_11 :
    (6000 : ℤ) • (kr (adj (Mof b15_0)) (adj (Mof b5_0)) * (Mof OhStar.c15_5_11 * Mof b11_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c5_5_3)] :
      List (V × MV (2 * 2) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2u ⊗ E1/2g → A2u. -/
theorem fac_15_5_12 :
    (6000 : ℤ) • (kr (adj (Mof b15_0)) (adj (Mof b5_0)) * (Mof OhStar.c15_5_12 * Mof b12_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c5_5_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2u ⊗ G3/2g → T1u. -/
theorem fac_15_6_9 :
    (6000 : ℤ) • (kr (adj (Mof b15_0)) (adj (Mof b6_0)) * (Mof OhStar.c15_6_9 * Mof b9_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c5_6_1)] :
      List (V × MV (2 * 4) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2u ⊗ G3/2g → Eu. -/
theorem fac_15_6_10 :
    (6000 : ℤ) • (kr (adj (Mof b15_0)) (adj (Mof b6_0)) * (Mof OhStar.c15_6_10 * Mof b10_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c5_6_2)] :
      List (V × MV (2 * 4) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2u ⊗ G3/2g → T2u. -/
theorem fac_15_6_11 :
    (6000 : ℤ) • (kr (adj (Mof b15_0)) (adj (Mof b6_0)) * (Mof OhStar.c15_6_11 * Mof b11_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c5_6_3)] :
      List (V × MV (2 * 4) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2u ⊗ E5/2g → A1u. -/
theorem fac_15_7_8 :
    (6000 : ℤ) • (kr (adj (Mof b15_0)) (adj (Mof b7_0)) * (Mof OhStar.c15_7_8 * Mof b8_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c5_7_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2u ⊗ E5/2g → T1u. -/
theorem fac_15_7_9 :
    (6000 : ℤ) • (kr (adj (Mof b15_0)) (adj (Mof b7_0)) * (Mof OhStar.c15_7_9 * Mof b9_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c5_7_1)] :
      List (V × MV (2 * 2) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2u ⊗ A1u → E5/2g. -/
theorem fac_15_8_7 :
    (6000 : ℤ) • (kr (adj (Mof b15_0)) (adj (Mof b8_0)) * (Mof OhStar.c15_8_7 * Mof b7_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c5_4_7)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2u ⊗ T1u → G3/2g. -/
theorem fac_15_9_6 :
    (6000 : ℤ) • (kr (adj (Mof b15_0)) (adj (Mof b9_0)) * (Mof OhStar.c15_9_6 * Mof b6_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c5_1_6)] :
      List (V × MV (2 * 3) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2u ⊗ T1u → E5/2g. -/
theorem fac_15_9_7 :
    (6000 : ℤ) • (kr (adj (Mof b15_0)) (adj (Mof b9_0)) * (Mof OhStar.c15_9_7 * Mof b7_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c5_1_7)] :
      List (V × MV (2 * 3) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2u ⊗ Eu → G3/2g. -/
theorem fac_15_10_6 :
    (6000 : ℤ) • (kr (adj (Mof b15_0)) (adj (Mof b10_0)) * (Mof OhStar.c15_10_6 * Mof b6_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c5_2_6)] :
      List (V × MV (2 * 2) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2u ⊗ T2u → E1/2g. -/
theorem fac_15_11_5 :
    (6000 : ℤ) • (kr (adj (Mof b15_0)) (adj (Mof b11_0)) * (Mof OhStar.c15_11_5 * Mof b5_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c5_3_5)] :
      List (V × MV (2 * 3) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2u ⊗ T2u → G3/2g. -/
theorem fac_15_11_6 :
    (6000 : ℤ) • (kr (adj (Mof b15_0)) (adj (Mof b11_0)) * (Mof OhStar.c15_11_6 * Mof b6_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c5_3_6)] :
      List (V × MV (2 * 3) 4)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2u ⊗ A2u → E1/2g. -/
theorem fac_15_12_5 :
    (6000 : ℤ) • (kr (adj (Mof b15_0)) (adj (Mof b12_0)) * (Mof OhStar.c15_12_5 * Mof b5_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c5_0_5)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2u ⊗ E1/2u → T2g. -/
theorem fac_15_13_3 :
    (6000 : ℤ) • (kr (adj (Mof b15_0)) (adj (Mof b13_0)) * (Mof OhStar.c15_13_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c5_7_1)] :
      List (V × MV (2 * 2) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2u ⊗ E1/2u → A2g. -/
theorem fac_15_13_4 :
    (6000 : ℤ) • (kr (adj (Mof b15_0)) (adj (Mof b13_0)) * (Mof OhStar.c15_13_4 * Mof b4_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c5_7_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2u ⊗ G3/2u → T1g. -/
theorem fac_15_14_1 :
    (6000 : ℤ) • (kr (adj (Mof b15_0)) (adj (Mof b14_0)) * (Mof OhStar.c15_14_1 * Mof b1_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c5_6_3)] :
      List (V × MV (2 * 4) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2u ⊗ G3/2u → Eg. -/
theorem fac_15_14_2 :
    (6000 : ℤ) • (kr (adj (Mof b15_0)) (adj (Mof b14_0)) * (Mof OhStar.c15_14_2 * Mof b2_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c5_6_2)] :
      List (V × MV (2 * 4) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2u ⊗ G3/2u → T2g. -/
theorem fac_15_14_3 :
    (6000 : ℤ) • (kr (adj (Mof b15_0)) (adj (Mof b14_0)) * (Mof OhStar.c15_14_3 * Mof b3_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c5_6_1)] :
      List (V × MV (2 * 4) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2u ⊗ E5/2u → A1g. -/
theorem fac_15_15_0 :
    (6000 : ℤ) • (kr (adj (Mof b15_0)) (adj (Mof b15_0)) * (Mof OhStar.c15_15_0 * Mof b0_0)) = (1200 : ℤ) • (([(t 0 (-10), TdStar.c5_5_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- E5/2u ⊗ E5/2u → T1g. -/
theorem fac_15_15_1 :
    (6000 : ℤ) • (kr (adj (Mof b15_0)) (adj (Mof b15_0)) * (Mof OhStar.c15_15_1 * Mof b1_0)) = (1200 : ℤ) • (([(t 0 10, TdStar.c5_5_3)] :
      List (V × MV (2 * 2) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)

end TabCertQ.BrOh_TdStar
