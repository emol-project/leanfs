import LeanFS.TabBranch
import LeanFS.TabOhData
import LeanFS.TabTdData
import LeanFS.TabBrD3_C3

/-!
# The branching `Oh ⊃ Td` (table `branch_Oh_Td.json`, generated)

Written by `tools/gen_lean_branch.py`; do not edit. The numbers are those of the table: `emb h` the element of
`Oh` that is the element `h` of `Td`, `b<x>_<a>` the matrix of the branch `a` of irrep `x` times the
scale `1`. Irreps of `Oh`: `0` = A1g, `1` = T1g, `2` = Eg, `3` = T2g, `4` = A2g, `5` = A1u, `6` = T1u, `7` = Eu, `8` = T2u, `9` = A2u; of `Td`: `0` = A1, `1` = T2, `2` = E, `3` = T1, `4` = A2.
* `emb_mul`, `emb_inj` : `emb` is an injective homomorphism;
* `br_<x>` : the branches of irrep `x` intertwine, are isometries, orthogonal to each other, and complete;
* `fac_<x>_<y>_<z>` : each coupling of the group, between the adapted bases, as a combination of the couplings of
  the subgroup; the numbers are the factors of the table times `1`.
(It imports `TabBrD3_C3` only so that the tables are built one after another.)
-/

namespace TabCertQ.BrOh_Td

open TabCertQ

set_option maxRecDepth 100000

def embT : BT ℕ := BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.lf (0)) (BT.lf (31))) (BT.lf (42))) (BT.nd (BT.nd (BT.lf (36)) (BT.lf (17))) (BT.lf (11)))) (BT.nd (BT.nd (BT.nd (BT.lf (32)) (BT.lf (20))) (BT.lf (28))) (BT.nd (BT.nd (BT.lf (6)) (BT.lf (16))) (BT.lf (34))))) (BT.nd (BT.nd (BT.nd (BT.nd (BT.lf (1)) (BT.lf (19))) (BT.lf (9))) (BT.nd (BT.nd (BT.lf (38)) (BT.lf (45))) (BT.lf (26)))) (BT.nd (BT.nd (BT.nd (BT.lf (3)) (BT.lf (46))) (BT.lf (15))) (BT.nd (BT.nd (BT.lf (29)) (BT.lf (47))) (BT.lf (13)))))

def emb (h : Fin 24) : Fin 48 := ⟨embT.get h % 48, Nat.mod_lt _ (by decide)⟩

theorem emb_ok : embCheck Oh.mul Td.mul emb = true := by decide +kernel
theorem emb_mul : ∀ g h, emb (Td.mul g h) = Oh.mul (emb g) (emb h) := emb_mul_of_check emb_ok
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
/-- A1u ⊃ A2. -/
def b5_0 : MV 1 1 := ![![t 0 1]]
/-- T1u ⊃ T2. -/
def b6_0 : MV 3 3 := ![![t 0 1, V.z, V.z], ![V.z, t 0 1, V.z], ![V.z, V.z, t 0 1]]
/-- Eu ⊃ E. -/
def b7_0 : MV 2 2 := ![![V.z, t 0 (-1)], ![t 0 1, V.z]]
/-- T2u ⊃ T1. -/
def b8_0 : MV 3 3 := ![![V.z, t 0 (-1), V.z], ![t 0 1, V.z, V.z], ![V.z, V.z, t 0 (-1)]]
/-- A2u ⊃ A1. -/
def b9_0 : MV 1 1 := ![![t 0 1]]

theorem br_0 :
    (∀ h, (6 : ℤ) • (Mof (Oh.r0 (emb h)) * Mof b0_0) = (6 : ℤ) • (Mof b0_0 * Mof (Td.r0 h))) ∧
    adj (Mof b0_0) * Mof b0_0 = (1 : ℤ) • 1 ∧
    Mof b0_0 * adj (Mof b0_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b0_0 (adjW b0_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_1 :
    (∀ h, (6 : ℤ) • (Mof (Oh.r1 (emb h)) * Mof b1_0) = (6 : ℤ) • (Mof b1_0 * Mof (Td.r3 h))) ∧
    adj (Mof b1_0) * Mof b1_0 = (1 : ℤ) • 1 ∧
    Mof b1_0 * adj (Mof b1_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b1_0 (adjW b1_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_2 :
    (∀ h, (6 : ℤ) • (Mof (Oh.r2 (emb h)) * Mof b2_0) = (6 : ℤ) • (Mof b2_0 * Mof (Td.r2 h))) ∧
    adj (Mof b2_0) * Mof b2_0 = (1 : ℤ) • 1 ∧
    Mof b2_0 * adj (Mof b2_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b2_0 (adjW b2_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_3 :
    (∀ h, (6 : ℤ) • (Mof (Oh.r3 (emb h)) * Mof b3_0) = (6 : ℤ) • (Mof b3_0 * Mof (Td.r1 h))) ∧
    adj (Mof b3_0) * Mof b3_0 = (1 : ℤ) • 1 ∧
    Mof b3_0 * adj (Mof b3_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b3_0 (adjW b3_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_4 :
    (∀ h, (6 : ℤ) • (Mof (Oh.r4 (emb h)) * Mof b4_0) = (6 : ℤ) • (Mof b4_0 * Mof (Td.r4 h))) ∧
    adj (Mof b4_0) * Mof b4_0 = (1 : ℤ) • 1 ∧
    Mof b4_0 * adj (Mof b4_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b4_0 (adjW b4_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_5 :
    (∀ h, (6 : ℤ) • (Mof (Oh.r5 (emb h)) * Mof b5_0) = (6 : ℤ) • (Mof b5_0 * Mof (Td.r4 h))) ∧
    adj (Mof b5_0) * Mof b5_0 = (1 : ℤ) • 1 ∧
    Mof b5_0 * adj (Mof b5_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b5_0 (adjW b5_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_6 :
    (∀ h, (6 : ℤ) • (Mof (Oh.r6 (emb h)) * Mof b6_0) = (6 : ℤ) • (Mof b6_0 * Mof (Td.r1 h))) ∧
    adj (Mof b6_0) * Mof b6_0 = (1 : ℤ) • 1 ∧
    Mof b6_0 * adj (Mof b6_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b6_0 (adjW b6_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_7 :
    (∀ h, (6 : ℤ) • (Mof (Oh.r7 (emb h)) * Mof b7_0) = (6 : ℤ) • (Mof b7_0 * Mof (Td.r2 h))) ∧
    adj (Mof b7_0) * Mof b7_0 = (1 : ℤ) • 1 ∧
    Mof b7_0 * adj (Mof b7_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b7_0 (adjW b7_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_8 :
    (∀ h, (6 : ℤ) • (Mof (Oh.r8 (emb h)) * Mof b8_0) = (6 : ℤ) • (Mof b8_0 * Mof (Td.r3 h))) ∧
    adj (Mof b8_0) * Mof b8_0 = (1 : ℤ) • 1 ∧
    Mof b8_0 * adj (Mof b8_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b8_0 (adjW b8_0)) (B := scW 1 oneW) (by decide +kernel)⟩
theorem br_9 :
    (∀ h, (6 : ℤ) • (Mof (Oh.r9 (emb h)) * Mof b9_0) = (6 : ℤ) • (Mof b9_0 * Mof (Td.r0 h))) ∧
    adj (Mof b9_0) * Mof b9_0 = (1 : ℤ) • 1 ∧
    Mof b9_0 * adj (Mof b9_0) = (1 : ℤ) • 1 :=
  ⟨br_of_check (by decide +kernel),
    adj_mul_of_check (by decide +kernel),
    by
      simpa only [Mof_add, Mof_mm, Mof_adj, Mof_sc, Mof_one] using
        eqW_sound (A := mmW b9_0 (adjW b9_0)) (B := scW 1 oneW) (by decide +kernel)⟩

/-- A1g ⊗ A1g → A1g. -/
theorem fac_0_0_0 :
    (6 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b0_0)) * (Mof Oh.c0_0_0 * Mof b0_0)) = (6 : ℤ) • (([(t 0 1, Td.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1g ⊗ T1g → T1g. -/
theorem fac_0_1_1 :
    (6 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b1_0)) * (Mof Oh.c0_1_1 * Mof b1_0)) = (6 : ℤ) • (([(t 0 1, Td.c0_3_3)] :
      List (V × MV (1 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1g ⊗ Eg → Eg. -/
theorem fac_0_2_2 :
    (6 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b2_0)) * (Mof Oh.c0_2_2 * Mof b2_0)) = (6 : ℤ) • (([(t 0 1, Td.c0_2_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1g ⊗ T2g → T2g. -/
theorem fac_0_3_3 :
    (6 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b3_0)) * (Mof Oh.c0_3_3 * Mof b3_0)) = (6 : ℤ) • (([(t 0 1, Td.c0_1_1)] :
      List (V × MV (1 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1g ⊗ A2g → A2g. -/
theorem fac_0_4_4 :
    (6 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b4_0)) * (Mof Oh.c0_4_4 * Mof b4_0)) = (6 : ℤ) • (([(t 0 1, Td.c0_4_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1g ⊗ A1u → A1u. -/
theorem fac_0_5_5 :
    (6 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b5_0)) * (Mof Oh.c0_5_5 * Mof b5_0)) = (6 : ℤ) • (([(t 0 1, Td.c0_4_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1g ⊗ T1u → T1u. -/
theorem fac_0_6_6 :
    (6 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b6_0)) * (Mof Oh.c0_6_6 * Mof b6_0)) = (6 : ℤ) • (([(t 0 1, Td.c0_1_1)] :
      List (V × MV (1 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1g ⊗ Eu → Eu. -/
theorem fac_0_7_7 :
    (6 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b7_0)) * (Mof Oh.c0_7_7 * Mof b7_0)) = (6 : ℤ) • (([(t 0 1, Td.c0_2_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1g ⊗ T2u → T2u. -/
theorem fac_0_8_8 :
    (6 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b8_0)) * (Mof Oh.c0_8_8 * Mof b8_0)) = (6 : ℤ) • (([(t 0 1, Td.c0_3_3)] :
      List (V × MV (1 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1g ⊗ A2u → A2u. -/
theorem fac_0_9_9 :
    (6 : ℤ) • (kr (adj (Mof b0_0)) (adj (Mof b9_0)) * (Mof Oh.c0_9_9 * Mof b9_0)) = (6 : ℤ) • (([(t 0 1, Td.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1g ⊗ A1g → T1g. -/
theorem fac_1_0_1 :
    (6 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b0_0)) * (Mof Oh.c1_0_1 * Mof b1_0)) = (6 : ℤ) • (([(t 0 1, Td.c3_0_3)] :
      List (V × MV (3 * 1) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1g ⊗ T1g → A1g. -/
theorem fac_1_1_0 :
    (6 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof Oh.c1_1_0 * Mof b0_0)) = (6 : ℤ) • (([(t 0 1, Td.c3_3_0)] :
      List (V × MV (3 * 3) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1g ⊗ T1g → T1g. -/
theorem fac_1_1_1 :
    (6 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof Oh.c1_1_1 * Mof b1_0)) = (6 : ℤ) • (([(t 0 1, Td.c3_3_3)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1g ⊗ T1g → Eg. -/
theorem fac_1_1_2 :
    (6 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof Oh.c1_1_2 * Mof b2_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c3_3_2)] :
      List (V × MV (3 * 3) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1g ⊗ T1g → T2g. -/
theorem fac_1_1_3 :
    (6 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b1_0)) * (Mof Oh.c1_1_3 * Mof b3_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c3_3_1)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1g ⊗ Eg → T1g. -/
theorem fac_1_2_1 :
    (6 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b2_0)) * (Mof Oh.c1_2_1 * Mof b1_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c3_2_3)] :
      List (V × MV (3 * 2) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1g ⊗ Eg → T2g. -/
theorem fac_1_2_3 :
    (6 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b2_0)) * (Mof Oh.c1_2_3 * Mof b3_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c3_2_1)] :
      List (V × MV (3 * 2) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1g ⊗ T2g → T1g. -/
theorem fac_1_3_1 :
    (6 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b3_0)) * (Mof Oh.c1_3_1 * Mof b1_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c3_1_3)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1g ⊗ T2g → Eg. -/
theorem fac_1_3_2 :
    (6 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b3_0)) * (Mof Oh.c1_3_2 * Mof b2_0)) = (6 : ℤ) • (([(t 0 1, Td.c3_1_2)] :
      List (V × MV (3 * 3) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1g ⊗ T2g → T2g. -/
theorem fac_1_3_3 :
    (6 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b3_0)) * (Mof Oh.c1_3_3 * Mof b3_0)) = (6 : ℤ) • (([(t 0 1, Td.c3_1_1)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1g ⊗ T2g → A2g. -/
theorem fac_1_3_4 :
    (6 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b3_0)) * (Mof Oh.c1_3_4 * Mof b4_0)) = (6 : ℤ) • (([(t 0 1, Td.c3_1_4)] :
      List (V × MV (3 * 3) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1g ⊗ A2g → T2g. -/
theorem fac_1_4_3 :
    (6 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b4_0)) * (Mof Oh.c1_4_3 * Mof b3_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c3_4_1)] :
      List (V × MV (3 * 1) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1g ⊗ A1u → T1u. -/
theorem fac_1_5_6 :
    (6 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b5_0)) * (Mof Oh.c1_5_6 * Mof b6_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c3_4_1)] :
      List (V × MV (3 * 1) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1g ⊗ T1u → A1u. -/
theorem fac_1_6_5 :
    (6 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b6_0)) * (Mof Oh.c1_6_5 * Mof b5_0)) = (6 : ℤ) • (([(t 0 1, Td.c3_1_4)] :
      List (V × MV (3 * 3) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1g ⊗ T1u → T1u. -/
theorem fac_1_6_6 :
    (6 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b6_0)) * (Mof Oh.c1_6_6 * Mof b6_0)) = (6 : ℤ) • (([(t 0 1, Td.c3_1_1)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1g ⊗ T1u → Eu. -/
theorem fac_1_6_7 :
    (6 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b6_0)) * (Mof Oh.c1_6_7 * Mof b7_0)) = (6 : ℤ) • (([(t 0 1, Td.c3_1_2)] :
      List (V × MV (3 * 3) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1g ⊗ T1u → T2u. -/
theorem fac_1_6_8 :
    (6 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b6_0)) * (Mof Oh.c1_6_8 * Mof b8_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c3_1_3)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1g ⊗ Eu → T1u. -/
theorem fac_1_7_6 :
    (6 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b7_0)) * (Mof Oh.c1_7_6 * Mof b6_0)) = (6 : ℤ) • (([(t 0 1, Td.c3_2_1)] :
      List (V × MV (3 * 2) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1g ⊗ Eu → T2u. -/
theorem fac_1_7_8 :
    (6 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b7_0)) * (Mof Oh.c1_7_8 * Mof b8_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c3_2_3)] :
      List (V × MV (3 * 2) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1g ⊗ T2u → T1u. -/
theorem fac_1_8_6 :
    (6 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b8_0)) * (Mof Oh.c1_8_6 * Mof b6_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c3_3_1)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1g ⊗ T2u → Eu. -/
theorem fac_1_8_7 :
    (6 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b8_0)) * (Mof Oh.c1_8_7 * Mof b7_0)) = (6 : ℤ) • (([(t 0 1, Td.c3_3_2)] :
      List (V × MV (3 * 3) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1g ⊗ T2u → T2u. -/
theorem fac_1_8_8 :
    (6 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b8_0)) * (Mof Oh.c1_8_8 * Mof b8_0)) = (6 : ℤ) • (([(t 0 1, Td.c3_3_3)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1g ⊗ T2u → A2u. -/
theorem fac_1_8_9 :
    (6 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b8_0)) * (Mof Oh.c1_8_9 * Mof b9_0)) = (6 : ℤ) • (([(t 0 1, Td.c3_3_0)] :
      List (V × MV (3 * 3) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1g ⊗ A2u → T2u. -/
theorem fac_1_9_8 :
    (6 : ℤ) • (kr (adj (Mof b1_0)) (adj (Mof b9_0)) * (Mof Oh.c1_9_8 * Mof b8_0)) = (6 : ℤ) • (([(t 0 1, Td.c3_0_3)] :
      List (V × MV (3 * 1) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ A1g → Eg. -/
theorem fac_2_0_2 :
    (6 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b0_0)) * (Mof Oh.c2_0_2 * Mof b2_0)) = (6 : ℤ) • (([(t 0 1, Td.c2_0_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ T1g → T1g. -/
theorem fac_2_1_1 :
    (6 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_0)) * (Mof Oh.c2_1_1 * Mof b1_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c2_3_3)] :
      List (V × MV (2 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ T1g → T2g. -/
theorem fac_2_1_3 :
    (6 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b1_0)) * (Mof Oh.c2_1_3 * Mof b3_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c2_3_1)] :
      List (V × MV (2 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ Eg → A1g. -/
theorem fac_2_2_0 :
    (6 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_0)) * (Mof Oh.c2_2_0 * Mof b0_0)) = (6 : ℤ) • (([(t 0 1, Td.c2_2_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ Eg → Eg. -/
theorem fac_2_2_2 :
    (6 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_0)) * (Mof Oh.c2_2_2 * Mof b2_0)) = (6 : ℤ) • (([(t 0 1, Td.c2_2_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ Eg → A2g. -/
theorem fac_2_2_4 :
    (6 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b2_0)) * (Mof Oh.c2_2_4 * Mof b4_0)) = (6 : ℤ) • (([(t 0 1, Td.c2_2_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ T2g → T1g. -/
theorem fac_2_3_1 :
    (6 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b3_0)) * (Mof Oh.c2_3_1 * Mof b1_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c2_1_3)] :
      List (V × MV (2 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ T2g → T2g. -/
theorem fac_2_3_3 :
    (6 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b3_0)) * (Mof Oh.c2_3_3 * Mof b3_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c2_1_1)] :
      List (V × MV (2 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ A2g → Eg. -/
theorem fac_2_4_2 :
    (6 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b4_0)) * (Mof Oh.c2_4_2 * Mof b2_0)) = (6 : ℤ) • (([(t 0 1, Td.c2_4_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ A1u → Eu. -/
theorem fac_2_5_7 :
    (6 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b5_0)) * (Mof Oh.c2_5_7 * Mof b7_0)) = (6 : ℤ) • (([(t 0 1, Td.c2_4_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ T1u → T1u. -/
theorem fac_2_6_6 :
    (6 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b6_0)) * (Mof Oh.c2_6_6 * Mof b6_0)) = (6 : ℤ) • (([(t 0 1, Td.c2_1_1)] :
      List (V × MV (2 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ T1u → T2u. -/
theorem fac_2_6_8 :
    (6 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b6_0)) * (Mof Oh.c2_6_8 * Mof b8_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c2_1_3)] :
      List (V × MV (2 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ Eu → A1u. -/
theorem fac_2_7_5 :
    (6 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b7_0)) * (Mof Oh.c2_7_5 * Mof b5_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c2_2_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ Eu → Eu. -/
theorem fac_2_7_7 :
    (6 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b7_0)) * (Mof Oh.c2_7_7 * Mof b7_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c2_2_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ Eu → A2u. -/
theorem fac_2_7_9 :
    (6 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b7_0)) * (Mof Oh.c2_7_9 * Mof b9_0)) = (6 : ℤ) • (([(t 0 1, Td.c2_2_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ T2u → T1u. -/
theorem fac_2_8_6 :
    (6 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b8_0)) * (Mof Oh.c2_8_6 * Mof b6_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c2_3_1)] :
      List (V × MV (2 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ T2u → T2u. -/
theorem fac_2_8_8 :
    (6 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b8_0)) * (Mof Oh.c2_8_8 * Mof b8_0)) = (6 : ℤ) • (([(t 0 1, Td.c2_3_3)] :
      List (V × MV (2 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eg ⊗ A2u → Eu. -/
theorem fac_2_9_7 :
    (6 : ℤ) • (kr (adj (Mof b2_0)) (adj (Mof b9_0)) * (Mof Oh.c2_9_7 * Mof b7_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c2_0_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2g ⊗ A1g → T2g. -/
theorem fac_3_0_3 :
    (6 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b0_0)) * (Mof Oh.c3_0_3 * Mof b3_0)) = (6 : ℤ) • (([(t 0 1, Td.c1_0_1)] :
      List (V × MV (3 * 1) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2g ⊗ T1g → T1g. -/
theorem fac_3_1_1 :
    (6 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_0)) * (Mof Oh.c3_1_1 * Mof b1_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c1_3_3)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2g ⊗ T1g → Eg. -/
theorem fac_3_1_2 :
    (6 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_0)) * (Mof Oh.c3_1_2 * Mof b2_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c1_3_2)] :
      List (V × MV (3 * 3) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2g ⊗ T1g → T2g. -/
theorem fac_3_1_3 :
    (6 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_0)) * (Mof Oh.c3_1_3 * Mof b3_0)) = (6 : ℤ) • (([(t 0 1, Td.c1_3_1)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2g ⊗ T1g → A2g. -/
theorem fac_3_1_4 :
    (6 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b1_0)) * (Mof Oh.c3_1_4 * Mof b4_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c1_3_4)] :
      List (V × MV (3 * 3) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2g ⊗ Eg → T1g. -/
theorem fac_3_2_1 :
    (6 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b2_0)) * (Mof Oh.c3_2_1 * Mof b1_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c1_2_3)] :
      List (V × MV (3 * 2) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2g ⊗ Eg → T2g. -/
theorem fac_3_2_3 :
    (6 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b2_0)) * (Mof Oh.c3_2_3 * Mof b3_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c1_2_1)] :
      List (V × MV (3 * 2) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2g ⊗ T2g → A1g. -/
theorem fac_3_3_0 :
    (6 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_0)) * (Mof Oh.c3_3_0 * Mof b0_0)) = (6 : ℤ) • (([(t 0 1, Td.c1_1_0)] :
      List (V × MV (3 * 3) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2g ⊗ T2g → T1g. -/
theorem fac_3_3_1 :
    (6 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_0)) * (Mof Oh.c3_3_1 * Mof b1_0)) = (6 : ℤ) • (([(t 0 1, Td.c1_1_3)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2g ⊗ T2g → Eg. -/
theorem fac_3_3_2 :
    (6 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_0)) * (Mof Oh.c3_3_2 * Mof b2_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c1_1_2)] :
      List (V × MV (3 * 3) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2g ⊗ T2g → T2g. -/
theorem fac_3_3_3 :
    (6 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b3_0)) * (Mof Oh.c3_3_3 * Mof b3_0)) = (6 : ℤ) • (([(t 0 1, Td.c1_1_1)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2g ⊗ A2g → T1g. -/
theorem fac_3_4_1 :
    (6 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b4_0)) * (Mof Oh.c3_4_1 * Mof b1_0)) = (6 : ℤ) • (([(t 0 1, Td.c1_4_3)] :
      List (V × MV (3 * 1) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2g ⊗ A1u → T2u. -/
theorem fac_3_5_8 :
    (6 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b5_0)) * (Mof Oh.c3_5_8 * Mof b8_0)) = (6 : ℤ) • (([(t 0 1, Td.c1_4_3)] :
      List (V × MV (3 * 1) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2g ⊗ T1u → T1u. -/
theorem fac_3_6_6 :
    (6 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b6_0)) * (Mof Oh.c3_6_6 * Mof b6_0)) = (6 : ℤ) • (([(t 0 1, Td.c1_1_1)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2g ⊗ T1u → Eu. -/
theorem fac_3_6_7 :
    (6 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b6_0)) * (Mof Oh.c3_6_7 * Mof b7_0)) = (6 : ℤ) • (([(t 0 1, Td.c1_1_2)] :
      List (V × MV (3 * 3) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2g ⊗ T1u → T2u. -/
theorem fac_3_6_8 :
    (6 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b6_0)) * (Mof Oh.c3_6_8 * Mof b8_0)) = (6 : ℤ) • (([(t 0 1, Td.c1_1_3)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2g ⊗ T1u → A2u. -/
theorem fac_3_6_9 :
    (6 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b6_0)) * (Mof Oh.c3_6_9 * Mof b9_0)) = (6 : ℤ) • (([(t 0 1, Td.c1_1_0)] :
      List (V × MV (3 * 3) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2g ⊗ Eu → T1u. -/
theorem fac_3_7_6 :
    (6 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b7_0)) * (Mof Oh.c3_7_6 * Mof b6_0)) = (6 : ℤ) • (([(t 0 1, Td.c1_2_1)] :
      List (V × MV (3 * 2) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2g ⊗ Eu → T2u. -/
theorem fac_3_7_8 :
    (6 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b7_0)) * (Mof Oh.c3_7_8 * Mof b8_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c1_2_3)] :
      List (V × MV (3 * 2) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2g ⊗ T2u → A1u. -/
theorem fac_3_8_5 :
    (6 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b8_0)) * (Mof Oh.c3_8_5 * Mof b5_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c1_3_4)] :
      List (V × MV (3 * 3) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2g ⊗ T2u → T1u. -/
theorem fac_3_8_6 :
    (6 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b8_0)) * (Mof Oh.c3_8_6 * Mof b6_0)) = (6 : ℤ) • (([(t 0 1, Td.c1_3_1)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2g ⊗ T2u → Eu. -/
theorem fac_3_8_7 :
    (6 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b8_0)) * (Mof Oh.c3_8_7 * Mof b7_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c1_3_2)] :
      List (V × MV (3 * 3) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2g ⊗ T2u → T2u. -/
theorem fac_3_8_8 :
    (6 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b8_0)) * (Mof Oh.c3_8_8 * Mof b8_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c1_3_3)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2g ⊗ A2u → T1u. -/
theorem fac_3_9_6 :
    (6 : ℤ) • (kr (adj (Mof b3_0)) (adj (Mof b9_0)) * (Mof Oh.c3_9_6 * Mof b6_0)) = (6 : ℤ) • (([(t 0 1, Td.c1_0_1)] :
      List (V × MV (3 * 1) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ A1g → A2g. -/
theorem fac_4_0_4 :
    (6 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b0_0)) * (Mof Oh.c4_0_4 * Mof b4_0)) = (6 : ℤ) • (([(t 0 1, Td.c4_0_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ T1g → T2g. -/
theorem fac_4_1_3 :
    (6 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b1_0)) * (Mof Oh.c4_1_3 * Mof b3_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c4_3_1)] :
      List (V × MV (1 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ Eg → Eg. -/
theorem fac_4_2_2 :
    (6 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b2_0)) * (Mof Oh.c4_2_2 * Mof b2_0)) = (6 : ℤ) • (([(t 0 1, Td.c4_2_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ T2g → T1g. -/
theorem fac_4_3_1 :
    (6 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b3_0)) * (Mof Oh.c4_3_1 * Mof b1_0)) = (6 : ℤ) • (([(t 0 1, Td.c4_1_3)] :
      List (V × MV (1 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ A2g → A1g. -/
theorem fac_4_4_0 :
    (6 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b4_0)) * (Mof Oh.c4_4_0 * Mof b0_0)) = (6 : ℤ) • (([(t 0 1, Td.c4_4_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ A1u → A2u. -/
theorem fac_4_5_9 :
    (6 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b5_0)) * (Mof Oh.c4_5_9 * Mof b9_0)) = (6 : ℤ) • (([(t 0 1, Td.c4_4_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ T1u → T2u. -/
theorem fac_4_6_8 :
    (6 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b6_0)) * (Mof Oh.c4_6_8 * Mof b8_0)) = (6 : ℤ) • (([(t 0 1, Td.c4_1_3)] :
      List (V × MV (1 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ Eu → Eu. -/
theorem fac_4_7_7 :
    (6 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b7_0)) * (Mof Oh.c4_7_7 * Mof b7_0)) = (6 : ℤ) • (([(t 0 1, Td.c4_2_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ T2u → T1u. -/
theorem fac_4_8_6 :
    (6 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b8_0)) * (Mof Oh.c4_8_6 * Mof b6_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c4_3_1)] :
      List (V × MV (1 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2g ⊗ A2u → A1u. -/
theorem fac_4_9_5 :
    (6 : ℤ) • (kr (adj (Mof b4_0)) (adj (Mof b9_0)) * (Mof Oh.c4_9_5 * Mof b5_0)) = (6 : ℤ) • (([(t 0 1, Td.c4_0_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ A1g → A1u. -/
theorem fac_5_0_5 :
    (6 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b0_0)) * (Mof Oh.c5_0_5 * Mof b5_0)) = (6 : ℤ) • (([(t 0 1, Td.c4_0_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ T1g → T1u. -/
theorem fac_5_1_6 :
    (6 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b1_0)) * (Mof Oh.c5_1_6 * Mof b6_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c4_3_1)] :
      List (V × MV (1 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ Eg → Eu. -/
theorem fac_5_2_7 :
    (6 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b2_0)) * (Mof Oh.c5_2_7 * Mof b7_0)) = (6 : ℤ) • (([(t 0 1, Td.c4_2_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ T2g → T2u. -/
theorem fac_5_3_8 :
    (6 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b3_0)) * (Mof Oh.c5_3_8 * Mof b8_0)) = (6 : ℤ) • (([(t 0 1, Td.c4_1_3)] :
      List (V × MV (1 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ A2g → A2u. -/
theorem fac_5_4_9 :
    (6 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b4_0)) * (Mof Oh.c5_4_9 * Mof b9_0)) = (6 : ℤ) • (([(t 0 1, Td.c4_4_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ A1u → A1g. -/
theorem fac_5_5_0 :
    (6 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b5_0)) * (Mof Oh.c5_5_0 * Mof b0_0)) = (6 : ℤ) • (([(t 0 1, Td.c4_4_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ T1u → T1g. -/
theorem fac_5_6_1 :
    (6 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b6_0)) * (Mof Oh.c5_6_1 * Mof b1_0)) = (6 : ℤ) • (([(t 0 1, Td.c4_1_3)] :
      List (V × MV (1 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ Eu → Eg. -/
theorem fac_5_7_2 :
    (6 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b7_0)) * (Mof Oh.c5_7_2 * Mof b2_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c4_2_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ T2u → T2g. -/
theorem fac_5_8_3 :
    (6 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b8_0)) * (Mof Oh.c5_8_3 * Mof b3_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c4_3_1)] :
      List (V × MV (1 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A1u ⊗ A2u → A2g. -/
theorem fac_5_9_4 :
    (6 : ℤ) • (kr (adj (Mof b5_0)) (adj (Mof b9_0)) * (Mof Oh.c5_9_4 * Mof b4_0)) = (6 : ℤ) • (([(t 0 1, Td.c4_0_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1u ⊗ A1g → T1u. -/
theorem fac_6_0_6 :
    (6 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b0_0)) * (Mof Oh.c6_0_6 * Mof b6_0)) = (6 : ℤ) • (([(t 0 1, Td.c1_0_1)] :
      List (V × MV (3 * 1) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1u ⊗ T1g → A1u. -/
theorem fac_6_1_5 :
    (6 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b1_0)) * (Mof Oh.c6_1_5 * Mof b5_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c1_3_4)] :
      List (V × MV (3 * 3) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1u ⊗ T1g → T1u. -/
theorem fac_6_1_6 :
    (6 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b1_0)) * (Mof Oh.c6_1_6 * Mof b6_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c1_3_1)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1u ⊗ T1g → Eu. -/
theorem fac_6_1_7 :
    (6 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b1_0)) * (Mof Oh.c6_1_7 * Mof b7_0)) = (6 : ℤ) • (([(t 0 1, Td.c1_3_2)] :
      List (V × MV (3 * 3) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1u ⊗ T1g → T2u. -/
theorem fac_6_1_8 :
    (6 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b1_0)) * (Mof Oh.c6_1_8 * Mof b8_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c1_3_3)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1u ⊗ Eg → T1u. -/
theorem fac_6_2_6 :
    (6 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b2_0)) * (Mof Oh.c6_2_6 * Mof b6_0)) = (6 : ℤ) • (([(t 0 1, Td.c1_2_1)] :
      List (V × MV (3 * 2) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1u ⊗ Eg → T2u. -/
theorem fac_6_2_8 :
    (6 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b2_0)) * (Mof Oh.c6_2_8 * Mof b8_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c1_2_3)] :
      List (V × MV (3 * 2) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1u ⊗ T2g → T1u. -/
theorem fac_6_3_6 :
    (6 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b3_0)) * (Mof Oh.c6_3_6 * Mof b6_0)) = (6 : ℤ) • (([(t 0 1, Td.c1_1_1)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1u ⊗ T2g → Eu. -/
theorem fac_6_3_7 :
    (6 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b3_0)) * (Mof Oh.c6_3_7 * Mof b7_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c1_1_2)] :
      List (V × MV (3 * 3) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1u ⊗ T2g → T2u. -/
theorem fac_6_3_8 :
    (6 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b3_0)) * (Mof Oh.c6_3_8 * Mof b8_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c1_1_3)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1u ⊗ T2g → A2u. -/
theorem fac_6_3_9 :
    (6 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b3_0)) * (Mof Oh.c6_3_9 * Mof b9_0)) = (6 : ℤ) • (([(t 0 1, Td.c1_1_0)] :
      List (V × MV (3 * 3) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1u ⊗ A2g → T2u. -/
theorem fac_6_4_8 :
    (6 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b4_0)) * (Mof Oh.c6_4_8 * Mof b8_0)) = (6 : ℤ) • (([(t 0 1, Td.c1_4_3)] :
      List (V × MV (3 * 1) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1u ⊗ A1u → T1g. -/
theorem fac_6_5_1 :
    (6 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b5_0)) * (Mof Oh.c6_5_1 * Mof b1_0)) = (6 : ℤ) • (([(t 0 1, Td.c1_4_3)] :
      List (V × MV (3 * 1) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1u ⊗ T1u → A1g. -/
theorem fac_6_6_0 :
    (6 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b6_0)) * (Mof Oh.c6_6_0 * Mof b0_0)) = (6 : ℤ) • (([(t 0 1, Td.c1_1_0)] :
      List (V × MV (3 * 3) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1u ⊗ T1u → T1g. -/
theorem fac_6_6_1 :
    (6 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b6_0)) * (Mof Oh.c6_6_1 * Mof b1_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c1_1_3)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1u ⊗ T1u → Eg. -/
theorem fac_6_6_2 :
    (6 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b6_0)) * (Mof Oh.c6_6_2 * Mof b2_0)) = (6 : ℤ) • (([(t 0 1, Td.c1_1_2)] :
      List (V × MV (3 * 3) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1u ⊗ T1u → T2g. -/
theorem fac_6_6_3 :
    (6 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b6_0)) * (Mof Oh.c6_6_3 * Mof b3_0)) = (6 : ℤ) • (([(t 0 1, Td.c1_1_1)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1u ⊗ Eu → T1g. -/
theorem fac_6_7_1 :
    (6 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b7_0)) * (Mof Oh.c6_7_1 * Mof b1_0)) = (6 : ℤ) • (([(t 0 1, Td.c1_2_3)] :
      List (V × MV (3 * 2) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1u ⊗ Eu → T2g. -/
theorem fac_6_7_3 :
    (6 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b7_0)) * (Mof Oh.c6_7_3 * Mof b3_0)) = (6 : ℤ) • (([(t 0 1, Td.c1_2_1)] :
      List (V × MV (3 * 2) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1u ⊗ T2u → T1g. -/
theorem fac_6_8_1 :
    (6 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b8_0)) * (Mof Oh.c6_8_1 * Mof b1_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c1_3_3)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1u ⊗ T2u → Eg. -/
theorem fac_6_8_2 :
    (6 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b8_0)) * (Mof Oh.c6_8_2 * Mof b2_0)) = (6 : ℤ) • (([(t 0 1, Td.c1_3_2)] :
      List (V × MV (3 * 3) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1u ⊗ T2u → T2g. -/
theorem fac_6_8_3 :
    (6 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b8_0)) * (Mof Oh.c6_8_3 * Mof b3_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c1_3_1)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1u ⊗ T2u → A2g. -/
theorem fac_6_8_4 :
    (6 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b8_0)) * (Mof Oh.c6_8_4 * Mof b4_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c1_3_4)] :
      List (V × MV (3 * 3) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T1u ⊗ A2u → T2g. -/
theorem fac_6_9_3 :
    (6 : ℤ) • (kr (adj (Mof b6_0)) (adj (Mof b9_0)) * (Mof Oh.c6_9_3 * Mof b3_0)) = (6 : ℤ) • (([(t 0 1, Td.c1_0_1)] :
      List (V × MV (3 * 1) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ A1g → Eu. -/
theorem fac_7_0_7 :
    (6 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b0_0)) * (Mof Oh.c7_0_7 * Mof b7_0)) = (6 : ℤ) • (([(t 0 1, Td.c2_0_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ T1g → T1u. -/
theorem fac_7_1_6 :
    (6 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b1_0)) * (Mof Oh.c7_1_6 * Mof b6_0)) = (6 : ℤ) • (([(t 0 1, Td.c2_3_1)] :
      List (V × MV (2 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ T1g → T2u. -/
theorem fac_7_1_8 :
    (6 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b1_0)) * (Mof Oh.c7_1_8 * Mof b8_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c2_3_3)] :
      List (V × MV (2 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ Eg → A1u. -/
theorem fac_7_2_5 :
    (6 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b2_0)) * (Mof Oh.c7_2_5 * Mof b5_0)) = (6 : ℤ) • (([(t 0 1, Td.c2_2_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ Eg → Eu. -/
theorem fac_7_2_7 :
    (6 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b2_0)) * (Mof Oh.c7_2_7 * Mof b7_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c2_2_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ Eg → A2u. -/
theorem fac_7_2_9 :
    (6 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b2_0)) * (Mof Oh.c7_2_9 * Mof b9_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c2_2_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ T2g → T1u. -/
theorem fac_7_3_6 :
    (6 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b3_0)) * (Mof Oh.c7_3_6 * Mof b6_0)) = (6 : ℤ) • (([(t 0 1, Td.c2_1_1)] :
      List (V × MV (2 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ T2g → T2u. -/
theorem fac_7_3_8 :
    (6 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b3_0)) * (Mof Oh.c7_3_8 * Mof b8_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c2_1_3)] :
      List (V × MV (2 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ A2g → Eu. -/
theorem fac_7_4_7 :
    (6 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b4_0)) * (Mof Oh.c7_4_7 * Mof b7_0)) = (6 : ℤ) • (([(t 0 1, Td.c2_4_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ A1u → Eg. -/
theorem fac_7_5_2 :
    (6 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b5_0)) * (Mof Oh.c7_5_2 * Mof b2_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c2_4_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ T1u → T1g. -/
theorem fac_7_6_1 :
    (6 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b6_0)) * (Mof Oh.c7_6_1 * Mof b1_0)) = (6 : ℤ) • (([(t 0 1, Td.c2_1_3)] :
      List (V × MV (2 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ T1u → T2g. -/
theorem fac_7_6_3 :
    (6 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b6_0)) * (Mof Oh.c7_6_3 * Mof b3_0)) = (6 : ℤ) • (([(t 0 1, Td.c2_1_1)] :
      List (V × MV (2 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ Eu → A1g. -/
theorem fac_7_7_0 :
    (6 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b7_0)) * (Mof Oh.c7_7_0 * Mof b0_0)) = (6 : ℤ) • (([(t 0 1, Td.c2_2_0)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ Eu → Eg. -/
theorem fac_7_7_2 :
    (6 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b7_0)) * (Mof Oh.c7_7_2 * Mof b2_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c2_2_2)] :
      List (V × MV (2 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ Eu → A2g. -/
theorem fac_7_7_4 :
    (6 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b7_0)) * (Mof Oh.c7_7_4 * Mof b4_0)) = (6 : ℤ) • (([(t 0 1, Td.c2_2_4)] :
      List (V × MV (2 * 2) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ T2u → T1g. -/
theorem fac_7_8_1 :
    (6 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b8_0)) * (Mof Oh.c7_8_1 * Mof b1_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c2_3_3)] :
      List (V × MV (2 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ T2u → T2g. -/
theorem fac_7_8_3 :
    (6 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b8_0)) * (Mof Oh.c7_8_3 * Mof b3_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c2_3_1)] :
      List (V × MV (2 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- Eu ⊗ A2u → Eg. -/
theorem fac_7_9_2 :
    (6 : ℤ) • (kr (adj (Mof b7_0)) (adj (Mof b9_0)) * (Mof Oh.c7_9_2 * Mof b2_0)) = (6 : ℤ) • (([(t 0 1, Td.c2_0_2)] :
      List (V × MV (2 * 1) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2u ⊗ A1g → T2u. -/
theorem fac_8_0_8 :
    (6 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b0_0)) * (Mof Oh.c8_0_8 * Mof b8_0)) = (6 : ℤ) • (([(t 0 1, Td.c3_0_3)] :
      List (V × MV (3 * 1) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2u ⊗ T1g → T1u. -/
theorem fac_8_1_6 :
    (6 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b1_0)) * (Mof Oh.c8_1_6 * Mof b6_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c3_3_1)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2u ⊗ T1g → Eu. -/
theorem fac_8_1_7 :
    (6 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b1_0)) * (Mof Oh.c8_1_7 * Mof b7_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c3_3_2)] :
      List (V × MV (3 * 3) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2u ⊗ T1g → T2u. -/
theorem fac_8_1_8 :
    (6 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b1_0)) * (Mof Oh.c8_1_8 * Mof b8_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c3_3_3)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2u ⊗ T1g → A2u. -/
theorem fac_8_1_9 :
    (6 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b1_0)) * (Mof Oh.c8_1_9 * Mof b9_0)) = (6 : ℤ) • (([(t 0 1, Td.c3_3_0)] :
      List (V × MV (3 * 3) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2u ⊗ Eg → T1u. -/
theorem fac_8_2_6 :
    (6 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b2_0)) * (Mof Oh.c8_2_6 * Mof b6_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c3_2_1)] :
      List (V × MV (3 * 2) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2u ⊗ Eg → T2u. -/
theorem fac_8_2_8 :
    (6 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b2_0)) * (Mof Oh.c8_2_8 * Mof b8_0)) = (6 : ℤ) • (([(t 0 1, Td.c3_2_3)] :
      List (V × MV (3 * 2) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2u ⊗ T2g → A1u. -/
theorem fac_8_3_5 :
    (6 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b3_0)) * (Mof Oh.c8_3_5 * Mof b5_0)) = (6 : ℤ) • (([(t 0 1, Td.c3_1_4)] :
      List (V × MV (3 * 3) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2u ⊗ T2g → T1u. -/
theorem fac_8_3_6 :
    (6 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b3_0)) * (Mof Oh.c8_3_6 * Mof b6_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c3_1_1)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2u ⊗ T2g → Eu. -/
theorem fac_8_3_7 :
    (6 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b3_0)) * (Mof Oh.c8_3_7 * Mof b7_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c3_1_2)] :
      List (V × MV (3 * 3) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2u ⊗ T2g → T2u. -/
theorem fac_8_3_8 :
    (6 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b3_0)) * (Mof Oh.c8_3_8 * Mof b8_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c3_1_3)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2u ⊗ A2g → T1u. -/
theorem fac_8_4_6 :
    (6 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b4_0)) * (Mof Oh.c8_4_6 * Mof b6_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c3_4_1)] :
      List (V × MV (3 * 1) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2u ⊗ A1u → T2g. -/
theorem fac_8_5_3 :
    (6 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b5_0)) * (Mof Oh.c8_5_3 * Mof b3_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c3_4_1)] :
      List (V × MV (3 * 1) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2u ⊗ T1u → T1g. -/
theorem fac_8_6_1 :
    (6 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b6_0)) * (Mof Oh.c8_6_1 * Mof b1_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c3_1_3)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2u ⊗ T1u → Eg. -/
theorem fac_8_6_2 :
    (6 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b6_0)) * (Mof Oh.c8_6_2 * Mof b2_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c3_1_2)] :
      List (V × MV (3 * 3) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2u ⊗ T1u → T2g. -/
theorem fac_8_6_3 :
    (6 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b6_0)) * (Mof Oh.c8_6_3 * Mof b3_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c3_1_1)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2u ⊗ T1u → A2g. -/
theorem fac_8_6_4 :
    (6 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b6_0)) * (Mof Oh.c8_6_4 * Mof b4_0)) = (6 : ℤ) • (([(t 0 1, Td.c3_1_4)] :
      List (V × MV (3 * 3) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2u ⊗ Eu → T1g. -/
theorem fac_8_7_1 :
    (6 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b7_0)) * (Mof Oh.c8_7_1 * Mof b1_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c3_2_3)] :
      List (V × MV (3 * 2) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2u ⊗ Eu → T2g. -/
theorem fac_8_7_3 :
    (6 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b7_0)) * (Mof Oh.c8_7_3 * Mof b3_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c3_2_1)] :
      List (V × MV (3 * 2) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2u ⊗ T2u → A1g. -/
theorem fac_8_8_0 :
    (6 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b8_0)) * (Mof Oh.c8_8_0 * Mof b0_0)) = (6 : ℤ) • (([(t 0 1, Td.c3_3_0)] :
      List (V × MV (3 * 3) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2u ⊗ T2u → T1g. -/
theorem fac_8_8_1 :
    (6 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b8_0)) * (Mof Oh.c8_8_1 * Mof b1_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c3_3_3)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2u ⊗ T2u → Eg. -/
theorem fac_8_8_2 :
    (6 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b8_0)) * (Mof Oh.c8_8_2 * Mof b2_0)) = (6 : ℤ) • (([(t 0 1, Td.c3_3_2)] :
      List (V × MV (3 * 3) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2u ⊗ T2u → T2g. -/
theorem fac_8_8_3 :
    (6 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b8_0)) * (Mof Oh.c8_8_3 * Mof b3_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c3_3_1)] :
      List (V × MV (3 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- T2u ⊗ A2u → T1g. -/
theorem fac_8_9_1 :
    (6 : ℤ) • (kr (adj (Mof b8_0)) (adj (Mof b9_0)) * (Mof Oh.c8_9_1 * Mof b1_0)) = (6 : ℤ) • (([(t 0 1, Td.c3_0_3)] :
      List (V × MV (3 * 1) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ A1g → A2u. -/
theorem fac_9_0_9 :
    (6 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b0_0)) * (Mof Oh.c9_0_9 * Mof b9_0)) = (6 : ℤ) • (([(t 0 1, Td.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ T1g → T2u. -/
theorem fac_9_1_8 :
    (6 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b1_0)) * (Mof Oh.c9_1_8 * Mof b8_0)) = (6 : ℤ) • (([(t 0 1, Td.c0_3_3)] :
      List (V × MV (1 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ Eg → Eu. -/
theorem fac_9_2_7 :
    (6 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b2_0)) * (Mof Oh.c9_2_7 * Mof b7_0)) = (6 : ℤ) • (([(t 0 (-1), Td.c0_2_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ T2g → T1u. -/
theorem fac_9_3_6 :
    (6 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b3_0)) * (Mof Oh.c9_3_6 * Mof b6_0)) = (6 : ℤ) • (([(t 0 1, Td.c0_1_1)] :
      List (V × MV (1 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ A2g → A1u. -/
theorem fac_9_4_5 :
    (6 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b4_0)) * (Mof Oh.c9_4_5 * Mof b5_0)) = (6 : ℤ) • (([(t 0 1, Td.c0_4_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ A1u → A2g. -/
theorem fac_9_5_4 :
    (6 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b5_0)) * (Mof Oh.c9_5_4 * Mof b4_0)) = (6 : ℤ) • (([(t 0 1, Td.c0_4_4)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ T1u → T2g. -/
theorem fac_9_6_3 :
    (6 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b6_0)) * (Mof Oh.c9_6_3 * Mof b3_0)) = (6 : ℤ) • (([(t 0 1, Td.c0_1_1)] :
      List (V × MV (1 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ Eu → Eg. -/
theorem fac_9_7_2 :
    (6 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b7_0)) * (Mof Oh.c9_7_2 * Mof b2_0)) = (6 : ℤ) • (([(t 0 1, Td.c0_2_2)] :
      List (V × MV (1 * 2) 2)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ T2u → T1g. -/
theorem fac_9_8_1 :
    (6 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b8_0)) * (Mof Oh.c9_8_1 * Mof b1_0)) = (6 : ℤ) • (([(t 0 1, Td.c0_3_3)] :
      List (V × MV (1 * 3) 3)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)
/-- A2u ⊗ A2u → A1g. -/
theorem fac_9_9_0 :
    (6 : ℤ) • (kr (adj (Mof b9_0)) (adj (Mof b9_0)) * (Mof Oh.c9_9_0 * Mof b0_0)) = (6 : ℤ) • (([(t 0 1, Td.c0_0_0)] :
      List (V × MV (1 * 1) 1)).map fun x => dq x.1 • Mof x.2).sum :=
  fac_of_check (by decide +kernel)

end TabCertQ.BrOh_Td
