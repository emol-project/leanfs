import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# `G₂ = Stab(φ)` and `SO(3) ⊂ G₂ ⊂ SO(7)` on the `f` orbitals (stage 230, step C3 of `notes/PLAN_fshell_20261203.md`)

The orbital space `l = 3` is `V₇ = Fin 7 → ℚ` in the basis `e_a = L₋ᵃ e₃` (`a = 0, …, 6`, `m = 3 - a`), where the
`l = 3` representation of `so(3)` is integer: `L₋ e_a = e_{a+1}`, `L₊ e_{a+1} = (a + 1)(6 - a) e_a`,
`L_z e_a = (3 - a) e_a` (`Lp`, `Lm`, `Lz`, Casimir `12 = l(l + 1)`, `L_comm`, `L_casimir`). In this basis

* the `SO(3)`-invariant 3-form is `φ = -e₀₃₆ + 2e₀₄₅ + e₁₂₆ - e₁₃₅ + e₂₃₄` (`phi`; it is the `⁴S` of `f³`, and the
  only invariant 3-form, `checks/check_g2phi.py`), and the invariant symmetric form is `B = antidiag(1, -1, …, 1)`.
* **`g2`** : the stabilizer of `φ` in `gl(7)`, `X·φ = 0` with `(X·φ)_ijk = Σ_l X_li φ_ljk + X_lj φ_ilk + X_lk φ_ijl`
  (`actQ`), is a Lie subalgebra (`actQ_bracket`); **`so3_le_g2`** : the `l = 3` `so(3)` lies in it (`SO(3) ⊂ G₂`).
* **`finrank_g2`** : `dim g₂ = 14`, with an explicit basis (`gB`, twice the reduced echelon basis over the entries
  `fr`): an element with zero coordinates vanishes (`g2_coord_zero`, `linear_combination` certificates printed by
  `check_g2phi.py --lean`), `g2_span`.
* **`g2_le_soB`**, **`g2_lt_soB`** : `g₂ ⊂ so(7, B)`, properly.

The integer facts are checked by `decide +kernel` on `ℤ` (`phi_alt`, `L_phi`, `gB_phi`, `gB_fr`, `gB_so`).
-/

namespace G2Phi

open Matrix

/-! ### Integer data -/

/-- The elementary alternating 3-tensor `e_a ∧ e_b ∧ e_c`. -/
def e3 (a b c i j k : Fin 7) : ℤ :=
  (if i = a ∧ j = b ∧ k = c then 1 else 0) + (if i = b ∧ j = c ∧ k = a then 1 else 0) +
    (if i = c ∧ j = a ∧ k = b then 1 else 0) - (if i = b ∧ j = a ∧ k = c then 1 else 0) -
    (if i = a ∧ j = c ∧ k = b then 1 else 0) - (if i = c ∧ j = b ∧ k = a then 1 else 0)

/-- **The `SO(3)`-invariant 3-form** `φ = -e₀₃₆ + 2e₀₄₅ + e₁₂₆ - e₁₃₅ + e₂₃₄`. -/
def phi (i j k : Fin 7) : ℤ :=
  -e3 0 3 6 i j k + 2 * e3 0 4 5 i j k + e3 1 2 6 i j k - e3 1 3 5 i j k + e3 2 3 4 i j k

/-- The action of `X ∈ gl(7)` on 3-tensors (as a derivation). -/
def actZ (X : Matrix (Fin 7) (Fin 7) ℤ) (T : Fin 7 → Fin 7 → Fin 7 → ℤ) (i j k : Fin 7) : ℤ :=
  ∑ l, (X l i * T l j k + X l j * T i l k + X l k * T i j l)

/-- `L₊`, `L₋`, `L_z` of `l = 3` in the basis `e_a = L₋ᵃ e₃`. -/
def Lp : Matrix (Fin 7) (Fin 7) ℤ :=
  !![0, 6, 0, 0, 0, 0, 0; 0, 0, 10, 0, 0, 0, 0; 0, 0, 0, 12, 0, 0, 0; 0, 0, 0, 0, 12, 0, 0;
    0, 0, 0, 0, 0, 10, 0; 0, 0, 0, 0, 0, 0, 6; 0, 0, 0, 0, 0, 0, 0]
def Lm : Matrix (Fin 7) (Fin 7) ℤ :=
  !![0, 0, 0, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 1, 0]
def Lz : Matrix (Fin 7) (Fin 7) ℤ :=
  !![3, 0, 0, 0, 0, 0, 0; 0, 2, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, -1, 0, 0; 0, 0, 0, 0, 0, -2, 0; 0, 0, 0, 0, 0, 0, -3]

/-- The invariant symmetric form `B`. -/
def Bf : Matrix (Fin 7) (Fin 7) ℤ := !![0, 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 0, (-1), 0; 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, (-1), 0, 0, 0; 0, 0, 1, 0, 0, 0, 0; 0, (-1), 0, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0, 0]

/-- The free entries of `g₂` and twice its reduced echelon basis over them. -/
def fr : Fin 14 → Fin 7 × Fin 7 := ![(1, 6), (2, 6), (3, 6), (4, 5), (4, 6), (5, 4), (5, 5), (5, 6), (6, 1), (6, 2), (6, 3), (6, 4), (6, 5), (6, 6)]
def gB : Fin 14 → Matrix (Fin 7) (Fin 7) ℤ := ![
  !![0, 0, 0, 0, 0, 2, 0; 0, 0, 0, 0, 0, 0, 2; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0],
  !![0, 0, 0, 0, (-2), 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 2; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0],
  !![0, 0, 0, 2, 0, 0, 0; 0, 0, 0, 0, (-2), 0, 0; 0, 0, 0, 0, 0, (-2), 0; 0, 0, 0, 0, 0, 0, 2; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0],
  !![0, 0, 0, 0, 0, 0, 0; 0, 0, 2, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 2, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0],
  !![0, 0, (-2), 0, 0, 0, 0; 0, 0, 0, 4, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, (-4), 0; 0, 0, 0, 0, 0, 0, 2; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0],
  !![0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 2, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 2, 0, 0; 0, 0, 0, 0, 0, 0, 0],
  !![0, 0, 0, 0, 0, 0, 0; 0, (-2), 0, 0, 0, 0, 0; 0, 0, 2, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, (-2), 0, 0; 0, 0, 0, 0, 0, 2, 0; 0, 0, 0, 0, 0, 0, 0],
  !![0, 2, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 4, 0, 0, 0; 0, 0, 0, 0, 4, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 2; 0, 0, 0, 0, 0, 0, 0],
  !![0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 2, 0, 0, 0, 0, 0, 0; 0, 2, 0, 0, 0, 0, 0],
  !![0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; (-2), 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 2, 0, 0, 0, 0],
  !![0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 2, 0, 0, 0, 0, 0, 0; 0, (-1), 0, 0, 0, 0, 0; 0, 0, (-1), 0, 0, 0, 0; 0, 0, 0, 2, 0, 0, 0],
  !![0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; (-2), 0, 0, 0, 0, 0, 0; 0, 2, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, (-2), 0, 0, 0; 0, 0, 0, 0, 2, 0, 0],
  !![0, 0, 0, 0, 0, 0, 0; 2, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 2, 0, 0, 0, 0; 0, 0, 0, 2, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 2, 0],
  !![(-2), 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, (-2), 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 2, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 2]]

/-- An element of `so(7, B)` that does not fix `φ`: `diag(1, 0, …, 0, -1)`. -/
def Xout : Matrix (Fin 7) (Fin 7) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, -1]

theorem phi_alt : (∀ i j k, phi j i k = -phi i j k) ∧ ∀ i j k, phi i k j = -phi i j k := by decide +kernel

theorem L_comm : Lp * Lm - Lm * Lp = 2 • Lz ∧ Lz * Lp - Lp * Lz = Lp ∧ Lz * Lm - Lm * Lz = -Lm := by
  decide +kernel

/-- **The Casimir is `l(l + 1) = 12`**: `2 L_z² + L₊L₋ + L₋L₊ = 24`. -/
theorem L_casimir : 2 • (Lz * Lz) + Lp * Lm + Lm * Lp = (24 : Matrix (Fin 7) (Fin 7) ℤ) := by decide +kernel

theorem L_phi : ∀ i j k, actZ Lp phi i j k = 0 ∧ actZ Lm phi i j k = 0 ∧ actZ Lz phi i j k = 0 := by
  decide +kernel

theorem gB_phi : ∀ t i j k, actZ (gB t) phi i j k = 0 := by decide +kernel

theorem gB_fr : ∀ t t', gB t (fr t').1 (fr t').2 = if t = t' then 2 else 0 := by decide +kernel

theorem gB_so : ∀ t, (gB t)ᵀ * Bf + Bf * gB t = 0 := by decide +kernel

theorem Xout_so : Xoutᵀ * Bf + Bf * Xout = 0 := by decide +kernel

theorem Xout_phi : actZ Xout phi 0 4 5 ≠ 0 := by decide +kernel

/-! ### The Lie algebras over `ℚ` -/

abbrev M7 := Matrix (Fin 7) (Fin 7) ℚ

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Integer matrices as rational ones. -/
abbrev q (X : Matrix (Fin 7) (Fin 7) ℤ) : M7 := (Int.castRingHom ℚ).mapMatrix X

def phiQ (i j k : Fin 7) : ℚ := phi i j k

/-- The action of `X ∈ gl(7)` on 3-tensors. -/
def actQ (X : M7) (T : Fin 7 → Fin 7 → Fin 7 → ℚ) (i j k : Fin 7) : ℚ :=
  ∑ l, (X l i * T l j k + X l j * T i l k + X l k * T i j l)

lemma actQ_q (X : Matrix (Fin 7) (Fin 7) ℤ) (i j k : Fin 7) : actQ (q X) phiQ i j k = actZ X phi i j k := by
  simp [actQ, actZ, phiQ]

/-- **The action is a Lie algebra homomorphism** (up to the order): `[X, Y]·T = Y·(X·T) - X·(Y·T)`. -/
lemma actQ_bracket (X Y : M7) (T : Fin 7 → Fin 7 → Fin 7 → ℚ) (i j k : Fin 7) :
    actQ (X * Y - Y * X) T i j k = actQ Y (actQ X T) i j k - actQ X (actQ Y T) i j k := by
  simp only [actQ, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_seven]
  ring

lemma actQ_add (X Y : M7) (T : Fin 7 → Fin 7 → Fin 7 → ℚ) (i j k : Fin 7) :
    actQ (X + Y) T i j k = actQ X T i j k + actQ Y T i j k := by
  simp only [actQ, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma actQ_smul (c : ℚ) (X : M7) (T : Fin 7 → Fin 7 → Fin 7 → ℚ) (i j k : Fin 7) :
    actQ (c • X) T i j k = c * actQ X T i j k := by
  simp only [actQ, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma actQ_zero (X : M7) (i j k : Fin 7) : actQ X (fun _ _ _ => 0) i j k = 0 := by simp [actQ]

/-- **`g₂ = Stab(φ)`**, a Lie subalgebra of `gl(7)`. -/
def g2 : LieSubalgebra ℚ M7 where
  carrier := {X | ∀ i j k, actQ X phiQ i j k = 0}
  add_mem' {X Y} hX hY i j k := by rw [actQ_add, hX, hY, add_zero]
  zero_mem' i j k := by simpa using actQ_smul 0 0 phiQ i j k
  smul_mem' c X hX i j k := by rw [actQ_smul, hX, mul_zero]
  lie_mem' {X Y} hX hY i j k := by
    have eX : actQ X phiQ = fun _ _ _ => 0 := funext fun i => funext fun j => funext fun k => hX i j k
    have eY : actQ Y phiQ = fun _ _ _ => 0 := funext fun i => funext fun j => funext fun k => hY i j k
    rw [Ring.lie_def, actQ_bracket, eX, eY, actQ_zero, actQ_zero, sub_zero]

lemma mem_g2 {X : M7} : X ∈ g2 ↔ ∀ i j k, actQ X phiQ i j k = 0 := Iff.rfl

/-- `so(7, B)`. -/
def soB : LieSubalgebra ℚ M7 where
  carrier := {X | Xᵀ * q Bf + q Bf * X = 0}
  add_mem' {X Y} hX hY := by
    simp only [Set.mem_ofPred_eq, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add] at *
    rw [show Xᵀ * q Bf + Yᵀ * q Bf + (q Bf * X + q Bf * Y) = (Xᵀ * q Bf + q Bf * X) + (Yᵀ * q Bf + q Bf * Y) by abel,
      hX, hY, add_zero]
  zero_mem' := by simp
  smul_mem' c X hX := by
    simp only [Set.mem_ofPred_eq, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul] at *
    rw [← smul_add, hX, smul_zero]
  lie_mem' {X Y} hX hY := by
    simp only [Set.mem_ofPred_eq] at *
    have hX' : Xᵀ * q Bf = -(q Bf * X) := eq_neg_of_add_eq_zero_left hX
    have hY' : Yᵀ * q Bf = -(q Bf * Y) := eq_neg_of_add_eq_zero_left hY
    rw [Ring.lie_def, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.sub_mul,
      Matrix.mul_assoc, Matrix.mul_assoc, hX', hY', Matrix.mul_neg, Matrix.mul_neg, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hX', hY', Matrix.mul_sub]
    simp only [Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
    abel

/-- The `l = 3` `so(3)`: spanned by `L₊`, `L₋`, `L_z`. -/
def so3 : LieSubalgebra ℚ M7 := LieSubalgebra.lieSpan ℚ M7 {q Lp, q Lm, q Lz}

/-- **`SO(3) ⊂ G₂`**: the `l = 3` `so(3)` fixes `φ`. -/
theorem so3_le_g2 : so3 ≤ g2 := by
  refine LieSubalgebra.lieSpan_le.mpr ?_
  rintro _ (rfl | rfl | rfl) <;> intro i j k <;> rw [actQ_q] <;> exact_mod_cast
    (by have := L_phi i j k; tauto)

/-- The basis of `g₂`. -/
noncomputable def gBQ (t : Fin 14) : M7 := (1 / 2 : ℚ) • q (gB t)

lemma gBQ_mem (t : Fin 14) : gBQ t ∈ g2 :=
  g2.smul_mem _ fun i j k => by rw [actQ_q]; exact_mod_cast gB_phi t i j k

lemma gBQ_fr (t t' : Fin 14) : gBQ t (fr t').1 (fr t').2 = if t = t' then 1 else 0 := by
  simp only [gBQ, q, Matrix.smul_apply, RingHom.mapMatrix_apply, Matrix.map_apply, gB_fr, smul_eq_mul]
  split_ifs <;> norm_num

lemma gBQ_so (t : Fin 14) : gBQ t ∈ soB := by
  refine soB.smul_mem _ ?_
  show (q (gB t))ᵀ * q Bf + q Bf * q (gB t) = 0
  have h := congrArg (Int.castRingHom ℚ).mapMatrix (gB_so t)
  rwa [map_add, map_mul, map_mul, map_zero, RingHom.mapMatrix_apply (Int.castRingHom ℚ) (gB t)ᵀ,
    Matrix.transpose_map, ← RingHom.mapMatrix_apply] at h

set_option maxHeartbeats 4000000 in
/-- **An element of `g₂` with zero coordinates vanishes** (`linear_combination` certificates). -/
theorem g2_coord_zero {X : M7} (hX : X ∈ g2) (hz : ∀ t, X (fr t).1 (fr t).2 = 0) : X = 0 := by
  have h : ∀ i j k, actQ X phiQ i j k = 0 := hX
  have x16 : X 1 6 = 0 := hz 0
  have x26 : X 2 6 = 0 := hz 1
  have x36 : X 3 6 = 0 := hz 2
  have x45 : X 4 5 = 0 := hz 3
  have x46 : X 4 6 = 0 := hz 4
  have x54 : X 5 4 = 0 := hz 5
  have x55 : X 5 5 = 0 := hz 6
  have x56 : X 5 6 = 0 := hz 7
  have x61 : X 6 1 = 0 := hz 8
  have x62 : X 6 2 = 0 := hz 9
  have x63 : X 6 3 = 0 := hz 10
  have x64 : X 6 4 = 0 := hz 11
  have x65 : X 6 5 = 0 := hz 12
  have x66 : X 6 6 = 0 := hz 13
  have e012 : (1) * X 6 0 = 0 := by
    have := h 0 1 2
    simp only [actQ, phiQ, Fin.sum_univ_seven] at this
    norm_num [phi, e3] at this
    linarith
  have e013 : (-1) * X 5 0 + (1) * X 6 1 = 0 := by
    have := h 0 1 3
    simp only [actQ, phiQ, Fin.sum_univ_seven] at this
    norm_num [phi, e3] at this
    linarith
  have e014 : (-2) * X 5 1 = 0 := by
    have := h 0 1 4
    simp only [actQ, phiQ, Fin.sum_univ_seven] at this
    norm_num [phi, e3] at this
    linarith
  have e015 : (1) * X 3 0 + (2) * X 4 1 = 0 := by
    have := h 0 1 5
    simp only [actQ, phiQ, Fin.sum_univ_seven] at this
    norm_num [phi, e3] at this
    linarith
  have e016 : (-1) * X 2 0 + (-1) * X 3 1 = 0 := by
    have := h 0 1 6
    simp only [actQ, phiQ, Fin.sum_univ_seven] at this
    norm_num [phi, e3] at this
    linarith
  have e023 : (1) * X 4 0 + (1) * X 6 2 = 0 := by
    have := h 0 2 3
    simp only [actQ, phiQ, Fin.sum_univ_seven] at this
    norm_num [phi, e3] at this
    linarith
  have e024 : (-1) * X 3 0 + (-2) * X 5 2 = 0 := by
    have := h 0 2 4
    simp only [actQ, phiQ, Fin.sum_univ_seven] at this
    norm_num [phi, e3] at this
    linarith
  have e025 : (2) * X 4 2 = 0 := by
    have := h 0 2 5
    simp only [actQ, phiQ, Fin.sum_univ_seven] at this
    norm_num [phi, e3] at this
    linarith
  have e026 : (1) * X 1 0 + (-1) * X 3 2 = 0 := by
    have := h 0 2 6
    simp only [actQ, phiQ, Fin.sum_univ_seven] at this
    norm_num [phi, e3] at this
    linarith
  have e034 : (1) * X 2 0 + (-2) * X 5 3 + (-1) * X 6 4 = 0 := by
    have := h 0 3 4
    simp only [actQ, phiQ, Fin.sum_univ_seven] at this
    norm_num [phi, e3] at this
    linarith
  have e035 : (-1) * X 1 0 + (2) * X 4 3 + (-1) * X 6 5 = 0 := by
    have := h 0 3 5
    simp only [actQ, phiQ, Fin.sum_univ_seven] at this
    norm_num [phi, e3] at this
    linarith
  have e036 : (-1) * X 0 0 + (-1) * X 3 3 + (-1) * X 6 6 = 0 := by
    have := h 0 3 6
    simp only [actQ, phiQ, Fin.sum_univ_seven] at this
    norm_num [phi, e3] at this
    linarith
  have e045 : (2) * X 0 0 + (2) * X 4 4 + (2) * X 5 5 = 0 := by
    have := h 0 4 5
    simp only [actQ, phiQ, Fin.sum_univ_seven] at this
    norm_num [phi, e3] at this
    linarith
  have e046 : (-1) * X 3 4 + (2) * X 5 6 = 0 := by
    have := h 0 4 6
    simp only [actQ, phiQ, Fin.sum_univ_seven] at this
    norm_num [phi, e3] at this
    linarith
  have e056 : (-1) * X 3 5 + (-2) * X 4 6 = 0 := by
    have := h 0 5 6
    simp only [actQ, phiQ, Fin.sum_univ_seven] at this
    norm_num [phi, e3] at this
    linarith
  have e123 : (1) * X 4 1 + (1) * X 5 2 + (1) * X 6 3 = 0 := by
    have := h 1 2 3
    simp only [actQ, phiQ, Fin.sum_univ_seven] at this
    norm_num [phi, e3] at this
    linarith
  have e124 : (-1) * X 3 1 + (1) * X 6 4 = 0 := by
    have := h 1 2 4
    simp only [actQ, phiQ, Fin.sum_univ_seven] at this
    norm_num [phi, e3] at this
    linarith
  have e125 : (-1) * X 3 2 + (1) * X 6 5 = 0 := by
    have := h 1 2 5
    simp only [actQ, phiQ, Fin.sum_univ_seven] at this
    norm_num [phi, e3] at this
    linarith
  have e126 : (1) * X 1 1 + (1) * X 2 2 + (1) * X 6 6 = 0 := by
    have := h 1 2 6
    simp only [actQ, phiQ, Fin.sum_univ_seven] at this
    norm_num [phi, e3] at this
    linarith
  have e134 : (1) * X 2 1 + (-1) * X 5 4 = 0 := by
    have := h 1 3 4
    simp only [actQ, phiQ, Fin.sum_univ_seven] at this
    norm_num [phi, e3] at this
    linarith
  have e135 : (-1) * X 1 1 + (-1) * X 3 3 + (-1) * X 5 5 = 0 := by
    have := h 1 3 5
    simp only [actQ, phiQ, Fin.sum_univ_seven] at this
    norm_num [phi, e3] at this
    linarith
  have e136 : (-1) * X 0 1 + (1) * X 2 3 + (-1) * X 5 6 = 0 := by
    have := h 1 3 6
    simp only [actQ, phiQ, Fin.sum_univ_seven] at this
    norm_num [phi, e3] at this
    linarith
  have e145 : (2) * X 0 1 + (-1) * X 3 4 = 0 := by
    have := h 1 4 5
    simp only [actQ, phiQ, Fin.sum_univ_seven] at this
    norm_num [phi, e3] at this
    linarith
  have e146 : (1) * X 2 4 = 0 := by
    have := h 1 4 6
    simp only [actQ, phiQ, Fin.sum_univ_seven] at this
    norm_num [phi, e3] at this
    linarith
  have e156 : (1) * X 2 5 + (1) * X 3 6 = 0 := by
    have := h 1 5 6
    simp only [actQ, phiQ, Fin.sum_univ_seven] at this
    norm_num [phi, e3] at this
    linarith
  have e234 : (1) * X 2 2 + (1) * X 3 3 + (1) * X 4 4 = 0 := by
    have := h 2 3 4
    simp only [actQ, phiQ, Fin.sum_univ_seven] at this
    norm_num [phi, e3] at this
    linarith
  have e235 : (-1) * X 1 2 + (1) * X 4 5 = 0 := by
    have := h 2 3 5
    simp only [actQ, phiQ, Fin.sum_univ_seven] at this
    norm_num [phi, e3] at this
    linarith
  have e236 : (-1) * X 0 2 + (-1) * X 1 3 + (1) * X 4 6 = 0 := by
    have := h 2 3 6
    simp only [actQ, phiQ, Fin.sum_univ_seven] at this
    norm_num [phi, e3] at this
    linarith
  have e245 : (2) * X 0 2 + (-1) * X 3 5 = 0 := by
    have := h 2 4 5
    simp only [actQ, phiQ, Fin.sum_univ_seven] at this
    norm_num [phi, e3] at this
    linarith
  have e246 : (-1) * X 1 4 + (-1) * X 3 6 = 0 := by
    have := h 2 4 6
    simp only [actQ, phiQ, Fin.sum_univ_seven] at this
    norm_num [phi, e3] at this
    linarith
  have e256 : (-1) * X 1 5 = 0 := by
    have := h 2 5 6
    simp only [actQ, phiQ, Fin.sum_univ_seven] at this
    norm_num [phi, e3] at this
    linarith
  have e345 : (2) * X 0 3 + (1) * X 1 4 + (1) * X 2 5 = 0 := by
    have := h 3 4 5
    simp only [actQ, phiQ, Fin.sum_univ_seven] at this
    norm_num [phi, e3] at this
    linarith
  have e346 : (1) * X 0 4 + (1) * X 2 6 = 0 := by
    have := h 3 4 6
    simp only [actQ, phiQ, Fin.sum_univ_seven] at this
    norm_num [phi, e3] at this
    linarith
  have e356 : (1) * X 0 5 + (-1) * X 1 6 = 0 := by
    have := h 3 5 6
    simp only [actQ, phiQ, Fin.sum_univ_seven] at this
    norm_num [phi, e3] at this
    linarith
  have e456 : (2) * X 0 6 = 0 := by
    have := h 4 5 6
    simp only [actQ, phiQ, Fin.sum_univ_seven] at this
    norm_num [phi, e3] at this
    linarith
  have x00 : X 0 0 = 0 := by linear_combination (-2/3) * e036 + (1/6) * e045 + (1/3) * e126 + (1/3) * e135 + (-1/3) * e234 + (-1) * x66
  have x01 : X 0 1 = 0 := by linear_combination (-1/2) * e046 + (1/2) * e145 + (1) * x56
  have x02 : X 0 2 = 0 := by linear_combination (-1/2) * e056 + (1/2) * e245 + (-1) * x46
  have x03 : X 0 3 = 0 := by linear_combination (-1/2) * e156 + (1/2) * e246 + (1/2) * e345 + (1) * x36
  have x04 : X 0 4 = 0 := by linear_combination (1) * e346 + (-1) * x26
  have x05 : X 0 5 = 0 := by linear_combination (1) * e356 + (1) * x16
  have x06 : X 0 6 = 0 := by linear_combination (1/2) * e456
  have x10 : X 1 0 = 0 := by linear_combination (1) * e026 + (-1) * e125 + (1) * x65
  have x11 : X 1 1 = 0 := by linear_combination (1/3) * e036 + (1/6) * e045 + (1/3) * e126 + (-2/3) * e135 + (-1/3) * e234 + (-1) * x55
  have x12 : X 1 2 = 0 := by linear_combination (-1) * e235 + (1) * x45
  have x13 : X 1 3 = 0 := by linear_combination (1/2) * e056 + (-1) * e236 + (-1/2) * e245 + (2) * x46
  have x14 : X 1 4 = 0 := by linear_combination (-1) * e246 + (-1) * x36
  have x15 : X 1 5 = 0 := by linear_combination (-1) * e256
  have x20 : X 2 0 = 0 := by linear_combination (-1) * e016 + (1) * e124 + (-1) * x64
  have x21 : X 2 1 = 0 := by linear_combination (1) * e134 + (1) * x54
  have x22 : X 2 2 = 0 := by linear_combination (-1/3) * e036 + (-1/6) * e045 + (2/3) * e126 + (2/3) * e135 + (1/3) * e234 + (1) * x55 + (-1) * x66
  have x23 : X 2 3 = 0 := by linear_combination (-1/2) * e046 + (1) * e136 + (1/2) * e145 + (2) * x56
  have x24 : X 2 4 = 0 := by linear_combination (1) * e146
  have x25 : X 2 5 = 0 := by linear_combination (1) * e156 + (-1) * x36
  have x30 : X 3 0 = 0 := by linear_combination (1/2) * e015 + (-1/2) * e024 + (-1) * e123 + (1) * x63
  have x31 : X 3 1 = 0 := by linear_combination (-1) * e124 + (1) * x64
  have x32 : X 3 2 = 0 := by linear_combination (-1) * e125 + (1) * x65
  have x33 : X 3 3 = 0 := by linear_combination (-1/3) * e036 + (-1/6) * e045 + (-1/3) * e126 + (-1/3) * e135 + (1/3) * e234
  have x34 : X 3 4 = 0 := by linear_combination (-1) * e046 + (2) * x56
  have x35 : X 3 5 = 0 := by linear_combination (-1) * e056 + (-2) * x46
  have x40 : X 4 0 = 0 := by linear_combination (1) * e023 + (-1) * x62
  have x41 : X 4 1 = 0 := by linear_combination (1/4) * e015 + (1/4) * e024 + (1/2) * e123 + (-1/2) * x63
  have x42 : X 4 2 = 0 := by linear_combination (1/2) * e025
  have x43 : X 4 3 = 0 := by linear_combination (1/2) * e026 + (1/2) * e035 + (-1/2) * e125 + (1) * x65
  have x44 : X 4 4 = 0 := by linear_combination (2/3) * e036 + (1/3) * e045 + (-1/3) * e126 + (-1/3) * e135 + (1/3) * e234 + (-1) * x55 + (1) * x66
  have x50 : X 5 0 = 0 := by linear_combination (-1) * e013 + (1) * x61
  have x51 : X 5 1 = 0 := by linear_combination (-1/2) * e014
  have x52 : X 5 2 = 0 := by linear_combination (-1/4) * e015 + (-1/4) * e024 + (1/2) * e123 + (-1/2) * x63
  have x53 : X 5 3 = 0 := by linear_combination (-1/2) * e016 + (-1/2) * e034 + (1/2) * e124 + (-1) * x64
  have x60 : X 6 0 = 0 := by linear_combination (1) * e012
  ext i j
  simp only [Matrix.zero_apply]
  fin_cases i <;> fin_cases j <;> assumption

/-- **The basis spans `g₂`.** -/
theorem g2_span {X : M7} (hX : X ∈ g2) : X = ∑ t, X (fr t).1 (fr t).2 • gBQ t := by
  have hm : X - ∑ t, X (fr t).1 (fr t).2 • gBQ t ∈ g2 :=
    g2.sub_mem hX (g2.toSubmodule.sum_mem fun t _ => g2.smul_mem _ (gBQ_mem t))
  refine sub_eq_zero.mp (g2_coord_zero hm fun t => ?_)
  simp [Matrix.sub_apply, Matrix.sum_apply, gBQ_fr]

/-- The coordinates on `g₂`. -/
def coord : g2 →ₗ[ℚ] (Fin 14 → ℚ) where
  toFun X t := (X : M7) (fr t).1 (fr t).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coord_bijective : Function.Bijective coord := by
  constructor
  · intro X Y hXY
    refine Subtype.ext ?_
    rw [g2_span X.2, g2_span Y.2]
    exact Finset.sum_congr rfl fun t _ => by rw [show (X : M7) (fr t).1 (fr t).2 = (Y : M7) (fr t).1 (fr t).2 from
      congrFun hXY t]
  · intro c
    refine ⟨⟨∑ t, c t • gBQ t, g2.toSubmodule.sum_mem fun t _ => g2.smul_mem _ (gBQ_mem t)⟩, funext fun t' => ?_⟩
    show (∑ t, c t • gBQ t) (fr t').1 (fr t').2 = c t'
    simp [Matrix.sum_apply, gBQ_fr]

/-- **`dim g₂ = 14`.** -/
theorem finrank_g2 : Module.finrank ℚ g2 = 14 := by
  rw [(LinearEquiv.ofBijective coord coord_bijective).finrank_eq]
  simp

/-- **`g₂ ⊂ so(7, B)`.** -/
theorem g2_le_soB : g2 ≤ soB := fun X hX => by
  rw [g2_span hX]
  exact soB.toSubmodule.sum_mem fun t _ => soB.smul_mem _ (gBQ_so t)

/-- **`g₂ ≠ so(7, B)`**: `diag(1, 0, …, 0, -1)` is in `so(7, B)` but moves `φ`. -/
theorem g2_lt_soB : g2 < soB := by
  refine lt_of_le_of_ne g2_le_soB fun h => ?_
  have hm : q Xout ∈ soB := by
    show (q Xout)ᵀ * q Bf + q Bf * q Xout = 0
    have h := congrArg (Int.castRingHom ℚ).mapMatrix Xout_so
    rwa [map_add, map_mul, map_mul, map_zero, RingHom.mapMatrix_apply (Int.castRingHom ℚ) Xoutᵀ,
      Matrix.transpose_map, ← RingHom.mapMatrix_apply] at h
  rw [← h] at hm
  have := hm 0 4 5
  rw [actQ_q] at this
  exact Xout_phi (by exact_mod_cast this)

end G2Phi
