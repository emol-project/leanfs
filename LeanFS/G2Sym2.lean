import LeanFS.G2Irr27
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# `Sym²V₇ = 1 ⊕ 27` under `G₂` (stage 241, step C4c-6)

Racah's `W = (200) → U = (00) + (20)`. Symmetric 2-tensors are the symmetric matrices `Sym2`, with
`X·S = Xᵀ S + S X` (the convention of `actQ`). For `X ∈ g₂ ⊆ so(B)`: `X·B = 0` (`actS_B`), and the trace form
`tB S = tr(B S)` is killed by `g₂` (`tB_inv`, from `B X ᵀ = -X B` and `B B = 1`), with `tB B = 7`. So

* `Sym2 = span B ⊕ W27s` with `W27s = Sym2 ⊓ ker tB` (`sym2_eq_sup`, `disjoint_B_W27s`), both `g₂`-stable;
* `finrank Sym2 = 28`, `finrank W27s = 27` (`finrank_sym2`, `finrank_W27s`): `B` and the three `so(3)`-strings
  `l = 6, 4, 2` of `W27s` are 28 eigenvectors of `H = L₊·L₋· + L_z·L_z·` with distinct eigenvalues, hence
  independent (`comp_mem`), and the upper-triangle entries embed `Sym2` in `ℚ²⁸`;
* **`W27s_irr`**: `W27s` is irreducible, by the edges along the strings and through `Y₅`, as in `G2Irr27`.

Here everything is a `7 × 7` matrix, so the integer facts are checked by `decide +kernel` directly. Numbers
from `checks/check_sym2.py --lean`.
-/

namespace G2Phi

open Submodule Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The action on 2-tensors over `ℤ`. -/
def actSZ (X S : Matrix (Fin 7) (Fin 7) ℤ) : Matrix (Fin 7) (Fin 7) ℤ := Xᵀ * S + S * X

/-- **The action on 2-tensors**, `X·S = Xᵀ S + S X`. -/
def actS (X : M7) : M7 →ₗ[ℚ] M7 where
  toFun S := Xᵀ * S + S * X
  map_add' S T := by simp only [Matrix.mul_add, Matrix.add_mul]; abel
  map_smul' c S := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, smul_add]

lemma actS_apply (X S : M7) : actS X S = Xᵀ * S + S * X := rfl

lemma q_mul (X Y : Matrix (Fin 7) (Fin 7) ℤ) : q (X * Y) = q X * q Y := map_mul _ X Y

lemma q_sum27 (f : Fin 27 → Matrix (Fin 7) (Fin 7) ℤ) : q (∑ j, f j) = ∑ j, q (f j) := map_sum _ f _

lemma q_actSZ (X S : Matrix (Fin 7) (Fin 7) ℤ) : q (actSZ X S) = actS (q X) (q S) := by
  rw [actSZ, q_add, q_mul, q_mul]
  rfl

/-- **The symmetric 2-tensors.** -/
def Sym2 : Submodule ℚ M7 where
  carrier := {S | Sᵀ = S}
  add_mem' {S T} hS hT := by
    simp only [Set.mem_ofPred_eq, Matrix.transpose_add] at *
    rw [hS, hT]
  zero_mem' := by simp
  smul_mem' c S hS := by
    simp only [Set.mem_ofPred_eq, Matrix.transpose_smul] at *
    rw [hS]

lemma mem_Sym2 {S : M7} : S ∈ Sym2 ↔ Sᵀ = S := Iff.rfl

lemma actS_sym (X : M7) {S : M7} (hS : S ∈ Sym2) : actS X S ∈ Sym2 := by
  rw [mem_Sym2] at *
  rw [actS_apply, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, hS, Matrix.transpose_transpose]
  abel

/-- The trace form `tB S = tr(B S)`. -/
def tB : M7 →ₗ[ℚ] ℚ where
  toFun S := Matrix.trace (q Bf * S)
  map_add' S T := by rw [Matrix.mul_add, Matrix.trace_add]
  map_smul' c S := by rw [Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply]

lemma tB_apply (S : M7) : tB S = Matrix.trace (q Bf * S) := rfl

theorem BB : Bf * Bf = 1 := by decide +kernel

lemma BBq : q Bf * q Bf = 1 := by rw [← map_mul, BB, map_one]

lemma soB_mem {X : M7} (hX : X ∈ g2) : Xᵀ * q Bf + q Bf * X = 0 := g2_le_soB hX

/-- **`g₂` kills `B`.** -/
lemma actS_B {X : M7} (hX : X ∈ g2) : actS X (q Bf) = 0 := soB_mem hX

/-- **`g₂` kills the trace form.** -/
lemma tB_inv {X : M7} (hX : X ∈ g2) (S : M7) : tB (actS X S) = 0 := by
  have hX' : Xᵀ * q Bf = -(q Bf * X) := eq_neg_of_add_eq_zero_left (soB_mem hX)
  have e : q Bf * Xᵀ = -(X * q Bf) := by
    calc q Bf * Xᵀ = q Bf * (Xᵀ * q Bf) * q Bf := by rw [Matrix.mul_assoc, Matrix.mul_assoc, BBq, Matrix.mul_one]
      _ = -(X * q Bf) := by
        rw [hX', Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, BBq, Matrix.one_mul]
  rw [tB_apply, actS_apply, Matrix.mul_add, Matrix.trace_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e,
    Matrix.trace_mul_cycle (q Bf) S X, Matrix.neg_mul, Matrix.trace_neg, neg_add_cancel]

lemma Bq_sym : q Bf ∈ Sym2 := by
  have : q Bfᵀ = q Bf := by rw [Bf_symm]
  exact this

lemma tB_B : tB (q Bf) = 7 := by
  rw [tB_apply, BBq, Matrix.trace_one]
  simp

/-! ### The parts -/

/-- The traceless symmetric 2-tensors. -/
def W27s : Submodule ℚ M7 := Sym2 ⊓ LinearMap.ker tB

theorem sym2_eq_sup : Sym2 = span ℚ {q Bf} ⊔ W27s := by
  refine le_antisymm (fun S hS => ?_) (sup_le (span_le.mpr (Set.singleton_subset_iff.mpr Bq_sym)) inf_le_left)
  have hP : (tB S / 7) • q Bf ∈ span ℚ {q Bf} := Submodule.smul_mem _ _ (subset_span rfl)
  have hR : S - (tB S / 7) • q Bf ∈ W27s := ⟨Sym2.sub_mem hS (Sym2.smul_mem _ Bq_sym), by
    show tB (S - (tB S / 7) • q Bf) = 0
    rw [map_sub, map_smul, tB_B, smul_eq_mul]
    ring⟩
  rw [show S = (tB S / 7) • q Bf + (S - (tB S / 7) • q Bf) by abel]
  exact Submodule.add_mem_sup hP hR

theorem disjoint_B_W27s : Disjoint (span ℚ {q Bf}) W27s := by
  rw [Submodule.disjoint_def]
  intro S h1 h2
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp h1
  have : tB (c • q Bf) = 0 := h2.2
  rw [map_smul, tB_B, smul_eq_mul] at this
  have hc : c = 0 := by linarith
  rw [hc, zero_smul]

lemma W27s_stable {X : M7} (hX : X ∈ g2) {S : M7} (hS : S ∈ W27s) : actS X S ∈ W27s :=
  ⟨actS_sym X hS.1, tB_inv hX S⟩

/-! ### The data (`checks/check_sym2.py --lean`) -/

def SZ : Fin 27 → Matrix (Fin 7) (Fin 7) ℤ := ![!![1, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0],
  !![0, 1, 0, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0],
  !![0, 0, 5, 0, 0, 0, 0; 0, 6, 0, 0, 0, 0, 0; 5, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0],
  !![0, 0, 0, 2, 0, 0, 0; 0, 0, 3, 0, 0, 0, 0; 0, 3, 0, 0, 0, 0, 0; 2, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0],
  !![0, 0, 0, 0, 2, 0, 0; 0, 0, 0, 4, 0, 0, 0; 0, 0, 5, 0, 0, 0, 0; 0, 4, 0, 0, 0, 0, 0; 2, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0],
  !![0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 3, 0, 0; 0, 0, 0, 5, 0, 0, 0; 0, 0, 5, 0, 0, 0, 0; 0, 3, 0, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0],
  !![0, 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 0, 6, 0; 0, 0, 0, 0, 15, 0, 0; 0, 0, 0, 20, 0, 0, 0; 0, 0, 15, 0, 0, 0, 0; 0, 6, 0, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0, 0],
  !![0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 0, 5, 0; 0, 0, 0, 0, 10, 0, 0; 0, 0, 0, 10, 0, 0, 0; 0, 0, 5, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0],
  !![0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 0, 4, 0; 0, 0, 0, 0, 6, 0, 0; 0, 0, 0, 4, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0],
  !![0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 0, 3, 0; 0, 0, 0, 0, 3, 0, 0; 0, 0, 0, 1, 0, 0, 0],
  !![0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 0, 2, 0; 0, 0, 0, 0, 1, 0, 0],
  !![0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 0, 1, 0],
  !![0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 1],
  !![0, 0, 1, 0, 0, 0, 0; 0, (-1), 0, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0],
  !![0, 0, 0, 3, 0, 0, 0; 0, 0, (-1), 0, 0, 0, 0; 0, (-1), 0, 0, 0, 0, 0; 3, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0],
  !![0, 0, 0, 0, 18, 0, 0; 0, 0, 0, 3, 0, 0, 0; 0, 0, (-10), 0, 0, 0, 0; 0, 3, 0, 0, 0, 0, 0; 18, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0],
  !![0, 0, 0, 0, 0, 10, 0; 0, 0, 0, 0, 8, 0, 0; 0, 0, 0, (-5), 0, 0, 0; 0, 0, (-5), 0, 0, 0, 0; 0, 8, 0, 0, 0, 0, 0; 10, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0],
  !![0, 0, 0, 0, 0, 0, 3; 0, 0, 0, 0, 0, 7, 0; 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, (-6), 0, 0, 0; 0, 0, 1, 0, 0, 0, 0; 0, 7, 0, 0, 0, 0, 0; 3, 0, 0, 0, 0, 0, 0],
  !![0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 3; 0, 0, 0, 0, 0, 4, 0; 0, 0, 0, 0, (-3), 0, 0; 0, 0, 0, (-3), 0, 0, 0; 0, 0, 4, 0, 0, 0, 0; 0, 3, 0, 0, 0, 0, 0],
  !![0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 3; 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, (-4), 0, 0; 0, 0, 0, 1, 0, 0, 0; 0, 0, 3, 0, 0, 0, 0],
  !![0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 3; 0, 0, 0, 0, 0, (-2), 0; 0, 0, 0, 0, (-2), 0, 0; 0, 0, 0, 3, 0, 0, 0],
  !![0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 3; 0, 0, 0, 0, 0, (-5), 0; 0, 0, 0, 0, 3, 0, 0],
  !![0, 0, 0, 0, 1, 0, 0; 0, 0, 0, (-1), 0, 0, 0; 0, 0, 1, 0, 0, 0, 0; 0, (-1), 0, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0],
  !![0, 0, 0, 0, 0, 5, 0; 0, 0, 0, 0, (-3), 0, 0; 0, 0, 0, 1, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0; 0, (-3), 0, 0, 0, 0, 0; 5, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0],
  !![0, 0, 0, 0, 0, 0, 5; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, (-3), 0, 0; 0, 0, 0, 4, 0, 0, 0; 0, 0, (-3), 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 5, 0, 0, 0, 0, 0, 0],
  !![0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 5; 0, 0, 0, 0, 0, (-5), 0; 0, 0, 0, 0, 2, 0, 0; 0, 0, 0, 2, 0, 0, 0; 0, 0, (-5), 0, 0, 0, 0; 0, 5, 0, 0, 0, 0, 0],
  !![0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 5; 0, 0, 0, 0, 0, (-10), 0; 0, 0, 0, 0, 12, 0, 0; 0, 0, 0, (-10), 0, 0, 0; 0, 0, 5, 0, 0, 0, 0]]

def hvS : Fin 27 → ℤ := ![36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 16, 17, 18, 19, 20, 21, 22, 23, 24, 4, 5, 6, 7, 8]

def pdnS : Fin 27 → Fin 27 := ![0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 2, 13, 14, 15, 16, 17, 18, 19, 20, 4, 22, 23, 24, 25]

def bdnS : Fin 27 → Fin 3 ⊕ Fin 11 := ![Sum.inl 2, Sum.inl 1, Sum.inl 1, Sum.inl 1, Sum.inl 1, Sum.inl 1, Sum.inl 1, Sum.inl 1, Sum.inl 1, Sum.inl 1, Sum.inl 1, Sum.inl 1, Sum.inl 1, Sum.inr 5, Sum.inl 1, Sum.inl 1, Sum.inl 1, Sum.inl 1, Sum.inl 1, Sum.inl 1, Sum.inl 1, Sum.inl 1, Sum.inr 5, Sum.inl 1, Sum.inl 1, Sum.inl 1, Sum.inl 1]

def ddS : Fin 27 → ℤ := ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 11, 1, 1, 1, 1, 1, 1, 1, 1, 11, 1, 1, 1, 1]

def AdS : Fin 27 → Fin 27 → ℤ := ![![6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, (-14), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, (-14), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]]

def pupS : Fin 27 → Fin 27 := ![0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 2, 13, 14, 15, 16, 17, 18, 19, 20, 4, 22, 23, 24, 25]

def bupS : Fin 27 → Fin 3 ⊕ Fin 11 := ![Sum.inl 2, Sum.inl 0, Sum.inl 0, Sum.inl 0, Sum.inl 0, Sum.inl 0, Sum.inl 0, Sum.inl 0, Sum.inl 0, Sum.inl 0, Sum.inl 0, Sum.inl 0, Sum.inl 0, Sum.inr 5, Sum.inl 0, Sum.inl 0, Sum.inl 0, Sum.inl 0, Sum.inl 0, Sum.inl 0, Sum.inl 0, Sum.inl 0, Sum.inr 5, Sum.inl 0, Sum.inl 0, Sum.inl 0, Sum.inl 0]

def duS : Fin 27 → ℤ := ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 11, 1, 1, 1, 1, 1, 1, 1, 1, 11, 1, 1, 1, 1]

def AuS : Fin 27 → Fin 27 → ℤ := ![![6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 30, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 42, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 40, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 36, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 30, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 22, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-420), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, (-26), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, 0, (-220), 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4]]

def pr : Fin 28 → Fin 7 × Fin 7 := ![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (3, 3), (3, 4), (3, 5), (3, 6), (4, 4), (4, 5), (4, 6), (5, 5), (5, 6), (6, 6)]

theorem S_sym : ∀ k, (SZ k)ᵀ = SZ k := by decide +kernel
theorem S_tr : ∀ k, Matrix.trace (Bf * SZ k) = 0 := by decide +kernel
theorem S_h : ∀ k, actSZ Lp (actSZ Lm (SZ k)) + actSZ Lz (actSZ Lz (SZ k)) = hvS k • SZ k := by decide +kernel
theorem B_h : actSZ Lp (actSZ Lm Bf) + actSZ Lz (actSZ Lz Bf) = 0 := by decide +kernel
/-- The eigenvalues of `H` on `B` and the strings. -/
def hvU : Fin 28 → ℤ := Fin.cons 0 hvS

theorem hvU_inj : ∀ a b, hvU a = hvU b → a = b := by decide +kernel
theorem dnS_eq : ∀ k, ddS k • actSZ (bZ (bdnS k)) (SZ k) = ∑ j, AdS k j • SZ j := by decide +kernel
theorem upS_eq : ∀ k, duS k • actSZ (bZ (bupS k)) (SZ (pupS k)) = ∑ j, AuS k j • SZ j := by decide +kernel
theorem dnS_ne : ∀ k, AdS k (pdnS k) ≠ 0 ∧ ddS k ≠ 0 := by decide +kernel
theorem upS_ne : ∀ k, AuS k k ≠ 0 ∧ duS k ≠ 0 := by decide +kernel
theorem dnS_lt : ∀ k : Fin 27, k ≠ 0 → (pdnS k).val < k.val := by decide +kernel
theorem upS_lt : ∀ k : Fin 27, k ≠ 0 → (pupS k).val < k.val := by decide +kernel
theorem S_ne : ∀ k, SZ k ≠ 0 := by decide +kernel
theorem pr_surj : ∀ i j : Fin 7, i ≤ j → ∃ p, pr p = (i, j) := by decide +kernel

/-! ### The basis -/

/-- **The strings `l = 6, 4, 2` of `W27s`.** -/
def vS (k : Fin 27) : M7 := q (SZ k)

/-- `B` followed by the strings. -/
def uS : Fin 28 → M7 := Fin.cons (q Bf) vS

/-- `H = L₊·L₋· + L_z·L_z·`. -/
def HS : M7 →ₗ[ℚ] M7 := actS (q Lp) ∘ₗ actS (q Lm) + actS (q Lz) ∘ₗ actS (q Lz)

lemma HS_apply (S : M7) : HS S = actS (q Lp) (actS (q Lm) S) + actS (q Lz) (actS (q Lz) S) := rfl

lemma HS_vS (k : Fin 27) : HS (vS k) = (hvS k : ℚ) • vS k := by
  rw [HS_apply, vS, ← q_actSZ, ← q_actSZ, ← q_actSZ, ← q_actSZ, ← q_add, S_h, q_smul]

lemma HS_uS (k : Fin 28) : HS (uS k) = (hvU k : ℚ) • uS k := by
  refine Fin.cases ?_ (fun k => ?_) k
  · simp only [uS, hvU, Fin.cons_zero, Int.cast_zero, zero_smul]
    rw [HS_apply, ← q_actSZ, ← q_actSZ, ← q_actSZ, ← q_actSZ, ← q_add, B_h]
    ext i j
    simp
  · simp only [uS, hvU, Fin.cons_succ]
    exact HS_vS k

lemma hvU_inj' : Function.Injective fun k => (hvU k : ℚ) :=
  fun a b e => hvU_inj a b (Int.cast_injective (α := ℚ) e)

lemma vS_ne (k : Fin 28) : uS k ≠ 0 := by
  refine Fin.cases ?_ (fun k => ?_) k
  · intro h
    have := congrArg tB h
    simp only [uS, Fin.cons_zero, tB_B, map_zero] at this
    norm_num at this
  · intro h
    apply S_ne k
    ext i j
    have := congrFun (congrFun h i) j
    simpa [uS, vS] using this

/-- **`B` and the strings are independent.** -/
theorem uS_li : LinearIndependent ℚ uS := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  by_contra hi
  have h0 := comp_mem (N := 27) hvU_inj' HS_uS (W := ⊥) (fun x hx => by
    rw [mem_bot] at hx ⊢
    rw [hx, map_zero]) g (by rw [hg]; exact zero_mem _) hi
  rw [mem_bot] at h0
  exact vS_ne i h0

lemma vS_mem (k : Fin 27) : vS k ∈ W27s := by
  refine ⟨?_, ?_⟩
  · show (q (SZ k))ᵀ = q (SZ k)
    have : q (SZ k)ᵀ = q (SZ k) := by rw [S_sym]
    exact this
  · show tB (q (SZ k)) = 0
    rw [tB_apply, ← q_mul]
    have := congrArg (Int.cast : ℤ → ℚ) (S_tr k)
    rw [Int.cast_zero] at this
    rw [← this]
    simp only [Matrix.trace, Matrix.diag, Int.cast_sum]
    rfl

lemma uS_mem (k : Fin 28) : uS k ∈ Sym2 :=
  Fin.cases Bq_sym (fun k => (vS_mem k).1) k

/-- The upper-triangle entries. -/
def coordSym : Sym2 →ₗ[ℚ] (Fin 28 → ℚ) where
  toFun S p := (S : M7) (pr p).1 (pr p).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma coordSym_inj : Function.Injective coordSym := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro S hS
  have h0 : ∀ p, (S : M7) (pr p).1 (pr p).2 = 0 := fun p => congrFun hS p
  have hsym : ∀ i j, (S : M7) i j = (S : M7) j i := fun i j => by
    have := congrFun (congrFun S.2 j) i
    simpa using this
  have hup : ∀ i j, i ≤ j → (S : M7) i j = 0 := fun i j hij => by
    obtain ⟨p, hp⟩ := pr_surj i j hij
    have := h0 p
    rwa [hp] at this
  ext i j
  rcases le_total i j with h | h
  · exact hup i j h
  · rw [hsym]
    exact hup j i h

theorem finrank_sym2 : Module.finrank ℚ Sym2 = 28 := by
  have hle : Module.finrank ℚ Sym2 ≤ 28 := by
    have := LinearMap.finrank_le_finrank_of_injective coordSym_inj
    rwa [Module.finrank_fin_fun] at this
  have hsp : span ℚ (Set.range uS) ≤ Sym2 := span_le.mpr (Set.range_subset_iff.mpr uS_mem)
  have h28 : Module.finrank ℚ (span ℚ (Set.range uS)) = 28 := by
    rw [finrank_span_eq_card uS_li, Fintype.card_fin]
  have := Submodule.finrank_mono hsp
  omega

lemma span_uS : span ℚ (Set.range uS) = Sym2 :=
  Submodule.eq_of_le_of_finrank_le (span_le.mpr (Set.range_subset_iff.mpr uS_mem))
    (by rw [finrank_sym2, finrank_span_eq_card uS_li, Fintype.card_fin])

/-- **The strings span `W27s`.** -/
theorem span_vS : span ℚ (Set.range vS) = W27s := by
  refine le_antisymm (span_le.mpr (Set.range_subset_iff.mpr vS_mem)) (fun S hS => ?_)
  have h := hS.1
  rw [← span_uS] at h
  obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp h
  have ht : tB (∑ i, g i • uS i) = 0 := hS.2
  rw [Fin.sum_univ_succ] at ht ⊢
  have hv0 : ∀ k, tB (vS k) = 0 := fun k => (vS_mem k).2
  simp only [uS, Fin.cons_zero, Fin.cons_succ, map_add, map_smul, map_sum, tB_B, hv0, smul_eq_mul] at ht
  simp only [mul_zero, Finset.sum_const_zero, add_zero] at ht
  have hg : g 0 = 0 := by linarith
  simp only [uS, Fin.cons_zero, Fin.cons_succ, hg, zero_smul, zero_add]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (subset_span ⟨k, rfl⟩)

theorem vS_li : LinearIndependent ℚ vS := by
  have := uS_li.comp Fin.succ (Fin.succ_injective _)
  simpa [Function.comp_def, uS] using this

theorem finrank_W27s : Module.finrank ℚ W27s = 27 := by
  rw [← span_vS, finrank_span_eq_card vS_li, Fintype.card_fin]

/-! ### Irreducibility -/

lemma hvS_inj27 : Function.Injective fun k => (hvS k : ℚ) := fun a b e =>
  Fin.succ_injective _ (hvU_inj' (by simpa [hvU] using e))

lemma dnS_vS (k : Fin 27) : actS (bQ (bdnS k)) (vS k) = ∑ j, ((AdS k j : ℚ) / ddS k) • vS j := by
  have h := congrArg q (dnS_eq k)
  rw [q_smul, q_actSZ, q_sum27] at h
  simp only [q_smul] at h
  have hd : (ddS k : ℚ) ≠ 0 := by exact_mod_cast (dnS_ne k).2
  have e : actS (bQ (bdnS k)) (vS k) = (ddS k : ℚ)⁻¹ • ((ddS k : ℚ) • actS (q (bZ (bdnS k))) (q (SZ k))) := by
    rw [smul_smul, inv_mul_cancel₀ hd, one_smul]
    rfl
  rw [e, h, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [smul_smul, vS]; congr 1; ring

lemma upS_vS (k : Fin 27) : actS (bQ (bupS k)) (vS (pupS k)) = ∑ j, ((AuS k j : ℚ) / duS k) • vS j := by
  have h := congrArg q (upS_eq k)
  rw [q_smul, q_actSZ, q_sum27] at h
  simp only [q_smul] at h
  have hd : (duS k : ℚ) ≠ 0 := by exact_mod_cast (upS_ne k).2
  have e : actS (bQ (bupS k)) (vS (pupS k)) =
      (duS k : ℚ)⁻¹ • ((duS k : ℚ) • actS (q (bZ (bupS k))) (q (SZ (pupS k)))) := by
    rw [smul_smul, inv_mul_cancel₀ hd, one_smul]
    rfl
  rw [e, h, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [smul_smul, vS]; congr 1; ring

section Stable

variable {W : Submodule ℚ M7} (hs : ∀ X ∈ g2, ∀ S ∈ W, actS X S ∈ W)
include hs

lemma HS_stable : ∀ x ∈ W, HS x ∈ W := fun x hx => by
  rw [HS_apply]
  exact W.add_mem (hs _ (bQ_mem (Sum.inl 0)) _ (hs _ (bQ_mem (Sum.inl 1)) _ hx))
    (hs _ (bQ_mem (Sum.inl 2)) _ (hs _ (bQ_mem (Sum.inl 2)) _ hx))

lemma stepS {a : Fin 27} {c : Fin 27 → ℚ} (b : Fin 3 ⊕ Fin 11) (he : actS (bQ b) (vS a) = ∑ j, c j • vS j)
    (ha : vS a ∈ W) {t : Fin 27} (ht : c t ≠ 0) : vS t ∈ W :=
  comp_mem (N := 26) hvS_inj27 HS_vS (HS_stable hs) c (he ▸ hs _ (bQ_mem _) _ ha) ht

lemma reachS_zero : ∀ k, vS k ∈ W → vS 0 ∈ W := by
  suffices h : ∀ n, ∀ k : Fin 27, k.val = n → vS k ∈ W → vS 0 ∈ W from fun k => h _ k rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k hk hm
    by_cases h0 : k = 0
    · rwa [h0] at hm
    exact ih _ (hk ▸ dnS_lt k h0) (pdnS k) rfl (stepS hs (bdnS k) (dnS_vS k) hm
      (div_ne_zero (by exact_mod_cast (dnS_ne k).1) (by exact_mod_cast (dnS_ne k).2)))

lemma reachS_all (h0 : vS 0 ∈ W) : ∀ k, vS k ∈ W := by
  suffices h : ∀ n, ∀ k : Fin 27, k.val = n → vS k ∈ W from fun k => h _ k rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k hk
    by_cases hk0 : k = 0
    · rwa [hk0]
    exact stepS hs (bupS k) (upS_vS k) (ih _ (hk ▸ upS_lt k hk0) (pupS k) rfl)
      (div_ne_zero (by exact_mod_cast (upS_ne k).1) (by exact_mod_cast (upS_ne k).2))

end Stable

/-- **The traceless symmetric 2-tensors are irreducible under `g₂`.** -/
theorem W27s_irr {W : Submodule ℚ M7} (hW : W ≤ W27s) (hs : ∀ X ∈ g2, ∀ S ∈ W, actS X S ∈ W) :
    W = ⊥ ∨ W = W27s := by
  by_cases hne : W = ⊥
  · exact Or.inl hne
  right
  obtain ⟨k, hk⟩ := exists_mem_of_ne (N := 26) hvS_inj27 HS_vS (span_vS ▸ hW) (HS_stable hs) hne
  have hall := reachS_all hs (reachS_zero hs k hk)
  refine le_antisymm hW ?_
  rw [← span_vS, span_le]
  rintro _ ⟨j, rfl⟩
  exact hall j

/-- **`Sym²V₇ = 1 ⊕ 27` under `G₂`** (Racah's `(200) → (00) + (20)`): `Sym2 = span B ⊕ W27s` of dimensions
`28 = 1 + 27`, `g₂` kills `B`, and `W27s` is `g₂`-stable and irreducible. -/
theorem sym2_branch : Sym2 = span ℚ {q Bf} ⊔ W27s ∧ Disjoint (span ℚ {q Bf}) W27s ∧
    Module.finrank ℚ Sym2 = 28 ∧ Module.finrank ℚ W27s = 27 ∧ (∀ X ∈ g2, actS X (q Bf) = 0) ∧
    (∀ X ∈ g2, ∀ S ∈ W27s, actS X S ∈ W27s) ∧
    (∀ W : Submodule ℚ M7, W ≤ W27s → (∀ X ∈ g2, ∀ S ∈ W, actS X S ∈ W) → W = ⊥ ∨ W = W27s) :=
  ⟨sym2_eq_sup, disjoint_B_W27s, finrank_sym2, finrank_W27s, fun _ hX => actS_B hX,
    fun _ hX _ hS => W27s_stable hX hS, fun _ hW hs => W27s_irr hW hs⟩

end G2Phi
