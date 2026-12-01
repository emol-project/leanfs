import Mathlib.Algebra.Quaternion
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Kramers degeneracy (feasibility study)

A time-reversal operator on a complex vector space `E` is a conjugate-linear map `T`
with `T ∘ T = -1` (the case of an odd number of electrons).

Main results
* `TimeReversal.finrank_even` : if `E` is finite-dimensional, `finrank ℂ E` is even.
* `TimeReversal.eigenspace_finrank_even` : every eigenspace of a `ℂ`-linear `H` that
  commutes with `T`, for a real eigenvalue, has even dimension (Kramers degeneracy).

Idea: `i` (scalar multiplication) and `j := T` make `E` a module over the real
quaternions `ℍ[ℝ]`, because `T (c • v) = conj c • T v` gives `j i = - i j`.
A vector space over a division ring of real dimension 4 has real dimension divisible by 4.
No inner product is needed. The reality of the eigenvalue is where Hermiticity enters.
-/

open Module Complex Quaternion

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- Time reversal for an odd number of fermions: conjugate-linear, `T² = -1`. -/
structure TimeReversal (E : Type*) [AddCommGroup E] [Module ℂ E] where
  T : E →ₗ⋆[ℂ] E
  sq : ∀ v, T (T v) = -v

namespace TimeReversal

variable (τ : TimeReversal E)

/-- The complex number `re + imI * i` attached to a quaternion. -/
noncomputable def cA (q : ℍ[ℝ]) : ℂ := (q.re : ℂ) + (q.imI : ℂ) * I
/-- The complex number `imJ + imK * i`, so that `q = cA q + cB q * j`. -/
noncomputable def cB (q : ℍ[ℝ]) : ℂ := (q.imJ : ℂ) + (q.imK : ℂ) * I

/-- `E` seen as a quaternionic vector space (type synonym). -/
def Q (_τ : TimeReversal E) : Type _ := E

instance : AddCommGroup τ.Q := inferInstanceAs (AddCommGroup E)

/-- The identity, read from `τ.Q` to `E`. -/
def toE : τ.Q → E := fun v => v
/-- The identity, read from `E` to `τ.Q`. -/
def ofE : E → τ.Q := fun v => v

@[simp] lemma toE_ofE (v : E) : τ.toE (τ.ofE v) = v := rfl
@[simp] lemma toE_add (v w : τ.Q) : τ.toE (v + w) = τ.toE v + τ.toE w := rfl
@[simp] lemma toE_zero : τ.toE 0 = 0 := rfl
lemma toE_inj {v w : τ.Q} (h : τ.toE v = τ.toE w) : v = w := h

/-- `q • v = cA q • v + cB q • T v`. -/
noncomputable instance : SMul ℍ[ℝ] τ.Q where
  smul q v := τ.ofE (cA q • τ.toE v + cB q • τ.T (τ.toE v))

@[simp] lemma toE_qsmul (q : ℍ[ℝ]) (v : τ.Q) :
    τ.toE (q • v) = cA q • τ.toE v + cB q • τ.T (τ.toE v) := rfl

lemma T_smul (c : ℂ) (v : E) : τ.T (c • v) = (starRingEnd ℂ c) • τ.T v :=
  LinearMap.map_smulₛₗ _ _ _

noncomputable instance : Module ℍ[ℝ] τ.Q where
  one_smul v := τ.toE_inj (by simp [cA, cB])
  mul_smul p q v := τ.toE_inj (by
    simp only [toE_qsmul]
    rw [map_add, τ.T_smul, τ.T_smul, τ.sq, smul_add, smul_add, smul_neg]
    simp only [smul_smul]
    have h1 : cA (p * q) = cA p * cA q - cB p * starRingEnd ℂ (cB q) := by
      apply Complex.ext <;>
        simp [cA, cB] <;> ring
    have h2 : cB (p * q) = cA p * cB q + cB p * starRingEnd ℂ (cA q) := by
      apply Complex.ext <;>
        simp [cA, cB] <;> ring
    rw [h1, h2]
    module)
  smul_zero q := τ.toE_inj (by simp)
  smul_add q v w := τ.toE_inj (by
    simp only [toE_qsmul, toE_add]
    rw [map_add, smul_add, smul_add]
    abel)
  add_smul p q v := τ.toE_inj (by
    simp only [toE_qsmul, toE_add]
    have h1 : cA (p + q) = cA p + cA q := by simp [cA]; ring
    have h2 : cB (p + q) = cB p + cB q := by simp [cB]; ring
    rw [h1, h2, add_smul, add_smul]
    abel)
  zero_smul v := τ.toE_inj (by simp [cA, cB])

/-- The real structure on `τ.Q` coming from `ℍ[ℝ]`. -/
noncomputable instance : Module ℝ τ.Q := Module.compHom τ.Q (algebraMap ℝ ℍ[ℝ])

instance : IsScalarTower ℝ ℍ[ℝ] τ.Q where
  smul_assoc r q v := by
    show (r • q) • v = (algebraMap ℝ ℍ[ℝ] r) • (q • v)
    rw [Algebra.smul_def, mul_smul]

/-- The real action on `τ.Q` agrees with the real action on `E` from `ℂ`. -/
lemma real_smul_eq (r : ℝ) (v : τ.Q) : τ.toE (r • v) = (r : ℂ) • τ.toE v := by
  show τ.toE ((algebraMap ℝ ℍ[ℝ] r) • v) = _
  simp [cA, cB]

/-- `τ.Q ≃ₗ[ℝ] E`, the identity map. -/
noncomputable def equivE : τ.Q ≃ₗ[ℝ] E where
  toFun := τ.toE
  invFun := τ.ofE
  map_add' _ _ := rfl
  map_smul' r v := by
    rw [τ.real_smul_eq]
    rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Kramers**: with `T² = -1`, the complex dimension is even. -/
theorem finrank_even (τ : TimeReversal E) [FiniteDimensional ℂ E] : Even (finrank ℂ E) := by
  have : FiniteDimensional ℝ τ.Q := LinearEquiv.finiteDimensional τ.equivE.symm
  have : Module.Finite ℍ[ℝ] τ.Q := Module.Finite.of_restrictScalars_finite ℝ ℍ[ℝ] τ.Q
  have h4 : finrank ℝ τ.Q = 4 * finrank ℍ[ℝ] τ.Q := by
    rw [← Module.finrank_mul_finrank ℝ ℍ[ℝ] τ.Q, Quaternion.finrank_eq_four]
  have h2 : finrank ℝ τ.Q = 2 * finrank ℂ E := by
    rw [τ.equivE.finrank_eq, finrank_real_of_complex]
  refine ⟨finrank ℍ[ℝ] τ.Q, ?_⟩
  omega

/-- Restriction of `τ` to a submodule that `T` maps into itself. -/
def restrict (W : Submodule ℂ E) (hW : ∀ w ∈ W, τ.T w ∈ W) : TimeReversal W where
  T :=
    { toFun := fun w => ⟨τ.T w, hW w w.2⟩
      map_add' := fun v w => by ext; simp
      map_smul' := fun c w => by ext; simp [τ.T_smul] }
  sq w := by ext; simp [τ.sq]

/-- **Kramers degeneracy**: if `H` commutes with `T`, each eigenspace of `H` for a real
eigenvalue has even dimension. -/
theorem eigenspace_finrank_even [FiniteDimensional ℂ E] (H : E →ₗ[ℂ] E)
    (hHT : ∀ v, τ.T (H v) = H (τ.T v)) (μ : ℝ) :
    Even (finrank ℂ (LinearMap.ker (H - (μ : ℂ) • LinearMap.id))) := by
  set W := LinearMap.ker (H - (μ : ℂ) • LinearMap.id)
  have hW : ∀ w ∈ W, τ.T w ∈ W := by
    intro w hw
    simp only [W, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, sub_eq_zero] at hw ⊢
    rw [← hHT, hw, τ.T_smul, Complex.conj_ofReal]
  exact (τ.restrict W hW).finrank_even

end TimeReversal
