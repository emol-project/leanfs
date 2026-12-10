import LeanFS.CfpCar
import LeanFS.FockGeneral
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Matrix.Normed

/-!
# The Fock space of `CfpCar`

`CfpCar.Fock` asks for creation and annihilation operators on an inner product space. Here is the standard one: the
functions on the finite sets of orbitals (the determinants, an orthonormal basis), with the Jordan–Wigner signs of
`FockGeneral`, over `ℂ` (`fock`). So the states of a certified table of cfp are states of this space.
-/

open Matrix
open scoped ComplexConjugate InnerProductSpace

namespace CfpCar

open FockGeneral

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

/-- The matrix of `a⁺_k` on the determinants. -/
def crM (k : ι) : Matrix (Finset ι) (Finset ι) ℚ := LinearMap.toMatrix' (crL k)
/-- The matrix of `a_k`. -/
def anM (k : ι) : Matrix (Finset ι) (Finset ι) ℚ := LinearMap.toMatrix' (anL k)

/-- `a_k` is the transpose of `a⁺_k`. -/
lemma anM_eq (k : ι) : anM k = (crM k)ᵀ := by
  ext S T
  rw [Matrix.transpose_apply, anM, crM, LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply, an_apply, cr_apply]
  simp only [Pi.single_apply]
  by_cases h : k ∈ S
  · rw [ite_eq_left h]
    by_cases hT : k ∈ T
    · have : T.erase k ≠ S := fun e => Finset.notMem_erase k T (e ▸ h)
      simp [this]
    · simp [hT]
  · rw [ite_eq_right h]
    by_cases hT : k ∈ T
    · by_cases e : insert k S = T
      · subst e
        simp [Finset.erase_insert h, sg_insert k h]
      · have : T.erase k ≠ S := fun e' => e (by rw [← e', Finset.insert_erase hT])
        simp [e, this, hT]
    · have : insert k S ≠ T := fun e => hT (e ▸ Finset.mem_insert_self k S)
      simp [this, hT]

/-- The anticommutation relation of the matrices. -/
lemma crM_car (u v : ι) : anM v * crM u + crM u * anM v = if u = v then 1 else 0 := by
  have e := congrArg LinearMap.toMatrix' (car.dc v u : anL v * crL u = _)
  rw [map_sub, Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp] at e
  rw [anM, crM, e, sub_add_cancel]
  by_cases h : u = v
  · rw [ite_eq_left h, ite_eq_left h.symm]
    exact LinearMap.toMatrix'_one
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), map_zero]

/-- The matrix of `a⁺_k` over `ℂ`. -/
noncomputable def crC (k : ι) : Matrix (Finset ι) (Finset ι) ℂ := (crM k).map (algebraMap ℚ ℂ)

lemma crC_adj (k : ι) : (crC k)ᴴ = (anM k).map (algebraMap ℚ ℂ) := by
  rw [anM_eq]
  ext S T
  simp [crC, Matrix.conjTranspose_apply]

lemma crC_car (u v : ι) : (crC v)ᴴ * crC u + crC u * (crC v)ᴴ = if u = v then 1 else 0 := by
  rw [crC_adj, crC, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add _), crM_car]
  split_ifs <;> ext <;> simp [Matrix.one_apply, apply_ite]

/-- **The Fock space**: the determinants of the orbitals `ι` are an orthonormal basis. -/
noncomputable def fock (ι : Type*) [LinearOrder ι] [Fintype ι] : Fock (EuclideanSpace ℂ (Finset ι)) ι where
  cr k := Matrix.toEuclideanLin (crC k)
  an k := Matrix.toEuclideanLin (crC k)ᴴ
  vac := EuclideanSpace.single ∅ 1
  adj u x y := by rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  car u v x := by
    have e := congrArg (fun M => Matrix.toEuclideanLin M x) (crC_car u v)
    simp only [map_add, LinearMap.add_apply, Matrix.toLpLin_mul_same, LinearMap.comp_apply] at e
    rw [e]
    split_ifs <;> simp
  vac_an u := by
    rw [crC_adj]
    ext S
    have e := congrFun (an_vac (ι := ι) u) S
    have e' : (anM u *ᵥ (vac : FockGeneral.Fock ι)) S = 0 := by
      rw [anM, LinearMap.toMatrix'_mulVec]
      exact e
    rw [Matrix.mulVec, dotProduct] at e'
    simp only [vac, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at e'
    simp [Matrix.toLpLin_apply, Matrix.mulVec_single, e']
  vac_norm := by simp

end CfpCar
