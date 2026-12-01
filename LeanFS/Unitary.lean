import LeanFS.SixJExist
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.RepresentationTheory.Semisimple

/-!
# Unitary representations

1. Any group: a finite-dimensional unitary representation is semisimple, so a complete set of
   couplings exists (`exists_decomp_unitary`). This covers SU(2).
2. Orthonormal couplings `α r ∘ (α s)† = δ`: the change between two such conventions is unitary
   (`gauge_unitary`), and every convention can be made orthonormal (`exists_orthonormal`).
3. The 6j between orthonormal couplings is unitary (`sixj_unitary`).
-/

open TensorProduct Matrix Representation
open scoped ComplexConjugate MonoidAlgebra

namespace Unitary

section Semisimple

variable {G W : Type*} [Group G] [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The group preserves the scalar product. -/
def IsUnitary (ρ : Representation ℂ G W) : Prop :=
  ∀ g v w, inner ℂ (ρ g v) (ρ g w) = inner ℂ v w

lemma IsUnitary.inner_left {ρ : Representation ℂ G W} (h : IsUnitary ρ) (g : G) (v w : W) :
    inner ℂ (ρ g v) w = inner ℂ v (ρ g⁻¹ w) := by
  rw [← h g v (ρ g⁻¹ w)]
  congr 1
  have : (ρ g * ρ g⁻¹) w = w := by rw [← map_mul, mul_inv_cancel, map_one]; rfl
  exact this.symm

/-- Complete reducibility from the scalar product, for **any** group. -/
theorem semisimple [FiniteDimensional ℂ W] {ρ : Representation ℂ G W} (h : IsUnitary ρ) :
    IsSemisimpleRepresentation ρ := by
  refine ⟨fun p => ⟨⟨p.toSubmoduleᗮ, fun g v hv => ?_⟩, ?_⟩⟩
  · rw [Submodule.mem_orthogonal] at hv ⊢
    intro w hw
    have := h.inner_left g⁻¹ w v
    rw [inv_inv] at this
    rw [← this]
    exact hv _ (p.apply_mem_toSubmodule g⁻¹ hw)
  · have hc := Submodule.isCompl_orthogonal p.toSubmodule
    constructor
    · rw [disjoint_iff]
      exact Subrepresentation.toSubmodule_injective hc.inf_eq_bot
    · rw [codisjoint_iff]
      exact Subrepresentation.toSubmodule_injective hc.sup_eq_top

/-- **Couplings exist for any group with an invariant scalar product**, e.g. SU(2). -/
theorem exists_decomp_unitary [FiniteDimensional ℂ W] {ρ : Representation ℂ G W}
    (h : IsUnitary ρ) {C : Type*} [Fintype C] [DecidableEq C] {X : C → Type*}
    [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Representation ℂ G (X x)}
    (hall : ∀ m : Submodule ℂ[G] ρ.asModule, IsSimpleModule ℂ[G] m →
      ∃ x, Nonempty (m ≃ₗ[ℂ[G]] (τ x).asModule)) :
    ∃ (n : ℕ) (cls : Fin n → C),
      Nonempty (SchurGauge.Decomp ρ τ (fun x => {i : Fin n // cls i = x})) :=
  have : IsSemisimpleModule ℂ[G] ρ.asModule :=
    (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp (semisimple h)
  SchurGauge.exists_decomp_of_semisimple hall

end Semisimple

section Ortho

variable {W X : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
variable [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
variable {ι κ : Type*}

/-- Orthonormal family of couplings. -/
def IsOrtho [DecidableEq ι] (α : ι → W →ₗ[ℂ] X) : Prop :=
  ∀ r s, α r ∘ₗ (α s).adjoint = if r = s then LinearMap.id else 0

lemma adjoint_gauge [Fintype ι] (u : Matrix κ ι ℂ) (α : ι → W →ₗ[ℂ] X) (s : κ) :
    (RacahGauge.gauge u α s).adjoint = ∑ j, conj (u s j) • (α j).adjoint := by
  simp only [RacahGauge.gauge, map_sum]
  exact Finset.sum_congr rfl fun j _ => map_smulₛₗ _ _ _

/-- The products of a family in a new gauge. -/
lemma gauge_mul_adjoint [Fintype ι] [DecidableEq ι] [DecidableEq κ] {α : ι → W →ₗ[ℂ] X}
    (hα : IsOrtho α) (u : Matrix κ ι ℂ) (r s : κ) :
    RacahGauge.gauge u α r ∘ₗ (RacahGauge.gauge u α s).adjoint = (u * uᴴ) r s • LinearMap.id := by
  rw [adjoint_gauge]
  ext v
  simp only [RacahGauge.gauge, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum,
    map_smul, LinearMap.id_apply]
  have e : ∀ i j, α i ((α j).adjoint v) = if i = j then v else 0 := by
    intro i j
    have := LinearMap.congr_fun (hα i j) v
    rw [LinearMap.comp_apply] at this
    rw [this]
    split_ifs <;> rfl
  simp only [e, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_smul, smul_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]
  rfl

/-- **A change between orthonormal conventions is unitary**, and conversely. -/
theorem gauge_unitary [Fintype ι] [DecidableEq ι] [DecidableEq κ] [Nontrivial X]
    {α : ι → W →ₗ[ℂ] X} (hα : IsOrtho α) (u : Matrix κ ι ℂ) :
    IsOrtho (RacahGauge.gauge u α) ↔ u * uᴴ = 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  constructor
  · intro h
    ext r s
    have := LinearMap.congr_fun ((gauge_mul_adjoint hα u r s).symm.trans (h r s)) v
    rw [LinearMap.smul_apply, LinearMap.id_apply] at this
    rw [Matrix.one_apply]
    split_ifs at this ⊢ with hrs
    · have h2 : ((u * uᴴ) r s - 1) • v = 0 := by
        rw [sub_smul, this, one_smul, LinearMap.id_apply, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hv)
    · exact (smul_eq_zero.mp this).resolve_right hv
  · intro h r s
    rw [gauge_mul_adjoint hα, h, Matrix.one_apply]
    split_ifs
    · rw [one_smul]
    · rw [zero_smul]

/-- If the products `α r ∘ (α s)†` are numbers (Schur) and `α` is independent, a change of
basis makes the family orthonormal. -/
theorem exists_orthonormal [Nontrivial X] {n : ℕ} (α : Fin n → W →ₗ[ℂ] X)
    (hs : ∀ r s, ∃ c : ℂ, α r ∘ₗ (α s).adjoint = c • LinearMap.id)
    (hi : LinearIndependent ℂ α) : ∃ u : Matrix (Fin n) (Fin n) ℂ, IsOrtho (RacahGauge.gauge u α) := by
  obtain ⟨v, hv0⟩ := exists_ne (0 : X)
  choose m hm using hs
  have hm' : ∀ r s w, α r ((α s).adjoint w) = m r s • w := fun r s w =>
    LinearMap.congr_fun (hm r s) w
  -- a unit vector
  set x : X := ((‖v‖⁻¹ : ℝ) : ℂ) • v with hx
  have hxn : inner ℂ x x = 1 := by
    have : ‖x‖ = 1 := by
      rw [hx, norm_smul, Complex.norm_real, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
    rw [inner_self_eq_norm_sq_to_K, this]; simp
  let f : Fin n → W := fun s => (α s).adjoint x
  have hf : LinearIndependent ℂ f := by
    rw [Fintype.linearIndependent_iff] at hi ⊢
    intro g hg
    have hT : ∑ s, conj (g s) • α s = 0 := by
      -- T T† is a number, and it vanishes on x
      set T : W →ₗ[ℂ] X := ∑ s, conj (g s) • α s with hTdef
      have hTa : T.adjoint = ∑ s, g s • (α s).adjoint := by
        rw [hTdef, map_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [map_smulₛₗ]; simp
      have hTx : T.adjoint x = 0 := by
        rw [hTa, LinearMap.sum_apply]; exact hg
      have hTT : ∃ c : ℂ, ∀ w, T (T.adjoint w) = c • w := by
        refine ⟨∑ r, ∑ s, conj (g r) * g s * m r s, fun w => ?_⟩
        rw [hTa, hTdef]
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, hm',
          Finset.smul_sum, Finset.sum_smul, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
        congr 1; ring
      obtain ⟨c, hc⟩ := hTT
      have hx0 : x ≠ 0 := by
        intro h; rw [h, inner_zero_left] at hxn; exact zero_ne_one hxn
      have hc0 : c = 0 := by
        have := hc x
        rw [hTx, map_zero] at this
        exact (smul_eq_zero.mp this.symm).resolve_right hx0
      have hTa0 : T.adjoint = 0 := by
        ext w
        have h1 : inner ℂ (T.adjoint w) (T.adjoint w) = 0 := by
          rw [LinearMap.adjoint_inner_left, hc w, hc0, zero_smul, inner_zero_right]
        exact inner_self_eq_zero.mp h1
      have := congrArg LinearMap.adjoint hTa0
      rwa [LinearMap.adjoint_adjoint, map_zero] at this
    intro s
    have := hi (fun s => conj (g s)) hT s
    exact (map_eq_zero _).mp this
  let e := InnerProductSpace.gramSchmidtNormed ℂ f
  have he : Orthonormal ℂ e := InnerProductSpace.gramSchmidtNormed_orthonormal hf
  have hspan : ∀ i, e i ∈ Submodule.span ℂ (Set.range f) := by
    intro i
    rw [← InnerProductSpace.span_gramSchmidt ℂ f,
      ← InnerProductSpace.span_gramSchmidtNormed_range f]
    exact Submodule.subset_span ⟨i, rfl⟩
  choose a ha using fun i => (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hspan i)
  refine ⟨Matrix.of fun i s => conj (a i s), fun r s => ?_⟩
  -- the product is a number; its value is the scalar product of the e's
  have hadj : ∀ i, (RacahGauge.gauge (Matrix.of fun i s => conj (a i s)) α i).adjoint x = e i := by
    intro i
    rw [adjoint_gauge, LinearMap.sum_apply, ← ha i]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [f]
  have hnum : ∃ c : ℂ, ∀ w, RacahGauge.gauge (Matrix.of fun i s => conj (a i s)) α r
      ((RacahGauge.gauge (Matrix.of fun i s => conj (a i s)) α s).adjoint w) = c • w := by
    refine ⟨∑ i, ∑ j, conj (a r i) * a s j * m i j, fun w => ?_⟩
    rw [adjoint_gauge]
    simp only [RacahGauge.gauge, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, hm',
      Finset.smul_sum, Finset.sum_smul, smul_smul, Matrix.of_apply, Complex.conj_conj]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1; ring
  obtain ⟨c, hc⟩ := hnum
  have hval : c = if r = s then 1 else 0 := by
    have h1 : inner ℂ (e r) (e s) = c := by
      rw [← hadj r, ← hadj s, LinearMap.adjoint_inner_left, hc, inner_smul_right, hxn, mul_one]
    rw [← h1]
    exact orthonormal_iff_ite.mp he r s
  ext w
  rw [LinearMap.comp_apply, hc, hval]
  split_ifs
  · rw [one_smul]; rfl
  · rw [zero_smul]; rfl

end Ortho

/-! ## Orthonormal trees and the unitary 6j -/

section Trees

variable {C : Type*} [DecidableEq C]
variable {V₁ V₂ V₃ U : Type*}
variable [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁] [FiniteDimensional ℂ V₁]
variable [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂] [FiniteDimensional ℂ V₂]
variable [NormedAddCommGroup V₃] [InnerProductSpace ℂ V₃] [FiniteDimensional ℂ V₃]
variable [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
variable {X : C → Type*} [∀ x, NormedAddCommGroup (X x)] [∀ x, InnerProductSpace ℂ (X x)]
variable [∀ x, FiniteDimensional ℂ (X x)]
variable {R S : C → Type*} [∀ x, DecidableEq (R x)] [∀ x, DecidableEq (S x)]

/-- Products of composite maps, for abstract spaces. -/
lemma comp_adj {W Y Y' U : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [FiniteDimensional ℂ Y]
    [NormedAddCommGroup Y'] [InnerProductSpace ℂ Y'] [FiniteDimensional ℂ Y']
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
    (b : Y →ₗ[ℂ] U) (p : W →ₗ[ℂ] Y) (b' : Y' →ₗ[ℂ] U) (p' : W →ₗ[ℂ] Y') :
    (b ∘ₗ p) ∘ₗ (b' ∘ₗ p').adjoint = b ∘ₗ (p ∘ₗ p'.adjoint) ∘ₗ b'.adjoint := by
  simp only [LinearMap.adjoint_comp, LinearMap.comp_assoc]

/-- An isometry in front drops out. -/
lemma comp_iso_adj {W W' Y : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [NormedAddCommGroup W'] [InnerProductSpace ℂ W']
    [FiniteDimensional ℂ W'] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [FiniteDimensional ℂ Y] (e : W ≃ₗᵢ[ℂ] W') (p : W' →ₗ[ℂ] Y) (p' : W' →ₗ[ℂ] Y) :
    (p ∘ₗ e.toLinearEquiv.toLinearMap) ∘ₗ (p' ∘ₗ e.toLinearEquiv.toLinearMap).adjoint
      = p ∘ₗ p'.adjoint := by
  have h := LinearIsometryEquiv.adjoint_toLinearMap_eq_symm e
  refine (comp_adj p e.toLinearEquiv.toLinearMap p' e.toLinearEquiv.toLinearMap).trans ?_
  rw [h]
  refine LinearMap.ext fun t => ?_
  change p (e (e.symm (p'.adjoint t))) = p (p'.adjoint t)
  rw [LinearIsometryEquiv.apply_symm_apply]

section Pair

variable {W V X X' U : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
  [NormedAddCommGroup X'] [InnerProductSpace ℂ X'] [FiniteDimensional ℂ X']
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]

lemma left_pair (a : W →ₗ[ℂ] X) (a' : W →ₗ[ℂ] X') (b : X ⊗[ℂ] V →ₗ[ℂ] U)
    (b' : X' ⊗[ℂ] V →ₗ[ℂ] U) :
    LinearMap.comp (b ∘ₗ a.rTensor V)
        (LinearMap.adjoint (𝕜 := ℂ) (E := W ⊗[ℂ] V) (F := U) (b' ∘ₗ a'.rTensor V))
      = LinearMap.comp b (LinearMap.comp ((a ∘ₗ a'.adjoint).rTensor V)
          (LinearMap.adjoint (𝕜 := ℂ) (E := X' ⊗[ℂ] V) (F := U) b')) := by
  refine (comp_adj (W := W ⊗[ℂ] V) (Y := X ⊗[ℂ] V) (Y' := X' ⊗[ℂ] V) (U := U)
    b (a.rTensor V) b' (a'.rTensor V)).trans ?_
  have e : LinearMap.adjoint (𝕜 := ℂ) (E := W ⊗[ℂ] V) (F := X' ⊗[ℂ] V) (a'.rTensor V)
      = a'.adjoint.rTensor V := LinearMap.adjoint_rTensor _
  rw [e, LinearMap.rTensor_comp]

lemma right_pair (a : W →ₗ[ℂ] X) (a' : W →ₗ[ℂ] X') (b : V ⊗[ℂ] X →ₗ[ℂ] U)
    (b' : V ⊗[ℂ] X' →ₗ[ℂ] U) :
    LinearMap.comp (b ∘ₗ a.lTensor V)
        (LinearMap.adjoint (𝕜 := ℂ) (E := V ⊗[ℂ] W) (F := U) (b' ∘ₗ a'.lTensor V))
      = LinearMap.comp b (LinearMap.comp ((a ∘ₗ a'.adjoint).lTensor V)
          (LinearMap.adjoint (𝕜 := ℂ) (E := V ⊗[ℂ] X') (F := U) b')) := by
  refine (comp_adj (W := V ⊗[ℂ] W) (Y := V ⊗[ℂ] X) (Y' := V ⊗[ℂ] X') (U := U)
    b (a.lTensor V) b' (a'.lTensor V)).trans ?_
  have e : LinearMap.adjoint (𝕜 := ℂ) (E := V ⊗[ℂ] W) (F := V ⊗[ℂ] X') (a'.lTensor V)
      = a'.adjoint.lTensor V := LinearMap.adjoint_lTensor _
  rw [e, LinearMap.lTensor_comp]

end Pair

/-- Left trees of orthonormal couplings are orthonormal. The products between different
channels vanish by Schur's lemma (`hcross`). -/
theorem leftTrees_ortho (α : ∀ x, R x → V₁ ⊗[ℂ] V₂ →ₗ[ℂ] X x)
    (β : ∀ x, S x → X x ⊗[ℂ] V₃ →ₗ[ℂ] U) (hα : ∀ x, IsOrtho (α x)) (hβ : ∀ x, IsOrtho (β x))
    (hcross : ∀ x y, x ≠ y → ∀ r r', α x r ∘ₗ (α y r').adjoint = 0) :
    IsOrtho (W := (V₁ ⊗[ℂ] V₂) ⊗[ℂ] V₃) (X := U) (RacahGauge.leftTrees α β) := by
  rintro ⟨x, r, s⟩ ⟨y, r', s'⟩
  refine (left_pair (W := V₁ ⊗[ℂ] V₂) (V := V₃) (α x r) (α y r') (β x s) (β y s')).trans ?_
  by_cases hxy : x = y
  · subst hxy
    rw [hα x r r']
    by_cases hr : r = r'
    · subst hr
      rw [ite_eq_left rfl, LinearMap.rTensor_id, LinearMap.id_comp, hβ x s s']
      simp
    · simp [hr]
  · rw [hcross x y hxy]
    simp [hxy]

/-- Right trees of orthonormal couplings are orthonormal. -/
theorem rightTrees_ortho (γ : ∀ x, R x → V₂ ⊗[ℂ] V₃ →ₗ[ℂ] X x)
    (δ : ∀ x, S x → V₁ ⊗[ℂ] X x →ₗ[ℂ] U) (hγ : ∀ x, IsOrtho (γ x)) (hδ : ∀ x, IsOrtho (δ x))
    (hcross : ∀ x y, x ≠ y → ∀ r r', γ x r ∘ₗ (γ y r').adjoint = 0) :
    IsOrtho (W := (V₁ ⊗[ℂ] V₂) ⊗[ℂ] V₃) (X := U) (RacahGauge.rightTrees γ δ) := by
  rintro ⟨x, r, s⟩ ⟨y, r', s'⟩
  refine (comp_iso_adj (W := (V₁ ⊗[ℂ] V₂) ⊗[ℂ] V₃) (W' := V₁ ⊗[ℂ] (V₂ ⊗[ℂ] V₃)) (Y := U)
    (TensorProduct.assocIsometry ℂ V₁ V₂ V₃)
    (δ x s ∘ₗ (γ x r).lTensor V₁) (δ y s' ∘ₗ (γ y r').lTensor V₁)).trans ?_
  refine (right_pair (W := V₂ ⊗[ℂ] V₃) (V := V₁) (γ x r) (γ y r') (δ x s) (δ y s')).trans ?_
  by_cases hxy : x = y
  · subst hxy
    rw [hγ x r r']
    by_cases hr : r = r'
    · subst hr
      rw [ite_eq_left rfl, LinearMap.lTensor_id, LinearMap.id_comp, hδ x s s']
      simp
    · simp [hr]
  · rw [hcross x y hxy]
    simp [hxy]

end Trees

/-- **The 6j of orthonormal couplings is unitary**: `F Fᴴ = 1` and `Fᴴ F = 1`. -/
theorem sixj_unitary {W U ι κ : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
    [Nontrivial U] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {L : ι → W →ₗ[ℂ] U} {M : κ → W →ₗ[ℂ] U} (hL : IsOrtho L) (hM : IsOrtho M)
    {F : Matrix ι κ ℂ} {F' : Matrix κ ι ℂ} (h : RacahGauge.IsRecoup L M F) (h1 : F' * F = 1) :
    F * Fᴴ = 1 ∧ Fᴴ * F = 1 := by
  have a : F * Fᴴ = 1 := (gauge_unitary hM F).mp (h ▸ hL)
  refine ⟨a, ?_⟩
  have e : F' = Fᴴ := by
    calc F' = F' * (F * Fᴴ) := by rw [a, Matrix.mul_one]
      _ = Fᴴ := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  rw [← e, h1]

end Unitary
