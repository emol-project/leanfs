import LeanFS.RacahGauge
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RepresentationTheory.Maschke
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Schur's lemma: every convention for the couplings is a gauge of any other

`Decomp` is a complete set of couplings `W → X x` (label `r`) with partners `X x → W`.
* `Decomp.basis` : by Schur's lemma the couplings to `X x` are a basis of `Hom_G(W, X x)`.
* `Decomp.any_convention` : any other basis of couplings is `gauge u`, with `u` invertible.
* `Decomp.tree_expand`, `Decomp.tree_independent` : the left trees span and are independent.
* `Decomp.wigner_eckart` : existence and uniqueness of reduced matrix elements.
-/

open TensorProduct Matrix Representation

namespace SchurGauge

variable {K G : Type*} [Field K] [Group G]
variable {W : Type*} [AddCommGroup W] [Module K W]
variable {C : Type*} [Fintype C]
variable {X : C → Type*} [∀ x, AddCommGroup (X x)] [∀ x, Module K (X x)]

/-- A complete set of couplings from `W` to the channels `X x`, with multiplicity label
`r : R x`. Orthogonality between different channels is not assumed: it is Schur's lemma. -/
structure Decomp (ρ : Representation K G W) (τ : ∀ x, Representation K G (X x))
    (R : C → Type*) [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] where
  a : ∀ x, R x → IntertwiningMap ρ (τ x)
  b : ∀ x, R x → IntertwiningMap (τ x) ρ
  complete : ∀ w, ∑ x, ∑ r, b x r (a x r w) = w
  orth : ∀ x r s v, a x r (b x s v) = if r = s then v else 0

variable {ρ : Representation K G W} {τ : ∀ x, Representation K G (X x)}
variable {R : C → Type*} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)]

/-- Schur: an intertwiner of an irreducible representation with itself is a number. -/
theorem schur_scalar [IsAlgClosed K] {Y : Type*} [AddCommGroup Y] [Module K Y]
    [FiniteDimensional K Y] {σ : Representation K G Y} [IsIrreducible σ]
    (f : IntertwiningMap σ σ) : ∃ c : K, ∀ v, f v = c • v := by
  obtain ⟨c, hc⟩ := (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := σ)).2 f
  refine ⟨c, fun v => ?_⟩
  rw [← hc, Algebra.algebraMap_eq_smul_one]
  rfl

/-- Schur: no intertwiner between irreducible representations that are not equivalent. -/
theorem schur_zero {Y Z : Type*} [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z]
    {σ : Representation K G Y} {σ' : Representation K G Z} [IsIrreducible σ] [IsIrreducible σ']
    (h : IsEmpty (Representation.Equiv σ σ')) (f : IntertwiningMap σ σ') : f = 0 :=
  Subsingleton.elim _ _

namespace Decomp

variable (D : Decomp ρ τ R)

include D in
/-- Any coupling is a combination of the couplings of the set. -/
theorem expand [IsAlgClosed K] [∀ x, FiniteDimensional K (X x)] [∀ x, IsIrreducible (τ x)]
    (hne : ∀ x y, x ≠ y → IsEmpty (Representation.Equiv (τ x) (τ y))) (x : C)
    (f : IntertwiningMap ρ (τ x)) : ∃ c : R x → K, f = ∑ r, c r • D.a x r := by
  choose c hc using fun r => schur_scalar (f.comp (D.b x r))
  refine ⟨c, ?_⟩
  apply DFunLike.ext
  intro w
  have h0 : f w = ∑ y, ∑ r, f (D.b y r (D.a y r w)) := by
    conv_lhs => rw [← D.complete w]
    simp only [map_sum]
  rw [h0, Finset.sum_eq_single x, IntertwiningMap.sum_apply]
  · refine Finset.sum_congr rfl fun r _ => ?_
    exact hc r (D.a x r w)
  · intro y _ hy
    refine Finset.sum_eq_zero fun r _ => ?_
    have := schur_zero (hne y x hy) (f.comp (D.b y r))
    exact DFunLike.congr_fun this (D.a y r w)
  · simp

theorem independent (x : C) [Nontrivial (X x)] : LinearIndependent K (D.a x) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg s
  obtain ⟨v, hv⟩ := exists_ne (0 : X x)
  have h := DFunLike.congr_fun hg (D.b x s v)
  rw [IntertwiningMap.sum_apply] at h
  have h' : ∑ r, g r • D.a x r (D.b x s v) = 0 := h
  simp only [D.orth, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h'
  exact (smul_eq_zero.mp h').resolve_right hv

/-- The couplings to the channel `x` are a basis of `Hom_G(W, X x)`. -/
noncomputable def basis [IsAlgClosed K] [∀ x, FiniteDimensional K (X x)]
    [∀ x, IsIrreducible (τ x)] [∀ x, Nontrivial (X x)]
    (hne : ∀ x y, x ≠ y → IsEmpty (Representation.Equiv (τ x) (τ y))) (x : C) :
    Module.Basis (R x) K (IntertwiningMap ρ (τ x)) :=
  Module.Basis.mk (D.independent x) (by
    intro f _
    obtain ⟨c, rfl⟩ := D.expand hne x f
    exact Submodule.sum_mem _ fun r _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩))

/-- **Every convention is a gauge.** Any basis `α` of the couplings to `X x` is `gauge u` of
the given set, with `u` invertible; the gauge group is the whole `GL` of the multiplicity
space, no more and no less. -/
theorem any_convention [IsAlgClosed K] [∀ x, FiniteDimensional K (X x)]
    [∀ x, IsIrreducible (τ x)] [∀ x, Nontrivial (X x)]
    (hne : ∀ x y, x ≠ y → IsEmpty (Representation.Equiv (τ x) (τ y))) (x : C)
    (α : Module.Basis (R x) K (IntertwiningMap ρ (τ x))) :
    ∃ u u' : Matrix (R x) (R x) K, u' * u = 1 ∧ u * u' = 1 ∧
      ⇑α = RacahGauge.gauge u (D.a x) := by
  set β := D.basis hne x with hβ
  have hb : ⇑β = D.a x := Module.Basis.coe_mk _ _
  refine ⟨(β.toMatrix α)ᵀ, (α.toMatrix β)ᵀ, ?_, ?_, ?_⟩
  · rw [← Matrix.transpose_mul, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.transpose_one]
  · rw [← Matrix.transpose_mul, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.transpose_one]
  · funext r
    rw [← hb]
    simp only [RacahGauge.gauge, Matrix.transpose_apply]
    exact (Module.Basis.sum_toMatrix_smul_self β α r).symm

omit [Fintype C] in
/-- **Wigner–Eckart**: an operator `W → X x` that commutes with the group has unique reduced
matrix elements, one for each multiplicity label, in every convention `α`. -/
theorem wigner_eckart (x : C) (α : Module.Basis (R x) K (IntertwiningMap ρ (τ x)))
    (T : IntertwiningMap ρ (τ x)) : ∃! t : R x → K, T = ∑ r, t r • α r := by
  refine ⟨fun r => α.repr T r, (α.sum_repr T).symm, fun t ht => ?_⟩
  funext r
  simp only [ht, map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
    Module.Basis.repr_self, smul_eq_mul]
  simp [Finsupp.single_apply]

/-! ### Trees -/

variable {V₃ U : Type*} [AddCommGroup V₃] [Module K V₃] [AddCommGroup U] [Module K U]
variable {ρ₃ : Representation K G V₃} {σ : Representation K G U}
variable {S : C → Type*} [∀ x, Fintype (S x)]

/-- The left trees span all operators `W ⊗ V₃ → U` that commute with the group. -/
theorem tree_expand
    (β : ∀ x, Module.Basis (S x) K (IntertwiningMap ((τ x).tprod ρ₃) σ))
    (T : IntertwiningMap (ρ.tprod ρ₃) σ) : ∃ t : (Σ x, R x × S x) → K,
      T.toLinearMap = ∑ i : Σ x, R x × S x, t i •
        ((β i.1 i.2.2).toLinearMap ∘ₗ (D.a i.1 i.2.1).toLinearMap.rTensor V₃) := by
  have hI : ∀ x r, ∀ g, (T.toLinearMap ∘ₗ (D.b x r).toLinearMap.rTensor V₃) ∘ₗ
      ((τ x).tprod ρ₃) g = σ g ∘ₗ (T.toLinearMap ∘ₗ (D.b x r).toLinearMap.rTensor V₃) := by
    intro x r g
    apply TensorProduct.ext'
    intro v z
    have h1 := IntertwiningMap.isIntertwining _ _ (D.b x r) g v
    have h2 := IntertwiningMap.isIntertwining _ _ T g (D.b x r v ⊗ₜ z)
    simp only [Representation.tprod_apply, TensorProduct.map_tmul] at h2
    simp only [LinearMap.comp_apply, Representation.tprod_apply, TensorProduct.map_tmul,
      LinearMap.rTensor_tmul, IntertwiningMap.toLinearMap_apply]
    rw [h1, h2]
  let f : ∀ x, R x → IntertwiningMap ((τ x).tprod ρ₃) σ := fun x r =>
    ⟨T.toLinearMap ∘ₗ (D.b x r).toLinearMap.rTensor V₃, hI x r⟩
  refine ⟨fun i => (β i.1).repr (f i.1 i.2.1) i.2.2, ?_⟩
  apply TensorProduct.ext'
  intro w z
  have hf : ∀ x r (v : X x), T (D.b x r v ⊗ₜ z)
      = ∑ s, (β x).repr (f x r) s • β x s (v ⊗ₜ z) := by
    intro x r v
    have e := DFunLike.congr_fun ((β x).sum_repr (f x r)) (v ⊗ₜ[K] z)
    rw [IntertwiningMap.sum_apply] at e
    exact e.symm
  have hw : T.toLinearMap (w ⊗ₜ z) = ∑ x, ∑ r, T (D.b x r (D.a x r w) ⊗ₜ z) := by
    conv_lhs => rw [← D.complete w]
    simp only [TensorProduct.sum_tmul, map_sum, IntertwiningMap.toLinearMap_apply]
  rw [hw, LinearMap.sum_apply, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hf]
  rfl

/-- The left trees are linearly independent. Schur's lemma separates the channels. -/
theorem tree_independent [∀ x, IsIrreducible (τ x)]
    (hne : ∀ x y, x ≠ y → IsEmpty (Representation.Equiv (τ x) (τ y)))
    (β : ∀ x, Module.Basis (S x) K (IntertwiningMap ((τ x).tprod ρ₃) σ)) :
    LinearIndependent K (fun i : Σ x, R x × S x =>
      (β i.1 i.2.2).toLinearMap ∘ₗ (D.a i.1 i.2.1).toLinearMap.rTensor V₃) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg ⟨y, r', s'⟩
  have key : ∑ s, g ⟨y, (r', s)⟩ • β y s = 0 := by
    apply IntertwiningMap.ext
    apply TensorProduct.ext'
    intro v z
    have h := LinearMap.congr_fun hg (D.b y r' v ⊗ₜ z)
    rw [LinearMap.sum_apply, Fintype.sum_sigma, Finset.sum_eq_single y] at h
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single r'] at h
      · simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.rTensor_tmul,
          IntertwiningMap.toLinearMap_apply, D.orth, ite_true, LinearMap.zero_apply] at h
        rw [IntertwiningMap.toLinearMap_apply, IntertwiningMap.sum_apply]
        exact h
      · intro r _ hr
        refine Finset.sum_eq_zero fun s _ => ?_
        simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.rTensor_tmul,
          IntertwiningMap.toLinearMap_apply, D.orth, hr, ite_false, TensorProduct.zero_tmul,
          map_zero, smul_zero]
      · simp
    · intro x _ hx
      refine Finset.sum_eq_zero fun p _ => ?_
      have h0 : D.a x p.1 (D.b y r' v) = 0 :=
        DFunLike.congr_fun (schur_zero (hne y x (Ne.symm hx)) ((D.a x p.1).comp (D.b y r'))) v
      simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.rTensor_tmul,
        IntertwiningMap.toLinearMap_apply, h0, TensorProduct.zero_tmul, map_zero, smul_zero]
    · simp
  exact Fintype.linearIndependent_iff.mp (β y).linearIndependent _ key s'

end Decomp

/-! ### Existence for finite groups (Maschke) -/

open scoped MonoidAlgebra

/-- For any group and any semisimple `W`, a complete set of couplings exists, as soon as the list
`X x` contains every irreducible constituent of `W`. -/
theorem exists_decomp_of_semisimple [DecidableEq C] [IsSemisimpleModule K[G] ρ.asModule]
    [FiniteDimensional K W]
    (hall : ∀ m : Submodule K[G] ρ.asModule, IsSimpleModule K[G] m →
      ∃ x, Nonempty (m ≃ₗ[K[G]] (τ x).asModule)) :
    ∃ (n : ℕ) (cls : Fin n → C), Nonempty (Decomp ρ τ (fun x => {i : Fin n // cls i = x})) := by
  classical
  have : Module.Finite K ρ.asModule := inferInstanceAs (Module.Finite K W)
  have : Module.Finite K[G] ρ.asModule := Module.Finite.of_restrictScalars_finite K K[G] _
  obtain ⟨n, S, e, hS⟩ :=
    IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp K[G] ρ.asModule
  choose cls hcls using fun i => hall (S i) (hS i)
  have E : ∀ x (i : {i : Fin n // cls i = x}), Nonempty (S i ≃ₗ[K[G]] (τ x).asModule) := by
    rintro x ⟨i, rfl⟩
    exact hcls i
  let ε : ∀ x (i : {i : Fin n // cls i = x}), S i ≃ₗ[K[G]] (τ x).asModule :=
    fun x i => (E x i).some
  let A : ∀ x (i : {i : Fin n // cls i = x}), ρ.asModule →ₗ[K[G]] (τ x).asModule := fun x i =>
    (ε x i).toLinearMap ∘ₗ DFinsupp.lapply i.1 ∘ₗ e.toLinearMap
  let B : ∀ x (i : {i : Fin n // cls i = x}), (τ x).asModule →ₗ[K[G]] ρ.asModule := fun x i =>
    e.symm.toLinearMap ∘ₗ DFinsupp.lsingle i.1 ∘ₗ (ε x i).symm.toLinearMap
  have hcomp : ∀ w : ρ.asModule, ∑ x, ∑ i, B x i (A x i w) = w := by
    intro w
    have h1 : ∀ x i, B x i (A x i w) = e.symm (DFinsupp.single i.1 (e w i.1)) := by
      intro x i
      simp [A, B]
    simp only [h1]
    rw [← Fintype.sum_sigma (fun p : Σ x, {i : Fin n // cls i = x} =>
      e.symm (DFinsupp.single p.2.1 (e w p.2.1)))]
    refine (Fintype.sum_equiv (Equiv.sigmaFiberEquiv cls) _
      (fun i => e.symm (DFinsupp.single i (e w i))) (fun p => rfl)).trans ?_
    rw [← map_sum]
    have h2 : ∑ i, DFinsupp.single i (e w i) = e w := by
      ext1 j
      simp [DFinsupp.finsetSum_apply, DFinsupp.single_apply]
    rw [h2, LinearEquiv.symm_apply_apply]
  have horth : ∀ x i j v, A x i (B x j v) = if i = j then v else 0 := by
    intro x i j v
    by_cases h : i = j
    · subst h
      simp [A, B]
    · have h' : j.1 ≠ i.1 := fun q => h (Subtype.ext q.symm)
      simp [A, B, h, DFinsupp.single_eq_of_ne (Ne.symm h')]
  exact ⟨n, cls, ⟨{
    a := fun x i => (IntertwiningMap.equivLinearMapAsModule ρ (τ x)).symm (A x i)
    b := fun x i => (IntertwiningMap.equivLinearMapAsModule (τ x) ρ).symm (B x i)
    complete := hcomp
    orth := horth }⟩⟩

/-- Finite groups whose order is not zero in `K` (Maschke). -/
theorem exists_decomp [DecidableEq C] [Finite G] [NeZero (Nat.card G : K)] [FiniteDimensional K W]
    (hall : ∀ m : Submodule K[G] ρ.asModule, IsSimpleModule K[G] m →
      ∃ x, Nonempty (m ≃ₗ[K[G]] (τ x).asModule)) :
    ∃ (n : ℕ) (cls : Fin n → C), Nonempty (Decomp ρ τ (fun x => {i : Fin n // cls i = x})) :=
  have : IsSemisimpleModule K[G] ρ.asModule := inferInstance
  exists_decomp_of_semisimple hall

end SchurGauge
