import LeanFS.SchurGauge

/-!
# Existence and invertibility of the 6j

Both the left trees `(V₁ V₂) V₃` and the right trees `V₁ (V₂ V₃)` are bases of the intertwiners
`V₁ ⊗ V₂ ⊗ V₃ → U`. Hence the recoupling matrix exists, is unique and invertible.
-/

open TensorProduct Matrix Representation

namespace SchurGauge

variable {K G : Type*} [Field K] [Group G]
variable {C : Type*} [Fintype C]
variable {X : C → Type*} [∀ x, AddCommGroup (X x)] [∀ x, Module K (X x)]
variable {τ : ∀ x, Representation K G (X x)}
variable {R : C → Type*} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)]

section Right

variable {W V₁ U : Type*} [AddCommGroup W] [Module K W] [AddCommGroup V₁] [Module K V₁]
variable [AddCommGroup U] [Module K U]
variable {ρ : Representation K G W} {ρ₁ : Representation K G V₁} {σ : Representation K G U}
variable {S : C → Type*} [∀ x, Fintype (S x)]
variable (D : Decomp ρ τ R)

/-- The right trees span the intertwiners `V₁ ⊗ W → U`. -/
theorem Decomp.rtree_expand
    (δ : ∀ x, Module.Basis (S x) K (IntertwiningMap (ρ₁.tprod (τ x)) σ))
    (T : IntertwiningMap (ρ₁.tprod ρ) σ) : ∃ t : (Σ x, R x × S x) → K,
      T.toLinearMap = ∑ i : Σ x, R x × S x, t i •
        ((δ i.1 i.2.2).toLinearMap ∘ₗ (D.a i.1 i.2.1).toLinearMap.lTensor V₁) := by
  have hI : ∀ x r, ∀ g, (T.toLinearMap ∘ₗ (D.b x r).toLinearMap.lTensor V₁) ∘ₗ
      (ρ₁.tprod (τ x)) g = σ g ∘ₗ (T.toLinearMap ∘ₗ (D.b x r).toLinearMap.lTensor V₁) := by
    intro x r g
    apply TensorProduct.ext'
    intro z v
    have h1 := IntertwiningMap.isIntertwining _ _ (D.b x r) g v
    have h2 := IntertwiningMap.isIntertwining _ _ T g (z ⊗ₜ D.b x r v)
    simp only [Representation.tprod_apply, TensorProduct.map_tmul] at h2
    simp only [LinearMap.comp_apply, Representation.tprod_apply, TensorProduct.map_tmul,
      LinearMap.lTensor_tmul, IntertwiningMap.toLinearMap_apply]
    rw [h1, h2]
  let f : ∀ x, R x → IntertwiningMap (ρ₁.tprod (τ x)) σ := fun x r =>
    ⟨T.toLinearMap ∘ₗ (D.b x r).toLinearMap.lTensor V₁, hI x r⟩
  refine ⟨fun i => (δ i.1).repr (f i.1 i.2.1) i.2.2, ?_⟩
  apply TensorProduct.ext'
  intro z w
  have hf : ∀ x r (v : X x), T (z ⊗ₜ D.b x r v)
      = ∑ s, (δ x).repr (f x r) s • δ x s (z ⊗ₜ v) := by
    intro x r v
    have e := DFunLike.congr_fun ((δ x).sum_repr (f x r)) (z ⊗ₜ[K] v)
    rw [IntertwiningMap.sum_apply] at e
    exact e.symm
  have hw : T.toLinearMap (z ⊗ₜ w) = ∑ x, ∑ r, T (z ⊗ₜ D.b x r (D.a x r w)) := by
    conv_lhs => rw [← D.complete w]
    simp only [TensorProduct.tmul_sum, map_sum, IntertwiningMap.toLinearMap_apply]
  rw [hw, LinearMap.sum_apply, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hf]
  rfl

theorem Decomp.rtree_independent [∀ x, IsIrreducible (τ x)]
    (hne : ∀ x y, x ≠ y → IsEmpty (Representation.Equiv (τ x) (τ y)))
    (δ : ∀ x, Module.Basis (S x) K (IntertwiningMap (ρ₁.tprod (τ x)) σ)) :
    LinearIndependent K (fun i : Σ x, R x × S x =>
      (δ i.1 i.2.2).toLinearMap ∘ₗ (D.a i.1 i.2.1).toLinearMap.lTensor V₁) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg ⟨y, r', s'⟩
  have key : ∑ s, g ⟨y, (r', s)⟩ • δ y s = 0 := by
    apply IntertwiningMap.ext
    apply TensorProduct.ext'
    intro z v
    have h := LinearMap.congr_fun hg (z ⊗ₜ D.b y r' v)
    rw [LinearMap.sum_apply, Fintype.sum_sigma, Finset.sum_eq_single y] at h
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single r'] at h
      · simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.lTensor_tmul,
          IntertwiningMap.toLinearMap_apply, D.orth, ite_true, LinearMap.zero_apply] at h
        rw [IntertwiningMap.toLinearMap_apply, IntertwiningMap.sum_apply]
        exact h
      · intro r _ hr
        refine Finset.sum_eq_zero fun s _ => ?_
        simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.lTensor_tmul,
          IntertwiningMap.toLinearMap_apply, D.orth, hr, ite_false, TensorProduct.tmul_zero,
          map_zero, smul_zero]
      · simp
    · intro x _ hx
      refine Finset.sum_eq_zero fun p _ => ?_
      have h0 : D.a x p.1 (D.b y r' v) = 0 :=
        DFunLike.congr_fun (schur_zero (hne y x (Ne.symm hx)) ((D.a x p.1).comp (D.b y r'))) v
      simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.lTensor_tmul,
        IntertwiningMap.toLinearMap_apply, h0, TensorProduct.tmul_zero, map_zero, smul_zero]
    · simp
  exact Fintype.linearIndependent_iff.mp (δ y).linearIndependent _ key s'

end Right

/-! ### The 6j -/

lemma gauge_inj {V α β : Type*} [AddCommGroup V] [Module K V] [Fintype β] {N : β → V}
    (hN : LinearIndependent K N) {A B : Matrix α β K}
    (h : RacahGauge.gauge A N = RacahGauge.gauge B N) : A = B := by
  ext i j
  have e : ∑ k, (A i k - B i k) • N k = 0 := by
    have := congrFun h i
    simp only [RacahGauge.gauge] at this
    simp only [sub_smul, Finset.sum_sub_distrib, this, sub_self]
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hN _ e j)

lemma gauge_one {V β : Type*} [AddCommGroup V] [Module K V] [Fintype β] [DecidableEq β]
    (N : β → V) : RacahGauge.gauge (1 : Matrix β β K) N = N := by
  ext i
  simp [RacahGauge.gauge, Matrix.one_apply, ite_smul]

/-- Two independent families that expand in each other are related by a unique invertible
matrix. -/
theorem recoup_of_expand {V ι κ : Type*} [AddCommGroup V] [Module K V] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {L : ι → V} {M : κ → V} (hL : LinearIndependent K L)
    (hM : LinearIndependent K M) (h1 : ∀ i, ∃ t : κ → K, L i = ∑ j, t j • M j)
    (h2 : ∀ j, ∃ t : ι → K, M j = ∑ i, t i • L i) :
    ∃ (F : Matrix ι κ K) (F' : Matrix κ ι K), RacahGauge.IsRecoup L M F ∧
      RacahGauge.IsRecoup M L F' ∧ F * F' = 1 ∧ F' * F = 1 ∧
      ∀ F₂, RacahGauge.IsRecoup L M F₂ → F₂ = F := by
  choose F hF using h1
  choose F' hF' using h2
  have eF : L = RacahGauge.gauge (Matrix.of F) M := funext hF
  have eF' : M = RacahGauge.gauge (Matrix.of F') L := funext hF'
  refine ⟨Matrix.of F, Matrix.of F', eF, eF', ?_, ?_, ?_⟩
  · apply gauge_inj hL
    rw [← RacahGauge.gauge_mul, ← eF', ← eF, gauge_one]
  · apply gauge_inj hM
    rw [← RacahGauge.gauge_mul, ← eF, ← eF', gauge_one]
  · intro F₂ h₂
    exact gauge_inj hM (h₂.symm.trans eF)

variable {V₁ V₂ V₃ U : Type*} [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
variable [AddCommGroup V₃] [Module K V₃] [AddCommGroup U] [Module K U]
variable {ρ₁ : Representation K G V₁} {ρ₂ : Representation K G V₂} {ρ₃ : Representation K G V₃}
variable {σ : Representation K G U}
variable [DecidableEq C] {S : C → Type*} [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]
variable {R' S' : C → Type*} [∀ x, Fintype (R' x)] [∀ x, DecidableEq (R' x)] [∀ x, Fintype (S' x)]
variable [∀ x, DecidableEq (S' x)]

/-- **The 6j exists, is unique and is invertible**, for complete couplings of `V₁ V₂` and
`V₂ V₃` and any bases of the second couplings. -/
theorem sixj_exists [∀ x, IsIrreducible (τ x)]
    (hne : ∀ x y, x ≠ y → IsEmpty (Representation.Equiv (τ x) (τ y)))
    (D : Decomp (ρ₁.tprod ρ₂) τ R) (D' : Decomp (ρ₂.tprod ρ₃) τ R')
    (β : ∀ x, Module.Basis (S x) K (IntertwiningMap ((τ x).tprod ρ₃) σ))
    (δ : ∀ x, Module.Basis (S' x) K (IntertwiningMap (ρ₁.tprod (τ x)) σ)) :
    ∃ (F : Matrix (Σ x, R x × S x) (Σ x, R' x × S' x) K)
      (F' : Matrix (Σ x, R' x × S' x) (Σ x, R x × S x) K),
      RacahGauge.IsRecoup
        (RacahGauge.leftTrees (fun x r => (D.a x r).toLinearMap) (fun x s => (β x s).toLinearMap))
        (RacahGauge.rightTrees (fun x r => (D'.a x r).toLinearMap) (fun x s => (δ x s).toLinearMap))
        F ∧ F * F' = 1 ∧ F' * F = 1 ∧
      ∀ F₂, RacahGauge.IsRecoup
        (RacahGauge.leftTrees (fun x r => (D.a x r).toLinearMap) (fun x s => (β x s).toLinearMap))
        (RacahGauge.rightTrees (fun x r => (D'.a x r).toLinearMap) (fun x s => (δ x s).toLinearMap))
        F₂ → F₂ = F := by
  set as := TensorProduct.assoc K V₁ V₂ V₃ with has
  set L := RacahGauge.leftTrees (fun x r => (D.a x r).toLinearMap)
    (fun x s => (β x s).toLinearMap) with hLdef
  set M := RacahGauge.rightTrees (fun x r => (D'.a x r).toLinearMap)
    (fun x s => (δ x s).toLinearMap) with hMdef
  let M₀ : (Σ x, R' x × S' x) → (V₁ ⊗[K] (V₂ ⊗[K] V₃) →ₗ[K] U) := fun i =>
    (δ i.1 i.2.2).toLinearMap ∘ₗ (D'.a i.1 i.2.1).toLinearMap.lTensor V₁
  have hM0 : ∀ i, M i = M₀ i ∘ₗ as.toLinearMap := fun i => rfl
  -- associativity commutes with the group
  have hass : ∀ g t, as (((ρ₁.tprod ρ₂).tprod ρ₃) g t) = (ρ₁.tprod (ρ₂.tprod ρ₃)) g (as t) := by
    intro g
    have : as.toLinearMap ∘ₗ ((ρ₁.tprod ρ₂).tprod ρ₃) g
        = (ρ₁.tprod (ρ₂.tprod ρ₃)) g ∘ₗ as.toLinearMap := by
      apply TensorProduct.ext_threefold
      intro x y z
      rfl
    exact fun t => LinearMap.congr_fun this t
  have hL : LinearIndependent K L := D.tree_independent hne β
  have hMi : LinearIndependent K M := by
    have h0 : LinearIndependent K M₀ := D'.rtree_independent hne δ
    rw [Fintype.linearIndependent_iff] at h0 ⊢
    intro g hg
    refine h0 g ?_
    refine LinearMap.ext fun t => ?_
    have := LinearMap.congr_fun hg (as.symm t)
    simpa [LinearMap.sum_apply, hM0] using this
  refine (recoup_of_expand hL hMi ?_ ?_).imp fun F h => h.imp fun F' h => ⟨h.1, h.2.2.1, h.2.2.2⟩
  · -- each left tree is an intertwiner, so it expands in the right trees
    intro i
    have hi : ∀ g, L i ∘ₗ ((ρ₁.tprod ρ₂).tprod ρ₃) g = σ g ∘ₗ L i :=
      RacahGauge.leftTree_intertwiner ρ₁ ρ₂ ρ₃ σ (τ i.1)
        (fun g => (D.a i.1 i.2.1).isIntertwining' g) (fun g => (β i.1 i.2.2).isIntertwining' g)
    let T : IntertwiningMap (ρ₁.tprod (ρ₂.tprod ρ₃)) σ :=
      ⟨L i ∘ₗ as.symm.toLinearMap, fun g => by
        refine LinearMap.ext fun t => ?_
        obtain ⟨s, rfl⟩ := as.surjective t
        change L i (as.symm ((ρ₁.tprod (ρ₂.tprod ρ₃)) g (as s))) = σ g (L i (as.symm (as s)))
        rw [← hass, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
        exact LinearMap.congr_fun (hi g) s⟩
    obtain ⟨t, ht⟩ := D'.rtree_expand δ T
    refine ⟨t, ?_⟩
    refine LinearMap.ext fun s => ?_
    have := LinearMap.congr_fun ht (as s)
    have e : T.toLinearMap (as s) = L i s := by
      change L i (as.symm (as s)) = L i s
      rw [LinearEquiv.symm_apply_apply]
    rw [e] at this
    rw [this, LinearMap.sum_apply, LinearMap.sum_apply]
    rfl
  · intro j
    have hj : ∀ g, M j ∘ₗ ((ρ₁.tprod ρ₂).tprod ρ₃) g = σ g ∘ₗ M j :=
      RacahGauge.rightTree_intertwiner ρ₁ ρ₂ ρ₃ σ (τ j.1)
        (fun g => (D'.a j.1 j.2.1).isIntertwining' g) (fun g => (δ j.1 j.2.2).isIntertwining' g)
    obtain ⟨t, ht⟩ := D.tree_expand β ⟨M j, hj⟩
    exact ⟨t, ht⟩

end SchurGauge
