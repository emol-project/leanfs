import LeanFS.CParNine

/-!
# Time reversal and complex conjugation of the recoupling numbers (stage 179)

A complex system (`CMSys`, no antilinear element) describes a double group whose time reversal `T` was left out
(option (a)). `T` commutes with the group and is antilinear, so it maps a channel `y` onto a channel `x̄`
(`¹E ↔ ²E`, `F₁ ↔ F₂` for `T*`; `x̄ = x` for the others). This file says what that means for the numbers.

* `Decomp.conjT` : couplings carried by antilinear bijections `Φ : W → W'` and `θ x : X (σ x) → X x` that commute
  with the group: the maps `θ ∘ a ∘ Φ⁻¹`, `Φ ∘ b ∘ θ⁻¹` are again complex linear, and complete and orthogonal.
* `CMSys.conjS` : **the conjugate system** `S̄`: the channels `x` with the couplings of `σ x` carried by `θ`
  (`θ x ⊗ θ y` on the products).
* **`CMSys.conj_isRecL`, `conj_isRecW`, `conj_isSwap`** : **the numbers of `S̄` are the complex conjugates of
  those of `S`** (at the channels `σ x`); **`CMSys.conj_nine`** : so are the 9-Γ.
* **`TStar.csysTbar`**, **`TStar.nine_tr`** : for `T*`, time reversal of the spins gives `θ`; the 9-Γ of
  `x̄₁, …, ū` in the convention carried by `T` are the complex conjugates of those of `x₁, …, u`.
-/

open TensorProduct ComplexConjugate Corep

/-! ### Antilinear maps on tensor products -/

section Tens

variable {E E' F F' : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup E'] [Module ℂ E'] [AddCommGroup F]
  [Module ℂ F] [AddCommGroup F'] [Module ℂ F']

/-- `θ ⊗ θ'` for antilinear bijections. -/
noncomputable def tconj (f : E ≃ₛₗ[starRingEnd ℂ] E') (g : F ≃ₛₗ[starRingEnd ℂ] F') :
    E ⊗[ℂ] F →ₛₗ[starRingEnd ℂ] E' ⊗[ℂ] F' :=
  TensorProduct.map f.toLinearMap g.toLinearMap

/-- `θ⁻¹ ⊗ θ'⁻¹`. -/
noncomputable def tconjInv (f : E ≃ₛₗ[starRingEnd ℂ] E') (g : F ≃ₛₗ[starRingEnd ℂ] F') :
    E' ⊗[ℂ] F' →ₛₗ[starRingEnd ℂ] E ⊗[ℂ] F :=
  TensorProduct.map f.symm.toLinearMap g.symm.toLinearMap

lemma tconj_tmul (f : E ≃ₛₗ[starRingEnd ℂ] E') (g : F ≃ₛₗ[starRingEnd ℂ] F') (v : E) (w : F) :
    tconj f g (v ⊗ₜ w) = f v ⊗ₜ g w := rfl

lemma tconjInv_tmul (f : E ≃ₛₗ[starRingEnd ℂ] E') (g : F ≃ₛₗ[starRingEnd ℂ] F') (v : E') (w : F') :
    tconjInv f g (v ⊗ₜ w) = f.symm v ⊗ₜ g.symm w := rfl

lemma tconj_inv (f : E ≃ₛₗ[starRingEnd ℂ] E') (g : F ≃ₛₗ[starRingEnd ℂ] F') (t : E' ⊗[ℂ] F') :
    tconj f g (tconjInv f g t) = t := by
  induction t using TensorProduct.inductionOn with
  | tmul v w => rw [tconjInv_tmul, tconj_tmul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

lemma tconjInv_conj (f : E ≃ₛₗ[starRingEnd ℂ] E') (g : F ≃ₛₗ[starRingEnd ℂ] F') (t : E ⊗[ℂ] F) :
    tconjInv f g (tconj f g t) = t := by
  induction t using TensorProduct.inductionOn with
  | tmul v w => rw [tconj_tmul, tconjInv_tmul, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

end Tens

namespace Corep

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} {X : C → Type*} [∀ x, AddCommGroup (X x)]
  [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)} {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W']
  [Module ℂ W'] {ω : Cor anti W} {ω' : Cor anti W'}
  {R : C → Type*} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]

/-- **Couplings carried by antilinear bijections** commuting with the group. -/
noncomputable def Decomp.conjT (D : Decomp ω τ R) (σ : C ≃ C) (Φ : W →ₛₗ[starRingEnd ℂ] W')
    (Ψ : W' →ₛₗ[starRingEnd ℂ] W) (hΦΨ : ∀ t, Φ (Ψ t) = t) (hΨΦ : ∀ t, Ψ (Φ t) = t)
    (hΦ : ∀ g t, Φ (ω.op g t) = ω'.op g (Φ t)) (θ : ∀ x, X (σ x) ≃ₛₗ[starRingEnd ℂ] X x)
    (hθ : ∀ x g v, θ x ((τ (σ x)).op g v) = (τ x).op g (θ x v)) : Decomp ω' τ (fun x => R (σ x)) :=
  have hΨ : ∀ g t, Ψ (ω'.op g t) = ω.op g (Ψ t) := fun g t => by
    conv_lhs => rw [← hΦΨ t, ← hΦ, hΨΦ]
  have hθs : ∀ x g v, (θ x).symm ((τ x).op g v) = (τ (σ x)).op g ((θ x).symm v) := fun x g v => by
    conv_lhs => rw [← LinearEquiv.apply_symm_apply (θ x) v, ← hθ, LinearEquiv.symm_apply_apply]
  { a := fun x r =>
      { toFun := fun t => θ x (D.a (σ x) r (Ψ t))
        map_add' := fun s t => by rw [map_add, map_add, map_add]
        map_smul' := fun c t => by
          rw [Ψ.map_smulₛₗ, map_smul, LinearEquiv.map_smulₛₗ, Complex.conj_conj]
          rfl }
    b := fun x r =>
      { toFun := fun v => Φ (D.b (σ x) r ((θ x).symm v))
        map_add' := fun s t => by rw [map_add, map_add, map_add]
        map_smul' := fun c v => by
          rw [LinearEquiv.map_smulₛₗ, map_smul, Φ.map_smulₛₗ]
          change (starRingEnd ℂ) ((starRingEnd ℂ) c) • _ = _
          rw [Complex.conj_conj]
          rfl }
    ha := fun x r g t => by
      change θ x (D.a (σ x) r (Ψ (ω'.op g t))) = (τ x).op g (θ x (D.a (σ x) r (Ψ t)))
      rw [hΨ, D.ha, hθ]
    hb := fun x r g v => by
      change Φ (D.b (σ x) r ((θ x).symm ((τ x).op g v))) = ω'.op g (Φ (D.b (σ x) r ((θ x).symm v)))
      rw [hθs, D.hb, hΦ]
    complete := fun t => by
      have h := D.complete (Ψ t)
      have e : ∑ i : Σ x, R (σ x), Φ (D.b (σ i.1) i.2 ((θ i.1).symm (θ i.1 (D.a (σ i.1) i.2 (Ψ t))))) =
          Φ (∑ j : Σ x, R x, D.b j.1 j.2 (D.a j.1 j.2 (Ψ t))) := by
        rw [map_sum]
        exact Fintype.sum_equiv (Equiv.sigmaCongrLeft (β := R) σ) _ _ fun i => by
          rw [LinearEquiv.symm_apply_apply]
          rfl
      change ∑ i : Σ x, R (σ x), Φ (D.b (σ i.1) i.2 ((θ i.1).symm (θ i.1 (D.a (σ i.1) i.2 (Ψ t))))) = t
      rw [e, h, hΦΨ]
    orth := fun x r s v => by
      change θ x (D.a (σ x) r (Ψ (Φ (D.b (σ x) s ((θ x).symm v))))) = _
      rw [hΨΦ, D.orth]
      split_ifs
      · exact LinearEquiv.apply_symm_apply _ _
      · exact map_zero _ }

end Corep

/-! ### Antilinear maps and the canonical isomorphisms -/

section Canon

variable {E E' A A' B B' : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup E'] [Module ℂ E'] [AddCommGroup A]
  [Module ℂ A] [AddCommGroup A'] [Module ℂ A'] [AddCommGroup B] [Module ℂ B] [AddCommGroup B'] [Module ℂ B']

lemma lTensor_conj (g : E →ₛₗ[starRingEnd ℂ] E') (h : A →ₛₗ[starRingEnd ℂ] A') (k : B →ₛₗ[starRingEnd ℂ] B')
    (f : A →ₗ[ℂ] B) (f' : A' →ₗ[ℂ] B') (hf : ∀ a, f' (h a) = k (f a)) (s : E ⊗[ℂ] A) :
    f'.lTensor E' (TensorProduct.map g h s) = TensorProduct.map g k (f.lTensor E s) := by
  induction s using TensorProduct.inductionOn with
  | tmul e a => simp only [TensorProduct.map_tmul, LinearMap.lTensor_tmul, hf]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

lemma rTensor_conj (g : E →ₛₗ[starRingEnd ℂ] E') (h : A →ₛₗ[starRingEnd ℂ] A') (k : B →ₛₗ[starRingEnd ℂ] B')
    (f : A →ₗ[ℂ] B) (f' : A' →ₗ[ℂ] B') (hf : ∀ a, f' (h a) = k (f a)) (s : A ⊗[ℂ] E) :
    f'.rTensor E' (TensorProduct.map h g s) = TensorProduct.map k g (f.rTensor E s) := by
  induction s using TensorProduct.inductionOn with
  | tmul a e => simp only [TensorProduct.map_tmul, LinearMap.rTensor_tmul, hf]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

lemma assoc_symm_conj (g : E →ₛₗ[starRingEnd ℂ] E') (h : A →ₛₗ[starRingEnd ℂ] A') (k : B →ₛₗ[starRingEnd ℂ] B')
    (s : E ⊗[ℂ] (A ⊗[ℂ] B)) : (TensorProduct.assoc ℂ E' A' B').symm (TensorProduct.map g (TensorProduct.map h k) s) =
      TensorProduct.map (TensorProduct.map g h) k ((TensorProduct.assoc ℂ E A B).symm s) := by
  induction s using TensorProduct.inductionOn with
  | tmul e t =>
    induction t using TensorProduct.inductionOn with
    | tmul a b => simp only [TensorProduct.map_tmul, TensorProduct.assoc_symm_tmul]
    | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy, map_add, map_add]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

lemma assoc_conj (g : E →ₛₗ[starRingEnd ℂ] E') (h : A →ₛₗ[starRingEnd ℂ] A') (k : B →ₛₗ[starRingEnd ℂ] B')
    (s : (E ⊗[ℂ] A) ⊗[ℂ] B) : TensorProduct.assoc ℂ E' A' B' (TensorProduct.map (TensorProduct.map g h) k s) =
      TensorProduct.map g (TensorProduct.map h k) (TensorProduct.assoc ℂ E A B s) := by
  induction s using TensorProduct.inductionOn with
  | tmul t b =>
    induction t using TensorProduct.inductionOn with
    | tmul e a => simp only [TensorProduct.map_tmul, TensorProduct.assoc_tmul]
    | add x y hx hy => rw [TensorProduct.add_tmul, map_add, map_add, hx, hy, map_add, map_add]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

lemma comm_conj (g : E →ₛₗ[starRingEnd ℂ] E') (h : A →ₛₗ[starRingEnd ℂ] A') (s : E ⊗[ℂ] A) :
    TensorProduct.comm ℂ E' A' (TensorProduct.map g h s) = TensorProduct.map h g (TensorProduct.comm ℂ E A s) := by
  induction s using TensorProduct.inductionOn with
  | tmul e a => simp only [TensorProduct.map_tmul, TensorProduct.comm_tmul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- An equation `θ (A (θ⁻¹ v)) = c̄ v` for all `v` is `A u = c u` for all `u`. -/
lemma conj_scalar (θ : E ≃ₛₗ[starRingEnd ℂ] E') (F : E →ₗ[ℂ] E) (c : ℂ) :
    (∀ v, θ (F (θ.symm v)) = conj c • v) ↔ ∀ u, F u = c • u := by
  constructor
  · intro h u
    apply θ.injective
    have := h (θ u)
    rw [LinearEquiv.symm_apply_apply] at this
    rw [this, LinearEquiv.map_smulₛₗ]
  · intro h v
    rw [h, LinearEquiv.map_smulₛₗ, LinearEquiv.apply_symm_apply]

end Canon

/-! ### The conjugate system -/

/-- The labels of the conjugate system: those of `σ x, σ y → σ z`. -/
abbrev conjL {C : Type*} (σ : C ≃ C) (L : C → C → C → Type*) (x y z : C) : Type _ := L (σ x) (σ y) (σ z)

namespace CMSys

variable {G : Type*} [Group G] {anti : G → Bool}
variable {C : Type*} [DecidableEq C] {X : C → Type*} [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)]
  {τ : ∀ x, Cor anti (X x)}
variable {L : C → C → C → Type*} [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)]
  [∀ x y, Fintype (Σ z, L x y z)]

instance conjL_sigma (σ : C ≃ C) (x y : C) : Fintype (Σ z, conjL σ L x y z) :=
  relabelFintype (R := L (σ x) (σ y)) σ

variable (S : CMSys τ L) (σ : C ≃ C) (θ : ∀ x, X (σ x) ≃ₛₗ[starRingEnd ℂ] X x)
  (hθ : ∀ x g v, θ x ((τ (σ x)).op g v) = (τ x).op g (θ x v))

omit [DecidableEq C] in
include hθ in
lemma tconj_comm (x y : C) (g : G) (t : X (σ x) ⊗[ℂ] X (σ y)) :
    tconj (θ x) (θ y) (((τ (σ x)).tprod (τ (σ y))).op g t) = ((τ x).tprod (τ y)).op g (tconj (θ x) (θ y) t) := by
  induction t using TensorProduct.inductionOn with
  | tmul v w => rw [tprod_tmul, tconj_tmul, tconj_tmul, tprod_tmul, hθ, hθ]
  | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, map_add]

/-- **The conjugate system**: the couplings of `σ x, σ y` carried by `θ`. -/
noncomputable def conjS : CMSys τ (conjL σ L) where
  distinct := S.distinct
  scal := S.scal
  coup x y := (S.coup (σ x) (σ y)).conjT σ (tconj (θ x) (θ y)) (tconjInv (θ x) (θ y)) (tconj_inv _ _)
    (tconjInv_conj _ _) (tconj_comm σ θ hθ x y) θ hθ

lemma conj_a {x y z : C} (r : conjL σ L x y z) (t : X x ⊗[ℂ] X y) :
    ((S.conjS σ θ hθ).coup x y).a z r t = θ z ((S.coup (σ x) (σ y)).a (σ z) r (tconjInv (θ x) (θ y) t)) := rfl

lemma conj_b {x y z : C} (r : conjL σ L x y z) (v : X z) :
    ((S.conjS σ θ hθ).coup x y).b z r v = tconj (θ x) (θ y) ((S.coup (σ x) (σ y)).b (σ z) r ((θ z).symm v)) := rfl

lemma conj_a' {x y z : C} (r : conjL σ L x y z) (t : X (σ x) ⊗[ℂ] X (σ y)) :
    ((S.conjS σ θ hθ).coup x y).a z r (tconj (θ x) (θ y) t) = θ z ((S.coup (σ x) (σ y)).a (σ z) r t) := by
  rw [conj_a, tconjInv_conj]

/-- **The numbers `κ_L` of the conjugate system are complex conjugates.** -/
theorem conj_isRecL {e x y x' z₀ z : C} (p₁ : conjL σ L e x x') (q : conjL σ L x' y z) (p₀ : conjL σ L x y z₀)
    (p : conjL σ L e z₀ z) (κ : ℂ) : (S.conjS σ θ hθ).IsRecL p₁ q p₀ p (conj κ) ↔ S.IsRecL p₁ q p₀ p κ := by
  have key : ∀ v, ((S.conjS σ θ hθ).coup x' y).a z q ((((S.conjS σ θ hθ).coup e x).a x' p₁).rTensor (X y)
      ((TensorProduct.assoc ℂ (X e) (X x) (X y)).symm ((((S.conjS σ θ hθ).coup x y).b z₀ p₀).lTensor (X e)
        (((S.conjS σ θ hθ).coup e z₀).b z p v)))) =
      θ z ((S.coup (σ x') (σ y)).a (σ z) q (((S.coup (σ e) (σ x)).a (σ x') p₁).rTensor (X (σ y))
        ((TensorProduct.assoc ℂ _ _ _).symm (((S.coup (σ x) (σ y)).b (σ z₀) p₀).lTensor (X (σ e))
          ((S.coup (σ e) (σ z₀)).b (σ z) p ((θ z).symm v)))))) := fun v => by
    rw [conj_b]
    unfold tconj
    rw [lTensor_conj (θ e).toLinearMap (θ z₀).toLinearMap (TensorProduct.map (θ x).toLinearMap (θ y).toLinearMap)
      ((S.coup (σ x) (σ y)).b (σ z₀) p₀) (((S.conjS σ θ hθ).coup x y).b z₀ p₀)
      (fun a => by simp [conj_b, tconj]), assoc_symm_conj,
      rTensor_conj (θ y).toLinearMap (TensorProduct.map (θ e).toLinearMap (θ x).toLinearMap) (θ x').toLinearMap
      ((S.coup (σ e) (σ x)).a (σ x') p₁) (((S.conjS σ θ hθ).coup e x).a x' p₁)
      (fun a => conj_a' S σ θ hθ p₁ a)]
    exact conj_a' S σ θ hθ q _
  simp only [IsRecL, key]
  exact conj_scalar (θ z) (((S.coup (σ x') (σ y)).a (σ z) q) ∘ₗ (((S.coup (σ e) (σ x)).a (σ x') p₁).rTensor _) ∘ₗ
    (TensorProduct.assoc ℂ _ _ _).symm.toLinearMap ∘ₗ (((S.coup (σ x) (σ y)).b (σ z₀) p₀).lTensor _) ∘ₗ
    ((S.coup (σ e) (σ z₀)).b (σ z) p)) κ

/-- **The numbers `κ_W` of the conjugate system are complex conjugates.** -/
theorem conj_isRecW {e₁ e₂ π z₀ z₁ z : C} (l : conjL σ L e₁ e₂ π) (p' : conjL σ L e₂ z₀ z₁)
    (p : conjL σ L e₁ z₁ z) (q : conjL σ L π z₀ z) (w : ℂ) :
    (S.conjS σ θ hθ).IsRecW l p' p q (conj w) ↔ S.IsRecW l p' p q w := by
  have key : ∀ v, ((S.conjS σ θ hθ).coup e₁ z₁).a z p ((((S.conjS σ θ hθ).coup e₂ z₀).a z₁ p').lTensor (X e₁)
      (TensorProduct.assoc ℂ _ _ _ ((((S.conjS σ θ hθ).coup e₁ e₂).b π l).rTensor (X z₀)
        (((S.conjS σ θ hθ).coup π z₀).b z q v)))) =
      θ z ((S.coup (σ e₁) (σ z₁)).a (σ z) p (((S.coup (σ e₂) (σ z₀)).a (σ z₁) p').lTensor (X (σ e₁))
        (TensorProduct.assoc ℂ _ _ _ (((S.coup (σ e₁) (σ e₂)).b (σ π) l).rTensor (X (σ z₀))
          ((S.coup (σ π) (σ z₀)).b (σ z) q ((θ z).symm v)))))) := fun v => by
    rw [conj_b]
    unfold tconj
    rw [rTensor_conj (θ z₀).toLinearMap (θ π).toLinearMap (TensorProduct.map (θ e₁).toLinearMap (θ e₂).toLinearMap)
      ((S.coup (σ e₁) (σ e₂)).b (σ π) l) (((S.conjS σ θ hθ).coup e₁ e₂).b π l)
      (fun a => by simp [conj_b, tconj]), assoc_conj,
      lTensor_conj (θ e₁).toLinearMap (TensorProduct.map (θ e₂).toLinearMap (θ z₀).toLinearMap) (θ z₁).toLinearMap
      ((S.coup (σ e₂) (σ z₀)).a (σ z₁) p') (((S.conjS σ θ hθ).coup e₂ z₀).a z₁ p')
      (fun a => conj_a' S σ θ hθ p' a)]
    exact conj_a' S σ θ hθ p _
  simp only [IsRecW, key]
  exact conj_scalar (θ z) (((S.coup (σ e₁) (σ z₁)).a (σ z) p) ∘ₗ (((S.coup (σ e₂) (σ z₀)).a (σ z₁) p').lTensor _) ∘ₗ
    (TensorProduct.assoc ℂ _ _ _).toLinearMap ∘ₗ (((S.coup (σ e₁) (σ e₂)).b (σ π) l).rTensor _) ∘ₗ
    ((S.coup (σ π) (σ z₀)).b (σ z) q)) w

/-- **The exchanges of the conjugate system are complex conjugates.** -/
theorem conj_isSwap {x y z : C} (p : conjL σ L x y z) (q : conjL σ L y x z) (s : ℂ) :
    (S.conjS σ θ hθ).IsSwap p q (conj s) ↔ S.IsSwap p q s := by
  have key : ∀ v, ((S.conjS σ θ hθ).coup y x).a z q (TensorProduct.comm ℂ (X x) (X y)
      (((S.conjS σ θ hθ).coup x y).b z p v)) =
      θ z ((S.coup (σ y) (σ x)).a (σ z) q (TensorProduct.comm ℂ _ _ ((S.coup (σ x) (σ y)).b (σ z) p
        ((θ z).symm v)))) := fun v => by
    rw [conj_b]
    unfold tconj
    rw [comm_conj]
    exact conj_a' S σ θ hθ q _
  simp only [IsSwap, key]
  exact conj_scalar (θ z) (((S.coup (σ y) (σ x)).a (σ z) q) ∘ₗ (TensorProduct.comm ℂ _ _).toLinearMap ∘ₗ
    ((S.coup (σ x) (σ y)).b (σ z) p)) s

/-- **The 9-Γ of the conjugate system are the complex conjugates** of those of `S` at the channels `σ x`. -/
theorem conj_nine (e₁ e₂ e₃ e₄ u : C) {x z x' z' : C} (r : conjL σ L e₁ e₂ x) (s : conjL σ L e₃ e₄ z)
    (t : conjL σ L x z u) (r' : conjL σ L e₁ e₃ x') (s' : conjL σ L e₂ e₄ z') (t' : conjL σ L x' z' u) (ν : ℂ)
    (hν : ∀ w, (nine S.distinct (S.data9 (σ e₁) (σ e₂) (σ e₃) (σ e₄)) (σ u) ⟨σ x', r', σ z', s', t'⟩
      ⟨σ x, r, σ z, s, t⟩).1 w = ν • w) (v : X u) :
    (nine (S.conjS σ θ hθ).distinct ((S.conjS σ θ hθ).data9 e₁ e₂ e₃ e₄) u ⟨x', r', z', s', t'⟩
      ⟨x, r, z, s, t⟩).1 v = conj ν • v := by
  have h₁ := fun y (q : L (σ x) (σ e₃) y) (p : L y (σ e₄) (σ u)) => (S.exists_recL q p s t).choose_spec
  have hW := fun y (q : L (σ x) (σ e₃) y) w (l : L (σ e₂) (σ e₃) w) (m : L (σ e₁) w y) =>
    (S.exists_recW r l m q).choose_spec
  have hs := fun w (l : L (σ e₂) (σ e₃) w) (l' : L (σ e₃) (σ e₂) w) => (S.exists_swap l l').choose_spec
  have hκ := fun y (q' : L (σ x') (σ e₂) y) w (l' : L (σ e₃) (σ e₂) w) (m : L (σ e₁) w y) =>
    (S.exists_recL r' q' l' m).choose_spec
  have hW' := fun y (q' : L (σ x') (σ e₂) y) (p : L y (σ e₄) (σ u)) => (S.exists_recW q' s' t' p).choose_spec
  obtain ⟨w₀, hw₀⟩ := @exists_ne _ (S.distinct.1 (σ u)).1 (0 : X (σ u))
  have hS := S.nine_sum (σ u) r s t r' s' t' h₁ hW hs hκ hW' w₀
  rw [hν] at hS
  have hνS := smul_left_injective ℂ hw₀ hS
  rw [(S.conjS σ θ hθ).nine_sum u r s t r' s' t'
    (fun y q p => (conj_isRecL S σ θ hθ q p s t _).mpr (h₁ (σ y) q p))
    (fun y q w l m => (conj_isRecW S σ θ hθ r l m q _).mpr (hW (σ y) q (σ w) l m))
    (fun w l l' => (conj_isSwap S σ θ hθ l l' _).mpr (hs (σ w) l l'))
    (fun y q' w l' m => (conj_isRecL S σ θ hθ r' q' l' m _).mpr (hκ (σ y) q' (σ w) l' m))
    (fun y q' p => (conj_isRecW S σ θ hθ q' s' t' p _).mpr (hW' (σ y) q' p)) v]
  congr 1
  rw [hνS]
  simp only [map_sum, map_mul]
  refine Fintype.sum_equiv (Equiv.sigmaCongrLeft (β := fun y => L (σ x') (σ e₂) y) σ) _ _ fun b => ?_
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  exact Fintype.sum_equiv (Equiv.sigmaCongrLeft (β := fun w => L (σ e₂) (σ e₃) w) σ) _ _ fun j => rfl

end CMSys
namespace TStar

open Su2Corep SpinRestrict

/-! ### `T*`: time reversal of the spins -/

/-- Time reversal on spin `n/2`, an antilinear bijection. -/
noncomputable def trV (n : ℕ) : V n ≃ₛₗ[starRingEnd ℂ] V n where
  toFun := (spin n).op tr
  invFun := (spin n).op tr⁻¹
  map_add' := map_add _
  map_smul' c v := by rw [(spin n).semilinear]; rfl
  left_inv v := by
    show ((spin n).op tr⁻¹ * (spin n).op tr) v = v
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  right_inv v := by
    show ((spin n).op tr * (spin n).op tr⁻¹) v = v
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl

/-- **Time reversal commutes with `T*`.** -/
lemma trV_comm {n : ℕ} (g : Tstar) (v : V n) : trV n ((res n).op g v) = (res n).op g (trV n v) := by
  show ((spin n).op tr * (spin n).op (g.1, 1)) v = ((spin n).op (g.1, 1) * (spin n).op tr) v
  rw [← map_mul, ← map_mul]
  congr 2
  exact Prod.ext (by simp [tr]) (by simp [tr])

lemma ω_real : conj ω ≠ ω := fun h => by
  obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.mp h
  have h3 := ω_cube
  rw [hr] at h3
  have h3' : r ^ 3 = 1 := by exact_mod_cast h3
  have : r = 1 := by nlinarith [sq_nonneg (r + 1 / 2), sq_nonneg (r - 1)]
  exact ω_prim.ne_one (by norm_num) (by rw [hr, this]; simp)

lemma conj_ω : conj ω = ω ^ 2 := by
  have hc : conj ω ^ 2 + conj ω + 1 = 0 := by
    have := congrArg conj ω_sum
    simpa using this
  have hf : (conj ω - ω) * (conj ω - ω ^ 2) = 0 := by linear_combination hc - (conj ω) * ω_sum + ω_cube
  rcases mul_eq_zero.mp hf with h | h
  · exact absurd (sub_eq_zero.mp h) ω_real
  · exact sub_eq_zero.mp h

/-- **`χ̄ = χ²`.** -/
lemma conj_chi (g : Tstar) : conj (chi g) = chi g ^ 2 := by
  refine tstar_induction (P := fun g => conj (chi g) = chi g ^ 2) (by rw [chi_t2]; simp) (by rw [chi_t3, conj_ω])
    (by simp) (fun a b ha hb => by rw [map_mul, map_mul, ha, hb, mul_pow]) (fun a ha => by
      rw [chi_inv, map_inv₀, ha, inv_pow]) g

/-- Time reversal on the channels: `¹E ↔ ²E`, `F₁ ↔ F₂`. -/
def cbF : Ch → Ch
  | .a => .a
  | .e1 => .e2
  | .e2 => .e1
  | .t => .t
  | .s => .s
  | .f1 => .f2
  | .f2 => .f1

/-- `x ↦ x̄`, an involution. -/
def cbE : Ch ≃ Ch where
  toFun := cbF
  invFun := cbF
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

/-- Time reversal from `x̄` to `x`. -/
noncomputable def θT : ∀ x, XT (cbE x) ≃ₛₗ[starRingEnd ℂ] XT x
  | .a => trV 0
  | .e1 => trV 0
  | .e2 => trV 0
  | .t => trV 2
  | .s => trV 1
  | .f1 => trV 1
  | .f2 => trV 1

lemma tw_tr {n : ℕ} (k k' : ℕ) (hk : (2 * k) % 3 = k' % 3) (g : Tstar) (v : V n) :
    trV n ((twk noT_false chi k (res n)).op g v) = (twk noT_false chi k' (res n)).op g (trV n v) := by
  rw [twk_op, twk_op, LinearEquiv.map_smulₛₗ, map_pow, conj_chi, ← pow_mul, trV_comm, chi_pow3, hk, ← chi_pow3]

/-- **Time reversal maps the channel `x̄` onto `x`.** -/
lemma θT_comm (x : Ch) (g : Tstar) (v : XT (cbE x)) :
    θT x ((τT (cbE x)).op g v) = (τT x).op g (θT x v) := by
  cases x
  exacts [tw_tr 0 0 rfl g v, tw_tr 2 1 rfl g v, tw_tr 1 2 rfl g v, tw_tr 0 0 rfl g v, tw_tr 0 0 rfl g v,
    tw_tr 2 1 rfl g v, tw_tr 1 2 rfl g v]
/-- **The convention of `T*` carried by time reversal.** -/
noncomputable def csysTbar : CMSys τT (conjL cbE LT) := csysT.conjS cbE θT θT_comm

/-- **Time reversal conjugates the 9-Γ of `T*`**: in the convention carried by `T`, the 9-Γ of `x₁, …, u` are the
complex conjugates of those of `x̄₁, …, ū`. -/
theorem nine_tr (e₁ e₂ e₃ e₄ u : Ch) {x z x' z' : Ch} (r : conjL cbE LT e₁ e₂ x) (s : conjL cbE LT e₃ e₄ z)
    (t : conjL cbE LT x z u) (r' : conjL cbE LT e₁ e₃ x') (s' : conjL cbE LT e₂ e₄ z') (t' : conjL cbE LT x' z' u)
    (ν : ℂ) (hν : ∀ w, (nine csysT.distinct (csysT.data9 (cbE e₁) (cbE e₂) (cbE e₃) (cbE e₄)) (cbE u)
      ⟨cbE x', r', cbE z', s', t'⟩ ⟨cbE x, r, cbE z, s, t⟩).1 w = ν • w) (v : XT u) :
    (nine csysTbar.distinct (csysTbar.data9 e₁ e₂ e₃ e₄) u ⟨x', r', z', s', t'⟩ ⟨x, r, z, s, t⟩).1 v =
      conj ν • v :=
  csysT.conj_nine cbE θT θT_comm e₁ e₂ e₃ e₄ u r s t r' s' t' ν hν v

end TStar