import LeanFS.ExtForm

/-!
# Gram matrices and the normalization of fractional parentage, in any convention

An invariant bilinear form `γ` of a space with a complete set of couplings is a **real** matrix for each channel
(`IsGram`, `exists_gram`), invertible if `γ` is nondegenerate (`gram_invertible`). For the coupling of two
channels it is one number `ν` for each label.
* `cfp_adjoint` : `cᵀ M = ν M₀ a` for the coefficients `c` of `create` and `a` of `split`.
* `cfp_complete` : `∑ c a = k + 1`.
* `cfp_normalized` : `∑ ν⁻¹ c M₀⁻¹ cᵀ M = k + 1`, in any convention. `cfp_orthonormal` : for `M = M₀ = 1`.
-/

open TensorProduct exteriorPower Corep
open Su2Corep (left_inverse)

namespace Sys

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} [DecidableEq C] {X : C → Type*}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {L : C → C → C → Type*} [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)]
variable [∀ x y, Fintype (Σ z, L x y z)] (S : Sys τ L)
variable {φ : X S.o →ₗ[ℂ] ℂ} (hφ : S.IsUnit₀ φ)

include hφ in
/-- An invariant bilinear map of two channels, as an intertwiner to the trivial channel. -/
lemma lift_form {J J' : C} (γ : X J →ₗ[ℂ] X J' →ₗ[ℂ] ℂ)
    (hγ : ∀ g u w, γ ((τ J).op g u) ((τ J').op g w) = cj (anti g) (γ u w)) :
    ∃ f : X J ⊗[ℂ] X J' →ₗ[ℂ] X S.o, Comm ((τ J).tprod (τ J')) (τ S.o) f ∧ ∀ u w, φ (f (u ⊗ₜ w)) = γ u w := by
  have hinj : Function.Injective φ := (injective_iff_map_eq_zero φ).mpr hφ.2
  obtain ⟨v, hv⟩ := S.exists_v S.o
  let E := LinearEquiv.ofBijective φ ⟨hinj, fun z => ⟨(z / φ v) • v, by
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ fun h => hv (hφ.2 v h)]⟩⟩
  have hE : ∀ z, φ (E.symm z) = z := E.apply_symm_apply
  refine ⟨E.symm.toLinearMap ∘ₗ TensorProduct.lift γ, comm_of_tmul fun g u w => hinj ?_, fun u w => hE _⟩
  rw [hφ.1]
  exact (hE _).trans ((hγ g u w).trans (congrArg _ (hE _).symm))

variable {W : Type*} [AddCommGroup W] [Module ℂ W] {ω : Cor anti W} {γ : Bil W}
variable {R : C → Type*} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]

/-- `M` is the matrix of `γ` in the convention `D`. -/
def IsGram (φ : X S.o →ₗ[ℂ] ℂ) (γ : Bil W) (D : Decomp ω τ R) (M : ∀ J, Matrix (R J) (R J) ℝ) : Prop :=
  (∀ J r s u w, γ (D.b J r u) (D.b J s w) = M J r s * S.bil φ J u w) ∧
    ∀ J J', J ≠ J' → ∀ r s u w, γ (D.b J r u) (D.b J' s w) = 0

include hφ in
theorem exists_gram (hγ : Inv ω γ) (D : Decomp ω τ R) : ∃ M, S.IsGram φ γ D M := by
  have h : ∀ J J' (r : R J) (s : R J'), ∃ f : X J ⊗[ℂ] X J' →ₗ[ℂ] X S.o,
      Comm ((τ J).tprod (τ J')) (τ S.o) f ∧ ∀ u w, φ (f (u ⊗ₜ w)) = γ (D.b J r u) (D.b J' s w) := fun J J' r s =>
    S.lift_form hφ (γ.compl₁₂ (D.b J r) (D.b J' s)) fun g u w => by
      rw [LinearMap.compl₁₂_apply, D.hb, D.hb, hγ]; rfl
  choose f hf hfv using h
  choose M hM using fun J r s => S.form_unique _ (hf J J r s)
  exact ⟨M, fun J r s u w => (hfv J J r s u w).symm.trans ((congrArg φ (hM J r s _)).trans (map_smul φ _ _)),
    fun J J' hJ r s u w => (hfv J J' r s u w).symm.trans
      ((congrArg φ (LinearMap.congr_fun (S.form_zero hJ _ (hf J J' r s)) _)).trans (map_zero φ))⟩

variable {D : Decomp ω τ R} {M : ∀ J, Matrix (R J) (R J) ℝ}

lemma gram_left (hM : S.IsGram φ γ D M) (J : C) (s : R J) (y : W) (w : X J) :
    γ y (D.b J s w) = ∑ t, (M J t s : ℂ) * S.bil φ J (D.a J t y) w := by
  conv_lhs => rw [← D.complete y, map_sum, LinearMap.sum_apply]
  rw [sum_channel J _ fun i hi => hM.2 i.1 J hi i.2 s _ w]
  exact Finset.sum_congr rfl fun t _ => hM.1 J t s _ w

lemma gram_right (hM : S.IsGram φ γ D M) (J : C) (r : R J) (u : X J) (y : W) :
    γ (D.b J r u) y = ∑ t, (M J r t : ℂ) * S.bil φ J u (D.a J t y) := by
  conv_lhs => rw [← D.complete y, map_sum]
  rw [sum_channel J _ fun i hi => hM.2 J i.1 (Ne.symm hi) r i.2 u _]
  exact Finset.sum_congr rfl fun t _ => hM.1 J r t u _

/-- **The Gram matrix is invertible** in every channel. -/
theorem gram_invertible (hM : S.IsGram φ γ D M) (hn : Nondeg γ) (J : C) :
    ∃ Q : Matrix (R J) (R J) ℝ, M J * Q = 1 ∧ Q * M J = 1 := by
  obtain ⟨v, hv⟩ := S.exists_v J
  obtain ⟨Q, hQ⟩ := left_inverse (M J) fun c hc => by
    have hy : ∑ s, (c s : ℂ) • D.b J s v = 0 := hn _ fun x => by
      simp only [map_sum, map_smul, S.gram_left hM, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun t _ => ?_
      have ht := congrArg (fun r : ℝ => (r : ℂ)) (congrFun hc t)
      simp only [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, Pi.zero_apply,
        Complex.ofReal_zero] at ht
      refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_) ((Finset.sum_mul _ _ (S.bil φ J (D.a J t x) v)).symm.trans
        (by rw [ht, zero_mul]))
      ring
    funext r
    have e := congrArg (D.a J r) hy
    simp only [map_zero, map_sum, map_smul, D.orth] at e
    simpa [hv] using e
  exact ⟨Q, mul_eq_one_comm.mp hQ, hQ⟩

/-! ### Fractional parentage -/

variable {hg : IsGrading anti} {e : C} {k : ℕ}
variable {R' : C → Type*} [∀ x, Fintype (R' x)] [∀ x, DecidableEq (R' x)] [Fintype (Σ x, R' x)]
variable {D₀ : Decomp (extCor hg (τ e) k) τ R} {D₁ : Decomp (extCor hg (τ e) (k + 1)) τ R'}

/-- `a` are the coefficients of fractional parentage of `split`. -/
def IsSplit (D₀ : Decomp (extCor hg (τ e) k) τ R) (D₁ : Decomp (extCor hg (τ e) (k + 1)) τ R') (J₀ J : C)
    (p : L e J₀ J) (a : Matrix (R J₀) (R' J) ℝ) : Prop := ∀ r s w,
  (S.coup e J₀).a J p ((D₀.a J₀ r).lTensor (X e) (split (X e) k (D₁.b J s w))) = (a r s : ℂ) • w

theorem exists_split (D₀ : Decomp (extCor hg (τ e) k) τ R) (D₁ : Decomp (extCor hg (τ e) (k + 1)) τ R')
    (J₀ J : C) (p : L e J₀ J) : ∃ a, S.IsSplit D₀ D₁ J₀ J p a := by
  choose a ha using fun r s => S.real (Comm.comp ((S.coup e J₀).ha J p) (Comm.comp
    (comm_lTensor (τ e) (D₀.ha J₀ r)) (Comm.comp (comm_split k) (D₁.hb J s))))
  exact ⟨a, ha⟩

variable {S}

lemma IsCfp.apply {J₀ J : C} {p : L e J₀ J} {c : Matrix (R' J) (R J₀) ℝ} (hc : S.IsCfp D₀ D₁ J₀ J p c) (t : R' J)
    (r : R J₀) (x : X e ⊗[ℂ] X J₀) : D₁.a J t (create (X e) k ((D₀.b J₀ r).lTensor (X e) x))
      = (c t r : ℂ) • (S.coup e J₀).a J p x :=
  LinearMap.congr_fun (TensorProduct.ext' (g := D₁.a J t ∘ₗ create (X e) k ∘ₗ (D₀.b J₀ r).lTensor (X e))
    (h := (c t r : ℂ) • (S.coup e J₀).a J p) fun v u => hc t r v u) x

variable (S)

include S in
/-- Summation over couplings with at most one label. -/
lemma sum_label {J₀ J : C} (p : L e J₀ J) (f : L e J₀ J → ℂ) : ∑ q, f q = f p :=
  Finset.sum_eq_single p (fun q _ h => absurd (S.uniq q p) h) (by simp)

variable {M₀ : ∀ J, Matrix (R J) (R J) ℝ} {M₁ : ∀ J, Matrix (R' J) (R' J) ℝ}
variable {N : ∀ J₀ J, Matrix (L e J₀ J) (L e J₀ J) ℝ}

/-- **`create` and `split` in the couplings**: `cᵀ M = ν M₀ a`. -/
theorem cfp_adjoint (hM₀ : S.IsGram φ (extForm (S.bil φ e) k) D₀ M₀)
    (hM₁ : S.IsGram φ (extForm (S.bil φ e) (k + 1)) D₁ M₁) {J₀ J : C} (p : L e J₀ J)
    (hN : S.IsGram φ (tForm (S.bil φ e) (S.bil φ J₀)) (S.coup e J₀) (N J₀)) {c : Matrix (R' J) (R J₀) ℝ}
    {a : Matrix (R J₀) (R' J) ℝ} (hc : S.IsCfp D₀ D₁ J₀ J p c) (ha : S.IsSplit D₀ D₁ J₀ J p a) (hφ : S.IsUnit₀ φ) :
    c.transpose * M₁ J = N J₀ J p p • (M₀ J₀ * a) := by
  ext r s
  obtain ⟨u, w, hne⟩ : ∃ u w, S.bil φ J u w ≠ 0 := by
    by_contra! h
    exact S.form_ne J fun z w => hφ.2 _ (h z w)
  have hR : ∀ (x : X e ⊗[ℂ] X J₀) (y : X e ⊗[ℂ] ⋀[ℂ]^k (X e)),
      tForm (S.bil φ e) (extForm (S.bil φ e) k) ((D₀.b J₀ r).lTensor (X e) x) y
        = ∑ t, (M₀ J₀ r t : ℂ) * tForm (S.bil φ e) (S.bil φ J₀) x ((D₀.a J₀ t).lTensor (X e) y) := fun x y => by
    induction x using TensorProduct.inductionOn with
    | add x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz, mul_add, Finset.sum_add_distrib]
    | tmul v u =>
      induction y using TensorProduct.inductionOn with
      | add x z hx hz => simp only [map_add, hx, hz, mul_add, Finset.sum_add_distrib]
      | tmul v' z =>
        simp only [LinearMap.lTensor_tmul, tForm_tmul, S.gram_right hM₀, Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => by ring
  have key := create_adjoint (S.bil φ e) k ((D₀.b J₀ r).lTensor (X e) ((S.coup e J₀).b J p u)) (D₁.b J s w)
  rw [S.gram_left hM₁, hR] at key
  simp only [hc.apply, (S.coup e J₀).orth, S.gram_right hN, S.sum_label p, ha _ _ _, map_smul,
    LinearMap.smul_apply, smul_eq_mul, ite_true] at key
  have e2 : (∑ t, (M₁ J t s : ℂ) * c t r) * S.bil φ J u w
      = (∑ t, (M₀ J₀ r t : ℂ) * (N J₀ J p p * a t s)) * S.bil φ J u w := by
    rw [Finset.sum_mul, Finset.sum_mul]
    simpa only [mul_assoc] using key
  have e3 := mul_right_cancel₀ hne e2
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
  have e4 : ∑ t, M₁ J t s * c t r = ∑ t, M₀ J₀ r t * (N J₀ J p p * a t s) := by exact_mod_cast e3
  simpa only [Matrix.transpose_apply, mul_comm, mul_left_comm] using e4

/-- `∑ c a = k + 1`, over all parents. -/
theorem cfp_complete {J : C} {c : ∀ J₀, L e J₀ J → Matrix (R' J) (R J₀) ℝ}
    {a : ∀ J₀, L e J₀ J → Matrix (R J₀) (R' J) ℝ} (hc : ∀ J₀ p, S.IsCfp D₀ D₁ J₀ J p (c J₀ p))
    (ha : ∀ J₀ p, S.IsSplit D₀ D₁ J₀ J p (a J₀ p)) (t s : R' J) :
    ∑ i : Σ x, R x, ∑ p : L e i.1 J, c i.1 p t i.2 * a i.1 p i.2 s = if t = s then (k : ℝ) + 1 else 0 := by
  obtain ⟨w, hw⟩ := S.exists_v J
  have h0 : ∀ z : X e ⊗[ℂ] ⋀[ℂ]^k (X e),
      ∑ i : Σ x, R x, (D₀.b i.1 i.2).lTensor (X e) ((D₀.a i.1 i.2).lTensor (X e) z) = z := fun z => by
    induction z using TensorProduct.inductionOn with
    | add x z hx hz => simp only [map_add, Finset.sum_add_distrib, hx, hz]
    | tmul v z => simp only [LinearMap.lTensor_tmul, ← TensorProduct.tmul_sum, D₀.complete]
  have h1 : ∀ i : Σ x, R x, D₁.a J t (create (X e) k ((D₀.b i.1 i.2).lTensor (X e)
      ((D₀.a i.1 i.2).lTensor (X e) (split (X e) k (D₁.b J s w)))))
        = ((∑ p : L e i.1 J, c i.1 p t i.2 * a i.1 p i.2 s : ℝ) : ℂ) • w := fun i => by
    refine ((S.coup e i.1).expand S.distinct J (D₁.a J t ∘ₗ create (X e) k ∘ₗ (D₀.b i.1 i.2).lTensor (X e))
      (Comm.comp (D₁.ha J t) (Comm.comp (comm_create k) (comm_lTensor (τ e) (D₀.hb i.1 i.2)))) _).trans ?_
    rw [Complex.ofReal_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun p _ => (hc i.1 p).apply t i.2 _ |>.trans ?_
    rw [(S.coup e i.1).orth, ite_eq_left rfl, ha i.1 p, smul_smul, Complex.ofReal_mul]
  have key := congrArg (D₁.a J t) (create_split k (D₁.b J s w))
  rw [← h0 (split (X e) k (D₁.b J s w)), map_sum, map_sum, Finset.sum_congr rfl fun i _ => h1 i, ← Finset.sum_smul,
    map_smul, D₁.orth] at key
  have e2 := smul_left_injective ℂ hw (key.trans (show _ = (if t = s then (k : ℂ) + 1 else 0) • w by
    split_ifs <;> simp))
  split_ifs at e2 ⊢ <;> exact_mod_cast e2

/-- **The normalization of fractional parentage**, in any convention. -/
theorem cfp_normalized (hM₀ : S.IsGram φ (extForm (S.bil φ e) k) D₀ M₀)
    (hM₁ : S.IsGram φ (extForm (S.bil φ e) (k + 1)) D₁ M₁)
    (hN : ∀ J₀, S.IsGram φ (tForm (S.bil φ e) (S.bil φ J₀)) (S.coup e J₀) (N J₀)) (hφ : S.IsUnit₀ φ)
    {Q₀ : ∀ J, Matrix (R J) (R J) ℝ} (hQ : ∀ J, Q₀ J * M₀ J = 1) {J : C}
    {c : ∀ J₀, L e J₀ J → Matrix (R' J) (R J₀) ℝ} (hc : ∀ J₀ p, S.IsCfp D₀ D₁ J₀ J p (c J₀ p)) (t s : R' J) :
    ∑ i : Σ x, R x, ∑ p : L e i.1 J, (N i.1 J p p)⁻¹ *
      (c i.1 p t i.2 * (Q₀ i.1 * ((c i.1 p).transpose * M₁ J)) i.2 s) = if t = s then (k : ℝ) + 1 else 0 := by
  choose a ha using fun J₀ p => S.exists_split D₀ D₁ J₀ J p
  rw [← S.cfp_complete hc ha t s]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => ?_
  have hν : N i.1 J p p ≠ 0 := by
    have := S.fin e
    have := S.fin i.1
    obtain ⟨Q, hQ, -⟩ := S.gram_invertible (hN i.1) (tForm_nondeg (S.bil_nondeg hφ e) (S.bil_nondeg hφ i.1)) J
    intro h0
    have h := congrFun (congrFun hQ p) p
    rw [Matrix.mul_apply, Finset.sum_eq_single p (fun q _ h => absurd (S.uniq q p) h) (by simp), h0] at h
    simp at h
  rw [S.cfp_adjoint hM₀ hM₁ p (hN i.1) (hc i.1 p) (ha i.1 p) hφ, Matrix.mul_smul, ← Matrix.mul_assoc, hQ,
    Matrix.one_mul, Matrix.smul_apply, smul_eq_mul]
  field_simp

/-- **Orthonormal conventions**: the normalized coefficients `c / √(ν (k + 1))` have orthonormal rows. -/
theorem cfp_orthonormal (hM₀ : S.IsGram φ (extForm (S.bil φ e) k) D₀ fun _ => 1)
    (hM₁ : S.IsGram φ (extForm (S.bil φ e) (k + 1)) D₁ fun _ => 1)
    (hN : ∀ J₀, S.IsGram φ (tForm (S.bil φ e) (S.bil φ J₀)) (S.coup e J₀) (N J₀)) (hφ : S.IsUnit₀ φ)
    {J : C} {c : ∀ J₀, L e J₀ J → Matrix (R' J) (R J₀) ℝ} (hc : ∀ J₀ p, S.IsCfp D₀ D₁ J₀ J p (c J₀ p))
    (t s : R' J) : ∑ i : Σ x, R x, ∑ p : L e i.1 J, (N i.1 J p p)⁻¹ * (c i.1 p t i.2 * c i.1 p s i.2)
      = if t = s then (k : ℝ) + 1 else 0 := by
  simpa using S.cfp_normalized hM₀ hM₁ hN hφ (Q₀ := fun _ => 1) (fun _ => Matrix.one_mul _) hc t s

end Sys
