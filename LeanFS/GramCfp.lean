import LeanFS.GramMult

/-!
# Fractional parentage with multiplicity

No `Sys`: the couplings of an orbital `E` with a channel `X J₀` are any complete set `P J₀`, with multiplicity (the
labels `L J₀ J` of `J` in `E ⊗ X J₀` may be many). The forms `βc J` of the channels are any bilinear forms.
* `IsGramM` : the matrices of a form in a convention; `IsCfpM`, `IsSplitM` : the coefficients of `create` and
  `split`, now with a label `p` of the coupling; `exists_cfpM`, `exists_splitM` : real, if `D = ℝ`.
* **`cfpM_adjoint`** : `c_pᵀ M₁ = ∑_q N_pq M₀ a_q`; the norm `ν` of `Gram` becomes the Gram matrix `N` of the
  couplings.
* `cfpM_complete` : `∑ c a = k + 1`.
* **`cfpM_normalized`** : `∑_(q, p) (N⁻¹)_qp c_q M₀⁻¹ c_pᵀ M₁ = k + 1`, in any convention.
-/

open TensorProduct exteriorPower

namespace Corep

variable {G : Type*} [Group G] {anti : G → Bool} {hg : IsGrading anti}
variable {C : Type*} {X : C → Type*} [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {E : Type*} [AddCommGroup E] [Module ℂ E] {ρ : Cor anti E}
variable {R : C → Type*} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]

section Gram

variable {W : Type*} [AddCommGroup W] [Module ℂ W] {ω : Cor anti W}

/-- `M` is the matrix of `γ` in the convention `D`, for the forms `βc` of the channels. -/
def IsGramM (βc : ∀ J, Bil (X J)) (γ : Bil W) (D : Decomp ω τ R) (M : ∀ J, Matrix (R J) (R J) ℝ) : Prop :=
  (∀ J r s u w, γ (D.b J r u) (D.b J s w) = M J r s * βc J u w) ∧
    ∀ J J', J ≠ J' → ∀ r s u w, γ (D.b J r u) (D.b J' s w) = 0

variable {βc : ∀ J, Bil (X J)} {γ : Bil W} {D : Decomp ω τ R} {M : ∀ J, Matrix (R J) (R J) ℝ}

lemma gramM_left (hM : IsGramM βc γ D M) (J : C) (s : R J) (y : W) (w : X J) :
    γ y (D.b J s w) = ∑ t, (M J t s : ℂ) * βc J (D.a J t y) w := by
  conv_lhs => rw [← D.complete y, map_sum, LinearMap.sum_apply]
  rw [sum_channel J _ fun i hi => hM.2 i.1 J hi i.2 s _ w]
  exact Finset.sum_congr rfl fun t _ => hM.1 J t s _ w

lemma gramM_right (hM : IsGramM βc γ D M) (J : C) (r : R J) (u : X J) (y : W) :
    γ (D.b J r u) y = ∑ t, (M J r t : ℂ) * βc J u (D.a J t y) := by
  conv_lhs => rw [← D.complete y, map_sum]
  rw [sum_channel J _ fun i hi => hM.2 J i.1 (Ne.symm hi) r i.2 u _]
  exact Finset.sum_congr rfl fun t _ => hM.1 J r t u _

end Gram

variable {k : ℕ} {R' : C → Type*} [∀ x, Fintype (R' x)] [∀ x, DecidableEq (R' x)] [Fintype (Σ x, R' x)]
variable {L : C → C → Type*} [∀ x y, Fintype (L x y)] [∀ x y, DecidableEq (L x y)] [∀ x, Fintype (Σ y, L x y)]
variable (P : ∀ J₀, Decomp (ρ.tprod (τ J₀)) τ (L J₀))
variable (D₀ : Decomp (extCor hg ρ k) τ R) (D₁ : Decomp (extCor hg ρ (k + 1)) τ R')

/-- `c` are the coefficients of fractional parentage of `create`, with the label `p` of the coupling. -/
def IsCfpM (J₀ J : C) (c : L J₀ J → Matrix (R' J) (R J₀) ℝ) : Prop :=
  ∀ t r x, D₁.a J t (create E k ((D₀.b J₀ r).lTensor E x)) = ∑ p, (c p t r : ℂ) • (P J₀).a J p x

/-- `a` are the coefficients of fractional parentage of `split`. -/
def IsSplitM (J₀ J : C) (a : L J₀ J → Matrix (R J₀) (R' J) ℝ) : Prop :=
  ∀ p r s w, (P J₀).a J p ((D₀.a J₀ r).lTensor E (split E k (D₁.b J s w))) = (a p r s : ℂ) • w

variable (hD : ∀ J {f : X J →ₗ[ℂ] X J}, Comm (τ J) (τ J) f → ∃ r : ℝ, ∀ v, f v = (r : ℂ) • v)

include hD in
theorem exists_cfpM (hτ : Distinct τ) (J₀ J : C) : ∃ c, IsCfpM P D₀ D₁ J₀ J c := by
  have hf : ∀ t r, Comm (ρ.tprod (τ J₀)) (τ J) (D₁.a J t ∘ₗ create E k ∘ₗ (D₀.b J₀ r).lTensor E) :=
    fun t r => Comm.comp (D₁.ha J t) (Comm.comp (comm_create k) (comm_lTensor ρ (D₀.hb J₀ r)))
  choose c hc using fun t r p => hD J (Comm.comp (hf t r) ((P J₀).hb J p))
  exact ⟨fun p => Matrix.of fun t r => c t r p, fun t r x =>
    ((P J₀).expand hτ J _ (hf t r) x).trans (Finset.sum_congr rfl fun p _ => hc t r p _)⟩

include hD in
theorem exists_splitM (J₀ J : C) : ∃ a, IsSplitM P D₀ D₁ J₀ J a := by
  choose a ha using fun p r s => hD J (Comm.comp ((P J₀).ha J p) (Comm.comp (comm_lTensor ρ (D₀.ha J₀ r))
    (Comm.comp (comm_split k) (D₁.hb J s))))
  exact ⟨fun p => Matrix.of fun r s => a p r s, fun p r s w => ha p r s w⟩

variable {P D₀ D₁} {β : Bil E} {βc : ∀ J, Bil (X J)}
variable {M₀ : ∀ J, Matrix (R J) (R J) ℝ} {M₁ : ∀ J, Matrix (R' J) (R' J) ℝ}
variable {N : ∀ J₀ J, Matrix (L J₀ J) (L J₀ J) ℝ}

/-- **`create` and `split` with multiplicity**: `c_pᵀ M₁ = ∑_q N_pq M₀ a_q`. -/
theorem cfpM_adjoint (hM₀ : IsGramM βc (extForm β k) D₀ M₀) (hM₁ : IsGramM βc (extForm β (k + 1)) D₁ M₁)
    {J₀ J : C} (hN : IsGramM βc (tForm β (βc J₀)) (P J₀) (N J₀)) (hne : ∃ u w, βc J u w ≠ 0)
    {c : L J₀ J → Matrix (R' J) (R J₀) ℝ} {a : L J₀ J → Matrix (R J₀) (R' J) ℝ} (hc : IsCfpM P D₀ D₁ J₀ J c)
    (ha : IsSplitM P D₀ D₁ J₀ J a) (p : L J₀ J) :
    (c p).transpose * M₁ J = ∑ q, N J₀ J p q • (M₀ J₀ * a q) := by
  ext r s
  obtain ⟨u, w, hne⟩ := hne
  have hR : ∀ (x : E ⊗[ℂ] X J₀) (y : E ⊗[ℂ] ⋀[ℂ]^k E),
      tForm β (extForm β k) ((D₀.b J₀ r).lTensor E x) y
        = ∑ t, (M₀ J₀ r t : ℂ) * tForm β (βc J₀) x ((D₀.a J₀ t).lTensor E y) := fun x y => by
    induction x using TensorProduct.inductionOn with
    | add x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz, mul_add, Finset.sum_add_distrib]
    | tmul v u =>
      induction y using TensorProduct.inductionOn with
      | add x z hx hz => simp only [map_add, hx, hz, mul_add, Finset.sum_add_distrib]
      | tmul v' z =>
        simp only [LinearMap.lTensor_tmul, tForm_tmul, gramM_right hM₀, Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => by ring
  have hc' : ∀ t x, D₁.a J t (create E k ((D₀.b J₀ r).lTensor E x)) = ∑ q, (c q t r : ℂ) • (P J₀).a J q x :=
    fun t x => hc t r x
  have key := create_adjoint β k ((D₀.b J₀ r).lTensor E ((P J₀).b J p u)) (D₁.b J s w)
  rw [gramM_left hM₁, hR] at key
  simp only [hc', (P J₀).orth, gramM_right hN, ha _ _ _, map_smul, LinearMap.smul_apply,
    smul_eq_mul, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at key
  have e2 : (∑ t, (M₁ J t s : ℂ) * c p t r) * βc J u w
      = (∑ t, (M₀ J₀ r t : ℂ) * ∑ q, (N J₀ J p q : ℂ) * a q t s) * βc J u w := by
    simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc] at key ⊢
    exact key
  have e4 : ∑ t, M₁ J t s * c p t r = ∑ t, M₀ J₀ r t * ∑ q, N J₀ J p q * a q t s := by
    exact_mod_cast mul_right_cancel₀ hne e2
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul,
    Finset.mul_sum] at e4 ⊢
  rw [Finset.sum_comm]
  exact (Finset.sum_congr rfl fun t _ => by ring).trans (e4.trans
    (Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun q _ => by ring))

/-- `∑ c a = k + 1`, over all parents and labels. -/
theorem cfpM_complete {J : C} [Nontrivial (X J)] {c : ∀ J₀, L J₀ J → Matrix (R' J) (R J₀) ℝ}
    {a : ∀ J₀, L J₀ J → Matrix (R J₀) (R' J) ℝ} (hc : ∀ J₀, IsCfpM P D₀ D₁ J₀ J (c J₀))
    (ha : ∀ J₀, IsSplitM P D₀ D₁ J₀ J (a J₀)) (t s : R' J) :
    ∑ i : Σ x, R x, ∑ p, c i.1 p t i.2 * a i.1 p i.2 s = if t = s then (k : ℝ) + 1 else 0 := by
  obtain ⟨w, hw⟩ := exists_ne (0 : X J)
  have h0 : ∀ z : E ⊗[ℂ] ⋀[ℂ]^k E,
      ∑ i : Σ x, R x, (D₀.b i.1 i.2).lTensor E ((D₀.a i.1 i.2).lTensor E z) = z := fun z => by
    induction z using TensorProduct.inductionOn with
    | add x z hx hz => simp only [map_add, Finset.sum_add_distrib, hx, hz]
    | tmul v z => simp only [LinearMap.lTensor_tmul, ← TensorProduct.tmul_sum, D₀.complete]
  have h1 : ∀ i : Σ x, R x, D₁.a J t (create E k ((D₀.b i.1 i.2).lTensor E
      ((D₀.a i.1 i.2).lTensor E (split E k (D₁.b J s w)))))
        = ((∑ p, c i.1 p t i.2 * a i.1 p i.2 s : ℝ) : ℂ) • w := fun i => by
    rw [hc, Complex.ofReal_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [ha i.1 p, smul_smul, Complex.ofReal_mul]
  have key := congrArg (D₁.a J t) (create_split k (D₁.b J s w))
  rw [← h0 (split E k (D₁.b J s w)), map_sum, map_sum, Finset.sum_congr rfl fun i _ => h1 i, ← Finset.sum_smul,
    map_smul, D₁.orth] at key
  have e2 := smul_left_injective ℂ hw (key.trans (show _ = (if t = s then (k : ℂ) + 1 else 0) • w by
    split_ifs <;> simp))
  split_ifs at e2 ⊢ <;> exact_mod_cast e2

include hD in
/-- **The normalization of fractional parentage with multiplicity**, in any convention:
`∑_(q, p) (N⁻¹)_qp c_q M₀⁻¹ c_pᵀ M₁ = k + 1`. -/
theorem cfpM_normalized (hM₀ : IsGramM βc (extForm β k) D₀ M₀) (hM₁ : IsGramM βc (extForm β (k + 1)) D₁ M₁)
    {J : C} [Nontrivial (X J)] (hN : ∀ J₀, IsGramM βc (tForm β (βc J₀)) (P J₀) (N J₀))
    (hne : ∃ u w, βc J u w ≠ 0) {Q₀ : ∀ J, Matrix (R J) (R J) ℝ} (hQ : ∀ J, Q₀ J * M₀ J = 1)
    {Ni : ∀ J₀, Matrix (L J₀ J) (L J₀ J) ℝ} (hNi : ∀ J₀, Ni J₀ * N J₀ J = 1)
    {c : ∀ J₀, L J₀ J → Matrix (R' J) (R J₀) ℝ} (hc : ∀ J₀, IsCfpM P D₀ D₁ J₀ J (c J₀)) (t s : R' J) :
    ∑ i : Σ x, R x, ∑ q, ∑ p, Ni i.1 q p * (c i.1 q t i.2 * (Q₀ i.1 * ((c i.1 p).transpose * M₁ J)) i.2 s)
      = if t = s then (k : ℝ) + 1 else 0 := by
  choose a ha using fun J₀ => exists_splitM P D₀ D₁ hD J₀ J
  rw [← cfpM_complete hc ha t s]
  refine Finset.sum_congr rfl fun i _ => ?_
  have haq : ∀ q, a i.1 q = Q₀ i.1 * ∑ p, Ni i.1 q p • ((c i.1 p).transpose * M₁ J) := fun q => by
    have h1 : ∑ p, Ni i.1 q p • ((c i.1 p).transpose * M₁ J) = M₀ i.1 * a i.1 q := by
      simp only [cfpM_adjoint hM₀ hM₁ (hN i.1) hne (hc i.1) (ha i.1), Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      have h2 : ∀ q', ∑ p, Ni i.1 q p * N i.1 J p q' = if q = q' then 1 else 0 := fun q' => by
        rw [← Matrix.mul_apply, hNi, Matrix.one_apply]
      simp only [← Finset.sum_smul, h2, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
        ite_true]
    rw [h1, ← Matrix.mul_assoc, hQ, Matrix.one_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [haq q, Matrix.mul_sum, Matrix.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  ring

end Corep
