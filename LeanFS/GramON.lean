import LeanFS.GramCfp
import LeanFS.Orthonormal

/-!
# Orthonormal conventions with multiplicity

For a corepresentation with a positive invariant Hermitian form, any complete set of couplings into channels with
`D = ℝ` and positive invariant Hermitian forms is gauged to an orthonormal one by the square root of its Gram matrix:
no induction on the number of electrons and no case-by-case positivity.
* `exists_gauge_one` : a real symmetric positive definite `M` has `Uᵀ M U = 1` with `U` invertible.
* `herm_cross_zero` : an invariant sesquilinear form between inequivalent channels vanishes.
* **`exists_orthonormalH`** : an orthonormal convention exists, with multiplicity.
* `isGramM_of_herm` : the Hermitian Gram matrix is the bilinear one of `GramCfp` (for `β_t`); `extForm_hermN`.
* `cfpM_orthonormal` : in orthonormal conventions `∑_(parents, p) c_p(t) c_p(s) = (k + 1) δ_ts`.
-/

open TensorProduct exteriorPower ComplexConjugate

namespace Corep

variable {G : Type*} [Group G] {anti : G → Bool}

open scoped MatrixOrder in
/-- **The square root of a Gram matrix**: a real symmetric positive definite `M` is `Uᵀ⁻¹ U⁻¹`. -/
lemma exists_gauge_one {A : Type*} [Fintype A] [DecidableEq A] {M : Matrix A A ℝ} (hs : M.transpose = M)
    (hp : ∀ c : A → ℝ, c ≠ 0 → 0 < ∑ r, ∑ s, c r * M r s * c s) :
    ∃ U V : Matrix A A ℝ, U * V = 1 ∧ U.transpose * M * U = 1 := by
  have hpd : M.PosDef := by
    refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hs], fun x hx => ?_⟩
    have h0 : (x : A → ℝ) ≠ 0 := fun h => hx (Finsupp.ext fun i => congrFun h i)
    have e : ∀ i (a : ℝ), (x.sum fun j xj => a * M i j * xj) = ∑ j, a * M i j * x j := fun i a =>
      Finsupp.sum_fintype _ _ fun j => by simp
    simp only [star_trivial]
    rw [Finsupp.sum_fintype _ _ fun i => by rw [e]; simp]
    simp only [e]
    exact hp x h0
  obtain ⟨Y, hY⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hpd.posSemidef.nonneg
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hY
  have hdet : IsUnit Y.det := by
    have := (Matrix.isUnit_iff_isUnit_det M).mp hpd.isUnit
    rw [hY, Matrix.det_mul] at this
    exact isUnit_of_mul_isUnit_right this
  refine ⟨Y⁻¹, Y, Matrix.nonsing_inv_mul Y hdet, ?_⟩
  rw [hY, ← Matrix.mul_assoc, Matrix.mul_assoc _ Y, Matrix.mul_nonsing_inv Y hdet, Matrix.mul_one,
    ← Matrix.transpose_mul, Matrix.mul_nonsing_inv Y hdet, Matrix.transpose_one]

variable {E E' : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup E'] [Module ℂ E'] {ρ : Cor anti E}
  {ρ' : Cor anti E'}

lemma βt_nondeg {h : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ} (hp : IsPosHerm h) {t : G} (ht : anti t = true) (u : E)
    (hu : ∀ w, βt ρ h t ht u w = 0) : u = 0 := by
  by_contra h0
  have h1 : ρ.op t u ≠ 0 := fun h2 => h0 (op_inj t (h2.trans (map_zero _).symm))
  have := hp.2 _ h1
  rw [← βt_apply h t ht, hu, Complex.zero_re] at this
  exact lt_irrefl _ this

/-- `(u, w) ↦ f(t u, w)` for a form of two spaces. -/
noncomputable def βt₂ (ρ' : Cor anti E') (f : E' →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ) (t : G) (ht : anti t = true) :
    E' →ₗ[ℂ] E →ₗ[ℂ] ℂ where
  toFun u := f (ρ'.op t u)
  map_add' a b := by rw [map_add, map_add]
  map_smul' c u := by
    rw [ρ'.semilinear, ht, ite_eq_left rfl, LinearMap.map_smulₛₗ]
    simp

/-- **Schur for forms of two channels**: an invariant sesquilinear form between inequivalent irreducible channels
vanishes. -/
theorem herm_cross_zero [FiniteDimensional ℂ E] (hρ' : Irreducible ρ') (hρ : Irreducible ρ)
    (hne : ∀ f : E' →ₗ[ℂ] E, Comm ρ' ρ f → ¬ Function.Bijective f) {h : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ} (hp : IsPosHerm h)
    (hih : InvS ρ h) {f : E' →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ} (hif : ∀ g u w, f (ρ'.op g u) (ρ.op g w) = cj (anti g) (f u w))
    {t : G} (ht : anti t = true) (hc : ∀ g, t * g = g * t) (u : E') (w : E) : f u w = 0 := by
  obtain ⟨A, hA⟩ := bil_rep (βt_nondeg (ρ := ρ) hp ht) (βt₂ ρ' f t ht)
  have hiβ := βt_inv (ρ := ρ) ht hih hc
  have hf' : ∀ g u w, βt₂ ρ' f t ht (ρ'.op g u) (ρ.op g w) = cj (anti g) (βt₂ ρ' f t ht u w) := fun g u w => by
    change f (ρ'.op t (ρ'.op g u)) (ρ.op g w) = cj (anti g) (f (ρ'.op t u) w)
    rw [← mul_apply_eq_comp, ← map_mul, hc, map_mul, mul_apply_eq_comp, hif]
  have hcA : Comm ρ' ρ A := fun g v => by
    refine sub_eq_zero.mp (βt_nondeg (ρ := ρ) hp ht _ fun w => ?_)
    have hw : ρ.op g (ρ.op g⁻¹ w) = w := op_inv g w
    rw [map_sub, LinearMap.sub_apply, ← hw, ← hA, hf', hiβ, ← hA, sub_self]
  have h0 := (schur hρ' hρ A hcA).resolve_right (hne A hcA)
  have := hA (ρ'.op t⁻¹ u) w
  change f (ρ'.op t (ρ'.op t⁻¹ u)) w = _ at this
  rw [op_inv, h0, LinearMap.zero_apply, map_zero, LinearMap.zero_apply] at this
  exact this

section Gram

variable {C : Type*} {X : C → Type*} [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {W : Type*} [AddCommGroup W] [Module ℂ W] {ω : Cor anti W}
variable {R : C → Type*} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]

/-- **Orthonormal conventions exist, with multiplicity**: the gauge by the square root of the Gram matrix. -/
theorem exists_orthonormalH (D : Decomp ω τ R) (hτ : Distinct τ) [∀ J, FiniteDimensional ℂ (X J)]
    (hD : ∀ J {f : X J →ₗ[ℂ] X J}, Comm (τ J) (τ J) f → ∃ r : ℝ, ∀ v, f v = (r : ℂ) • v)
    {H : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ} {h : ∀ J, X J →ₗ⋆[ℂ] X J →ₗ[ℂ] ℂ} (hH : IsPosHerm H) (hiH : InvS ω H)
    (hp : ∀ J, IsPosHerm (h J)) (hih : ∀ J, InvS (τ J) (h J)) {t : G} (ht : anti t = true)
    (hc : ∀ g, t * g = g * t) :
    ∃ D' : Decomp ω τ R, (∀ J r s u w, H (D'.b J r u) (D'.b J s w) = if r = s then h J u w else 0) ∧
      ∀ J J', J ≠ J' → ∀ r s u w, H (D'.b J r u) (D'.b J' s w) = 0 := by
  have hg : ∀ J, ∃ M : Matrix (R J) (R J) ℝ, (∀ r s u w, H (D.b J r u) (D.b J s w) = M r s * h J u w) ∧
      M.transpose = M ∧ ∀ c : R J → ℝ, c ≠ 0 → 0 < ∑ r, ∑ s, c r * M r s * c s := fun J => by
    have := (hτ.1 J).1
    exact gram_mult D J (hD J) hH hiH (hp J) (hih J) ht hc
  choose M hM hs hpos using hg
  choose U V hUV hU using fun J => exists_gauge_one (hs J) (hpos J)
  have hx : ∀ J J', J ≠ J' → ∀ (r : R J) (s : R J') u w, H (D.b J r u) (D.b J' s w) = 0 :=
    fun J J' hJ r s u w => herm_cross_zero (hτ.1 J) (hτ.1 J') (hτ.2 J J' hJ) (hp J') (hih J')
      (f := pullH H (D.b J r) (D.b J' s)) (fun g u w => by rw [pullH_apply, pullH_apply, D.hb, D.hb, hiH])
      ht hc u w
  refine ⟨D.gauge U V hUV, fun J r s u w => ?_, fun J J' hJ r s u w => ?_⟩
  · have e : (if r = s then h J u w else 0) = ((((U J).transpose * M J * U J) r s : ℝ) : ℂ) * h J u w := by
      rw [hU J, Matrix.one_apply]; split_ifs <;> simp
    rw [e, Matrix.mul_apply]
    simp only [Decomp.gauge, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, LinearMap.map_smulₛₗ, map_smul,
      hM, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul, Complex.conj_ofReal, Finset.mul_sum,
      Finset.sum_mul, Complex.ofReal_sum, Complex.ofReal_mul]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun t _ => by ring
  · simp only [Decomp.gauge, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, LinearMap.map_smulₛₗ, map_smul,
      hx J J' hJ, smul_zero, Finset.sum_const_zero]

/-- **The Hermitian Gram matrix is the bilinear one**: if `γ(x, y) = H(t x, y)`, a Hermitian Gram matrix `M` is the
Gram matrix of `γ` for the forms `β_t` of the channels. -/
theorem isGramM_of_herm {γ : Bil W} {H : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ} {h : ∀ J, X J →ₗ⋆[ℂ] X J →ₗ[ℂ] ℂ} {t : G}
    (ht : anti t = true) (hγ : ∀ x y, γ x y = H (ω.op t x) y) {D : Decomp ω τ R} {M : ∀ J, Matrix (R J) (R J) ℝ}
    (hM : ∀ J r s u w, H (D.b J r u) (D.b J s w) = M J r s * h J u w)
    (hx : ∀ J J', J ≠ J' → ∀ (r : R J) (s : R J') u w, H (D.b J r u) (D.b J' s w) = 0) :
    IsGramM (fun J => βt (τ J) (h J) t ht) γ D M :=
  ⟨fun J r s u w => by rw [hγ, ← D.hb, hM, βt_apply], fun J J' hJ r s u w => by rw [hγ, ← D.hb, hx J J' hJ]⟩

end Gram

/-- The form of `n` electrons is the Hermitian one after `t`. -/
lemma extForm_hermN {hg : IsGrading anti} (h : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ) (t : G) (ht : anti t = true) (n : ℕ)
    (x y : ⋀[ℂ]^n E) :
    extForm (βt ρ h t ht) n x y = hermN (hg := hg) (ρ := ρ) h t ht n ((extCor hg ρ n).op t x) y := by
  rw [hermN]
  congr 2
  simp

section Cfp

variable {hg : IsGrading anti} {C : Type*} {X : C → Type*} [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)]
variable {τ : ∀ x, Cor anti (X x)}
variable {R : C → Type*} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]
variable {k : ℕ} {R' : C → Type*} [∀ x, Fintype (R' x)] [∀ x, DecidableEq (R' x)] [Fintype (Σ x, R' x)]
variable {L : C → C → Type*} [∀ x y, Fintype (L x y)] [∀ x y, DecidableEq (L x y)] [∀ x, Fintype (Σ y, L x y)]
variable {P : ∀ J₀, Decomp (ρ.tprod (τ J₀)) τ (L J₀)}
variable {D₀ : Decomp (extCor hg ρ k) τ R} {D₁ : Decomp (extCor hg ρ (k + 1)) τ R'}

/-- **Orthonormal conventions**: `∑_(parents, p) c_p(t) c_p(s) = (k + 1) δ_ts`, with multiplicity. -/
theorem cfpM_orthonormal (hD : ∀ J {f : X J →ₗ[ℂ] X J}, Comm (τ J) (τ J) f → ∃ r : ℝ, ∀ v, f v = (r : ℂ) • v)
    {β : Bil E} {βc : ∀ J, Bil (X J)} (hM₀ : IsGramM βc (extForm β k) D₀ fun _ => 1)
    (hM₁ : IsGramM βc (extForm β (k + 1)) D₁ fun _ => 1) {J : C} [Nontrivial (X J)]
    (hN : ∀ J₀, IsGramM βc (tForm β (βc J₀)) (P J₀) fun _ => 1) (hne : ∃ u w, βc J u w ≠ 0)
    {c : ∀ J₀, L J₀ J → Matrix (R' J) (R J₀) ℝ} (hc : ∀ J₀, IsCfpM P D₀ D₁ J₀ J (c J₀)) (t s : R' J) :
    ∑ i : Σ x, R x, ∑ p, c i.1 p t i.2 * c i.1 p s i.2 = if t = s then (k : ℝ) + 1 else 0 := by
  have := cfpM_normalized hD hM₀ hM₁ hN hne (Q₀ := fun _ => 1) (fun _ => Matrix.one_mul _)
    (Ni := fun _ => 1) (fun _ => Matrix.one_mul _) hc t s
  simpa [Matrix.one_apply] using this

end Cfp

end Corep
