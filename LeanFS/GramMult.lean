import LeanFS.Hermitian

/-!
# Gram matrices with multiplicity, from Hermitian forms

No system of couplings `Sys` and no multiplicity-freeness: any complete set of couplings `D` of a corepresentation
`ω` with a positive invariant Hermitian form `H`, into channels with `D = ℝ` and positive invariant Hermitian forms
`h_J`.
* `bil_rep` : a nondegenerate bilinear form on a finite-dimensional space represents every bilinear form.
* `form_schur` : on a channel with `D = ℝ`, an invariant bilinear form is a real multiple of a nondegenerate one.
* `herm_schur` : the same for invariant sesquilinear forms and a positive Hermitian one.
* **`gram_mult`** : `H(b_r u, b_s w) = M_rs h_J(u, w)` with a **real symmetric positive definite** matrix `M`, in any
  convention. With multiplicity `M` is a matrix, not a number; no case-by-case positivity is needed.
-/

open ComplexConjugate

namespace Corep

variable {G : Type*} [Group G] {anti : G → Bool} {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- **Riesz**: a nondegenerate bilinear form represents every bilinear form. -/
lemma bil_rep [FiniteDimensional ℂ E] {E' : Type*} [AddCommGroup E'] [Module ℂ E'] {β : Bil E}
    (hβ : ∀ u, (∀ w, β u w = 0) → u = 0) (f : E' →ₗ[ℂ] E →ₗ[ℂ] ℂ) :
    ∃ A : E' →ₗ[ℂ] E, ∀ u w, f u w = β (A u) w := by
  have hi : Function.Injective β := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    exact fun u hu => hβ u fun w => by rw [LinearMap.mem_ker.mp hu, LinearMap.zero_apply]
  have hb : Function.Bijective β := ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := ℂ) (V := E)).symm).mp hi⟩
  let e := LinearEquiv.ofBijective β hb
  refine ⟨e.symm.toLinearMap ∘ₗ f, fun u w => ?_⟩
  have : β (e.symm (f u)) = f u := e.apply_symm_apply (f u)
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, this]

variable {ρ : Cor anti E}

/-- **Schur for invariant bilinear forms** (`D = ℝ`): a real multiple of a nondegenerate one. -/
theorem form_schur [FiniteDimensional ℂ E]
    (hD : ∀ {f : E →ₗ[ℂ] E}, Comm ρ ρ f → ∃ r : ℝ, ∀ v, f v = (r : ℂ) • v) {β f : Bil E}
    (hβ : ∀ u, (∀ w, β u w = 0) → u = 0) (hiβ : Inv ρ β) (hif : Inv ρ f) :
    ∃ c : ℝ, ∀ u w, f u w = c * β u w := by
  obtain ⟨A, hA⟩ := bil_rep hβ f
  have hc : Comm ρ ρ A := fun g v => by
    refine sub_eq_zero.mp (hβ _ fun w => ?_)
    have hw : ρ.op g (ρ.op g⁻¹ w) = w := op_inv g w
    rw [map_sub, LinearMap.sub_apply, ← hw, ← hA, hif, hiβ, ← hA, sub_self]
  obtain ⟨r, hr⟩ := hD hc
  exact ⟨r, fun u w => by rw [hA, hr, map_smul, LinearMap.smul_apply, smul_eq_mul]⟩

/-- A positive Hermitian form. -/
def IsPosHerm (h : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ) : Prop :=
  (∀ u w, h w u = conj (h u w)) ∧ ∀ u, u ≠ 0 → 0 < (h u u).re

/-- An invariant sesquilinear form. -/
def InvS (ρ : Cor anti E) (h : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ) : Prop :=
  ∀ g u w, h (ρ.op g u) (ρ.op g w) = cj (anti g) (h u w)

lemma op_inj (g : G) {u v : E} (h : ρ.op g u = ρ.op g v) : u = v := by
  have hu : ρ.op g⁻¹ (ρ.op g u) = u := by simp
  have hv : ρ.op g⁻¹ (ρ.op g v) = v := by simp
  rw [← hu, h, hv]

/-- **Schur for invariant sesquilinear forms**: a real multiple of a positive Hermitian one. -/
theorem herm_schur [FiniteDimensional ℂ E]
    (hD : ∀ {f : E →ₗ[ℂ] E}, Comm ρ ρ f → ∃ r : ℝ, ∀ v, f v = (r : ℂ) • v)
    {h f : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ} (hp : IsPosHerm h) (hih : InvS ρ h) (hif : InvS ρ f) {t : G}
    (ht : anti t = true) (hc : ∀ g, t * g = g * t) : ∃ c : ℝ, ∀ u w, f u w = c * h u w := by
  have hn : ∀ u, (∀ w, βt ρ h t ht u w = 0) → u = 0 := fun u hu => by
    by_contra h0
    have h1 : ρ.op t u ≠ 0 := fun h2 => h0 (op_inj t (h2.trans (map_zero _).symm))
    have := hp.2 _ h1
    rw [← βt_apply h t ht, hu, Complex.zero_re] at this
    exact lt_irrefl _ this
  obtain ⟨c, hcf⟩ := form_schur hD hn (βt_inv ht hih hc) (βt_inv ht hif hc)
  refine ⟨c, fun u w => ?_⟩
  have := hcf (ρ.op t⁻¹ u) w
  rwa [βt_apply, βt_apply, op_inv] at this

section Gram

variable {C : Type*} {X : C → Type*} [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)]
variable {W : Type*} [AddCommGroup W] [Module ℂ W] {ω : Cor anti W} {τ : ∀ x, Cor anti (X x)}
variable {R : C → Type*} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]

/-- The form `(u, w) ↦ H(b_r u, b_s w)` on a channel. -/
noncomputable def pullH {E' : Type*} [AddCommGroup E'] [Module ℂ E'] (H : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (b : E' →ₗ[ℂ] W)
    (b' : E →ₗ[ℂ] W) : E' →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ :=
  (H.comp b).compl₂ b'

lemma pullH_apply {E' : Type*} [AddCommGroup E'] [Module ℂ E'] (H : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (b : E' →ₗ[ℂ] W)
    (b' : E →ₗ[ℂ] W) (u : E') (w : E) : pullH H b b' u w = H (b u) (b' w) :=
  rfl

/-- **The Gram matrix of any convention, with multiplicity**: `H(b_r u, b_s w) = M_rs h_J(u, w)` with `M` real,
symmetric and positive definite. -/
theorem gram_mult (D : Decomp ω τ R) (J : C) [FiniteDimensional ℂ (X J)] [Nontrivial (X J)]
    (hD : ∀ {f : X J →ₗ[ℂ] X J}, Comm (τ J) (τ J) f → ∃ r : ℝ, ∀ v, f v = (r : ℂ) • v)
    {H : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ} {h : X J →ₗ⋆[ℂ] X J →ₗ[ℂ] ℂ} (hH : IsPosHerm H) (hiH : InvS ω H)
    (hp : IsPosHerm h) (hih : InvS (τ J) h) {t : G} (ht : anti t = true) (hc : ∀ g, t * g = g * t) :
    ∃ M : Matrix (R J) (R J) ℝ, (∀ r s u w, H (D.b J r u) (D.b J s w) = M r s * h u w) ∧
      M.transpose = M ∧ ∀ c : R J → ℝ, c ≠ 0 → 0 < ∑ r, ∑ s, c r * M r s * c s := by
  have hinv : ∀ r s, InvS (τ J) (pullH H (D.b J r) (D.b J s)) := fun r s g u w => by
    rw [pullH_apply, pullH_apply, D.hb, D.hb, hiH]
  choose M hM using fun r s => herm_schur hD hp hih (hinv r s) ht hc
  obtain ⟨v, hv⟩ := exists_ne (0 : X J)
  have hpos := hp.2 v hv
  have hvv : h v v = ((h v v).re : ℂ) := by
    have h1 := congrArg Complex.im (hp.1 v v)
    rw [Complex.conj_im] at h1
    apply Complex.ext
    · simp
    · simp; linarith
  have hM' : ∀ r s u w, H (D.b J r u) (D.b J s w) = M r s * h u w := hM
  refine ⟨Matrix.of M, hM', ?_, fun c hc0 => ?_⟩
  · ext r s
    have h1 := hM r s v v
    have h2 := hM s r v v
    rw [pullH_apply] at h1 h2
    rw [hH.1, h1, map_mul, Complex.conj_ofReal, ← hp.1] at h2
    have h3 : ((M s r : ℂ) - M r s) * h v v = 0 := by rw [sub_mul, h2, sub_self]
    have h4 : (M s r : ℂ) - M r s = 0 := (mul_eq_zero.mp h3).resolve_right fun h0 => by
      rw [h0, Complex.zero_re] at hpos; exact lt_irrefl _ hpos
    simpa [sub_eq_zero] using h4
  · set x : W := ∑ r, (c r : ℂ) • D.b J r v
    have hx : x ≠ 0 := by
      obtain ⟨s, hs⟩ := Function.ne_iff.mp hc0
      intro h0
      have := congrArg (D.a J s) h0
      simp only [x, map_sum, map_smul, D.orth, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ite_true, map_zero] at this
      exact hs (by simpa [hv] using this)
    have hxx : H x x = ((∑ s, ∑ r, c r * M r s * c s : ℝ) : ℂ) * h v v := by
      simp only [x, map_sum, LinearMap.map_smulₛₗ, LinearMap.sum_apply, LinearMap.smul_apply, map_smul, hM',
        Complex.conj_ofReal, smul_eq_mul, Finset.mul_sum]
      push_cast
      simp only [Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
    have := hH.2 x hx
    rw [hxx, hvv, ← Complex.ofReal_mul, Complex.ofReal_re] at this
    rw [Finset.sum_comm]
    exact pos_of_mul_pos_left this hpos.le

end Gram

end Corep
