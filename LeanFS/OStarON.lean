import LeanFS.OStarHerm

/-!
# Orthonormal conventions and fractional parentage of `Uⁿ`, with multiplicity

* `IsONH` : a convention orthonormal for a Hermitian form (with the forms `h` of the channels);
  `IsONH.isGramM` : its Gram matrices for the forms `β_t` are `1`.
* `HN n`, `HP J₀` : the Hermitian forms of `⋀ⁿ U` and `U ⊗ J₀` built from `hO`; invariant and positive.
* `exists_onO` : any convention of a corepresentation of `O* × Z₄` with a positive invariant form has an orthonormal
  gauge.
* **`cfp_U`** : for any conventions of `⋀ᵏ U`, `⋀ᵏ⁺¹ U` and any couplings `K` of `U ⊗ J₀` (with multiplicity), there are
  orthonormal gauges, and in them the coefficients of fractional parentage satisfy
  `∑_(parents, p) c_p(t) c_p(s) = (k + 1) δ_ts`. They exist (`exists_cfpM`).
-/

open ComplexConjugate TensorProduct exteriorPower

namespace Corep

variable {G : Type*} [Group G] {anti : G → Bool}
variable {C : Type*} {X : C → Type*} [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {W : Type*} [AddCommGroup W] [Module ℂ W] {ω : Cor anti W}
variable {R : C → Type*} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]

/-- **Orthonormal** for `H`, with the forms `h` of the channels. -/
def IsONH (h : ∀ J, X J →ₗ⋆[ℂ] X J →ₗ[ℂ] ℂ) (H : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (D : Decomp ω τ R) : Prop :=
  (∀ J r s u w, H (D.b J r u) (D.b J s w) = if r = s then h J u w else 0) ∧
    ∀ J J', J ≠ J' → ∀ (r : R J) (s : R J') u w, H (D.b J r u) (D.b J' s w) = 0

/-- An orthonormal convention has the Gram matrices `1` for the forms `β_t`. -/
lemma IsONH.isGramM {h : ∀ J, X J →ₗ⋆[ℂ] X J →ₗ[ℂ] ℂ} {H : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ} {D : Decomp ω τ R}
    (hD : IsONH h H D) {γ : Bil W} {t : G} (ht : anti t = true) (hγ : ∀ x y, γ x y = H (ω.op t x) y) :
    IsGramM (fun J => βt (τ J) (h J) t ht) γ D fun _ => 1 :=
  isGramM_of_herm ht hγ (fun J r s u w => by
    rw [hD.1, Matrix.one_apply]
    split_ifs <;> simp) hD.2

end Corep

namespace OStar

open Corep Su2Corep SpinRestrict RacahGeneral

/-- The bilinear forms `β_t` of the channels. -/
noncomputable abbrev βO (J : Ch) : Bil (XO J) := βt (τO J) (hO J) tO tO_anti

/-- The Hermitian form of `n` electrons in `U`. -/
noncomputable abbrev HN (n : ℕ) : ⋀[ℂ]^n (XO .u) →ₗ⋆[ℂ] ⋀[ℂ]^n (XO .u) →ₗ[ℂ] ℂ :=
  hermOf (extCor gradingT (τO .u) n) (extForm (βO .u) n) tO⁻¹ (anti_inv gradingT tO_anti)

/-- The Hermitian form of `U ⊗ J₀`. -/
noncomputable abbrev HP (J₀ : Ch) :=
  hermOf ((τO .u).tprod (τO J₀)) (tForm (βO .u) (βO J₀)) tO⁻¹ (anti_inv gradingT tO_anti)

lemma βO_inv (J : Ch) : Inv (τO J) (βO J) := βt_inv tO_anti (hO_inv J) tO_comm

theorem HN_pos (n : ℕ) : IsPosHerm (HN n) := posHerm_ext (bO .u) (hbO .u) tO_anti n

theorem HN_inv (n : ℕ) : InvS (extCor gradingT (τO .u) n) (HN n) := hermOf_inv (ext_inv (βO_inv .u) n) _ tO_comm

theorem HP_pos (J₀ : Ch) : IsPosHerm (HP J₀) := posHerm_tprod (hg := gradingT) (bO .u) (bO J₀) (hbO .u) (hbO J₀) tO_anti

theorem HP_inv (J₀ : Ch) : InvS ((τO .u).tprod (τO J₀)) (HP J₀) :=
  hermOf_inv (tForm_inv (βO_inv .u) (βO_inv J₀)) _ tO_comm

/-- **Orthonormal gauges exist** for a positive invariant form. -/
theorem exists_onO {W : Type*} [AddCommGroup W] [Module ℂ W] {ω : Cor (antiT (G₀ := Ostar)) W}
    {H : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ} (hH : IsPosHerm H) (hiH : InvS ω H) {R : Ch → Type*} [∀ x, Fintype (R x)]
    [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)] (D : Decomp ω τO R) : ∃ D' : Decomp ω τO R, IsONH hO H D' :=
  exists_orthonormalH D distinct endo_real hH hiH hO_pos hO_inv tO_anti tO_comm

lemma βO_ne (J : Ch) : ∃ u w, βO J u w ≠ 0 := by
  have := (irrO J).1
  obtain ⟨i⟩ : Nonempty (Fin (dimO J)) := (bO J).index_nonempty
  refine ⟨(τO J).op tO⁻¹ (bO J i), bO J i, ?_⟩
  rw [βt_apply, op_inv, hbO]
  simp

/-- **Fractional parentage of `Uⁿ` with multiplicity**: in orthonormal gauges of any conventions,
`∑_(parents, p) c_p(t) c_p(s) = (k + 1) δ_ts`. -/
theorem cfp_U (k : ℕ) {R R' : Ch → Type*} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]
    [∀ x, Fintype (R' x)] [∀ x, DecidableEq (R' x)] [Fintype (Σ x, R' x)] {M : Ch → Ch → Type*}
    [∀ x y, Fintype (M x y)] [∀ x y, DecidableEq (M x y)] [∀ x, Fintype (Σ y, M x y)]
    (D₀ : Decomp (extCor gradingT (τO .u) k) τO R) (D₁ : Decomp (extCor gradingT (τO .u) (k + 1)) τO R')
    (K : ∀ J₀, Decomp ((τO .u).tprod (τO J₀)) τO (M J₀)) :
    ∃ (D₀' : Decomp (extCor gradingT (τO .u) k) τO R) (D₁' : Decomp (extCor gradingT (τO .u) (k + 1)) τO R')
      (P : ∀ J₀, Decomp ((τO .u).tprod (τO J₀)) τO (M J₀)),
      IsONH hO (HN k) D₀' ∧ IsONH hO (HN (k + 1)) D₁' ∧ (∀ J₀, IsONH hO (HP J₀) (P J₀)) ∧
      ∀ J (c : ∀ J₀, M J₀ J → Matrix (R' J) (R J₀) ℝ), (∀ J₀, IsCfpM P D₀' D₁' J₀ J (c J₀)) → ∀ t s,
        ∑ i : Σ x, R x, ∑ p, c i.1 p t i.2 * c i.1 p s i.2 = if t = s then (k : ℝ) + 1 else 0 := by
  obtain ⟨D₀', h₀⟩ := exists_onO (HN_pos k) (HN_inv k) D₀
  obtain ⟨D₁', h₁⟩ := exists_onO (HN_pos (k + 1)) (HN_inv (k + 1)) D₁
  choose P hP using fun J₀ => exists_onO (HP_pos J₀) (HP_inv J₀) (K J₀)
  refine ⟨D₀', D₁', P, h₀, h₁, hP, fun J c hc t s => ?_⟩
  have := (irrO J).1
  exact cfpM_orthonormal endo_real (h₀.isGramM tO_anti (hermOf_op _ _ _))
    (h₁.isGramM tO_anti (hermOf_op _ _ _)) (fun J₀ => (hP J₀).isGramM tO_anti (hermOf_op _ _ _)) (βO_ne J) hc t s

/-- The coefficients exist (real). -/
theorem exists_cfp_U {k : ℕ} {R R' : Ch → Type*} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)]
    [Fintype (Σ x, R x)] [∀ x, Fintype (R' x)] [∀ x, DecidableEq (R' x)] [Fintype (Σ x, R' x)]
    {M : Ch → Ch → Type*} [∀ x y, Fintype (M x y)] [∀ x y, DecidableEq (M x y)] [∀ x, Fintype (Σ y, M x y)]
    (D₀ : Decomp (extCor gradingT (τO .u) k) τO R) (D₁ : Decomp (extCor gradingT (τO .u) (k + 1)) τO R')
    (P : ∀ J₀, Decomp ((τO .u).tprod (τO J₀)) τO (M J₀)) (J₀ J : Ch) : ∃ c, IsCfpM P D₀ D₁ J₀ J c :=
  exists_cfpM P D₀ D₁ endo_real distinct J₀ J

end OStar
