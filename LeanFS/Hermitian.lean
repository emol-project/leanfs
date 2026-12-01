import LeanFS.TopUnique

/-!
# Hermitian forms: orthonormal conventions are unitary

A Hermitian (sesquilinear) form `h` of the orbitals and an antilinear element `t` (time reversal) give the bilinear
form `β_t(u, w) = h(t u, w)`.
* `βt` : this form; `βt_inv` : invariant if `h` is and `t` is central.
* `hermN` : `hₙ(x, y) = Bₙ(t⁻¹ x, y)` on `n` electrons; **`hermN_det` : on determinants it is `det h(vᵢ, wⱼ)`**, the
  usual product of Slater determinants.
* `herm_gram` : **in any convention the Hermitian Gram matrix is the bilinear one**: orthonormal conventions of
  `Orthonormal` are orthonormal for the Slater product (with the induced form of each channel).
-/

open TensorProduct exteriorPower Corep ComplexConjugate

namespace Corep

variable {G : Type*} [Group G] {anti : G → Bool} {E : Type*} [AddCommGroup E] [Module ℂ E] {ρ : Cor anti E}

/-- `β_t(u, w) = h(t u, w)`, bilinear. -/
noncomputable def βt (ρ : Cor anti E) (h : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ) (t : G) (ht : anti t = true) : Bil E where
  toFun u := h (ρ.op t u)
  map_add' a b := by rw [map_add, map_add]
  map_smul' c u := by
    rw [ρ.semilinear, ht, ite_eq_left rfl, LinearMap.map_smulₛₗ]
    simp

lemma βt_apply (h : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ) (t : G) (ht : anti t = true) (u w : E) :
    βt ρ h t ht u w = h (ρ.op t u) w := rfl

lemma op_inv (g : G) (v : E) : ρ.op g (ρ.op g⁻¹ v) = v := by
  rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl

variable {hg : IsGrading anti}

/-- The Hermitian form of `n` electrons. -/
noncomputable def hermN (h : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ) (t : G) (ht : anti t = true) (n : ℕ) (x y : ⋀[ℂ]^n E) : ℂ :=
  extForm (βt ρ h t ht) n ((extCor hg ρ n).op t⁻¹ x) y

/-- **On determinants: `det h(vᵢ, wⱼ)`.** -/
theorem hermN_det (h : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ) (t : G) (ht : anti t = true) (n : ℕ) (v w : Fin n → E) :
    hermN (hg := hg) (ρ := ρ) h t ht n (ιMulti ℂ n v) (ιMulti ℂ n w) = (Matrix.of fun i j => h (v i) (w j)).det := by
  rw [hermN, ext_det, extForm_det]
  congr 1; ext i j
  rw [Matrix.of_apply, Matrix.of_apply, βt_apply, op_inv]

/-- `β_t` is invariant if `h` is and `t` is central. -/
theorem βt_inv {h : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ} {t : G} (ht : anti t = true)
    (hu : ∀ g u w, h (ρ.op g u) (ρ.op g w) = cj (anti g) (h u w)) (hc : ∀ g, t * g = g * t) : Inv ρ (βt ρ h t ht) :=
  fun g u w => by
    rw [βt_apply, βt_apply, ← mul_apply_eq_comp, ← map_mul, hc, map_mul, mul_apply_eq_comp, hu]

end Corep

namespace Sys

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} [DecidableEq C] {X : C → Type*}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {L : C → C → C → Type*} [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)]
variable [∀ x y, Fintype (Σ z, L x y z)] (S : Sys τ L) {φ : X S.o →ₗ[ℂ] ℂ} {hg : IsGrading anti} {e : C}
variable {R : C → Type*} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]

/-- **The Hermitian Gram matrix is the bilinear one**, in any convention: `hₙ(b_r u, b_s w) = M_rs h_J(u, w)` with
`h_J(u, w) = bil_J(t⁻¹ u, w)`. -/
theorem herm_gram (h : X e →ₗ⋆[ℂ] X e →ₗ[ℂ] ℂ) (t : G) (ht : anti t = true) {n : ℕ}
    {D : Decomp (extCor hg (τ e) n) τ R} {M : ∀ J, Matrix (R J) (R J) ℝ}
    (hM : S.IsGram φ (extForm (βt (τ e) h t ht) n) D M) (J : C) (r s : R J) (u w : X J) :
    hermN (hg := hg) (ρ := τ e) h t ht n (D.b J r u) (D.b J s w) = M J r s * S.bil φ J ((τ J).op t⁻¹ u) w := by
  rw [hermN, ← D.hb, hM.1]

theorem herm_cross (h : X e →ₗ⋆[ℂ] X e →ₗ[ℂ] ℂ) (t : G) (ht : anti t = true) {n : ℕ}
    {D : Decomp (extCor hg (τ e) n) τ R} {M : ∀ J, Matrix (R J) (R J) ℝ}
    (hM : S.IsGram φ (extForm (βt (τ e) h t ht) n) D M) {J J' : C} (hJ : J ≠ J') (r : R J) (s : R J') (u : X J)
    (w : X J') : hermN (hg := hg) (ρ := τ e) h t ht n (D.b J r u) (D.b J' s w) = 0 := by
  rw [hermN, ← D.hb, hM.2 J J' hJ]

/-- `β_t` is a real multiple of the form of the channel. -/
theorem βt_real (hφ : S.IsUnit₀ φ) {h : X e →ₗ⋆[ℂ] X e →ₗ[ℂ] ℂ} {t : G} (ht : anti t = true)
    (hu : ∀ g u w, h ((τ e).op g u) ((τ e).op g w) = cj (anti g) (h u w)) (hc : ∀ g, t * g = g * t) :
    ∃ c : ℝ, ∀ u w, βt (τ e) h t ht u w = c * S.bil φ e u w := by
  obtain ⟨f, hf, hfv⟩ := S.lift_form hφ (βt (τ e) h t ht) (βt_inv ht hu hc)
  obtain ⟨c, hc'⟩ := S.form_unique f hf
  exact ⟨c, fun u w => by rw [← hfv, hc', map_smul, smul_eq_mul]; rfl⟩

end Sys
