import LeanFS.Orthonormal

/-!
# Fractional parentage of holes, normalized, for every shell `jⁿ`

* `Sys.hole_normalized` : for any shell and any number of electrons, with the numbers `κ`, `ν` given.
* `jn_normalized` : for `j = m/2`, `k → k + 1` electrons against `l → l + 1`, `k + 1 + l = 2j + 1`, in any orthonormal
  conventions, with the sign `(-1)^(k + J + J₀ + q)`, `q = (m + J - J₀)/2` (doubled angular momenta).

The matrices `P`, `P₀` of these theorems are **the matrices of the wedge product** into the closed shell (`IsPair θ`),
both for the same `θ`, and `P / √λ`, `P₀ / √λ` are orthogonal. This is what gives the sign a meaning: `θ` is unique up
to a real factor `c` (`Sys.top_unique`), which multiplies `P / √λ` and `P₀ / √λ` by the same sign of `c`, so the
relation does not change. (With arbitrary orthogonal `P`, `P₀` in place of these, a sign `ε(J) η(J₀)` could be moved
into them, and `(-1)^(J + J₀ + q)` is of this form.)
-/

open TensorProduct exteriorPower Corep

theorem Sys.hole_normalized {G : Type*} [Group G] {anti : G → Bool} {C : Type*} [DecidableEq C] {X : C → Type*}
    [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)} {L : C → C → C → Type*}
    [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)] [∀ x y, Fintype (Σ z, L x y z)] (S : Sys τ L)
    {φ : X S.o →ₗ[ℂ] ℂ} (hφ : S.IsUnit₀ φ) {hg : IsGrading anti} {e : C} {N k l : ℕ}
    (hN : Module.finrank ℂ (X e) = N) (hcl : S.Closed hg e N) (h : k + 1 + l = N) (h' : k + (l + 1) = N)
        {R R' U U' : C → Type}
    [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]
    [∀ x, Fintype (R' x)] [∀ x, DecidableEq (R' x)] [Fintype (Σ x, R' x)]
    [∀ x, Fintype (U x)] [∀ x, DecidableEq (U x)] [Fintype (Σ x, U x)]
    [∀ x, Fintype (U' x)] [∀ x, DecidableEq (U' x)] [Fintype (Σ x, U' x)]
    {D₀ : Decomp (extCor hg (τ e) k) τ R} {D : Decomp (extCor hg (τ e) (k + 1)) τ R'}
    {D' : Decomp (extCor hg (τ e) l) τ U} {D₀' : Decomp (extCor hg (τ e) (l + 1)) τ U'}
    (g₀ : S.IsGram φ (extForm (S.bil φ e) k) D₀ fun _ => 1) (g : S.IsGram φ (extForm (S.bil φ e) (k + 1)) D fun _ => 1)
    (g' : S.IsGram φ (extForm (S.bil φ e) l) D' fun _ => 1)
    (g₀' : S.IsGram φ (extForm (S.bil φ e) (l + 1)) D₀' fun _ => 1) :
    ∃ (θ : ⋀[ℂ]^N (X e) →ₗ[ℂ] X S.o) (lam : ℝ) (P : ∀ J, Matrix (R' J) (U J) ℝ) (P₀ : ∀ J, Matrix (R J) (U' J) ℝ),
      Comm (extCor hg (τ e) N) (τ S.o) θ ∧ Function.Injective θ ∧ S.IsPair θ h D D' P ∧ S.IsPair θ h' D₀ D₀' P₀ ∧
      (∀ J, ((√lam)⁻¹ • P J).transpose * ((√lam)⁻¹ • P J) = 1) ∧
      (∀ J, ((√lam)⁻¹ • P₀ J).transpose * ((√lam)⁻¹ • P₀ J) = 1) ∧
      ∀ (J₀ J : C) (p : L e J₀ J) (q : L e J J₀) c c' (κ ν ν' d d₀ : ℝ), S.IsCfp D₀ D J₀ J p c →
        S.IsCfp D' D₀' J J₀ q c' → (∀ v u w, S.form J ((S.coup e J₀).a J p (v ⊗ₜ u) ⊗ₜ w)
          = (κ : ℂ) • S.form J₀ (u ⊗ₜ (S.coup e J).a J₀ q (v ⊗ₜ w))) →
        0 < ν → 0 < ν' → 0 < d → 0 < d₀ → κ ^ 2 * ν * d₀ = ν' * d →
          √((k + 1) * d) • (((√(ν * (k + 1)))⁻¹ • c).transpose * ((√lam)⁻¹ • P J))
            = ((-1) ^ k * SignType.sign κ * √((l + 1) * d₀)) •
              (((√lam)⁻¹ • P₀ J₀) * ((√(ν' * (l + 1)))⁻¹ • c')) := by
  obtain ⟨θ, hθ, hi⟩ := S.exists_top hg hN hcl
  obtain ⟨P, hP⟩ := S.pairMat hθ h D D'
  obtain ⟨P₀, hP₀⟩ := S.pairMat hθ h' D₀ D₀'
  obtain ⟨ε, he, hε⟩ := S.bil_symm hφ e
  obtain ⟨lam, hl⟩ := S.pair_orth hφ (hg := hg) hε (by exact_mod_cast he) hN θ
  have o := hl _ _ h _ _ D D' P g g' hP
  have o₀ := hl _ _ h' _ _ D₀ D₀' P₀ g₀ g₀' hP₀
  have i := S.pairMat_invertible hN hi h D D' hP
  have i₀ := S.pairMat_invertible hN hi h' D₀ D₀' hP₀
  refine ⟨θ, lam, P, P₀, hθ, hi, hP, hP₀, fun x => scale_orth (o x) (i x).choose_spec.2,
    fun x => scale_orth (o₀ x) (i₀ x).choose_spec.2, fun J₀ J p q c c' κ ν ν' d d₀ hc hc' hκ hν hν' hd hd₀ hk => ?_⟩
  ext r s
  obtain ⟨Q, -, hQ⟩ := i J
  exact congrFun (congrFun (normalized hν hν' hd hd₀ (by positivity) (by positivity) (lam_pos (o J) hQ s)
    (S.cfp_hole h h' D₀ D D' D₀' hP hP₀ p q hc hc' hκ) hk) r) s

namespace Su2Corep

lemma sign_kapJ {m J₀ J : ℕ} (p : Lab m J₀ J) (q : Lab m J J₀) :
    ((SignType.sign (kapJ p q) : SignType) : ℝ) = (-1) ^ (J + J₀ + q.1) := by
  rw [kapJ, mul_div_assoc, sign_mul, sign_pos (a := _ / _) (by positivity), mul_one]
  rcases neg_one_pow_eq_or ℝ (J + J₀ + q.1) with h | h <;> rw [h] <;> simp

/-- **`jᵏ → jᵏ⁺¹` against `jˡ → jˡ⁺¹`, normalized**, in any orthonormal conventions, `j = m/2`. -/
theorem jn_normalized {m k l : ℕ} (h : k + 1 + l = m + 1) {R R' U U' : ℕ → Type}
    [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]
    [∀ x, Fintype (R' x)] [∀ x, DecidableEq (R' x)] [Fintype (Σ x, R' x)]
    [∀ x, Fintype (U x)] [∀ x, DecidableEq (U x)] [Fintype (Σ x, U x)]
    [∀ x, Fintype (U' x)] [∀ x, DecidableEq (U' x)] [Fintype (Σ x, U' x)]
    {D₀ : Decomp (extCor grading (spin m) k) spin R} {D : Decomp (extCor grading (spin m) (k + 1)) spin R'}
    {D' : Decomp (extCor grading (spin m) l) spin U} {D₀' : Decomp (extCor grading (spin m) (l + 1)) spin U'}
    (g₀ : sysSU2.IsGram (co 0) (extForm (bl m) k) D₀ fun _ => 1)
    (g : sysSU2.IsGram (co 0) (extForm (bl m) (k + 1)) D fun _ => 1)
    (g' : sysSU2.IsGram (co 0) (extForm (bl m) l) D' fun _ => 1)
    (g₀' : sysSU2.IsGram (co 0) (extForm (bl m) (l + 1)) D₀' fun _ => 1) :
    ∃ (θ : _) (lam : ℝ) (P :∀ J, Matrix (R' J) (U J) ℝ) (P₀ : ∀ J, Matrix (R J) (U' J) ℝ),
      Comm (extCor grading (spin m) (m + 1)) (spin sysSU2.o) θ ∧ Function.Injective θ ∧
      sysSU2.IsPair θ h D D' P ∧ sysSU2.IsPair θ (show k + (l + 1) = m + 1 by omega) D₀ D₀' P₀ ∧
      (∀ J, ((√lam)⁻¹ • P J).transpose * ((√lam)⁻¹ • P J) = 1) ∧
      (∀ J, ((√lam)⁻¹ • P₀ J).transpose * ((√lam)⁻¹ • P₀ J) = 1) ∧
      ∀ (J₀ J : ℕ) (p : Lab m J₀ J) (q : Lab m J J₀) c c', sysSU2.IsCfp D₀ D J₀ J p c → sysSU2.IsCfp D' D₀' J J₀ q c' →
        √((k + 1) * (J + 1)) • (((√(nuJ p * (k + 1)))⁻¹ • c).transpose * ((√lam)⁻¹ • P J))
          = ((-1) ^ k * (-1) ^ (J + J₀ + q.1) * √((l + 1) * (J₀ + 1))) •
            (((√lam)⁻¹ • P₀ J₀) * ((√(nuJ q * (l + 1)))⁻¹ • c')) := by
  obtain ⟨θ, lam, P, P₀, hθ, hi, hP, hP₀, o, o₀, hr⟩ :=
    sysSU2.hole_normalized unit_SU2 (finrank_V m) (closed m) h (by omega) g₀ g g' g₀'
  refine ⟨θ, lam, P, P₀, hθ, hi, hP, hP₀, o, o₀, fun J₀ J p q c c' hc hc' => ?_⟩
  rw [← sign_kapJ p q]
  exact hr J₀ J p q c c' _ _ _ _ _ hc hc' (recouple_kap p q) (nuJ_pos p) (nuJ_pos q) (by positivity) (by positivity)
    (kap_nu p q)

end Su2Corep
