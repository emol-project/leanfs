import LeanFS.Star

/-!
# Fractional parentage of holes, normalized

* `kap_nu`, `kap_nuLS` : `κ² ν (J₀ + 1) = ν' (J + 1)` (doubled angular momenta; for terms the weight is the product).
* `lam_pos` : `λ > 0` for `Pᵀ P = λ`.
* `bil_symm` : the form of a channel is symmetric or antisymmetric.
* `normalized` : `cfp_hole` for `c̃ = c / √(ν a)`, `c̃' = c' / √(ν' b)`, with
  `a = k + 1`, `b = N - k`, the sign of `κ`, and orthogonal `P / √λ`.
* `d4_d6_normalized` : `d³ → d⁴` against `d⁶ → d⁷`, orthonormal conventions.
-/

open TensorProduct exteriorPower Corep

namespace Su2Corep

/-- **`κ` and the norms.** -/
theorem kap_nu {m J₀ J : ℕ} (p : Lab m J₀ J) (q : Lab m J J₀) :
    kapJ p q ^ 2 * nuJ p * (J₀ + 1) = nuJ q * (J + 1) := by
  obtain ⟨⟨p, hp⟩, hp'⟩ := p
  obtain ⟨⟨q, hq⟩, hq'⟩ := q
  simp only [chan] at hp' hq'
  obtain ⟨t, rfl⟩ : ∃ t, J₀ = p + t := ⟨J₀ - p, by omega⟩
  obtain rfl : J = q + t := by omega
  obtain rfl : m = p + q := by omega
  have hs : ∀ n : ℕ, ((-1 : ℝ) ^ n) ^ 2 = 1 := fun n => by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  simp only [kapJ, nuJ, div_pow, mul_pow, hs, show p + q - p = q by omega, show p + q - q = p by omega,
    Nat.add_sub_cancel_left, show p + q + (p + t) - p = p + q + t by omega,
    show p + q + (q + t) - q = p + q + t by omega, Nat.factorial_succ (p + t), Nat.factorial_succ (q + t)]
  push_cast
  field_simp

end Su2Corep

/-- The algebra of the normalization: `a`, `b` electrons, weights `d`, `d₀`. -/
lemma normalized {A B C' D' : Type*} [Fintype A] [Fintype C'] {κ ν ν' d d₀ a b lam σ : ℝ} (hν : 0 < ν)
    (hν' : 0 < ν') (hd : 0 < d) (hd₀ : 0 < d₀) (ha : 0 < a) (hb : 0 < b) (hl : 0 < lam) {c : Matrix A B ℝ}
    {P : Matrix A D' ℝ} {P₀ : Matrix B C' ℝ} {c' : Matrix C' D' ℝ}
    (h : κ • (c.transpose * P) = σ • (P₀ * c')) (hk : κ ^ 2 * ν * d₀ = ν' * d) :
    √(a * d) • (((√(ν * a))⁻¹ • c).transpose * ((√lam)⁻¹ • P))
      = (σ * SignType.sign κ * √(b * d₀)) • (((√lam)⁻¹ • P₀) * ((√(ν' * b))⁻¹ • c')) := by
  have hκ : κ ≠ 0 := by rintro rfl; nlinarith [mul_pos hν' hd]
  have h1 : |κ| * √ν * √d₀ = √ν' * √d := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg κ), ← Real.sqrt_mul (by positivity), hk,
      Real.sqrt_mul hν'.le]
  have h2 : (SignType.sign κ : ℝ) * κ = |κ| := sign_mul_self κ
  have h3 : |κ| • (c.transpose * P) = (σ * SignType.sign κ) • (P₀ * c') := by
    rw [← h2, ← smul_smul, h, smul_smul, mul_comm σ]
  have := Real.sqrt_pos.mpr hν; have := Real.sqrt_pos.mpr hν'; have := Real.sqrt_pos.mpr ha
  have := Real.sqrt_pos.mpr hb; have := Real.sqrt_pos.mpr hd; have := Real.sqrt_pos.mpr hd₀
  have := Real.sqrt_pos.mpr hl; have hκ' := abs_pos.mpr hκ
  ext i j
  have h4 := congrFun (congrFun h3 i) j
  simp only [Matrix.smul_apply, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_eq_mul,
    Real.sqrt_mul ha.le, Real.sqrt_mul hb.le, Real.sqrt_mul hν.le, Real.sqrt_mul hν'.le] at h4 ⊢
  generalize (c.transpose * P) i j = x at h4 ⊢
  generalize (P₀ * c') i j = y at h4 ⊢
  field_simp
  linear_combination (√ν * √d₀) * h4 - x * h1

lemma lam_pos {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B] {P : Matrix A B ℝ} {Q : Matrix B A ℝ} {lam : ℝ}
    (h : P.transpose * P = lam • 1) (hQ : Q * P = 1) (s : B) : 0 < lam := by
  have h1 := congrFun (congrFun h s) s
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one] at h1
  refine (h1 ▸ Finset.sum_nonneg fun t _ => mul_self_nonneg _).lt_of_ne' fun h0 => ?_
  have h2 := fun t => (Finset.sum_eq_zero_iff_of_nonneg fun t _ => mul_self_nonneg (P t s)).mp (h1.trans h0) t
  have h3 := congrFun (congrFun hQ s) s
  rw [Matrix.mul_apply, Finset.sum_eq_zero fun t ht => by rw [mul_self_eq_zero.mp (h2 t ht), mul_zero]] at h3
  simp at h3

lemma scale_orth {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B] {P : Matrix A B ℝ} {Q : Matrix B A ℝ}
    {lam : ℝ} (h : P.transpose * P = lam • 1) (hQ : Q * P = 1) : ((√lam)⁻¹ • P).transpose * ((√lam)⁻¹ • P) = 1 := by
  ext s r
  have hl := lam_pos h hQ s
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, h, smul_smul, smul_smul, ← mul_inv,
    Real.mul_self_sqrt hl.le, inv_mul_cancel₀ hl.ne', one_smul]

/-- Symmetric or antisymmetric. -/
theorem Sys.bil_symm {G : Type*} [Group G] {anti : G → Bool} {C : Type*} [DecidableEq C] {X : C → Type*}
    [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)} {L : C → C → C → Type*}
    [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)] [∀ x y, Fintype (Σ z, L x y z)] (S : Sys τ L)
    {φ : X S.o →ₗ[ℂ] ℂ} (hφ : S.IsUnit₀ φ) (J : C) : ∃ ε : ℝ, ε * ε = 1 ∧ ∀ u w, S.bil φ J w u = ε * S.bil φ J u w := by
  obtain ⟨ε, hε⟩ := S.form_unique (S.form J ∘ₗ (TensorProduct.comm ℂ (X J) (X J)).toLinearMap)
    (comm_of_tmul fun g u w => by
      have := (S.coup J J).ha S.o (S.lab0 J) g (w ⊗ₜ u)
      rwa [tprod_tmul] at this)
  have h1 : ∀ u w, S.bil φ J w u = ε * S.bil φ J u w := fun u w =>
    (congrArg φ (hε (u ⊗ₜ w))).trans (map_smul φ _ _)
  refine ⟨ε, ?_, h1⟩
  by_contra hne
  refine S.form_ne J fun z w => hφ.2 _ ?_
  have h2 := h1 w z
  rw [h1 z w, ← mul_assoc] at h2
  exact (mul_eq_zero.mp (show ((ε : ℂ) * ε - 1) * S.bil φ J z w = 0 by linear_combination -h2)).resolve_left
    fun h => hne (by exact_mod_cast sub_eq_zero.mp h)

namespace LS

open Su2Corep (kapJ nuJ kap_nu)

/-- The weight `(2L + 1) (2S + 1)`. -/
def wt (x : ℕ × ℕ) : ℝ := (x.1 + 1) * (x.2 + 1)

/-- An orthonormal convention of `dⁿ`. -/
abbrev IsON {n : ℕ} {R : ℕ × ℕ → Type} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]
    (D : Decomp (shell 2 n) terms R) : Prop := sysLS.IsGram co₂ (extForm (blLS (4, 1)) n) D fun _ => 1

variable {R R' U U' : ℕ × ℕ → Type} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]
variable [∀ x, Fintype (R' x)] [∀ x, DecidableEq (R' x)] [Fintype (Σ x, R' x)]
variable [∀ x, Fintype (U x)] [∀ x, DecidableEq (U x)] [Fintype (Σ x, U x)]
variable [∀ x, Fintype (U' x)] [∀ x, DecidableEq (U' x)] [Fintype (Σ x, U' x)]

/-- **`d³ → d⁴` against `d⁶ → d⁷`, normalized**, in any orthonormal conventions. -/
theorem d4_d6_normalized (D₃ : Decomp (shell 2 3) terms R) (D₄ : Decomp (shell 2 4) terms R')
    (D₆ : Decomp (shell 2 6) terms U) (D₇ : Decomp (shell 2 7) terms U')
    (h₃ : IsON D₃) (h₄ : IsON D₄) (h₆ : IsON D₆) (h₇ : IsON D₇) :
    ∃ (θ : _) (lam : ℝ) (P :∀ x, Matrix (R' x) (U x) ℝ) (P₀ : ∀ x, Matrix (R x) (U' x) ℝ),
      Comm (shell 2 (4 * 2 + 2)) (terms sysLS.o) θ ∧ Function.Injective θ ∧
      sysLS.IsPair θ (show 4 + 6 = 4 * 2 + 2 by norm_num) D₄ D₆ P ∧
      sysLS.IsPair θ (show 3 + 7 = 4 * 2 + 2 by norm_num) D₃ D₇ P₀ ∧
      (∀ x, ((√lam)⁻¹ • P x).transpose * ((√lam)⁻¹ • P x) = 1) ∧
      (∀ x, ((√lam)⁻¹ • P₀ x).transpose * ((√lam)⁻¹ • P₀ x) = 1) ∧
      ∀ (x₀ x : ℕ × ℕ) (p : LabLS (4, 1) x₀ x) (q : LabLS (4, 1) x x₀) c c',
        sysLS.IsCfp D₃ D₄ x₀ x p c → sysLS.IsCfp D₆ D₇ x x₀ q c' →
          √(4 * wt x) • (((√(nuLS p * 4))⁻¹ • c).transpose * ((√lam)⁻¹ • P x))
            = (-1 * SignType.sign (kapLS p q) * √(7 * wt x₀)) •
              (((√lam)⁻¹ • P₀ x₀) * ((√(nuLS q * 7))⁻¹ • c')) := by
  obtain ⟨θ, hθ, hi⟩ := sysLS.exists_top grading (finrank_shell 2) (closed 2)
  obtain ⟨P, hP⟩ := sysLS.pairMat hθ (show 4 + 6 = 4 * 2 + 2 by norm_num) D₄ D₆
  obtain ⟨P₀, hP₀⟩ := sysLS.pairMat hθ (show 3 + 7 = 4 * 2 + 2 by norm_num) D₃ D₇
  obtain ⟨ε, he, hε⟩ := sysLS.bil_symm unit_LS (4, 1)
  obtain ⟨lam, hl⟩ := sysLS.pair_orth unit_LS (hg := grading) hε (by exact_mod_cast he) (finrank_shell 2) θ
  have o := hl 4 6 _ _ _ D₄ D₆ P h₄ h₆ hP
  have o₀ := hl 3 7 _ _ _ D₃ D₇ P₀ h₃ h₇ hP₀
  have i := sysLS.pairMat_invertible (finrank_shell 2) hi _ D₄ D₆ hP
  have i₀ := sysLS.pairMat_invertible (finrank_shell 2) hi _ D₃ D₇ hP₀
  refine ⟨θ, lam, P, P₀, hθ, hi, hP, hP₀, fun x => scale_orth (o x) (i x).choose_spec.2,
    fun x => scale_orth (o₀ x) (i₀ x).choose_spec.2, fun x₀ x p q c c' hc hc' => ?_⟩
  ext r s
  obtain ⟨Q, -, hQ⟩ := i x
  have h := sysLS.cfp_hole (k := 3) (l := 6) (by norm_num) (by norm_num) D₃ D₄ D₆ D₇ hP hP₀ p q hc hc'
    (recouple_kapLS p q)
  rw [show (-1 : ℝ) ^ 3 = -1 by norm_num] at h
  have hw : ∀ x, 0 < wt x := fun x => by unfold wt; positivity
  refine congrFun (congrFun (normalized (nuLS_pos p) (nuLS_pos q) (hw x) (hw x₀) (by norm_num) (by norm_num)
    (lam_pos (o x) hQ s) h ?_) r) s
  simp only [kapLS, nuLS, wt]
  linear_combination (kapJ p.2 q.2 ^ 2 * nuJ p.2 * (x₀.2 + 1)) * kap_nu p.1 q.1 + (nuJ q.1 * (x.1 + 1)) * kap_nu p.2 q.2

end LS
