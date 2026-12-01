import LeanFS.WSixJ

/-!
# Standard basis, Clebsch–Gordan coefficients and Edmonds' reduced elements

* `std n q` : the standard basis vector `|j m⟩` of spin `j = n/2`, `q = j - m`; `stdCo q` : the component along it.
* `cg` : **the Clebsch–Gordan coefficient** `⟨j₁ m₁ j₂ m₂|J M⟩` by Racah's formula (Condon–Shortley phases);
  `cg_mul_abs` : its signed square is Racah's `cgSq` (`condonShortley`, `sum_cgSq`). `cg_swap` : exchange of
  `j₁, j₂` gives `(-1)^(j₁+j₂-J)`.
* `coupA_std` : **the matrix of the coupling** `coup.a` in the standard bases is `cg / μ`.
* `IsEdmonds t ρ` : `ρ` is Edmonds' reduced element `⟨x‖t‖c⟩`. `edmonds_coupA`, `rec_of_edmonds` : for
  `t = r · coup.a` this holds exactly when `r = rOfE ρ = (-1)^((k+c-x)/2) ρ μ(k,c;x) / √(x+1)`.
-/

open TensorProduct Corep

namespace RacahGeneral

open Su2Coupling Su2Corep

/-- **The standard basis vector** `|j m⟩` of spin `j = n/2`, `q = j - m`: `√binom(n, q) xⁿ⁻ᵠ yᵠ`. -/
noncomputable def std (n : ℕ) (q : Fin (n + 1)) : V n := ((√(n.choose q : ℝ) : ℝ) : ℂ) • mono n q

/-- The component along `|j m⟩`, `q = j - m`. -/
noncomputable def stdCo {n : ℕ} (q : ℕ) : V n →ₗ[ℂ] ℂ := ((1 / √(n.choose q : ℝ) : ℝ) : ℂ) • co q

/-- **The Clebsch–Gordan coefficient** `⟨j₁ m₁ j₂ m₂|J M⟩` by Racah's formula, doubled angular momenta,
`a = j₁ - m₁`, `b = j₂ - m₂`, `q = J - M`, `p = j₁ + j₂ - J`. -/
noncomputable def cg (n₁ n₂ p a b q : ℕ) : ℝ :=
  if a + b = p + q then (racahSum n₁ n₂ p a b : ℝ) * √(racahRad n₁ n₂ p a b q : ℝ) else 0

lemma racahRad_nonneg (n₁ n₂ p a b q : ℕ) : (0 : ℝ) ≤ (racahRad n₁ n₂ p a b q : ℝ) :=
  Rat.cast_nonneg.mpr (by unfold racahRad; positivity)

/-- Its signed square is Racah's `cgSq`. -/
lemma cg_mul_abs (n₁ n₂ p a b q : ℕ) : cg n₁ n₂ p a b q * |cg n₁ n₂ p a b q| = (cgSq n₁ n₂ p a b q : ℝ) := by
  unfold cg cgSq
  split_ifs
  · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_mul_mul_comm,
      Real.mul_self_sqrt (racahRad_nonneg _ _ _ _ _ _)]
    push_cast; ring
  · simp

lemma racahSum_swap (n₁ n₂ p a b : ℕ) : racahSum n₂ n₁ p b a = (-1) ^ p * racahSum n₁ n₂ p a b := by
  unfold racahSum
  conv_lhs => rw [← Finset.sum_range_reflect]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hz := Finset.mem_range.mp hz
  rw [show p + 1 - 1 - z = p - z by omega]
  by_cases h : z ≤ a ∧ z + b ≤ n₂ ∧ p + a ≤ n₁ + z ∧ p ≤ b + z
  · rw [ite_eq_left (show p - z ≤ b ∧ p - z + a ≤ n₁ ∧ p + b ≤ n₂ + (p - z) ∧ p ≤ a + (p - z) by omega),
      ite_eq_left h, show p - (p - z) = z by omega, show b - (p - z) = b + z - p by omega,
      show n₁ - a - (p - z) = n₁ + z - p - a by omega, show n₂ + (p - z) - p - b = n₂ - b - z by omega,
      show a + (p - z) - p = a - z by omega]
    obtain ⟨d, rfl⟩ : ∃ d, p = z + d := ⟨p - z, by omega⟩
    rw [show z + d - z = d by omega, pow_add]
    rcases neg_one_pow_eq_or ℚ z with h' | h' <;> rw [h'] <;> (push_cast; field_simp)
  · rw [ite_eq_right (show ¬(p - z ≤ b ∧ p - z + a ≤ n₁ ∧ p + b ≤ n₂ + (p - z) ∧ p ≤ a + (p - z)) by omega),
      ite_eq_right h, mul_zero]

lemma racahRad_swap (n₁ n₂ p a b q : ℕ) : racahRad n₂ n₁ p b a q = racahRad n₁ n₂ p a b q := by
  simp only [racahRad, Nat.add_comm n₂ n₁]
  push_cast; ring

/-- **Exchange of `j₁, j₂`**: `⟨j₂ m₂ j₁ m₁|J M⟩ = (-1)^(j₁+j₂-J) ⟨j₁ m₁ j₂ m₂|J M⟩`. -/
lemma cg_swap (n₁ n₂ p a b q : ℕ) : cg n₂ n₁ p b a q = (-1) ^ p * cg n₁ n₂ p a b q := by
  unfold cg
  rw [racahSum_swap, racahRad_swap, Nat.add_comm b a]
  split_ifs <;> push_cast <;> ring

variable {n₁ n₂ : ℕ}

/-- **The matrix of the coupling in the standard bases**: `⟨J M|coup.a|j₁ m₁ j₂ m₂⟩ = ⟨j₁ m₁ j₂ m₂|J M⟩ / μ`. -/
theorem coupA_std {N : ℕ} (p : Lab n₁ n₂ N) {q : ℕ} (hq : q ≤ N) (a : Fin (n₁ + 1)) (b : Fin (n₂ + 1)) :
    stdCo q ((coup n₁ n₂).a N p (std n₁ a ⊗ₜ std n₂ b)) = ((cg n₁ n₂ p.1 a b q / mu n₁ n₂ p.1 : ℝ) : ℂ) := by
  obtain ⟨h₁, h₂, hN⟩ := lab_le p
  have ha : (a : ℕ) ≤ n₁ := by omega
  have hb : (b : ℕ) ≤ n₂ := by omega
  rw [std, std, TensorProduct.smul_tmul_smul, map_smul, stdCo, LinearMap.smul_apply, map_smul, co_coup p hq,
    smul_eq_mul, smul_eq_mul]
  suffices key : 1 / √(N.choose q : ℝ) * (√(n₁.choose a : ℝ) * √(n₂.choose b : ℝ) *
      ((racahV n₁ n₂ p.1 q (a, b) / (kf n₁ n₂ p.1 * normK n₁ n₂ p.1) : ℚ) : ℝ)) =
      cg n₁ n₂ p.1 a b q / mu n₁ n₂ p.1 by
    have := congrArg (fun x : ℝ => (x : ℂ)) key
    push_cast at this ⊢
    linear_combination this
  have hK := normK_pos n₁ n₂ p.1
  have hk := kf_pos n₁ n₂ p.1
  have hc₁ : (0 : ℝ) < n₁.choose a := by exact_mod_cast Nat.choose_pos ha
  have hc₂ : (0 : ℝ) < n₂.choose b := by exact_mod_cast Nat.choose_pos hb
  have hcN : (0 : ℝ) < N.choose q := by exact_mod_cast Nat.choose_pos hq
  unfold cg mu
  simp only [racahV]
  split_ifs with h
  · set F : ℕ := (a : ℕ).factorial * (n₁ - a).factorial * (b : ℕ).factorial * (n₂ - b).factorial
    have hR : racahRad n₁ n₂ p.1 a b q =
        (F : ℚ) ^ 2 * ((n₁.choose a : ℚ) * n₂.choose b / (N.choose q * normK n₁ n₂ p.1)) := by
      simp only [racahRad, normK, F, show n₁ + n₂ - 2 * (p.1 : ℕ) = N by omega]
      rw [Nat.cast_choose ℚ ha, Nat.cast_choose ℚ hb, Nat.cast_choose ℚ hq]
      push_cast
      field_simp
    have hR' : (racahRad n₁ n₂ p.1 a b q : ℝ) =
        (F : ℝ) ^ 2 * ((n₁.choose a : ℝ) * n₂.choose b / (N.choose q * (normK n₁ n₂ p.1 : ℝ))) := by
      rw [hR]; push_cast; ring
    have hKr : (0 : ℝ) < (normK n₁ n₂ p.1 : ℝ) := by exact_mod_cast hK
    have hkr : (0 : ℝ) < (kf n₁ n₂ p.1 : ℝ) := by exact_mod_cast hk
    rw [hR', Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_div (by positivity),
      Real.sqrt_mul hc₁.le, Real.sqrt_mul hcN.le]
    have hsK : 0 < √(normK n₁ n₂ p.1 : ℝ) := Real.sqrt_pos.mpr hKr
    have hsN : 0 < √(N.choose q : ℝ) := Real.sqrt_pos.mpr hcN
    have hK2 := Real.mul_self_sqrt hKr.le
    push_cast
    field_simp
    rw [Real.sq_sqrt hKr.le]
  · simp

/-! ### Edmonds' reduced elements -/

/-- **`ρ` is Edmonds' reduced element** `⟨x‖t‖c⟩` of `t : V k ⊗ V c → V x` (a tensor operator of rank `k/2`):
`⟨x m|t_q|c m'⟩ = ⟨c m' k q|x m⟩ ⟨x‖t‖c⟩ / √(2x+1)` in the standard bases, `t_q = t(|k q⟩ ⊗ ·)`. For integer rank
this is Edmonds' (5.4.1), `(-1)^(x-m) (x k c; -m q m') ⟨x‖t‖c⟩`, by the relation of the 3j symbol to the Clebsch–Gordan
coefficient and its symmetries (Edmonds (3.7.3)–(3.7.5); not formalized here). -/
def IsEdmonds {k c x : ℕ} (t : V k ⊗[ℂ] V c →ₗ[ℂ] V x) (ρ : ℝ) : Prop :=
  ∀ (i : Fin (k + 1)) (j : Fin (c + 1)) (q : ℕ), q ≤ x →
    stdCo q (t (std k i ⊗ₜ std c j)) = ((cg c k ((k + c - x) / 2) j i q * ρ / √((x + 1 : ℕ) : ℝ) : ℝ) : ℂ)

/-- The reduced element relative to `coup` of the operator with Edmonds' element `ρ`. -/
noncomputable def rOfE (k c x : ℕ) (ρ : ℝ) : ℝ :=
  (-1) ^ ((k + c - x) / 2) * ρ * mu k c ((k + c - x) / 2) / √((x + 1 : ℕ) : ℝ)

variable {k c x : ℕ}

lemma lab_half (p : Lab k c x) : (k + c - x) / 2 = p.1 := by
  obtain ⟨_, _, h⟩ := lab_le p; omega

/-- **`rOfE ρ · coup.a` has Edmonds' element `ρ`.** -/
theorem edmonds_coupA (p : Lab k c x) (ρ : ℝ) : IsEdmonds (((rOfE k c x ρ : ℝ) : ℂ) • (coup k c).a x p) ρ := by
  intro i j q hq
  rw [LinearMap.smul_apply, map_smul, coupA_std p hq, smul_eq_mul, ← Complex.ofReal_mul, lab_half p]
  congr 1
  rw [rOfE, lab_half p, show cg k c p.1 i j q = (-1) ^ (p.1 : ℕ) * cg c k p.1 j i q from cg_swap _ _ _ _ _ _]
  have := mu_pos k c p.1
  rcases neg_one_pow_eq_or ℝ (p.1 : ℕ) with h' | h' <;> rw [h'] <;> field_simp

/-- **Edmonds' element is unique.** -/
theorem edmonds_unique (p : Lab k c x) {t : V k ⊗[ℂ] V c →ₗ[ℂ] V x} {ρ ρ' : ℝ} (h : IsEdmonds t ρ)
    (h' : IsEdmonds t ρ') : ρ = ρ' := by
  obtain ⟨h₁, h₂, -⟩ := lab_le p
  have e := (h ⟨p.1, by omega⟩ 0 0 (Nat.zero_le _)).symm.trans (h' ⟨p.1, by omega⟩ 0 0 (Nat.zero_le _))
  rw [lab_half p] at e
  have e' := Complex.ofReal_injective e
  have hcg : cg c k p.1 0 p.1 0 ≠ 0 := fun h0 => by
    have hs := condonShortley (n₁ := c) (n₂ := k) (p := p.1) h₂ h₁
    have := cg_mul_abs c k p.1 0 p.1 0
    rw [h0, zero_mul] at this
    exact hs.ne' (by exact_mod_cast this.symm)
  have hx : 0 < √((x + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  simp only [Fin.val_zero] at e'
  field_simp at e'
  exact e'

/-- **The reduced element relative to `coup` from Edmonds' element**: if `r · coup.a` has Edmonds' element `ρ`,
then `r = rOfE ρ`. -/
theorem rec_of_edmonds (p : Lab k c x) {r ρ : ℝ} (h : IsEdmonds (((r : ℝ) : ℂ) • (coup k c).a x p) ρ) :
    r = rOfE k c x ρ := by
  obtain ⟨ρ₀, hρ₀⟩ : ∃ ρ₀, ρ₀ = (-1) ^ (p.1 : ℕ) * √((x + 1 : ℕ) : ℝ) * r / mu k c p.1 := ⟨_, rfl⟩
  have hr : rOfE k c x ρ₀ = r := by
    have := mu_pos k c p.1
    have hx : 0 < √((x + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    rw [rOfE, lab_half p, hρ₀]
    rcases neg_one_pow_eq_or ℝ (p.1 : ℕ) with h' | h' <;> rw [h'] <;> field_simp
  have h₀ := edmonds_coupA p ρ₀
  rw [hr] at h₀
  rw [edmonds_unique p h h₀, hr]

end RacahGeneral
