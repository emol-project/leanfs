import LeanFS.StdBasis
import LeanFS.SixJClosed

/-!
# Wigner's 3j symbol and the Clebsch–Gordan coefficients (stages 216, 217)

Doubled angular momenta `n_i = 2 j_i`; the projections are encoded as `a = j₁ - m₁`, `b = j₂ - m₂`, `c = j₃ - m₃`
(natural numbers, `a ≤ n₁`, …, `2(a + b + c) = n₁ + n₂ + n₃`, i.e. `m₁ + m₂ + m₃ = 0`). `cg n₁ n₂ p a b q` is Racah's
formula for `⟨j₁ m₁ j₂ m₂|J M⟩` (`StdBasis`, `p = j₁ + j₂ - J`, `q = J - M`).

* **`threej`** : **Edmonds (3.7.3)**, `(j₁ j₂ j₃; m₁ m₂ m₃) = (-1)^(j₁-j₂-m₃) ⟨j₁ m₁ j₂ m₂|j₃ -m₃⟩ / √(2j₃ + 1)`
  (`threej_cg`), the phase written as `(-1)^((n₁+n₂+n₃)/2 + n₂ + n₃ + c)`.
* `racahRad_three` : the radicand is `(2j₃ + 1) Δ(j₁ j₂ j₃) ∏ᵢ (jᵢ + mᵢ)! (jᵢ - mᵢ)!`; **`threej_racah`** : **Racah's
  symmetric form** `threej = (-1)^E √(Δ ∏ᵢ (jᵢ + mᵢ)! (jᵢ - mᵢ)!) · racahSum`.
* `racahSum_neg`, `racahRad_neg`, `cg_neg` : `⟨j₁ -m₁ j₂ -m₂|J -M⟩ = (-1)^(j₁+j₂-J) ⟨j₁ m₁ j₂ m₂|J M⟩`.
* **`threej_swap12`** : exchanging the first two columns gives `(-1)^(j₁+j₂+j₃)`; **`threej_neg`** : so does
  `m ↦ -m`.
* `tri_cyc`, `racahSum_cyc` : shifting the index of Racah's sum permutes its six factorials;
  **`threej_cyc`** : **the cyclic permutation of the columns leaves the 3j symbol unchanged**. With `threej_swap12`
  these give all permutations.

Numbers: `checks/check_threej.py`.
-/

namespace RacahGeneral

open Su2Coupling

/-- Two powers of `-1` with exponents of the same parity agree. -/
lemma neg_one_pow_congr {R : Type*} [Ring R] {k l : ℕ} (h : k % 2 = l % 2) :
    ((-1 : R) ^ k) = (-1) ^ l := by
  rw [neg_one_pow_eq_pow_mod_two, h, ← neg_one_pow_eq_pow_mod_two]

/-- The conditions of a nonzero 3j symbol: triangle, `|mᵢ| ≤ jᵢ`, `m₁ + m₂ + m₃ = 0`. -/
abbrev TJ (n₁ n₂ n₃ a b c : ℕ) : Prop :=
  n₃ ≤ n₁ + n₂ ∧ n₁ ≤ n₂ + n₃ ∧ n₂ ≤ n₁ + n₃ ∧ a ≤ n₁ ∧ b ≤ n₂ ∧ c ≤ n₃ ∧ 2 * (a + b + c) = n₁ + n₂ + n₃

/-- **Wigner's 3j symbol** `(j₁ j₂ j₃; m₁ m₂ m₃)`, doubled angular momenta, `a = j₁ - m₁`, `b = j₂ - m₂`,
`c = j₃ - m₃`: Edmonds (3.7.3), `(-1)^(j₁-j₂-m₃) ⟨j₁ m₁ j₂ m₂|j₃ -m₃⟩ / √(2j₃ + 1)`. -/
noncomputable def threej (n₁ n₂ n₃ a b c : ℕ) : ℝ :=
  if TJ n₁ n₂ n₃ a b c then
    (-1) ^ ((n₁ + n₂ + n₃) / 2 + n₂ + n₃ + c) * cg n₁ n₂ ((n₁ + n₂ - n₃) / 2) a b (n₃ - c) / √((n₃ : ℝ) + 1)
  else 0

/-- **The 3j symbol and the Clebsch–Gordan coefficient** (Edmonds (3.7.3)). -/
theorem threej_cg {n₁ n₂ n₃ a b c : ℕ} (h : TJ n₁ n₂ n₃ a b c) :
    threej n₁ n₂ n₃ a b c =
      (-1) ^ ((n₁ + n₂ + n₃) / 2 + n₂ + n₃ + c) * cg n₁ n₂ ((n₁ + n₂ - n₃) / 2) a b (n₃ - c) / √((n₃ : ℝ) + 1) :=
  ite_eq_left h

/-! ### Racah's symmetric form -/

/-- The radicand of the 3j symbol: `racahRad = (2j₃ + 1) Δ(j₁ j₂ j₃) ∏ᵢ (jᵢ + mᵢ)! (jᵢ - mᵢ)!`. -/
lemma racahRad_three {n₁ n₂ n₃ a b c : ℕ} (h : TJ n₁ n₂ n₃ a b c) :
    racahRad n₁ n₂ ((n₁ + n₂ - n₃) / 2) a b (n₃ - c) = ((n₃ : ℚ) + 1) * (tri n₁ n₂ n₃ *
      (a.factorial * (n₁ - a).factorial * b.factorial * (n₂ - b).factorial * c.factorial * (n₃ - c).factorial)) := by
  obtain ⟨h₁, h₂, h₃, ha, hb, hc, hs⟩ := h
  have hf : ((n₁ + n₂ + n₃) / 2 + 1).factorial ≠ 0 := Nat.factorial_ne_zero _
  rw [racahRad, tri, show n₁ + n₂ - 2 * ((n₁ + n₂ - n₃) / 2) = n₃ by omega, Nat.sub_sub_self hc,
    show n₁ - (n₁ + n₂ - n₃) / 2 = (n₁ + n₃ - n₂) / 2 by omega, show n₂ - (n₁ + n₂ - n₃) / 2 = (n₂ + n₃ - n₁) / 2 by omega,
    show n₁ + n₂ - (n₁ + n₂ - n₃) / 2 + 1 = (n₁ + n₂ + n₃) / 2 + 1 by omega]
  push_cast
  field_simp

/-- **Racah's symmetric form of the 3j symbol**:
`(j₁ j₂ j₃; m₁ m₂ m₃) = (-1)^E √(Δ(j₁ j₂ j₃) ∏ᵢ (jᵢ + mᵢ)! (jᵢ - mᵢ)!) · racahSum`. -/
theorem threej_racah {n₁ n₂ n₃ a b c : ℕ} (h : TJ n₁ n₂ n₃ a b c) :
    threej n₁ n₂ n₃ a b c = (-1) ^ ((n₁ + n₂ + n₃) / 2 + n₂ + n₃ + c) *
      √((tri n₁ n₂ n₃ * (a.factorial * (n₁ - a).factorial * b.factorial * (n₂ - b).factorial * c.factorial *
        (n₃ - c).factorial) : ℚ) : ℝ) * (racahSum n₁ n₂ ((n₁ + n₂ - n₃) / 2) a b : ℝ) := by
  have hab : a + b = (n₁ + n₂ - n₃) / 2 + (n₃ - c) := by obtain ⟨h₁, -, -, -, -, hc, hs⟩ := h; omega
  have hn : (0 : ℝ) < (n₃ : ℝ) + 1 := by positivity
  rw [threej_cg h, cg, ite_eq_left hab, racahRad_three h]
  push_cast
  rw [Real.sqrt_mul hn.le, mul_comm (√((n₃ : ℝ) + 1)), ← mul_assoc, mul_div_assoc, ← mul_assoc]
  have hs : √((n₃ : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr hn).ne'
  field_simp

/-! ### Reflection `m ↦ -m` -/

lemma racahSum_neg {n₁ n₂ p a b : ℕ} (ha : a ≤ n₁) (hb : b ≤ n₂) :
    racahSum n₁ n₂ p (n₁ - a) (n₂ - b) = (-1) ^ p * racahSum n₁ n₂ p a b := by
  unfold racahSum
  conv_lhs => rw [← Finset.sum_range_reflect]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hz := Finset.mem_range.mp hz
  rw [show p + 1 - 1 - z = p - z by omega]
  by_cases h : z ≤ a ∧ z + b ≤ n₂ ∧ p + a ≤ n₁ + z ∧ p ≤ b + z
  · rw [ite_eq_left (show p - z ≤ n₁ - a ∧ p - z + (n₂ - b) ≤ n₂ ∧ p + (n₁ - a) ≤ n₁ + (p - z) ∧
        p ≤ n₂ - b + (p - z) by omega), ite_eq_left h, show p - (p - z) = z by omega,
      show n₁ - a - (p - z) = n₁ + z - p - a by omega, show n₂ - (n₂ - b) - (p - z) = b + z - p by omega,
      show n₁ + (p - z) - p - (n₁ - a) = a - z by omega, show n₂ - b + (p - z) - p = n₂ - b - z by omega]
    obtain ⟨d, rfl⟩ : ∃ d, p = z + d := ⟨p - z, by omega⟩
    rw [show z + d - z = d by omega, pow_add]
    rcases neg_one_pow_eq_or ℚ z with h' | h' <;> rw [h'] <;> (push_cast; field_simp)
  · rw [ite_eq_right (show ¬(p - z ≤ n₁ - a ∧ p - z + (n₂ - b) ≤ n₂ ∧ p + (n₁ - a) ≤ n₁ + (p - z) ∧
        p ≤ n₂ - b + (p - z)) by omega), ite_eq_right h, mul_zero]

lemma racahRad_neg {n₁ n₂ p a b q : ℕ} (ha : a ≤ n₁) (hb : b ≤ n₂) (hq : q ≤ n₁ + n₂ - 2 * p) :
    racahRad n₁ n₂ p (n₁ - a) (n₂ - b) (n₁ + n₂ - 2 * p - q) = racahRad n₁ n₂ p a b q := by
  simp only [racahRad, Nat.sub_sub_self ha, Nat.sub_sub_self hb, Nat.sub_sub_self hq]
  push_cast; ring

/-- **`⟨j₁ -m₁ j₂ -m₂|J -M⟩ = (-1)^(j₁+j₂-J) ⟨j₁ m₁ j₂ m₂|J M⟩`.** -/
lemma cg_neg {n₁ n₂ p a b q : ℕ} (ha : a ≤ n₁) (hb : b ≤ n₂) (hp : 2 * p ≤ n₁ + n₂) (hq : q ≤ n₁ + n₂ - 2 * p) :
    cg n₁ n₂ p (n₁ - a) (n₂ - b) (n₁ + n₂ - 2 * p - q) = (-1) ^ p * cg n₁ n₂ p a b q := by
  have hiff : n₁ - a + (n₂ - b) = p + (n₁ + n₂ - 2 * p - q) ↔ a + b = p + q := by omega
  unfold cg
  rw [racahSum_neg ha hb, racahRad_neg ha hb hq]
  by_cases h : a + b = p + q
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]; push_cast; ring
  · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h, mul_zero]

/-! ### The symmetries -/

/-- **Exchange of the first two columns**: `(j₂ j₁ j₃; m₂ m₁ m₃) = (-1)^(j₁+j₂+j₃) (j₁ j₂ j₃; m₁ m₂ m₃)`. -/
theorem threej_swap12 (n₁ n₂ n₃ a b c : ℕ) :
    threej n₂ n₁ n₃ b a c = (-1) ^ ((n₁ + n₂ + n₃) / 2) * threej n₁ n₂ n₃ a b c := by
  unfold threej
  by_cases h : TJ n₁ n₂ n₃ a b c
  · rw [ite_eq_left (by obtain ⟨h₁, h₂, h₃, ha, hb, hc, hs⟩ := h; exact ⟨by omega, by omega, by omega, hb, ha, hc, by omega⟩),
      ite_eq_left h, Nat.add_comm n₂ n₁, cg_swap]
    have hs : (-1 : ℝ) ^ ((n₁ + n₂ + n₃) / 2 + n₁ + n₃ + c) * (-1) ^ ((n₁ + n₂ - n₃) / 2) =
        (-1) ^ ((n₁ + n₂ + n₃) / 2) * (-1) ^ ((n₁ + n₂ + n₃) / 2 + n₂ + n₃ + c) := by
      rw [← pow_add, ← pow_add]
      exact neg_one_pow_congr (by obtain ⟨h₁, h₂, h₃, ha, hb, hc, hs⟩ := h; omega)
    rw [← mul_assoc, hs]
    ring
  · rw [ite_eq_right (by intro h'; obtain ⟨h₁, h₂, h₃, ha, hb, hc, hs⟩ := h'; exact h ⟨by omega, by omega, by omega, hb, ha,
      hc, by omega⟩), ite_eq_right h, mul_zero]

/-- **Reflection `m ↦ -m`**: `(j₁ j₂ j₃; -m₁ -m₂ -m₃) = (-1)^(j₁+j₂+j₃) (j₁ j₂ j₃; m₁ m₂ m₃)`. -/
theorem threej_neg {n₁ n₂ n₃ a b c : ℕ} (ha : a ≤ n₁) (hb : b ≤ n₂) (hc : c ≤ n₃) :
    threej n₁ n₂ n₃ (n₁ - a) (n₂ - b) (n₃ - c) = (-1) ^ ((n₁ + n₂ + n₃) / 2) * threej n₁ n₂ n₃ a b c := by
  unfold threej
  by_cases h : TJ n₁ n₂ n₃ a b c
  · obtain ⟨h₁, h₂, h₃, -, -, -, hs⟩ := h
    rw [ite_eq_left ⟨h₁, h₂, h₃, Nat.sub_le _ _, Nat.sub_le _ _, Nat.sub_le _ _, by omega⟩,
      ite_eq_left ⟨h₁, h₂, h₃, ha, hb, hc, hs⟩,
      show n₃ - (n₃ - c) = n₁ + n₂ - 2 * ((n₁ + n₂ - n₃) / 2) - (n₃ - c) by omega,
      cg_neg ha hb (by omega) (by omega)]
    have hsg : (-1 : ℝ) ^ ((n₁ + n₂ + n₃) / 2 + n₂ + n₃ + (n₃ - c)) * (-1) ^ ((n₁ + n₂ - n₃) / 2) =
        (-1) ^ ((n₁ + n₂ + n₃) / 2) * (-1) ^ ((n₁ + n₂ + n₃) / 2 + n₂ + n₃ + c) := by
      rw [← pow_add, ← pow_add]
      exact neg_one_pow_congr (by omega)
    rw [← mul_assoc, hsg]
    ring
  · rw [ite_eq_right (by intro h'; obtain ⟨h₁, h₂, h₃, -, -, -, hs⟩ := h'; exact h ⟨h₁, h₂, h₃, ha, hb, hc, by omega⟩),
      ite_eq_right h, mul_zero]

/-! ### The cyclic permutation (stage 217) -/

/-- `Δ` is symmetric: `Δ(j₂ j₃ j₁) = Δ(j₁ j₂ j₃)`. -/
lemma tri_cyc (n₁ n₂ n₃ : ℕ) : tri n₂ n₃ n₁ = tri n₁ n₂ n₃ := by
  simp only [tri]
  rw [show n₂ + n₁ - n₃ = n₁ + n₂ - n₃ by omega, show n₃ + n₁ - n₂ = n₁ + n₃ - n₂ by omega,
    show n₂ + n₃ + n₁ = n₁ + n₂ + n₃ by omega]
  ring

/-- **Racah's sum under the cyclic permutation**: shifting the summation index by `j₂ - m₂ - (j₁ + j₂ - j₃)`
permutes the six factorials, so `racahSum(j₂ j₃; m₂ m₃) = (-1)^(b + p) racahSum(j₁ j₂; m₁ m₂)`. -/
lemma racahSum_cyc {n₁ n₂ n₃ a b c : ℕ} (h : TJ n₁ n₂ n₃ a b c) :
    racahSum n₂ n₃ ((n₂ + n₃ - n₁) / 2) b c =
      (-1) ^ (b + (n₁ + n₂ - n₃) / 2) * racahSum n₁ n₂ ((n₁ + n₂ - n₃) / 2) a b := by
  obtain ⟨h₁, h₂, h₃, ha, hb, hc, hs⟩ := h
  obtain ⟨p, hp⟩ : ∃ p, p = (n₁ + n₂ - n₃) / 2 := ⟨_, rfl⟩
  obtain ⟨p', hp'⟩ : ∃ p', p' = (n₂ + n₃ - n₁) / 2 := ⟨_, rfl⟩
  rw [← hp, ← hp']
  unfold racahSum
  rw [Finset.mul_sum]
  refine Finset.sum_bij_ne_zero (fun w _ _ => w + p - b) ?_ ?_ ?_ ?_
  · intro w _ hf
    split_ifs at hf with hw
    · exact Finset.mem_range.mpr (by omega)
    · exact absurd rfl hf
  · intro w₁ _ hf₁ w₂ _ hf₂ heq
    split_ifs at hf₁ hf₂ with hw₁ hw₂
    · omega
    all_goals exact absurd rfl (by assumption)
  · intro z hz hg
    by_cases hcz : z ≤ a ∧ z + b ≤ n₂ ∧ p + a ≤ n₁ + z ∧ p ≤ b + z
    · have hz' := Finset.mem_range.mp hz
      refine ⟨z + b - p, Finset.mem_range.mpr (by omega), ?_, by omega⟩
      rw [ite_eq_left (show z + b - p ≤ b ∧ z + b - p + c ≤ n₃ ∧ p' + b ≤ n₂ + (z + b - p) ∧
        p' ≤ c + (z + b - p) by omega)]
      exact div_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (Nat.cast_ne_zero.mpr (by positivity))
    · rw [ite_eq_right hcz, mul_zero] at hg
      exact absurd rfl hg
  · intro w hw0 hf
    have := Finset.mem_range.mp hw0
    split_ifs at hf with hw
    · rw [ite_eq_left hw, ite_eq_left (show w + p - b ≤ a ∧ w + p - b + b ≤ n₂ ∧ p + a ≤ n₁ + (w + p - b) ∧
          p ≤ b + (w + p - b) by omega),
        show p - (w + p - b) = b - w by omega, show a - (w + p - b) = n₃ - c - w by omega,
        show n₂ - b - (w + p - b) = p' - w by omega, show n₁ + (w + p - b) - p - a = c + w - p' by omega,
        show b + (w + p - b) - p = w by omega, show n₂ + w - p' - b = w + p - b by omega, ← mul_div_assoc,
        ← pow_add, neg_one_pow_congr (show w % 2 = (b + p + (w + p - b)) % 2 by omega)]
      push_cast
      ring
    · exact absurd rfl hf

/-- **The cyclic permutation**: `(j₂ j₃ j₁; m₂ m₃ m₁) = (j₁ j₂ j₃; m₁ m₂ m₃)`. -/
theorem threej_cyc (n₁ n₂ n₃ a b c : ℕ) : threej n₂ n₃ n₁ b c a = threej n₁ n₂ n₃ a b c := by
  by_cases h : TJ n₁ n₂ n₃ a b c
  · have h' : TJ n₂ n₃ n₁ b c a := by
      obtain ⟨h₁, h₂, h₃, ha, hb, hc, hs⟩ := h
      exact ⟨by omega, by omega, by omega, hb, hc, ha, by omega⟩
    rw [threej_racah h', threej_racah h, racahSum_cyc h]
    have hR : tri n₂ n₃ n₁ * (b.factorial * (n₂ - b).factorial * c.factorial * (n₃ - c).factorial * a.factorial *
        (n₁ - a).factorial) = tri n₁ n₂ n₃ * (a.factorial * (n₁ - a).factorial * b.factorial * (n₂ - b).factorial *
        c.factorial * (n₃ - c).factorial) := by
      rw [tri_cyc]; ring
    have hsg : (-1 : ℝ) ^ ((n₂ + n₃ + n₁) / 2 + n₃ + n₁ + a) * (-1) ^ (b + (n₁ + n₂ - n₃) / 2) =
        (-1) ^ ((n₁ + n₂ + n₃) / 2 + n₂ + n₃ + c) := by
      rw [← pow_add]
      exact neg_one_pow_congr (by obtain ⟨h₁, h₂, h₃, ha, hb, hc, hs⟩ := h; omega)
    rw [hR]
    push_cast
    rw [← hsg]
    ring
  · rw [threej, threej, ite_eq_right h, ite_eq_right (fun h' => h (by
      obtain ⟨h₁, h₂, h₃, hb, hc, ha, hs⟩ := h'
      exact ⟨by omega, by omega, by omega, ha, hb, hc, by omega⟩))]

end RacahGeneral
