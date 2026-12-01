import LeanFS.Su2Racah

/-!
# Racah's coefficients for all spins: sign and recurrences

Statements of `Su2Coupling` that were checked for `n₁, n₂ ≤ 4`, now for all `n₁ n₂ p q`:
* `condonShortley` : `⟨j₁ j₁, j₂ J-j₁ | J J⟩ > 0`.
* `Y_raise`, `Y_lower` : the recurrences of the alternating sums.
* `raise` : `e R_(q+1) = (N - q) R_q`.
-/

open Matrix

namespace RacahGeneral

open Su2Coupling Su2Corep

/-! ### Sign -/

lemma Z_top (n₁ n₂ p : ℕ) : Z n₁ n₂ p 0 p = 1 := by
  rw [Z, Finset.sum_eq_single 0]
  · simp
  · intro z _ hz
    rw [ite_eq_right (by omega)]
  · simp

/-- **Condon–Shortley** for all spins. -/
theorem condonShortley {n₁ n₂ p : ℕ} (h₁ : p ≤ n₁) (h₂ : p ≤ n₂) : 0 < cgSq n₁ n₂ p 0 p 0 := by
  have hS : 0 < racahSum n₁ n₂ p 0 p := by
    rw [racahSum_eq h₁ h₂, Z_top]
    positivity
  have hR : 0 < racahRad n₁ n₂ p 0 p 0 := by
    unfold racahRad
    positivity
  rw [cgSq, ite_eq_left (by omega)]
  exact mul_pos (mul_pos hS (abs_pos.mpr hS.ne')) hR

/-! ### Recurrences of the sums -/

/-- Binomial coefficient with an integer lower index (zero for negative index). -/
def ch (n : ℕ) (k : ℤ) : ℤ := if 0 ≤ k then (n.choose k.toNat : ℤ) else 0

lemma ch_succ (n : ℕ) (k : ℤ) : (k + 1) * ch n (k + 1) = (n - k) * ch n k := by
  rcases lt_trichotomy k (-1) with h | rfl | h
  · rw [ch, ch, ite_eq_right (by omega), ite_eq_right (by omega)]; simp
  · simp [ch]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m := ⟨k.toNat, by omega⟩
    rw [ch, ch, ite_eq_left (by omega), ite_eq_left (by omega), show ((m : ℤ) + 1).toNat = m + 1 by omega,
      Int.toNat_natCast]
    rcases le_or_gt m n with hm | hm
    · have := Nat.choose_succ_right_eq n m
      have h2 : ((n.choose (m + 1) : ℤ)) * (m + 1) = n.choose m * (n - m) := by
        rw [← Nat.cast_sub hm]; exact_mod_cast this
      linarith
    · rw [Nat.choose_eq_zero_of_lt hm, Nat.choose_eq_zero_of_lt (by omega)]; simp

/-- The sum with integer indices. -/
def Y (m l p : ℕ) (a b : ℤ) : ℤ :=
  ∑ z ∈ Finset.range (p + 1), (-1) ^ z * p.choose z * ch m (a - z) * ch l (b + z - p)

lemma Z_eq (n₁ n₂ p a b : ℕ) : Z n₁ n₂ p a b = Y (n₁ - p) (n₂ - p) p a b := by
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h : z ≤ a ∧ p ≤ b + z
  · rw [ite_eq_left h, ch, ch, ite_eq_left (by omega), ite_eq_left (by omega),
      show ((a : ℤ) - z).toNat = a - z by omega, show ((b : ℤ) + z - p).toNat = b + z - p by omega]
    push_cast; ring
  · rw [ite_eq_right h]
    rcases not_and_or.mp h with h | h
    · rw [ch, ite_eq_right (by omega)]; ring
    · rw [show ch (n₂ - p) ((b : ℤ) + z - p) = 0 by rw [ch, ite_eq_right (by omega)]]; ring

/-- The shift `z → z + 1` used in both recurrences. -/
lemma shift (p : ℕ) (F : ℕ → ℤ) :
    ∑ z ∈ Finset.range (p + 1), (-1) ^ z * p.choose z * z * F z
      = -∑ z ∈ Finset.range (p + 1), (-1) ^ z * p.choose z * (p - z) * F (z + 1) := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ _ p, sub_self]
  simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hz := Finset.mem_range.mp hz
  have h : (p.choose (z + 1) : ℤ) * (z + 1) = p.choose z * (p - z) := by
    rw [← Nat.cast_sub hz.le]; exact_mod_cast Nat.choose_succ_right_eq p z
  push_cast
  linear_combination (-1) ^ (z + 1) * F (z + 1) * h

theorem Y_raise (m l p : ℕ) (a b : ℤ) :
    (a + 1) * Y m l p (a + 1) b + (b + 1) * Y m l p a (b + 1) = (m + l + p - a - b) * Y m l p a b := by
  have hs := shift p fun z => ch m (a + 1 - z) * ch l (b + z - p)
  simp only [Y, Finset.mul_sum, ← Finset.sum_add_distrib]
  have e : ∀ z ∈ Finset.range (p + 1),
      (a + 1) * ((-1) ^ z * p.choose z * ch m (a + 1 - z) * ch l (b + z - p)) +
        (b + 1) * ((-1) ^ z * p.choose z * ch m (a - z) * ch l (b + 1 + z - p))
      = (m + l + p - a - b) * ((-1) ^ z * p.choose z * ch m (a - z) * ch l (b + z - p)) +
        ((-1) ^ z * p.choose z * z * (ch m (a + 1 - z) * ch l (b + z - p)) +
          (-1) ^ z * p.choose z * (p - z) * (ch m (a - z) * ch l (b + 1 + z - p))) := fun z _ => by
    have h1 := ch_succ m (a - z)
    have h2 := ch_succ l (b + z - p)
    rw [show a - z + 1 = a + 1 - z by ring] at h1
    rw [show b + z - p + 1 = b + 1 + z - p by ring] at h2
    linear_combination ((-1) ^ z * p.choose z * ch l (b + z - p)) * h1 +
      ((-1) ^ z * p.choose z * ch m (a - z)) * h2
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_add_distrib, hs]
  have e2 : ∀ z : ℕ, ch m (a + 1 - (z + 1 : ℕ)) * ch l (b + (z + 1 : ℕ) - p)
      = ch m (a - z) * ch l (b + 1 + z - p) := fun z => by
    push_cast; congr 2 <;> ring
  simp only [e2]
  ring

theorem Y_lower (m l p : ℕ) (a b : ℤ) :
    (m + p - a + 1) * Y m l p (a - 1) b + (l + p - b + 1) * Y m l p a (b - 1)
      = (a + b - p) * Y m l p a b := by
  have hs := shift p fun z => ch m (a - z) * ch l (b - 1 + z - p)
  simp only [Y, Finset.mul_sum, ← Finset.sum_add_distrib]
  have e : ∀ z ∈ Finset.range (p + 1),
      (m + p - a + 1) * ((-1) ^ z * p.choose z * ch m (a - 1 - z) * ch l (b + z - p)) +
        (l + p - b + 1) * ((-1) ^ z * p.choose z * ch m (a - z) * ch l (b - 1 + z - p))
      = (a + b - p) * ((-1) ^ z * p.choose z * ch m (a - z) * ch l (b + z - p)) +
        ((-1) ^ z * p.choose z * z * (ch m (a - z) * ch l (b - 1 + z - p)) +
          (-1) ^ z * p.choose z * (p - z) * (ch m (a - 1 - z) * ch l (b + z - p))) := fun z _ => by
    have h1 := ch_succ m (a - 1 - z)
    have h2 := ch_succ l (b - 1 + z - p)
    rw [show a - 1 - z + 1 = a - z by ring] at h1
    rw [show b - 1 + z - p + 1 = b + z - p by ring] at h2
    linear_combination (-((-1) ^ z * p.choose z * ch l (b + z - p))) * h1 -
      ((-1) ^ z * p.choose z * ch m (a - z)) * h2
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_add_distrib, hs]
  have e2 : ∀ z : ℕ, ch m (a - (z + 1 : ℕ)) * ch l (b - 1 + (z + 1 : ℕ) - p)
      = ch m (a - 1 - z) * ch l (b + z - p) := fun z => by
    push_cast; congr 2 <;> ring
  simp only [e2]
  ring

/-! ### Ladder -/

def fa (n a : ℕ) : ℚ := a.factorial * (n - a).factorial

lemma fa_up {n a : ℕ} (h : a < n) : ((n : ℚ) - a) * fa n (a + 1) = (a + 1) * fa n a := by
  obtain ⟨k, rfl⟩ : ∃ k, n = a + 1 + k := ⟨n - a - 1, by omega⟩
  rw [fa, fa, show a + 1 + k - (a + 1) = k by omega, show a + 1 + k - a = k + 1 by omega,
    Nat.factorial_succ, Nat.factorial_succ]
  push_cast; ring

lemma racahV_eq {n₁ n₂ p : ℕ} (h₁ : p ≤ n₁) (h₂ : p ≤ n₂) (q : ℕ) (x : Idx n₁ n₂) :
    racahV n₁ n₂ p q x = if (x.1 : ℕ) + x.2 = p + q then fa n₁ x.1 * fa n₂ x.2 *
      (Y (n₁ - p) (n₂ - p) p x.1 x.2 / (p.factorial * (n₁ - p).factorial * (n₂ - p).factorial : ℕ))
      else 0 := by
  simp only [racahV, racahSum_eq h₁ h₂, Z_eq, fa]
  split_ifs
  · push_cast; ring
  · rfl

lemma Y_out (m l p : ℕ) {a b : ℤ} (h : a < 0 ∨ b < 0 ∨ m + p < a ∨ l + p < b) : Y m l p a b = 0 := by
  have hc : ∀ (n : ℕ) (k : ℤ), k < 0 ∨ n < k → ch n k = 0 := fun n k hk => by
    rw [ch]
    split_ifs
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; rfl
    · rfl
  refine Finset.sum_eq_zero fun z hz => ?_
  have := Finset.mem_range.mp hz
  by_cases h' : a < 0 ∨ m + p < a
  · rw [hc m _ (by omega)]; ring
  · rw [hc l _ (by omega)]; ring

variable {n₁ n₂ p : ℕ}

/-- **`e R_(q+1) = (N - q) R_q`**, all spins. -/
theorem raise (h₁ : p ≤ n₁) (h₂ : p ≤ n₂) (q : ℕ) : E n₁ n₂ *ᵥ racahV n₁ n₂ p (q + 1)
    = ((n₁ : ℚ) + n₂ - 2 * p - q) • racahV n₁ n₂ p q := by
  ext ⟨a, b⟩
  rw [E_apply, Pi.smul_apply, smul_eq_mul]
  simp only [racahV_eq h₁ h₂]
  by_cases hg : (a : ℕ) + b = p + q
  · rw [ite_eq_left hg]
    have hY := congrArg (fun k : ℤ => (k : ℚ)) (Y_raise (n₁ - p) (n₂ - p) p a b)
    push_cast [Nat.cast_sub h₁, Nat.cast_sub h₂] at hY
    set K : ℚ := ((p.factorial * (n₁ - p).factorial * (n₂ - p).factorial : ℕ) : ℚ)
    have hgq : ((a : ℕ) : ℚ) + (b : ℕ) = p + q := by exact_mod_cast hg
    trans (((a : ℕ) : ℚ) + 1) * (fa n₁ a * fa n₂ b * (Y (n₁ - p) (n₂ - p) p (a + 1) b / K)) +
      (((b : ℕ) : ℚ) + 1) * (fa n₁ a * fa n₂ b * (Y (n₁ - p) (n₂ - p) p a (b + 1) / K))
    · congr 1
      · by_cases h : (a : ℕ) < n₁
        · rw [dite_eq_left h, ite_eq_left (by omega)]; push_cast
          linear_combination (fa n₂ b * (Y (n₁ - p) (n₂ - p) p (a + 1) b / K)) * fa_up h
        · rw [dite_eq_right h, Y_out _ _ _ (by omega)]; simp
      · by_cases h : (b : ℕ) < n₂
        · rw [dite_eq_left h, ite_eq_left (by omega)]; push_cast
          linear_combination (fa n₁ a * (Y (n₁ - p) (n₂ - p) p a (b + 1) / K)) * fa_up h
        · rw [dite_eq_right h, Y_out _ _ _ (by omega)]; simp
    · linear_combination (fa n₁ a * fa n₂ b / K) * hY -
        (fa n₁ a * fa n₂ b * Y (n₁ - p) (n₂ - p) p a b / K) * hgq
  · rw [ite_eq_right hg]
    simp [show ¬ ((a : ℕ) + 1 + b = p + (q + 1)) by omega, show ¬ ((a : ℕ) + (b + 1) = p + (q + 1)) by omega]

end RacahGeneral
