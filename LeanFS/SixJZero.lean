import LeanFS.YSixJ

/-!
# 6j symbols with a zero

* `sixj_zero` : `{a 0 a; d e d} = (-1)^((a+d+e)/2) / √((a+1)(d+1))`.
* `sixj_zero'` : `{a b c; 0 c b} = (-1)^((a+b+c)/2) / √((b+1)(c+1))`.

Racah's sum has one term.
-/

open Finset

namespace RacahGeneral

/-- Racah's sum with one term `t = u + v + w`. -/
lemma racah6_one {a b c d e f u v w : ℕ} (ht : ∀ t, (a + b + c) / 2 ≤ t ∧ (a + e + f) / 2 ≤ t ∧ (d + b + f) / 2 ≤ t ∧
      (d + e + c) / 2 ≤ t ∧ t ≤ (a + b + d + e) / 2 ∧ t ≤ (b + c + e + f) / 2 ↔ t = u + v + w)
    (hM : u + v + w ≤ (c + a + f + d) / 2)
    (h : (u + v + w - (a + b + c) / 2).factorial * (u + v + w - (a + e + f) / 2).factorial *
      (u + v + w - (d + b + f) / 2).factorial * (u + v + w - (d + e + c) / 2).factorial *
        ((a + b + d + e) / 2 - (u + v + w)).factorial * ((b + c + e + f) / 2 - (u + v + w)).factorial *
          ((c + a + f + d) / 2 - (u + v + w)).factorial = u.factorial * v.factorial * w.factorial) :
    racah6 a b c d e f = (-1) ^ (u + v + w) * ((u + v + w + 1).factorial : ℚ) /
      (u.factorial * v.factorial * w.factorial) := by
  rw [racah6, Finset.sum_eq_single (u + v + w)]
  · rw [ite_eq_left ((ht _).mpr rfl)]
    exact_mod_cast congrArg (fun n : ℕ => (-1 : ℚ) ^ (u + v + w) * ((u + v + w + 1).factorial : ℚ) / (n : ℚ)) h
  · exact fun t _ hne => ite_eq_right fun h' => hne ((ht t).mp h')
  · exact fun hn => absurd (Finset.mem_range.mpr (by omega)) hn

/-- **`{a 0 a; d e d}`.** -/
theorem sixj_zero {a d e u v w : ℕ} (hu : a + d = e + 2 * u) (hv : a + e = d + 2 * v) (hw : d + e = a + 2 * w) :
    sixj a 0 a d e d = (-1) ^ (u + v + w) / √(((a + 1) * (d + 1) : ℕ) : ℝ) := by
  have hr := racah6_one (a := a) (b := 0) (c := a) (d := d) (e := e) (f := d) (u := u) (v := v) (w := w)
    (fun t => by omega) (by omega) (by
      rw [show u + v + w - (a + 0 + a) / 2 = w by omega, show u + v + w - (a + e + d) / 2 = 0 by omega,
        show u + v + w - (d + 0 + d) / 2 = v by omega, show u + v + w - (d + e + a) / 2 = 0 by omega,
        show (a + 0 + d + e) / 2 - (u + v + w) = 0 by omega, show (0 + a + e + d) / 2 - (u + v + w) = 0 by omega,
        show (a + a + d + d) / 2 - (u + v + w) = u by omega]
      simp only [Nat.factorial_zero]; ring)
  have t₁ : tri a 0 a = 1 / ((a : ℚ) + 1) := by
    rw [tri_eq (u := 0) (v := a) (w := 0) (m := a + 1) (by omega) (by omega) (by omega) (by omega),
      Nat.factorial_succ]
    simp only [Nat.factorial_zero]; push_cast; field_simp
  have t₂ : tri d 0 d = 1 / ((d : ℚ) + 1) := by
    rw [tri_eq (u := 0) (v := d) (w := 0) (m := d + 1) (by omega) (by omega) (by omega) (by omega),
      Nat.factorial_succ]
    simp only [Nat.factorial_zero]; push_cast; field_simp
  have t₃ : tri a e d = u.factorial * v.factorial * w.factorial / (u + v + w + 1).factorial := by
    rw [tri_eq (u := v) (v := u) (w := w) (m := u + v + w + 1) (by omega) (by omega) (by omega) (by omega)]; ring
  have t₄ : tri d e a = u.factorial * v.factorial * w.factorial / (u + v + w + 1).factorial := by
    rw [tri_eq (u := w) (v := u) (w := v) (m := u + v + w + 1) (by omega) (by omega) (by omega) (by omega)]; ring
  unfold sixj
  rw [hr, t₁, t₂, t₃, t₄]
  have hf : (0 : ℝ) < (u + v + w + 1).factorial := by positivity
  have hk : (0 : ℝ) < u.factorial * v.factorial * w.factorial := by positivity
  have hsq : (((1 / ((a : ℚ) + 1) * (u.factorial * v.factorial * w.factorial / (u + v + w + 1).factorial) *
      (1 / ((d : ℚ) + 1)) * (u.factorial * v.factorial * w.factorial / (u + v + w + 1).factorial)) : ℚ) : ℝ) =
      ((u.factorial * v.factorial * w.factorial / (u + v + w + 1).factorial : ℝ)) ^ 2 /
        (((a + 1) * (d + 1) : ℕ) : ℝ) := by
    push_cast; field_simp
  rw [hsq, Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by positivity)]
  push_cast
  field_simp

/-- **`{a b c; 0 c b}`.** -/
theorem sixj_zero' {a b c u v w : ℕ} (hu : a + b = c + 2 * u) (hv : a + c = b + 2 * v) (hw : b + c = a + 2 * w) :
    sixj a b c 0 c b = (-1) ^ (u + v + w) / √(((b + 1) * (c + 1) : ℕ) : ℝ) := by
  have hr := racah6_one (a := a) (b := b) (c := c) (d := 0) (e := c) (f := b) (u := u) (v := v) (w := w)
    (fun t => by omega) (by omega) (by
      rw [show u + v + w - (a + b + c) / 2 = 0 by omega, show u + v + w - (a + c + b) / 2 = 0 by omega,
        show u + v + w - (0 + b + b) / 2 = v by omega, show u + v + w - (0 + c + c) / 2 = u by omega,
        show (a + b + 0 + c) / 2 - (u + v + w) = 0 by omega, show (b + c + c + b) / 2 - (u + v + w) = w by omega,
        show (c + a + b + 0) / 2 - (u + v + w) = 0 by omega]
      simp only [Nat.factorial_zero]; ring)
  have t₁ : tri 0 b b = 1 / ((b : ℚ) + 1) := by
    rw [tri_eq (u := 0) (v := 0) (w := b) (m := b + 1) (by omega) (by omega) (by omega) (by omega),
      Nat.factorial_succ]
    simp only [Nat.factorial_zero]; push_cast; field_simp
  have t₂ : tri 0 c c = 1 / ((c : ℚ) + 1) := by
    rw [tri_eq (u := 0) (v := 0) (w := c) (m := c + 1) (by omega) (by omega) (by omega) (by omega),
      Nat.factorial_succ]
    simp only [Nat.factorial_zero]; push_cast; field_simp
  have t₃ : tri a b c = u.factorial * v.factorial * w.factorial / (u + v + w + 1).factorial :=
    tri_eq (by omega) (by omega) (by omega) (by omega)
  have t₄ : tri a c b = u.factorial * v.factorial * w.factorial / (u + v + w + 1).factorial := by
    rw [tri_eq (u := v) (v := u) (w := w) (m := u + v + w + 1) (by omega) (by omega) (by omega) (by omega)]; ring
  unfold sixj
  rw [hr, t₁, t₂, t₃, t₄]
  have hf : (0 : ℝ) < (u + v + w + 1).factorial := by positivity
  have hk : (0 : ℝ) < u.factorial * v.factorial * w.factorial := by positivity
  have hsq : ((((u.factorial * v.factorial * w.factorial / (u + v + w + 1).factorial) *
      (u.factorial * v.factorial * w.factorial / (u + v + w + 1).factorial) * (1 / ((b : ℚ) + 1)) *
        (1 / ((c : ℚ) + 1))) : ℚ) : ℝ) =
      ((u.factorial * v.factorial * w.factorial / (u + v + w + 1).factorial : ℝ)) ^ 2 /
        (((b + 1) * (c + 1) : ℕ) : ℝ) := by
    push_cast; field_simp
  rw [hsq, Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by positivity)]
  push_cast
  field_simp

end RacahGeneral
