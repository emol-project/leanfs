import LeanFS.Whipple

/-!
# The 6j closed formula

The recoupling numbers `xL`, `xR` of `SixJValue` are Wigner's 6j symbols, for all spins:
* `tri a b c` : Racah's triangle coefficient `Δ(abc)²`; `sixj` : the 6j symbol by Racah's formula
  (Phys. Rev. 62, 438 (1942)), `racah6 · √(Δ(abc)² Δ(aef)² Δ(dbf)² Δ(dec)²)`, doubled angular momenta;
  `mu n₁ n₂ p = kf · √normK` (`μ² = kf² normK`, the norm factor of `coup`).
* `const_eq` : the constant of `xL_racah` is `(-1)^((e+x+y+z)/2) (x'+1) Δ(e x x')² Δ(y z x')²` times `kf` ratios.
* `xL_sixj` : `X_L = (-1)^((e+x+y+z)/2) √((x'+1)(z₀+1)) {e x x'; y z z₀} μ(x,y;z₀) μ(e,z₀;z) / (μ(x',y;z) μ(e,x;x'))`.
* `xR_swap`, `xR_sixj` : `X_R` is `X_L` with `x, y` exchanged, up to `(-1)^(p₀+q)`, so
  `X_R = (-1)^((e+x+y'+z₀)/2) √((y'+1)(z₀+1)) {e y y'; x z z₀} μ(x,y;z₀) μ(e,z₀;z) / (μ(x,y';z) μ(e,y;y'))`.
These are the formulas checked numerically in `check_6j.py`, now proved.
-/

namespace RacahGeneral

open Finset Su2Coupling Su2Corep

/-- Racah's triangle coefficient `Δ(abc)² = ((a+b-c)/2)! ((a-b+c)/2)! ((-a+b+c)/2)! / ((a+b+c)/2+1)!`,
doubled angular momenta. -/
def tri (a b c : ℕ) : ℚ :=
  ((a + b - c) / 2).factorial * ((a + c - b) / 2).factorial * ((b + c - a) / 2).factorial /
    ((a + b + c) / 2 + 1).factorial

/-- **Wigner's 6j symbol** `{a b c; d e f}` by Racah's formula, doubled angular momenta. -/
noncomputable def sixj (a b c d e f : ℕ) : ℝ :=
  racah6 a b c d e f * √((tri a b c * tri a e f * tri d b f * tri d e c : ℚ) : ℝ)

/-- The norm of the coupling `n₁ ⊗ n₂ → n₁ + n₂ - 2p`: `μ = kf √normK`. -/
noncomputable def mu (n₁ n₂ p : ℕ) : ℝ := kf n₁ n₂ p * √(normK n₁ n₂ p : ℝ)

lemma tri_eq {a b c u v w m : ℕ} (hu : a + b = c + 2 * u) (hv : a + c = b + 2 * v) (hw : b + c = a + 2 * w)
    (hm : a + b + c + 2 = 2 * m) :
    tri a b c = u.factorial * v.factorial * w.factorial / m.factorial := by
  rw [tri, show (a + b - c) / 2 = u by omega, show (a + c - b) / 2 = v by omega, show (b + c - a) / 2 = w by omega,
    show (a + b + c) / 2 + 1 = m by omega]

lemma tri_nonneg (a b c : ℕ) : 0 ≤ tri a b c := by unfold tri; positivity

lemma normK_pos (n₁ n₂ p : ℕ) : 0 < normK n₁ n₂ p := by unfold normK; positivity

lemma kf_pos (n₁ n₂ p : ℕ) : 0 < kf n₁ n₂ p := by unfold kf; positivity

/-- **The constant of `xL_racah`**, without square roots. -/
theorem const_eq {e x y x' z₀ z : ℕ} (p₁ : Lab e x x') (q : Lab x' y z) (p₀ : Lab x y z₀) (p : Lab e z₀ z) :
    cL e x y x' z₀ p₁.1 q.1 p₀.1 p.1 * ((-1) ^ ((x' + e + z₀ + y) / 2) *
      (kB e x y x' p₁.1 q.1 p₀.1 p.1 / kA e y p₁.1 q.1 p₀.1 p.1)) =
    (-1) ^ ((e + x + y + z) / 2) * (kf x y p₀.1 * kf e z₀ p.1 / (kf x' y q.1 * kf e x p₁.1)) *
      ((x' + 1 : ℕ) * tri e x x' * tri y z x') := by
  obtain ⟨a₁, a₂, a₃⟩ := lab_le p₁
  obtain ⟨b₁, b₂, b₃⟩ := lab_le q
  obtain ⟨c₁, c₂, c₃⟩ := lab_le p₀
  obtain ⟨d₁, d₂, d₃⟩ := lab_le p
  rw [show ((-1 : ℚ)) ^ ((e + x + y + z) / 2) = (-1) ^ ((p.1 : ℕ) + p₁.1) * (-1) ^ ((x' + e + z₀ + y) / 2) by
    rw [← pow_add, show (p.1 : ℕ) + p₁.1 + (x' + e + z₀ + y) / 2 = (e + x + y + z) / 2 + 2 * p.1 by omega,
      pow_add, pow_mul, neg_one_sq, one_pow, mul_one]]
  rw [tri_eq (u := p₁.1) (v := e - p₁.1) (w := x - p₁.1) (m := e + x - p₁.1 + 1) (by omega) (by omega) (by omega)
      (by omega),
    tri_eq (u := y - q.1) (v := q.1) (w := x' - q.1) (m := x' + y - q.1 + 1) (by omega) (by omega) (by omega)
      (by omega)]
  simp only [cL, kB, kA, kn, normK]
  rw [show e + z₀ - 2 * (p.1 : ℕ) = z by omega, show e + x - 2 * (p₁.1 : ℕ) = x' by omega,
    show x' + y - 2 * (q.1 : ℕ) = z by omega, show e + y - ((q.1 : ℕ) + p₁.1) = e + y - p₀.1 - p.1 by omega,
    show y + x' + 1 - (q.1 : ℕ) = x' + y - q.1 + 1 by omega,
    show y + x' + 1 + (p.1 : ℕ) - 2 * q.1 = e + z₀ - p.1 + 1 by omega]
  have := kf_pos x' y q.1
  have := kf_pos e x p₁.1
  have := kf_pos e z₀ p.1
  push_cast
  field_simp

/-- `μ(x,y) Δ⁴ / μ(x',…)`: the square roots of the 6j and the `μ` collapse to a rational number. -/
lemma sqrt_collapse {e x y x' z₀ z : ℕ} (p₁ : Lab e x x') (q : Lab x' y z) (p₀ : Lab x y z₀) (p : Lab e z₀ z) :
    √(((x' + 1) * (z₀ + 1) : ℕ) : ℝ) * √((tri e x x' * tri e z z₀ * tri y x z₀ * tri y z x' : ℚ) : ℝ) *
      (√(normK x y p₀.1 : ℝ) * √(normK e z₀ p.1 : ℝ)) / (√(normK x' y q.1 : ℝ) * √(normK e x p₁.1 : ℝ)) =
    (((x' + 1 : ℕ) * tri e x x' * tri y z x' : ℚ) : ℝ) := by
  obtain ⟨a₁, a₂, a₃⟩ := lab_le p₁
  obtain ⟨b₁, b₂, b₃⟩ := lab_le q
  obtain ⟨c₁, c₂, c₃⟩ := lab_le p₀
  obtain ⟨d₁, d₂, d₃⟩ := lab_le p
  have n1 := normK_pos x y p₀.1
  have n2 := normK_pos e z₀ p.1
  have n3 := normK_pos x' y q.1
  have n4 := normK_pos e x p₁.1
  have t1 := tri_nonneg e x x'
  have t2 := tri_nonneg e z z₀
  have t3 := tri_nonneg y x z₀
  have t4 := tri_nonneg y z x'
  have hsq : ((x' + 1) * (z₀ + 1) : ℕ) * (tri e x x' * tri e z z₀ * tri y x z₀ * tri y z x') *
      (normK x y p₀.1 * normK e z₀ p.1) =
      ((x' + 1 : ℕ) * tri e x x' * tri y z x') ^ 2 * (normK x' y q.1 * normK e x p₁.1) := by
    rw [tri_eq (u := p₁.1) (v := e - p₁.1) (w := x - p₁.1) (m := e + x - p₁.1 + 1) (by omega) (by omega)
        (by omega) (by omega),
      tri_eq (u := e - p.1) (v := p.1) (w := z₀ - p.1) (m := e + z₀ - p.1 + 1) (by omega) (by omega)
        (by omega) (by omega),
      tri_eq (u := p₀.1) (v := y - p₀.1) (w := x - p₀.1) (m := x + y - p₀.1 + 1) (by omega) (by omega)
        (by omega) (by omega),
      tri_eq (u := y - q.1) (v := q.1) (w := x' - q.1) (m := x' + y - q.1 + 1) (by omega) (by omega)
        (by omega) (by omega)]
    simp only [normK]
    rw [show e + z₀ - 2 * (p.1 : ℕ) = z by omega, show e + x - 2 * (p₁.1 : ℕ) = x' by omega,
      show x' + y - 2 * (q.1 : ℕ) = z by omega, show x + y - 2 * (p₀.1 : ℕ) = z₀ by omega]
    push_cast
    field_simp
  have hT : (0 : ℝ) ≤ (((x' + 1 : ℕ) * tri e x x' * tri y z x' : ℚ) : ℝ) := by
    exact_mod_cast mul_nonneg (mul_nonneg (Nat.cast_nonneg _) t1) t4
  have rA : (0 : ℝ) ≤ (((x' + 1) * (z₀ + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
  have rB : (0 : ℝ) ≤ ((tri e x x' * tri e z z₀ * tri y x z₀ * tri y z x' : ℚ) : ℝ) := by
    exact_mod_cast mul_nonneg (mul_nonneg (mul_nonneg t1 t2) t3) t4
  have r1 : (0 : ℝ) ≤ (normK x y p₀.1 : ℝ) := by exact_mod_cast n1.le
  have r3 : (0 : ℝ) ≤ (normK x' y q.1 : ℝ) := by exact_mod_cast n3.le
  have r34 : (0 : ℝ) < (normK x' y q.1 : ℝ) * (normK e x p₁.1 : ℝ) := by
    have : (0 : ℝ) < (normK x' y q.1 : ℝ) := by exact_mod_cast n3
    have : (0 : ℝ) < (normK e x p₁.1 : ℝ) := by exact_mod_cast n4
    positivity
  calc _ = √((((x' + 1) * (z₀ + 1) : ℕ) : ℝ) * ((tri e x x' * tri e z z₀ * tri y x z₀ * tri y z x' : ℚ) : ℝ) *
        ((normK x y p₀.1 : ℝ) * (normK e z₀ p.1 : ℝ))) / √((normK x' y q.1 : ℝ) * (normK e x p₁.1 : ℝ)) := by
        rw [Real.sqrt_mul (mul_nonneg rA rB), Real.sqrt_mul rA, Real.sqrt_mul r1, Real.sqrt_mul r3]
    _ = √((((x' + 1 : ℕ) * tri e x x' * tri y z x' : ℚ) : ℝ) ^ 2 *
        ((normK x' y q.1 : ℝ) * (normK e x p₁.1 : ℝ))) / √((normK x' y q.1 : ℝ) * (normK e x p₁.1 : ℝ)) := by
        congr 2
        have := congrArg (fun r : ℚ => (r : ℝ)) hsq
        push_cast at this ⊢
        linear_combination this
    _ = _ := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hT, mul_div_assoc,
          div_self (Real.sqrt_pos.mpr r34).ne', mul_one]

/-- **`X_L` is a 6j symbol**, for all spins:
`X_L = (-1)^((e+x+y+z)/2) √((x'+1)(z₀+1)) {e x x'; y z z₀} μ(x,y;z₀) μ(e,z₀;z) / (μ(x',y;z) μ(e,x;x'))`. -/
theorem xL_sixj {e x y x' z₀ z : ℕ} (p₁ : Lab e x x') (q : Lab x' y z) (p₀ : Lab x y z₀) (p : Lab e z₀ z) :
    (xL p₁ q p₀ p : ℝ) = (-1) ^ ((e + x + y + z) / 2) * √(((x' + 1) * (z₀ + 1) : ℕ) : ℝ) *
      sixj e x x' y z z₀ * (mu x y p₀.1 * mu e z₀ p.1 / (mu x' y q.1 * mu e x p₁.1)) := by
  have key := sqrt_collapse p₁ q p₀ p
  rw [xL_racah, const_eq p₁ q p₀ p]
  simp only [sixj, mu]
  push_cast at key ⊢
  linear_combination ((-1) ^ ((e + x + y + z) / 2) * (racah6 e x x' y z z₀ : ℝ) *
    ((kf x y p₀.1 : ℝ) * kf e z₀ p.1 / (kf x' y q.1 * kf e x p₁.1))) * key.symm

/-- A coupling label with the two factors exchanged. -/
def labSwap {n₁ n₂ N : ℕ} (p : Lab n₁ n₂ N) : Lab n₂ n₁ N :=
  ⟨⟨p.1.1, by have := p.1.2; have := min_comm n₁ n₂; omega⟩, by have := lab_le p; simp only [chan]; omega⟩

/-- The highest vectors of `n₁ ⊗ n₂` and `n₂ ⊗ n₁` differ by `(-1)^p`. -/
lemma racahV_swap0 {n₁ n₂ p : ℕ} (h₁ : p ≤ n₁) (h₂ : p ≤ n₂) (a : Fin (n₁ + 1)) (b : Fin (n₂ + 1)) :
    racahV n₁ n₂ p 0 (a, b) = (-1) ^ p * racahV n₂ n₁ p 0 (b, a) := by
  by_cases h : (a : ℕ) + b = p
  · rw [racahV_top h₁ h₂ (a, b) h, racahV_top h₂ h₁ (b, a) (by simp only; omega)]
    simp only
    rw [show ((p.choose b : ℕ) : ℚ) = p.choose a from by
      rw [Nat.choose_symm_of_eq_add (by omega : p = b + a)]]
    have hs : ((-1 : ℚ)) ^ p = (-1) ^ (a : ℕ) * (-1) ^ (b : ℕ) := by rw [← pow_add, ← h]
    rw [hs]
    simp only [fa]
    field_simp
    rw [← pow_mul, pow_mul', neg_one_sq, one_pow]
    push_cast
    ring
  · rw [racahV_off _ (by simpa using h), racahV_off _ (by simp only; omega)]; simp

lemma kf_comm (n₁ n₂ p : ℕ) : kf n₁ n₂ p = kf n₂ n₁ p := by unfold kf; rw [add_comm n₁]; ring

lemma normK_comm (n₁ n₂ p : ℕ) : normK n₁ n₂ p = normK n₂ n₁ p := by
  unfold normK; rw [add_comm n₁]; push_cast; ring

lemma kn_comm (n₁ n₂ p : ℕ) : kn n₁ n₂ p = kn n₂ n₁ p := by unfold kn; rw [kf_comm, normK_comm]

lemma mu_comm (n₁ n₂ p : ℕ) : mu n₁ n₂ p = mu n₂ n₁ p := by unfold mu; rw [kf_comm, normK_comm]

/-- **`X_R` is `X_L` with `x, y` exchanged**, up to `(-1)^(p₀+q)`. -/
theorem xR_swap {e x y y' z₀ z : ℕ} (p₁ : Lab e y y') (q : Lab x y' z) (p₀ : Lab x y z₀) (p : Lab e z₀ z) :
    xR p₁ q p₀ p = (-1) ^ ((p₀.1 : ℕ) + q.1) * xL p₁ (labSwap q) (labSwap p₀) p := by
  obtain ⟨b₁, b₂, -⟩ := lab_le q
  obtain ⟨c₁, c₂, -⟩ := lab_le p₀
  unfold xR xL
  rw [mul_div_assoc', Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [racahV_swap0 c₁ c₂, racahV_swap0 b₁ b₂, kf_comm x y, kn_comm x y']
  simp only [labSwap]
  ring

/-- **`X_R` is a 6j symbol**, for all spins:
`X_R = (-1)^((e+x+y'+z₀)/2) √((y'+1)(z₀+1)) {e y y'; x z z₀} μ(x,y;z₀) μ(e,z₀;z) / (μ(x,y';z) μ(e,y;y'))`. -/
theorem xR_sixj {e x y y' z₀ z : ℕ} (p₁ : Lab e y y') (q : Lab x y' z) (p₀ : Lab x y z₀) (p : Lab e z₀ z) :
    (xR p₁ q p₀ p : ℝ) = (-1) ^ ((e + x + y' + z₀) / 2) * √(((y' + 1) * (z₀ + 1) : ℕ) : ℝ) *
      sixj e y y' x z z₀ * (mu x y p₀.1 * mu e z₀ p.1 / (mu x y' q.1 * mu e y p₁.1)) := by
  obtain ⟨a₁, a₂, a₃⟩ := lab_le p₁
  obtain ⟨b₁, b₂, b₃⟩ := lab_le q
  obtain ⟨c₁, c₂, c₃⟩ := lab_le p₀
  rw [xR_swap, Rat.cast_mul, xL_sixj, mu_comm y x, mu_comm y' x]
  simp only [labSwap]
  rw [Rat.cast_pow, Rat.cast_neg, Rat.cast_one]
  rw [show ((-1 : ℝ)) ^ ((e + x + y' + z₀) / 2) = (-1) ^ ((p₀.1 : ℕ) + q.1) * (-1) ^ ((e + y + x + z) / 2) by
    rw [← pow_add, show (p₀.1 : ℕ) + q.1 + (e + y + x + z) / 2 = (e + x + y' + z₀) / 2 + 2 * p₀.1 by omega,
      pow_add, pow_mul, neg_one_sq, one_pow, mul_one]]
  ring

end RacahGeneral
