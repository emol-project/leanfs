import LeanFS.SixJSum
import Mathlib.RingTheory.Binomial

/-!
# From `S1` to Racah's single sum

Whipple's transformation of balanced `₄F₃(1)`, as two Pfaff–Saalschütz sums of one double sum, in factorial form
valid in all cases (no case distinction on which parameter is largest).
* `saal` : the Pfaff–Saalschütz identity with integer upper indices (`Ring.choose` over `ℤ`),
  `∑_k C(M,k) C(μ-M, n-k) C(r+k, μ) = C(r, μ-n) C(M+r-μ+n, n)`, by Chu–Vandermonde three times;
  `saalA` (natural indices) and `saalB` (one negative index, an alternating sum) are its two cases used here.
* `Dt` : the double sum (with `t = β₃ - j` on Racah's side). `margA` : its sum over `j` is `kA` times the
  term `k` of `S1`; `margB` : its sum over `k` is `kB` times the term `t = β₃ - j` of Racah's sum.
* `racah6` : Racah's single sum of `{a b c; d e f}` (doubled angular momenta).
* `S1_eq_racah` : `S1 = (-1)^β₃ (kB / kA) racah6 {e x x'; y z z₀}`; `xL_racah` : so `xL` is Racah's sum times
  an explicit constant.
Checked numerically before the proof (3,633 cases, `e, x, y ≤ 5`).
-/

namespace RacahGeneral

open Finset Su2Coupling Su2Corep

/-! ### Pfaff–Saalschütz with integer upper indices -/

lemma vdm_int (r s : ℤ) (n : ℕ) :
    Ring.choose (r + s) n = ∑ k ∈ range (n + 1), Ring.choose r k * Ring.choose s (n - k) := by
  rw [Ring.add_choose_eq n (Commute.all r s), Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

lemma choose_nat (n k : ℕ) : Ring.choose (n : ℤ) k = n.choose k := Ring.choose_natCast n k

/-- `∑_k C(M,k) C(k,b) C(N,n-k) = C(M,b) C(M-b+N, n-b)`. -/
lemma inner_saal (M N : ℤ) (n b : ℕ) :
    ∑ k ∈ range (n + 1), Ring.choose M k * (k.choose b : ℤ) * Ring.choose N (n - k)
      = if b ≤ n then Ring.choose M b * Ring.choose (M - b + N) (n - b) else 0 := by
  split_ifs with hb
  · rw [vdm_int, show n + 1 = b + (n - b + 1) by omega, Finset.sum_range_add,
      Finset.sum_eq_zero (fun k hk => by
        rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hk)]; simp), zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h := Ring.choose_smul_choose M (show b ≤ b + l by omega)
    rw [nsmul_eq_mul, show b + l - b = l by omega] at h
    rw [show n - (b + l) = n - b - l by omega]
    linear_combination (Ring.choose N (n - b - l)) * h
  · refine Finset.sum_eq_zero fun k hk => ?_
    rw [Nat.choose_eq_zero_of_lt (by have := Finset.mem_range.mp hk; omega)]; simp

/-- **Pfaff–Saalschütz**, with integer upper indices:
`∑_k C(M,k) C(μ-M, n-k) C(r+k, μ) = C(r, μ-n) C(M+r-μ+n, n)` (zero for `n > μ`). -/
theorem saal (M r : ℤ) (n μ : ℕ) :
    ∑ k ∈ range (n + 1), Ring.choose M k * Ring.choose ((μ : ℤ) - M) (n - k) * Ring.choose (r + k) μ
      = if n ≤ μ then Ring.choose r (μ - n) * Ring.choose (M + r - μ + n) n else 0 := by
  have h1 : ∀ k : ℕ, Ring.choose (r + k) μ
      = ∑ b ∈ range (μ + 1), (k.choose b : ℤ) * Ring.choose r (μ - b) := by
    intro k; rw [add_comm, vdm_int]; simp only [choose_nat]
  simp only [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h2 : ∀ b ∈ range (μ + 1), ∑ k ∈ range (n + 1), Ring.choose M k * Ring.choose ((μ : ℤ) - M) (n - k) *
      ((k.choose b : ℤ) * Ring.choose r (μ - b))
      = Ring.choose r (μ - b) * (if b ≤ n then Ring.choose M b * ((μ - b).choose (n - b) : ℤ) else 0) := by
    intro b hb
    have hb := Finset.mem_range.mp hb
    have := inner_saal M ((μ : ℤ) - M) n b
    rw [show M - b + ((μ : ℤ) - M) = ((μ - b : ℕ) : ℤ) by omega, choose_nat] at this
    rw [← this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [Finset.sum_congr rfl h2]
  split_ifs with hn
  · rw [show μ + 1 = (n + 1) + (μ - n) by omega, Finset.sum_range_add,
      Finset.sum_eq_zero (s := range (μ - n)) fun i _ => by rw [ite_eq_right (by omega), mul_zero],
      add_zero, show M + r - μ + n = M + (r - ((μ - n : ℕ) : ℤ)) by omega, vdm_int, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb := Finset.mem_range.mp hb
    rw [ite_eq_left (by omega), Nat.choose_symm_of_eq_add (show μ - b = (n - b) + (μ - n) by omega)]
    have h := Ring.choose_smul_choose r (show μ - n ≤ μ - b by omega)
    rw [nsmul_eq_mul, show μ - b - (μ - n) = n - b by omega] at h
    linear_combination (Ring.choose M b) * h
  · refine Finset.sum_eq_zero fun b hb => ?_
    have hb := Finset.mem_range.mp hb
    split_ifs
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    · simp

/-- The unsigned case (all upper indices natural). -/
theorem saalA (G C D k : ℕ) (hk : k ≤ C + G) :
    ∑ i ∈ range (k + 1), (G.choose i * C.choose (k - i) * (C + D + G - k + i).choose (C + G) : ℕ)
      = (C + D + G - k).choose (C + G - k) * (D + G).choose k := by
  have h := saal (G : ℤ) ((C + D + G - k : ℕ) : ℤ) k (C + G)
  rw [ite_eq_left hk, show ((C + G : ℕ) : ℤ) - G = (C : ℤ) by push_cast; ring,
    show (G : ℤ) + ((C + D + G - k : ℕ) : ℤ) - ((C + G : ℕ) : ℤ) + k = ((D + G : ℕ) : ℤ) by omega] at h
  simp only [choose_nat] at h
  have e : ∀ i : ℕ, ((C + D + G - k : ℕ) : ℤ) + i = ((C + D + G - k + i : ℕ) : ℤ) := fun i => by push_cast; ring
  simp only [e, choose_nat] at h
  exact_mod_cast h

/-- `C(-E-1, n) = (-1)^n C(E+n, n)`. -/
lemma choose_negsucc (E n : ℕ) : Ring.choose (-(E : ℤ) - 1) n = (-1) ^ n * ((E + n).choose n : ℤ) := by
  rw [show -(E : ℤ) - 1 = -((E + 1 : ℕ) : ℤ) by push_cast; ring, Ring.choose_neg,
    show ((E + 1 : ℕ) : ℤ) + n - 1 = ((E + n : ℕ) : ℤ) by push_cast; ring, choose_nat,
    Units.smul_def, Int.coe_negOnePow_natCast, smul_eq_mul]

/-- The alternating case. -/
theorem saalB (μ E r m : ℕ) :
    ∑ i ∈ range (m + 1), ((μ + E + 1).choose i : ℤ) * ((-1) ^ (m - i) * ((E + (m - i)).choose (m - i) : ℤ)) *
      ((r + i).choose μ : ℤ)
      = if m ≤ μ then (r.choose (μ - m) * (E + 1 + r + m).choose m : ℕ) else 0 := by
  have h := saal ((μ + E + 1 : ℕ) : ℤ) (r : ℤ) m μ
  rw [show (μ : ℤ) - ((μ + E + 1 : ℕ) : ℤ) = -(E : ℤ) - 1 by push_cast; ring,
    show ((μ + E + 1 : ℕ) : ℤ) + r - μ + m = ((E + 1 + r + m : ℕ) : ℤ) by push_cast; ring] at h
  simp only [choose_negsucc, choose_nat] at h
  have e : ∀ i : ℕ, (r : ℤ) + i = ((r + i : ℕ) : ℤ) := fun i => by push_cast; ring
  simp only [e, choose_nat] at h
  rw [h]
  split_ifs <;> push_cast; rfl

/-! ### The double sum -/

/-- The double sum of Whipple's transformation, in factorial form. -/
def Dt (e x y x' p₁ q p₀ P k j : ℕ) : ℚ :=
  if j ≤ k ∧ k ≤ P ∧ k ≤ q ∧ j ≤ e - p₁ ∧ j ≤ y - p₀ ∧ P ≤ p₁ + j then
    (-1) ^ k * ((x + P - (p₁ + k)).factorial * (e + y - (q + p₁) + k - j).factorial : ℚ) /
      ((P - k).factorial * (q - k).factorial * (y + x' + 1 + k - 2 * q).factorial * (k - j).factorial *
        j.factorial * (e - p₁ - j).factorial * (y - p₀ - j).factorial * (p₁ + j - P).factorial)
  else 0

/-- The constant on the side of `S1`. -/
def kA (e y p₁ q p₀ P : ℕ) : ℚ :=
  ((e + y - p₀ - P).factorial : ℚ) /
    (p₁.factorial * (e - p₁).factorial * (y - p₀).factorial * (e - P).factorial * (y - q).factorial)

/-- **The sum over `j` is `S1`.** -/
theorem margA {e x y x' p₁ q p₀ P : ℕ} (hq : q + p₁ = p₀ + P) (h1 : p₁ ≤ e)
    (h4 : q ≤ y) (h6 : p₀ ≤ y) (h7 : P ≤ e) {k : ℕ} (hk : k ≤ q) :
    ∑ j ∈ range (q + 1), Dt e x y x' p₁ q p₀ P k j = kA e y p₁ q p₀ P *
      (if k ≤ P ∧ P ≤ p₁ + k then
        (-1) ^ k * (p₁.choose (P - k) : ℚ) * (e - P + k).factorial * (x + P - (p₁ + k)).factorial *
          (y + k - q).factorial / (k.factorial * (q - k).factorial * (y + x' + 1 + k - 2 * q).factorial)
        else 0) := by
  split_ifs with h
  · rw [show q + 1 = (k + 1) + (q - k) by omega, Finset.sum_range_add,
      Finset.sum_eq_zero (s := range (q - k)) fun i _ => by rw [Dt, ite_eq_right (by omega)], add_zero]
    have hterm : ∀ j ∈ range (k + 1), Dt e x y x' p₁ q p₀ P k j =
        (-1) ^ k * ((x + P - (p₁ + k)).factorial * (e - P + k).factorial : ℚ) /
          ((P - k).factorial * (q - k).factorial * (y + x' + 1 + k - 2 * q).factorial *
            (e - p₁).factorial * (p₁ + k - P).factorial) *
        (fun i => (((p₁ + k - P).choose i * (e - p₁).choose (k - i) *
          (e - p₁ + (y - p₀) + (p₁ + k - P) - k + i).choose (e - p₁ + (p₁ + k - P)) : ℕ) : ℚ)) (k + 1 - 1 - j) := by
      intro j hj
      have hj := Finset.mem_range.mp hj
      simp only
      rw [show k + 1 - 1 - j = k - j by omega, show k - (k - j) = j by omega,
        show e - p₁ + (y - p₀) + (p₁ + k - P) - k + (k - j) = e + y - (q + p₁) + k - j by omega,
        show e - p₁ + (p₁ + k - P) = e - P + k by omega]
      by_cases hc : j ≤ e - p₁ ∧ j ≤ y - p₀ ∧ P ≤ p₁ + j
      · rw [Dt, ite_eq_left ⟨by omega, h.1, hk, hc⟩]
        push_cast
        rw [Nat.cast_choose ℚ (show k - j ≤ p₁ + k - P by omega), Nat.cast_choose ℚ hc.1,
          Nat.cast_choose ℚ (show e - P + k ≤ e + y - (q + p₁) + k - j by omega),
          show p₁ + k - P - (k - j) = p₁ + j - P by omega,
          show e + y - (q + p₁) + k - j - (e - P + k) = y - p₀ - j by omega]
        field_simp
      · rw [Dt, ite_eq_right (by omega)]
        rcases (by omega : ¬ j ≤ e - p₁ ∨ ¬ j ≤ y - p₀ ∨ ¬ P ≤ p₁ + j) with h' | h' | h'
        · rw [Nat.choose_eq_zero_of_lt (n := e - p₁) (by omega)]; simp
        · rw [Nat.choose_eq_zero_of_lt (n := e + y - (q + p₁) + k - j) (by omega)]; simp
        · rw [Nat.choose_eq_zero_of_lt (n := p₁ + k - P) (by omega)]; simp
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_range_reflect (fun i =>
      (((p₁ + k - P).choose i * (e - p₁).choose (k - i) *
        (e - p₁ + (y - p₀) + (p₁ + k - P) - k + i).choose (e - p₁ + (p₁ + k - P)) : ℕ) : ℚ)) (k + 1)]
    rw [← Nat.cast_sum, saalA (p₁ + k - P) (e - p₁) (y - p₀) k (by omega),
      show e - p₁ + (y - p₀) + (p₁ + k - P) - k = e + y - p₀ - P by omega,
      show e - p₁ + (p₁ + k - P) - k = e - P by omega, show y - p₀ + (p₁ + k - P) = y + k - q by omega]
    unfold kA
    push_cast
    rw [Nat.cast_choose ℚ (show e - P ≤ e + y - p₀ - P by omega), Nat.cast_choose ℚ (show k ≤ y + k - q by omega),
      Nat.cast_choose ℚ (show P - k ≤ p₁ by omega), show e + y - p₀ - P - (e - P) = y - p₀ by omega,
      show y + k - q - k = y - q by omega, show p₁ - (P - k) = p₁ + k - P by omega]
    field_simp
  · refine (Finset.sum_eq_zero fun j _ => ?_).trans (mul_zero _).symm
    rw [Dt, ite_eq_right (by omega)]

/-- The constant on the side of Racah's sum. -/
def kB (e x y x' p₁ q p₀ P : ℕ) : ℚ :=
  ((e + y - (q + p₁)).factorial * (x - p₀).factorial * (x - p₁).factorial : ℚ) /
    ((y + x' + 1 - q).factorial * (y + x' + 1 + P - 2 * q).factorial)

/-- The term `t = β₃ - j` of Racah's sum, without the sign `(-1)^β₃`. -/
def Rj (e x y p₁ q p₀ P j : ℕ) : ℚ :=
  if j ≤ y - p₀ ∧ j ≤ q ∧ j ≤ e - p₁ ∧ j ≤ P ∧ P ≤ p₁ + j ∧ q ≤ x - p₁ + j then
    (-1) ^ j * ((e + x + y - p₁ - p₀ - j + 1).factorial : ℚ) /
      ((y - p₀ - j).factorial * (q - j).factorial * (e - p₁ - j).factorial * (P - j).factorial *
        (p₁ + j - P).factorial * (x - p₁ + j - q).factorial * j.factorial)
  else 0

lemma sum_range_eq_of_zero (f : ℕ → ℚ) (a b : ℕ) (ha : ∀ k, a < k → f k = 0) (hb : ∀ k, b < k → f k = 0) :
    ∑ k ∈ range (a + 1), f k = ∑ k ∈ range (b + 1), f k := by
  have e : ∀ c, c ≤ a + b → (∀ k, c < k → f k = 0) →
      ∑ k ∈ range (c + 1), f k = ∑ k ∈ range (a + b + 1), f k := by
    intro c hc' hc
    rw [show a + b + 1 = (c + 1) + (a + b - c) by omega, Finset.sum_range_add f (c + 1),
      Finset.sum_eq_zero (s := range (a + b - c)) fun i _ => hc _ (by omega), add_zero]
  rw [e a (by omega) ha, e b (by omega) hb]

/-- **The sum over `k` is a term of Racah's sum.** -/
theorem margB {e x y x' p₁ q p₀ P : ℕ} (hq : q + p₁ = p₀ + P) (h1 : p₁ ≤ e) (h2 : p₁ ≤ x)
    (hx' : e + x = x' + 2 * p₁) (h3 : q ≤ x') (h4 : q ≤ y) (h5 : p₀ ≤ x) {j : ℕ} :
    ∑ k ∈ range (q + 1), Dt e x y x' p₁ q p₀ P k j = kB e x y x' p₁ q p₀ P * Rj e x y p₁ q p₀ P j := by
  by_cases hc : j ≤ y - p₀ ∧ j ≤ q ∧ j ≤ e - p₁ ∧ j ≤ P ∧ P ≤ p₁ + j
  · rw [sum_range_eq_of_zero _ q P (fun k hk => by rw [Dt, ite_eq_right (by omega)])
      (fun k hk => by rw [Dt, ite_eq_right (by omega)]),
      show P + 1 = j + (P - j + 1) by omega, Finset.sum_range_add,
      Finset.sum_eq_zero (s := range j) fun k hk => by
        rw [Dt, ite_eq_right (by have := Finset.mem_range.mp hk; omega)], zero_add,
      ← Finset.sum_range_reflect]
    have hterm : ∀ i ∈ range (P - j + 1), Dt e x y x' p₁ q p₀ P (j + (P - j + 1 - 1 - i)) j =
        (-1) ^ j * ((e + y - (q + p₁)).factorial * (x - p₀).factorial : ℚ) /
          ((x - p₀ + (e + y - (q + p₁)) + 1).factorial * j.factorial * (e - p₁ - j).factorial *
            (y - p₀ - j).factorial * (p₁ + j - P).factorial) *
        ((((x - p₀ + (e + y - (q + p₁)) + 1).choose i : ℤ) *
          ((-1) ^ (P - j - i) * ((e + y - (q + p₁) + (P - j - i)).choose (P - j - i) : ℤ)) *
          ((x - p₁ + i).choose (x - p₀) : ℤ) : ℤ) : ℚ) := by
      intro i hi
      have hi := Finset.mem_range.mp hi
      rw [show j + (P - j + 1 - 1 - i) = P - i by omega]
      push_cast
      by_cases hk : P - i ≤ q
      · rw [Dt, ite_eq_left ⟨by omega, by omega, hk, hc.2.2.1, hc.1, hc.2.2.2.2⟩,
          Nat.cast_choose ℚ (show i ≤ x - p₀ + (e + y - (q + p₁)) + 1 by omega),
          Nat.cast_choose ℚ (show P - j - i ≤ e + y - (q + p₁) + (P - j - i) by omega),
          Nat.cast_choose ℚ (show x - p₀ ≤ x - p₁ + i by omega),
          show x + P - (p₁ + (P - i)) = x - p₁ + i by omega,
          show e + y - (q + p₁) + (P - i) - j = e + y - (q + p₁) + (P - j - i) by omega,
          show P - (P - i) = i by omega, show q - (P - i) = x - p₁ + i - (x - p₀) by omega,
          show y + x' + 1 + (P - i) - 2 * q = x - p₀ + (e + y - (q + p₁)) + 1 - i by omega,
          show P - i - j = P - j - i by omega, show e + y - (q + p₁) + (P - j - i) - (P - j - i) = e + y -
              (q + p₁) by omega,
          show (-1 : ℚ) ^ (P - i) = (-1) ^ j * (-1) ^ (P - j - i) by rw [← pow_add]; congr 1; omega]
        field_simp
      · rw [Dt, ite_eq_right (by omega), Nat.choose_eq_zero_of_lt (n := x - p₁ + i) (by omega)]; simp
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Int.cast_sum]
    have hs := saalB (x - p₀) (e + y - (q + p₁)) (x - p₁) (P - j)
    rw [hs]
    unfold kB Rj
    split_ifs with h₁ h₂ h₂
    · push_cast
      rw [Nat.cast_choose ℚ (show x - p₀ - (P - j) ≤ x - p₁ by omega),
        Nat.cast_choose ℚ (show P - j ≤ e + y - (q + p₁) + 1 + (x - p₁) + (P - j) by omega),
        show x - p₁ - (x - p₀ - (P - j)) = q - j by omega,
        show e + y - (q + p₁) + 1 + (x - p₁) + (P - j) - (P - j) = y + x' + 1 - q by omega,
        show x - p₀ - (P - j) = x - p₁ + j - q by omega,
        show e + y - (q + p₁) + 1 + (x - p₁) + (P - j) = e + x + y - p₁ - p₀ - j + 1 by omega,
        show x - p₀ + (e + y - (q + p₁)) + 1 = y + x' + 1 + P - 2 * q by omega]
      field_simp
    · exact absurd ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2, by omega⟩ h₂
    · exact absurd h₂.2.2.2.2.2 (by omega)
    · simp
  · rw [Finset.sum_eq_zero fun k _ => ?_, Rj, ite_eq_right (fun h => hc ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩),
      mul_zero]
    rw [Dt, ite_eq_right (by omega)]

/-! ### Racah's single sum -/

/-- **Racah's single sum** of the 6j symbol `{a b c; d e f}` (doubled angular momenta):
`∑_t (-1)^t (t+1)! / ((t-α₁)! (t-α₂)! (t-α₃)! (t-α₄)! (β₁-t)! (β₂-t)! (β₃-t)!)`, with the triads
`α₁ = (a+b+c)/2`, `α₂ = (a+e+f)/2`, `α₃ = (d+b+f)/2`, `α₄ = (d+e+c)/2` and `β₁ = (a+b+d+e)/2`,
`β₂ = (b+c+e+f)/2`, `β₃ = (c+a+f+d)/2` (Racah, Phys. Rev. 62, 438 (1942)). -/
def racah6 (a b c d e f : ℕ) : ℚ :=
  ∑ t ∈ range ((c + a + f + d) / 2 + 1),
    if (a + b + c) / 2 ≤ t ∧ (a + e + f) / 2 ≤ t ∧ (d + b + f) / 2 ≤ t ∧ (d + e + c) / 2 ≤ t ∧
        t ≤ (a + b + d + e) / 2 ∧ t ≤ (b + c + e + f) / 2 then
      (-1) ^ t * ((t + 1).factorial : ℚ) /
        ((t - (a + b + c) / 2).factorial * (t - (a + e + f) / 2).factorial * (t - (d + b + f) / 2).factorial *
          (t - (d + e + c) / 2).factorial * ((a + b + d + e) / 2 - t).factorial *
          ((b + c + e + f) / 2 - t).factorial * ((c + a + f + d) / 2 - t).factorial)
    else 0

/-- Racah's sum read backwards, `t = β₃ - j`. -/
lemma racah_reindex {e x y x' z₀ z p₁ q p₀ P : ℕ} (a₁ : p₁ ≤ e) (a₂ : p₁ ≤ x) (a₃ : e + x = x' + 2 * p₁)
    (b₁ : q ≤ x') (b₂ : q ≤ y) (b₃ : x' + y = z + 2 * q) (c₁ : p₀ ≤ x) (c₂ : p₀ ≤ y)
    (c₃ : x + y = z₀ + 2 * p₀) (d₁ : P ≤ e) (d₂ : P ≤ z₀) (d₃ : e + z₀ = z + 2 * P) :
    ∑ j ∈ range (q + 1), Rj e x y p₁ q p₀ P j = (-1) ^ ((x' + e + z₀ + y) / 2) * racah6 e x x' y z z₀ := by
  unfold racah6
  have e1 : (e + x + x') / 2 = x' + p₁ := by omega
  have e2 : (e + z + z₀) / 2 = z + P := by omega
  have e3 : (y + x + z₀) / 2 = z₀ + p₀ := by omega
  have e4 : (y + z + x') / 2 = z + q := by omega
  have e5 : (e + x + y + z) / 2 = z + q + p₁ := by omega
  have e6 : (x + x' + z + z₀) / 2 = x - p₀ + z + q := by omega
  have e7 : (x' + e + z₀ + y) / 2 = z + q + P := by omega
  simp only [e1, e2, e3, e4, e5, e6, e7]
  clear e1 e2 e3 e4 e5 e6 e7
  symm
  rw [← Finset.sum_range_reflect, show z + q + P + 1 = (q + 1) + (z + P) by omega, Finset.sum_range_add,
    Finset.sum_eq_zero (s := range (z + P)) fun i hi => ?_, add_zero, Finset.mul_sum]
  swap
  · have := Finset.mem_range.mp hi
    split_ifs with h
    · exfalso; omega
    · rfl
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := Finset.mem_range.mp hj
  rw [show q + 1 + (z + P) - 1 - j = z + q + P - j by omega, Rj]
  split_ifs with h₁ h₂ h₂
  · rw [show z + q + P - j - (x' + p₁) = y - p₀ - j by omega,
      show z + q + P - j - (z + P) = q - j by omega,
      show z + q + P - j - (z₀ + p₀) = e - p₁ - j by omega,
      show z + q + P - j - (z + q) = P - j by omega,
      show z + q + p₁ - (z + q + P - j) = p₁ + j - P by omega,
      show x - p₀ + z + q - (z + q + P - j) = x - p₁ + j - q by omega,
      show z + q + P - (z + q + P - j) = j by omega,
      show z + q + P - j + 1 = e + x + y - p₁ - p₀ - j + 1 by omega,
      show (-1 : ℚ) ^ j = (-1) ^ (z + q + P) * (-1) ^ (z + q + P - j) by
        rw [← pow_add]; exact neg_one_pow_of_even ⟨z + q + P, by omega⟩]
    ring
  · exfalso; omega
  · exfalso; omega
  · simp

/-- **`S1` is Racah's single sum** (Whipple's transformation): for the 6j symbol `{e x x'; y z z₀}`,
`S1 = (-1)^β₃ (kB / kA) · racah6`. -/
theorem S1_eq_racah {e x y x' z₀ z : ℕ} (p₁ : Lab e x x') (q : Lab x' y z) (p₀ : Lab x y z₀) (p : Lab e z₀ z) :
    S1 e x y x' p₁.1 q.1 p.1 = (-1) ^ ((x' + e + z₀ + y) / 2) *
      (kB e x y x' p₁.1 q.1 p₀.1 p.1 / kA e y p₁.1 q.1 p₀.1 p.1) * racah6 e x x' y z z₀ := by
  obtain ⟨a₁, a₂, a₃⟩ := lab_le p₁
  obtain ⟨b₁, b₂, b₃⟩ := lab_le q
  obtain ⟨c₁, c₂, c₃⟩ := lab_le p₀
  obtain ⟨d₁, d₂, d₃⟩ := lab_le p
  have hq : (q.1 : ℕ) + p₁.1 = p₀.1 + p.1 := by omega
  have hA : ∑ k ∈ range (q.1 + 1), ∑ j ∈ range (q.1 + 1), Dt e x y x' p₁.1 q.1 p₀.1 p.1 k j
      = kA e y p₁.1 q.1 p₀.1 p.1 * S1 e x y x' p₁.1 q.1 p.1 := by
    rw [S1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k hk => margA hq a₁ b₂ c₂ d₁ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hB : ∑ k ∈ range (q.1 + 1), ∑ j ∈ range (q.1 + 1), Dt e x y x' p₁.1 q.1 p₀.1 p.1 k j
      = kB e x y x' p₁.1 q.1 p₀.1 p.1 * ∑ j ∈ range (q.1 + 1), Rj e x y p₁.1 q.1 p₀.1 p.1 j := by
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => margB hq a₁ a₂ (by omega) b₁ b₂ c₁
  have hR := racah_reindex a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ d₁ d₂ d₃
  have hkA : kA e y p₁.1 q.1 p₀.1 p.1 ≠ 0 := by unfold kA; positivity
  rw [hR] at hB
  have h := hA.symm.trans hB
  field_simp
  linear_combination h

/-- **`X_L` by Racah's single sum**: `xL = cL (-1)^β₃ (kB / kA) · racah6 {e x x'; y z z₀}`. -/
theorem xL_racah {e x y x' z₀ z : ℕ} (p₁ : Lab e x x') (q : Lab x' y z) (p₀ : Lab x y z₀) (p : Lab e z₀ z) :
    xL p₁ q p₀ p = cL e x y x' z₀ p₁.1 q.1 p₀.1 p.1 * ((-1) ^ ((x' + e + z₀ + y) / 2) *
      (kB e x y x' p₁.1 q.1 p₀.1 p.1 / kA e y p₁.1 q.1 p₀.1 p.1)) * racah6 e x x' y z z₀ := by
  rw [xL_eq p₁ q p₀ p, S1_eq_racah p₁ q p₀ p]; ring

end RacahGeneral
