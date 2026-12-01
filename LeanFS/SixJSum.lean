import LeanFS.Lowering
import LeanFS.SixJValue

/-!
# `X_L` as one single sum

Take the lowering form (`racahV_lowering`) for the general coupling `e ⊗ x → x'` in `xL`; the other three
couplings are at the highest weight. Then the free index `a` is summed by Vandermonde's identity (`inner`):
* `xL_eq` : `xL = cL · S1`, with `S1` a single sum (a balanced terminating `₄F₃(1)`)
  `S1 = ∑_k (-1)^k binom(p₁, P-k) (e-P+k)! (x+P-p₁-k)! (y+k-q)! / (k! (q-k)! (x'+y+1+k-2q)!)`.
Checked numerically in `check_j2b_route.py` (2).
-/

namespace RacahGeneral

open Su2Coupling Su2Corep

/-! ### Tools -/

lemma up_nat (r k : ℕ) : (up r k : ℚ) = (r + k).factorial / r.factorial := by
  induction k generalizing r with
  | zero => simp [Nat.factorial_ne_zero]
  | succ k ih =>
    rw [up_succ, show (r : ℤ) + 1 = ((r + 1 : ℕ) : ℤ) by push_cast; ring, Int.cast_mul, ih,
      show r + 1 + k = r + (k + 1) by ring, Nat.factorial_succ r]
    push_cast
    field_simp

lemma neg_one_pow_of_even {a b : ℕ} (h : Even (a + b)) : (-1 : ℚ) ^ a = (-1) ^ b := by
  have h1 : (-1 : ℚ) ^ a * (-1) ^ b = 1 := by rw [← pow_add, h.neg_one_pow]
  have h2 : (-1 : ℚ) ^ b * (-1) ^ b = 1 := by rw [← pow_add, Even.neg_one_pow ⟨b, rfl⟩]
  calc (-1 : ℚ) ^ a = (-1) ^ a * ((-1) ^ b * (-1) ^ b) := by rw [h2, mul_one]
    _ = (-1) ^ b := by rw [← mul_assoc, h1, one_mul]

/-- Vandermonde's identity as a sum over a range. -/
lemma vdm (m l n : ℕ) : ∑ j ∈ Finset.range (n + 1),
    (((l + j).choose l : ℕ) : ℚ) * ((m + (n - j)).choose m : ℕ) = ((m + l + 1 + n).choose n : ℕ) := by
  have h := vandermonde m l n
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  rw [← h]
  push_cast
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- One term of the sum over `a`, with `a = s + j`, `b = n - j`, `c = k + j`. -/
lemma term_eq (s j b k X Y m : ℕ) :
    (((s + j + b).choose (s + j) : ℕ) : ℚ) * ((s + j).factorial * (X + b).factorial) *
      ((k + j).factorial * (m + b).factorial * (b.factorial * (Y + s + j).factorial) *
        ((k + j + b).choose (k + j) : ℕ)) / (k + j).factorial *
      ((((k + j).choose k : ℕ) : ℚ) * (up ((X + b : ℕ) : ℤ) j : ℚ))
    = (s + j + b).factorial * (k + j + b).factorial * (X + b + j).factorial / k.factorial *
      ((Y + s).factorial * m.factorial) *
      ((((Y + s + j).choose (Y + s) : ℕ) : ℚ) * ((m + b).choose m : ℕ)) := by
  rw [up_nat, Nat.cast_add_choose, Nat.cast_add_choose, Nat.cast_add_choose, Nat.cast_add_choose,
    Nat.cast_add_choose]
  field_simp

/-! ### The sum over `a` -/

/-- The part of the summand of `xL` that depends on `a` (with `b = p₀ - a`, `c = P + a - p₁`). -/
def hA (x y x' p₀ p₁ P q k a : ℕ) : ℚ :=
  (-1) ^ (P - k) * ((-1) ^ a * (p₀.choose a : ℚ)) * fa x a *
    (fa x' (P + a - p₁) * fa y (p₀ - a) * ((-1) ^ (P + a - p₁) * (q.choose (P + a - p₁) : ℚ))) /
    (P + a - p₁).factorial *
    (((P + a - p₁).choose k : ℚ) * (up ((x : ℤ) - a) (P + a - p₁ - k) : ℚ))

/-- **The sum over `a` is Vandermonde's.** -/
theorem inner {x y x' p₀ p₁ P q k : ℕ} (hq : q + p₁ = p₀ + P) (hx : p₀ ≤ x) (hy : p₀ ≤ y) (hx' : q ≤ x')
    (hk : k ≤ q) (hkP : k ≤ P) (hP : P ≤ p₁ + k) :
    ∑ a ∈ Finset.range (x + 1), (if a ≤ p₀ ∧ p₁ ≤ P + a then hA x y x' p₀ p₁ P q k a else 0)
      = (-1) ^ (p₁ + k) * ((p₀.factorial * q.factorial * (x + P - (p₁ + k)).factorial / k.factorial : ℚ) *
        ((y + k - q).factorial * (x' - q).factorial) *
        ((x' - q + (y + k - q) + 1 + (q - k)).choose (q - k) : ℕ)) := by
  obtain ⟨s, hs⟩ : ∃ s, s + P = p₁ + k := ⟨p₁ + k - P, by omega⟩
  obtain ⟨n, hn⟩ : ∃ n, k + n = q := ⟨q - k, by omega⟩
  rw [show q - k = n by omega]
  rw [show x + 1 = s + (n + 1) + (x - p₀) by omega, Finset.sum_range_add, Finset.sum_range_add]
  rw [Finset.sum_eq_zero (s := Finset.range (x - p₀)) fun i _ => ite_eq_right (by omega),
    Finset.sum_eq_zero (s := Finset.range s) fun i hi => ?_, zero_add, add_zero]
  swap
  · have := Finset.mem_range.mp hi
    split_ifs
    · rw [hA, Nat.choose_eq_zero_of_lt (n := P + i - p₁) (k := k) (by omega)]; simp
    · rfl
  rw [← vdm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := Finset.mem_range.mp hj
  rw [ite_eq_left ⟨by omega, by omega⟩, hA, fa, fa, fa]
  rw [show P + (s + j) - p₁ = k + j by omega, show p₀ - (s + j) = n - j by omega,
    show k + j - k = j by omega, show x - (s + j) = x - p₀ + (n - j) by omega,
    show x' - (k + j) = x' - q + (n - j) by omega, show y - (n - j) = y - p₀ + s + j by omega,
    show (x : ℤ) - ((s + j : ℕ) : ℤ) = ((x - p₀ + (n - j) : ℕ) : ℤ) by omega]
  have hsg : (-1 : ℚ) ^ (P - k) * ((-1) ^ (s + j) * (-1) ^ (k + j)) = (-1) ^ (p₁ + k) := by
    rw [← pow_add, ← pow_add]; exact neg_one_pow_of_even ⟨p₁ + k + j, by omega⟩
  have ht := term_eq s j (n - j) k (x - p₀) (y - p₀) (x' - q)
  rw [show s + j + (n - j) = p₀ by omega, show k + j + (n - j) = q by omega,
    show x - p₀ + (n - j) + j = x + P - (p₁ + k) by omega, show y - p₀ + s = y + k - q by omega] at ht
  rw [show y - p₀ + s + j = y + k - q + j by omega, ← hsg, ← ht]
  ring

/-! ### `xL` -/

lemma lab_le {n₁ n₂ N : ℕ} (p : Lab n₁ n₂ N) :
    (p.1 : ℕ) ≤ n₁ ∧ (p.1 : ℕ) ≤ n₂ ∧ n₁ + n₂ = N + 2 * (p.1 : ℕ) := by
  have h1 := p.1.2
  have h2 := p.2
  simp only [chan] at h2
  have := min_le_left n₁ n₂
  have := min_le_right n₁ n₂
  omega

lemma racahV_off {n₁ n₂ p q : ℕ} (x : Idx n₁ n₂) (h : (x.1 : ℕ) + x.2 ≠ p + q) :
    racahV n₁ n₂ p q x = 0 := by
  simp [racahV, h]

lemma racahV_top {n₁ n₂ p : ℕ} (h₁ : p ≤ n₁) (h₂ : p ≤ n₂) (x : Idx n₁ n₂) (hx : (x.1 : ℕ) + x.2 = p) :
    racahV n₁ n₂ p 0 x = fa n₁ x.1 * fa n₂ x.2 * ((-1) ^ (x.1 : ℕ) * (p.choose x.1 : ℚ)) /
      (p.factorial * (n₁ - p).factorial * (n₂ - p).factorial : ℕ) := by
  rw [racahV_eq h₁ h₂, ite_eq_left (by omega), Y_base _ _ _ x.1 x.2 (by omega)]
  push_cast; ring

/-- The constant in front of the sum over `a`. -/
def c0 (e x y x' p₁ q p₀ P : ℕ) : ℚ :=
  kf x y p₀ * x.factorial * y.factorial * fa e P /
    ((p₀.factorial * (x - p₀).factorial * (y - p₀).factorial : ℕ) *
      (p₁.factorial * (e - p₁).factorial * (x - p₁).factorial : ℕ) *
      (q.factorial * (x' - q).factorial * (y - q).factorial : ℕ) * kn e x p₁ * kn x' y q)

/-- The coefficient of `F^k` on the first factor. -/
def tk (e p₁ P k : ℕ) : ℚ :=
  (up ((e : ℤ) - P) k : ℚ) * (if k ≤ P then (p₁.choose (P - k) : ℚ) else 0)

/-- **The single sum** `S1` (a balanced terminating `₄F₃(1)`). -/
def S1 (e x y x' p₁ q P : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (q + 1), if k ≤ P ∧ P ≤ p₁ + k then
    (-1) ^ k * (p₁.choose (P - k) : ℚ) * (e - P + k).factorial * (x + P - (p₁ + k)).factorial *
      (y + k - q).factorial / (k.factorial * (q - k).factorial * (y + x' + 1 + k - 2 * q).factorial)
    else 0

/-- The constant of `xL = cL · S1`. -/
def cL (e x y x' z₀ p₁ q p₀ P : ℕ) : ℚ :=
  (-1) ^ (P + p₁) * ((z₀ - P).factorial * x.factorial * y.factorial * P.factorial *
    (y + x' + 1 - q).factorial : ℕ) /
    ((z₀.factorial * (x - p₀).factorial * (y - p₀).factorial * p₁.factorial * (e - p₁).factorial *
      (x - p₁).factorial * (y - q).factorial : ℕ)) * (kn e z₀ P * kf x y p₀ / (kn e x p₁ * kn x' y q))

/-- One term of the summand of `xL` after the sums over `b` and `c`. -/
lemma collapse_term {e x y x' p₁ q p₀ P a k : ℕ} (ha : a ≤ x) (hb : p₀ - a ≤ y) :
    kf x y p₀ * (fa x a * fa y (p₀ - a) * ((-1) ^ a * ((p₀.choose a : ℕ) : ℚ)) /
      ((p₀.factorial : ℚ) * ((x - p₀).factorial : ℚ) * ((y - p₀).factorial : ℚ))) *
      (((x.choose a : ℕ) : ℚ) * ((y.choose (p₀ - a) : ℕ) : ℚ)) *
      (fa e P * fa x a / ((p₁.factorial : ℚ) * ((e - p₁).factorial : ℚ) * ((x - p₁).factorial : ℚ) *
        ((P + a - p₁).factorial : ℚ)) *
        ((((P + a - p₁).choose k : ℕ) : ℚ) * ((up ((e : ℤ) - P) k : ℚ) * (up ((x : ℤ) - a) (P + a - p₁ - k) : ℚ) *
          if k ≤ P then (-1) ^ (P - k) * ((p₁.choose (P - k) : ℕ) : ℚ) else 0)) / kn e x p₁) *
      (fa x' (P + a - p₁) * fa y (p₀ - a) * ((-1) ^ (P + a - p₁) * ((q.choose (P + a - p₁) : ℕ) : ℚ)) /
        ((q.factorial : ℚ) * ((x' - q).factorial : ℚ) * ((y - q).factorial : ℚ)) / kn x' y q)
    = c0 e x y x' p₁ q p₀ P * (tk e p₁ P k * hA x y x' p₀ p₁ P q k a) := by
  unfold c0 tk hA
  rw [Nat.cast_choose ℚ ha, Nat.cast_choose ℚ hb]
  simp only [fa]
  have := kn_ne e x p₁
  have := kn_ne x' y q
  push_cast
  split_ifs
  · field_simp
  · simp

/-- **`X_L` is one single sum**: `xL = cL · S1`. -/
theorem xL_eq {e x y x' z₀ z : ℕ} (p₁ : Lab e x x') (q : Lab x' y z) (p₀ : Lab x y z₀) (p : Lab e z₀ z) :
    xL p₁ q p₀ p = cL e x y x' z₀ p₁.1 q.1 p₀.1 p.1 * S1 e x y x' p₁.1 q.1 p.1 := by
  obtain ⟨a₁, a₂, a₃⟩ := lab_le p₁
  obtain ⟨b₁, b₂, b₃⟩ := lab_le q
  obtain ⟨c₁, c₂, c₃⟩ := lab_le p₀
  obtain ⟨d₁, d₂, d₃⟩ := lab_le p
  have hq : (q.1 : ℕ) + p₁.1 = p₀.1 + p.1 := by omega
  -- the sums over `b` and `c`
  have collapse : ∀ a : Fin (x + 1), (∑ b : Fin (y + 1), ∑ c : Fin (x' + 1),
      kf x y p₀.1 * racahV x y p₀.1 0 (a, b) * (x.choose a * y.choose b) *
        (racahV e x p₁.1 c (⟨p.1, by omega⟩, a) / kn e x p₁.1) * (racahV x' y q.1 0 (c, b) / kn x' y q.1))
      = if (a : ℕ) ≤ p₀.1 ∧ (p₁.1 : ℕ) ≤ p.1 + a then
        c0 e x y x' p₁.1 q.1 p₀.1 p.1 * ∑ k ∈ Finset.range (q.1 + 1),
          tk e p₁.1 p.1 k * hA x y x' p₀.1 p₁.1 p.1 q.1 k a else 0 := by
    intro a
    have ha := a.2
    split_ifs with hc
    · let b₀ : Fin (y + 1) := ⟨p₀.1 - a, by omega⟩
      let c₀ : Fin (x' + 1) := ⟨p.1 + a - p₁.1, by omega⟩
      rw [Finset.sum_eq_single b₀ (fun b _ hb => Finset.sum_eq_zero fun c _ => by
        rw [racahV_off (a, b) (fun h => hb (Fin.ext (by simp only [b₀]; simp at h; omega)))]; ring) (by simp)]
      rw [Finset.sum_eq_single c₀ (fun c _ hc' => by
        rw [racahV_off (⟨p.1, by omega⟩, a) (fun h => hc' (Fin.ext (by simp only [c₀]; simp at h; omega)))]; ring)
        (by simp)]
      rw [racahV_top c₁ c₂ (a, b₀) (by simp only [b₀]; omega),
        racahV_lowering a₁ a₂ _ (⟨p.1, by omega⟩, a) (by simp only [c₀]; omega),
        racahV_top b₁ b₂ (c₀, b₀) (by simp only [b₀, c₀]; omega)]
      have hc0 : (c₀ : ℕ) = p.1 + a - p₁.1 := rfl
      have hb0 : (b₀ : ℕ) = p₀.1 - a := rfl
      have hcq : (c₀ : ℕ) ≤ q.1 := by omega
      rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ hcq),
        Finset.sum_eq_zero (s := Finset.Ico _ _) fun k hk => ?_, add_zero, Finset.mul_sum]
      swap
      · have := Finset.mem_Ico.mp hk
        rw [hA, Nat.choose_eq_zero_of_lt (n := p.1 + a - p₁.1) (k := k) (by omega)]; simp
      push_cast
      simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hc0, hb0]
      exact collapse_term (by omega) (by omega)
    · refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
      rcases not_and_or.mp hc with h | h
      · rw [racahV_off (a, b) (by simp; omega)]; ring
      · rw [racahV_off (⟨p.1, by omega⟩, a) (by simp; omega)]; ring
  unfold xL
  rw [Finset.sum_congr rfl fun a _ => collapse a]
  have hfin : ∑ a : Fin (x + 1), (if (a : ℕ) ≤ p₀.1 ∧ (p₁.1 : ℕ) ≤ p.1 + a then
        c0 e x y x' p₁.1 q.1 p₀.1 p.1 * ∑ k ∈ Finset.range (q.1 + 1),
          tk e p₁.1 p.1 k * hA x y x' p₀.1 p₁.1 p.1 q.1 k a else 0)
      = ∑ a ∈ Finset.range (x + 1), (if a ≤ p₀.1 ∧ (p₁.1 : ℕ) ≤ p.1 + a then
        c0 e x y x' p₁.1 q.1 p₀.1 p.1 * ∑ k ∈ Finset.range (q.1 + 1),
          tk e p₁.1 p.1 k * hA x y x' p₀.1 p₁.1 p.1 q.1 k a else 0) :=
    Fin.sum_univ_eq_sum_range (fun a => if a ≤ p₀.1 ∧ (p₁.1 : ℕ) ≤ p.1 + a then
        c0 e x y x' p₁.1 q.1 p₀.1 p.1 * ∑ k ∈ Finset.range (q.1 + 1),
          tk e p₁.1 p.1 k * hA x y x' p₀.1 p₁.1 p.1 q.1 k a else 0) (x + 1)
  rw [hfin]
  -- exchange the sums over `a` and `k`
  have hswap : ∑ a ∈ Finset.range (x + 1), (if a ≤ p₀.1 ∧ (p₁.1 : ℕ) ≤ p.1 + a then
        c0 e x y x' p₁.1 q.1 p₀.1 p.1 * ∑ k ∈ Finset.range (q.1 + 1),
          tk e p₁.1 p.1 k * hA x y x' p₀.1 p₁.1 p.1 q.1 k a else 0)
      = c0 e x y x' p₁.1 q.1 p₀.1 p.1 * ∑ k ∈ Finset.range (q.1 + 1), tk e p₁.1 p.1 k *
        ∑ a ∈ Finset.range (x + 1), (if a ≤ p₀.1 ∧ (p₁.1 : ℕ) ≤ p.1 + a then
          hA x y x' p₀.1 p₁.1 p.1 q.1 k a else 0) := by
    calc _ = ∑ a ∈ Finset.range (x + 1), ∑ k ∈ Finset.range (q.1 + 1), c0 e x y x' p₁.1 q.1 p₀.1 p.1 *
          (tk e p₁.1 p.1 k * if a ≤ p₀.1 ∧ (p₁.1 : ℕ) ≤ p.1 + a then
            hA x y x' p₀.1 p₁.1 p.1 q.1 k a else 0) :=
          Finset.sum_congr rfl fun a _ => by split_ifs <;> simp [Finset.mul_sum]
      _ = _ := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
  rw [hswap]
  -- the sum over `a` for each `k`
  have hk : ∀ k ∈ Finset.range (q.1 + 1), tk e p₁.1 p.1 k *
      ∑ a ∈ Finset.range (x + 1), (if a ≤ p₀.1 ∧ (p₁.1 : ℕ) ≤ p.1 + a then
        hA x y x' p₀.1 p₁.1 p.1 q.1 k a else 0)
      = (-1) ^ (p₁.1 : ℕ) * ((p₀.1 : ℕ).factorial * (q.1 : ℕ).factorial * (x' - q.1).factorial *
          (y + x' + 1 - q.1).factorial / (e - p.1).factorial : ℚ) *
        (if k ≤ p.1 ∧ (p.1 : ℕ) ≤ p₁.1 + k then
          (-1) ^ k * ((p₁.1 : ℕ).choose (p.1 - k) : ℚ) * (e - p.1 + k).factorial *
            (x + p.1 - (p₁.1 + k)).factorial * (y + k - q.1).factorial /
            (k.factorial * (q.1 - k).factorial * (y + x' + 1 + k - 2 * q.1).factorial)
          else 0) := by
    intro k hk
    have hk := Finset.mem_range.mp hk
    unfold tk
    by_cases h : k ≤ p.1 ∧ (p.1 : ℕ) ≤ p₁.1 + k
    · rw [ite_eq_left h.1, ite_eq_left h, inner hq c₁ c₂ b₁ (by omega) h.1 h.2, show ((e : ℤ) - (p.1 : ℕ)) =
        ((e - p.1 : ℕ) : ℤ) by omega,
        up_nat, show x' - q.1 + (y + k - q.1) + 1 + (q.1 - k) = (q.1 - k) + (y + x' + 1 + k - 2 * q.1) by omega,
        Nat.cast_add_choose, show q.1 - k + (y + x' + 1 + k - 2 * q.1) = y + x' + 1 - q.1 by omega,
        show e - p.1 + k = e - (p.1 : ℕ) + k from rfl]
      field_simp
      ring
    · rw [ite_eq_right h]
      by_cases h' : k ≤ p.1
      · rw [ite_eq_left h', Nat.choose_eq_zero_of_lt (by omega : (p₁.1 : ℕ) < p.1 - k)]; simp
      · rw [ite_eq_right h']; simp
  rw [Finset.sum_congr rfl hk, ← Finset.mul_sum]
  have htop := sum_top e z₀ p.1 d₁ d₂
  have hσ : ((-1 : ℚ) ^ (p.1 : ℕ))⁻¹ = (-1) ^ (p.1 : ℕ) := by rw [← inv_pow, inv_neg, inv_one]
  rw [← hσ] at htop
  rw [htop]
  unfold cL c0 S1
  rw [fa]
  have := kn_ne e x p₁.1
  have := kn_ne x' y q.1
  have := kn_ne e z₀ p.1
  have : ((-1 : ℚ) ^ (p.1 : ℕ)) ≠ 0 := pow_ne_zero _ (by norm_num)
  push_cast
  field_simp
  ring

end RacahGeneral
