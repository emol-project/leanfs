import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.BigOperators.Fin

/-!
# Sums of square roots with rational coefficients, for the kernel

`RS = List (ℚ × ℕ)` stands for `∑ q √r` (`RS.ev`). Sums are lists joined, products the products of the terms
(`√r √r' = √(r r')`), so every number of the form `∑ q √r` with natural `r` is one, whatever primes divide `r`.

* `RS.ev_append`, `RS.ev_mul`, `RS.ev_neg`, `RS.ev_sum` : the operations.
* `RS.grp`, `RS.isZ` : **a test for zero**: the terms whose radicand `r` makes `r r₀` a square are `(√(r r₀)/r₀) √r₀`;
  their coefficients are added, and the test asks that every such sum vanish. `RS.isZ_sound` : then the number is `0`.
  (Only this direction is needed and proved; no independence of square roots is used.)
* `RS.eqZ`, `RS.eqZ_sound` : equality as the test of the difference.
-/

namespace RS

/-- A sum of square roots with rational coefficients. -/
abbrev T := List (ℚ × ℕ)

/-- `∑ q √r`. -/
noncomputable def ev (l : T) : ℝ := (l.map fun x => (x.1 : ℝ) * √(x.2 : ℝ)).sum

@[simp] lemma ev_nil : ev [] = 0 := rfl

lemma ev_cons (x : ℚ × ℕ) (l : T) : ev (x :: l) = (x.1 : ℝ) * √(x.2 : ℝ) + ev l := by
  simp [ev]

lemma ev_append (a b : T) : ev (a ++ b) = ev a + ev b := by
  simp [ev]

/-- The number `q`. -/
def lit (q : ℚ) : T := [(q, 1)]

lemma ev_lit (q : ℚ) : ev (lit q) = q := by simp [lit, ev]

/-- `q √r` with `r = u / v` rational: `(q / v) √(u v)`. -/
def sqrtQ (q : ℚ) (r : ℚ) : T := [(q / r.den, r.num.natAbs * r.den)]

lemma ev_sqrtQ (q : ℚ) {r : ℚ} (hr : 0 ≤ r) : ev (sqrtQ q r) = q * √(r : ℝ) := by
  simp only [sqrtQ, ev, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hd : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  have hn : ((r.num.natAbs : ℕ) : ℝ) = (r.num : ℝ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_nonneg.2 hr)]
  have hr' : (r : ℝ) = (r.num : ℝ) / r.den := by exact_mod_cast (Rat.num_div_den r).symm
  push_cast
  rw [hn, hr', Real.sqrt_mul' _ hd.le, Real.sqrt_div' _ hd.le]
  have hs : √(r.den : ℝ) ≠ 0 := (Real.sqrt_pos.2 hd).ne'
  have hss : √(r.den : ℝ) * √(r.den : ℝ) = r.den := Real.mul_self_sqrt hd.le
  field_simp
  rw [sq, hss]
  ring

/-- `-x`. -/
def neg (l : T) : T := l.map fun x => (-x.1, x.2)

lemma ev_neg (l : T) : ev (neg l) = -ev l := by
  induction l with
  | nil => simp [neg]
  | cons x l ih =>
    simp only [neg, List.map_cons] at ih ⊢
    rw [ev_cons, ev_cons, ih]
    push_cast; ring

/-- `f n`, with `n` evaluated first by the kernel (it must look at the constructor of `n`). -/
def force {A : Type} (n : ℕ) (f : ℕ → A) : A := Nat.rec (f 0) (fun k _ => f (Nat.succ k)) n

@[simp] lemma force_eq {A : Type} (n : ℕ) (f : ℕ → A) : force n f = f n := by cases n <;> rfl

/-- The product of two terms, with the common factor of the radicands taken out: `√(g a) √(g b) = g √(a b)`. -/
def mulT (x y : ℚ × ℕ) : ℚ × ℕ :=
  force x.2 fun a => force y.2 fun b => force (Nat.gcd a b) fun g => (x.1 * y.1 * (g : ℚ), (a / g) * (b / g))

lemma ev_mulT (x y : ℚ × ℕ) :
    ((mulT x y).1 : ℝ) * √((mulT x y).2 : ℝ) = (x.1 : ℝ) * √(x.2 : ℝ) * ((y.1 : ℝ) * √(y.2 : ℝ)) := by
  simp only [mulT, force_eq]
  set g := Nat.gcd x.2 y.2
  rcases Nat.eq_zero_or_pos g with hg | hg
  · have h1 : x.2 = 0 := (Nat.gcd_eq_zero_iff.1 hg).1
    have h2 : y.2 = 0 := (Nat.gcd_eq_zero_iff.1 hg).2
    simp [hg, h1, h2]
  · have ha : (x.2 : ℝ) = ((x.2 / g : ℕ) : ℝ) * g := by
      exact_mod_cast (Nat.div_mul_cancel (Nat.gcd_dvd_left x.2 y.2)).symm
    have hb : (y.2 : ℝ) = ((y.2 / g : ℕ) : ℝ) * g := by
      exact_mod_cast (Nat.div_mul_cancel (Nat.gcd_dvd_right x.2 y.2)).symm
    rw [ha, hb]
    generalize x.2 / g = a
    generalize y.2 / g = b
    push_cast
    have hg' : (0 : ℝ) ≤ g := Nat.cast_nonneg _
    rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _)]
    have hs : √(g : ℝ) * √(g : ℝ) = g := Real.mul_self_sqrt hg'
    linear_combination (↑x.1 * ↑y.1 * √(a : ℝ) * √(b : ℝ)) * hs.symm

/-- The product. -/
def mul (a b : T) : T := a.flatMap fun x => b.map fun y => mulT x y

lemma ev_mul_term (x : ℚ × ℕ) (b : T) : ev (b.map fun y => mulT x y) = (x.1 : ℝ) * √(x.2 : ℝ) * ev b := by
  induction b with
  | nil => simp
  | cons y b ih =>
    rw [List.map_cons, ev_cons, ih, ev_cons, ev_mulT]
    ring

lemma ev_mul (a b : T) : ev (mul a b) = ev a * ev b := by
  induction a with
  | nil => simp [mul]
  | cons x a ih =>
    simp only [mul, List.flatMap_cons] at ih ⊢
    rw [ev_append, ev_mul_term, ih, ev_cons]
    ring

/-- Add a term to a sum, merging it with a term of the same radicand. -/
def ins (x : ℚ × ℕ) : T → T
  | [] => [x]
  | y :: l => if y.2 = x.2 then (y.1 + x.1, y.2) :: l else y :: ins x l

lemma ev_ins (x : ℚ × ℕ) : ∀ l : T, ev (ins x l) = (x.1 : ℝ) * √(x.2 : ℝ) + ev l
  | [] => by simp [ins, ev]
  | y :: l => by
    simp only [ins]
    split_ifs with h
    · rw [ev_cons, ev_cons, h]; push_cast; ring
    · rw [ev_cons, ev_ins x l, ev_cons]; ring

/-- **The normal form** of a sum: one term for every radicand, the zero terms left out. -/
def norm (l : T) : T := (l.foldr ins []).filter fun x => x.1 != 0 && x.2 != 0

lemma ev_filter (l : T) : ev (l.filter fun x => x.1 != 0 && x.2 != 0) = ev l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.filter_cons]
    split_ifs with h
    · rw [ev_cons, ev_cons, ih]
    · rw [ih, ev_cons]
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, not_and_or, not_not] at h
      rcases h with h | h <;> simp [h]

lemma ev_norm (l : T) : ev (norm l) = ev l := by
  rw [norm, ev_filter]
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.foldr_cons, ev_ins, ih, ev_cons]

/-- The sum of a family over `range n`. -/
def sumN (n : ℕ) (f : ℕ → T) : T := (List.range n).flatMap f

lemma ev_sumN (n : ℕ) (f : ℕ → T) : ev (sumN n f) = ∑ i : Fin n, ev (f i) := by
  rw [sumN, Fin.sum_univ_eq_sum_range (fun i => ev (f i))]
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.flatMap_append, ev_append, ih, Finset.sum_range_succ]; simp

/-! ### The test for zero -/

/-- The terms whose radicand `r` makes `r r₀` a square, as one coefficient of `√r₀`, and the other terms. -/
def grp (r₀ : ℕ) : T → ℚ × T
  | [] => (0, [])
  | x :: l => force r₀ fun r => force (x.2 * r) fun u => force (Nat.sqrt u) fun s =>
    if Nat.beq (s * s) u then ((grp r l).1 + x.1 * (s : ℚ) / r, (grp r l).2) else ((grp r l).1, x :: (grp r l).2)

lemma grp_ev {r₀ : ℕ} (h0 : 0 < r₀) : ∀ l : T, ev l = ((grp r₀ l).1 : ℝ) * √(r₀ : ℝ) + ev (grp r₀ l).2
  | [] => by simp [grp]
  | x :: l => by
    have ih := grp_ev h0 l
    simp only [grp, force_eq, Nat.beq_eq]
    split_ifs with hs
    · rw [ev_cons, ih]
      have hr : (0 : ℝ) < r₀ := by exact_mod_cast h0
      have key : √(x.2 : ℝ) = (Nat.sqrt (x.2 * r₀) : ℝ) / r₀ * √(r₀ : ℝ) := by
        have e1 : √((x.2 : ℝ) * r₀) = Nat.sqrt (x.2 * r₀) := by
          have : ((x.2 : ℝ) * r₀) = (Nat.sqrt (x.2 * r₀) : ℝ) * (Nat.sqrt (x.2 * r₀) : ℝ) := by
            exact_mod_cast hs.symm
          rw [this, Real.sqrt_mul_self (Nat.cast_nonneg _)]
        rw [Real.sqrt_mul (Nat.cast_nonneg _)] at e1
        have hs0 : √(r₀ : ℝ) ≠ 0 := (Real.sqrt_pos.2 hr).ne'
        have hss : √(r₀ : ℝ) * √(r₀ : ℝ) = r₀ := Real.mul_self_sqrt hr.le
        field_simp
        rw [← e1, mul_assoc, hss]
      rw [key]
      push_cast
      ring
    · rw [ev_cons, ih, ev_cons]
      ring

/-- **The test for zero**, with fuel. -/
def isZ : ℕ → T → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | f + 1, x :: l =>
    if x.2 = 0 ∨ x.1 = 0 then isZ f l else
      let g := grp x.2 (x :: l)
      decide (g.1 = 0) && isZ f g.2

theorem isZ_sound : ∀ (f : ℕ) (l : T), isZ f l = true → ev l = 0
  | _, [], _ => rfl
  | 0, _ :: _, h => by simp [isZ] at h
  | f + 1, x :: l, h => by
    simp only [isZ] at h
    split_ifs at h with hx
    · rw [ev_cons, isZ_sound f l h]
      rcases hx with hx | hx <;> simp [hx]
    · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
      have hr : 0 < x.2 := Nat.pos_of_ne_zero fun e => hx (Or.inl e)
      rw [grp_ev hr, of_decide_eq_true h1, isZ_sound f _ h2]
      simp

/-- **Equality** of two sums, by the test of the difference. -/
def eqZ (a b : T) : Bool := isZ (a.length + b.length) (a ++ neg b)

theorem eqZ_sound {a b : T} (h : eqZ a b = true) : ev a = ev b := by
  have := isZ_sound _ _ h
  rw [ev_append, ev_neg] at this
  linarith

end RS
