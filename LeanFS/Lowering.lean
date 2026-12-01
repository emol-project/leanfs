import LeanFS.RacahNorm

/-!
# The lowering form of Racah's coefficients

`R_q = F^q R_0 / q!` (`lower`), and `F^q = ∑ binom(q,k) F^k ⊗ F^(q-k)` on a product. On the alternating sums
`Y` of Racah's formula this reads, with `up x k = (x+1)(x+2)⋯(x+k)`:
* `Y_lowering` : `q! Y(a, b) = ∑_k binom(q,k) up(m+p-a, k) up(l+p-b, q-k) Y(a-k, b-q+k)`, for `a + b = p + q`;
  proved from the recurrence `Y_lower` by induction on `q`.
* `Y_base` : on `a + b = p` (the highest weight) `Y(a, b) = (-1)^a binom(p, a)`, also for integer `a`.
* `Y_lowering_closed` : so `Y(a, b)` is **one sum with one sign**,
  `q! Y(a, b) = ∑_(k ≤ a) (-1)^(a-k) binom(q,k) binom(p,a-k) up(m+p-a, k) up(l+p-b, q-k)`.
* `racahV_lowering` : the same for Racah's vectors `racahV`.
Checked numerically in `check_j2b_route.py` (1).
-/

namespace RacahGeneral

open Su2Coupling Su2Corep

/-- `up x k = (x+1)(x+2)⋯(x+k)`. -/
def up (x : ℤ) (k : ℕ) : ℤ := ∏ i ∈ Finset.range k, (x + 1 + i)

@[simp] lemma up_zero (x : ℤ) : up x 0 = 1 := by simp [up]

lemma up_succ (x : ℤ) (k : ℕ) : up x (k + 1) = (x + 1) * up (x + 1) k := by
  rw [up, Finset.prod_range_succ', up, mul_comm]
  congr 1
  · simp
  · refine Finset.prod_congr rfl fun i _ => ?_
    push_cast; ring

/-- Pascal's rule inside a binomial sum. -/
lemma pascal_sum (q : ℕ) (T : ℕ → ℤ) :
    ∑ k ∈ Finset.range (q + 1 + 1), ((q + 1).choose k : ℤ) * T k
      = ∑ k ∈ Finset.range (q + 1), (q.choose k : ℤ) * T (k + 1)
        + ∑ k ∈ Finset.range (q + 1), (q.choose k : ℤ) * T k := by
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_succ_succ', Nat.cast_add, add_mul, Finset.sum_add_distrib]
  rw [add_assoc]
  congr 1
  have e1 := Finset.sum_range_succ' (fun k => (q.choose k : ℤ) * T k) (q + 1)
  have e2 := Finset.sum_range_succ (fun k => (q.choose k : ℤ) * T k) (q + 1)
  rw [Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero] at e2
  rw [Nat.choose_zero_right] at e1
  rw [Nat.choose_zero_right, ← e2, e1]

/-- **The lowering form of Racah's sums**: for `a + b = p + q`,
`q! Y(a, b) = ∑_k binom(q,k) up(m+p-a, k) up(l+p-b, q-k) Y(a-k, b-(q-k))`. -/
theorem Y_lowering (m l p q : ℕ) (a b : ℤ) (h : a + b = p + q) :
    (q.factorial : ℤ) * Y m l p a b = ∑ k ∈ Finset.range (q + 1), (q.choose k : ℤ) *
      (up (m + p - a) k * up (l + p - b) (q - k) * Y m l p (a - k) (b - ((q - k : ℕ) : ℤ))) := by
  induction q generalizing a b with
  | zero => simp
  | succ q ih =>
    have hY := Y_lower m l p a b
    have h1 := ih (a - 1) b (by push_cast at h; linarith)
    have h2 := ih a (b - 1) (by push_cast at h; linarith)
    have hp := pascal_sum q fun k =>
      up (m + p - a) k * up (l + p - b) (q + 1 - k) * Y m l p (a - k) (b - ((q + 1 - k : ℕ) : ℤ))
    beta_reduce at hp
    rw [hp]
    have e1 : ∑ k ∈ Finset.range (q + 1), (q.choose k : ℤ) * (up (m + p - a) (k + 1) *
        up (l + p - b) (q + 1 - (k + 1)) * Y m l p (a - ((k + 1 : ℕ) : ℤ)) (b - ((q + 1 - (k + 1) : ℕ) : ℤ)))
        = (m + p - a + 1) * ((q.factorial : ℤ) * Y m l p (a - 1) b) := by
      rw [h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [up_succ, show (m : ℤ) + p - (a - 1) = m + p - a + 1 by ring, Nat.add_sub_add_right,
        show a - ((k + 1 : ℕ) : ℤ) = a - 1 - k by push_cast; ring]
      ring
    have e2 : ∑ k ∈ Finset.range (q + 1), (q.choose k : ℤ) * (up (m + p - a) k *
        up (l + p - b) (q + 1 - k) * Y m l p (a - k) (b - ((q + 1 - k : ℕ) : ℤ)))
        = (l + p - b + 1) * ((q.factorial : ℤ) * Y m l p a (b - 1)) := by
      rw [h2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show q + 1 - k = q - k + 1 by omega, up_succ, show (l : ℤ) + p - (b - 1) = l + p - b + 1 by ring,
        show b - ((q - k + 1 : ℕ) : ℤ) = b - 1 - ((q - k : ℕ) : ℤ) by push_cast; ring]
      ring
    rw [e1, e2, Nat.factorial_succ]
    push_cast at h ⊢
    linear_combination (-(q.factorial : ℤ)) * hY - ((q.factorial : ℤ) * Y m l p a b) * h

/-- **The highest weight**: `Y(c, p - c) = (-1)^c binom(p, c)`, zero for `c < 0`. -/
lemma Y_base (m l p : ℕ) (c : ℕ) (d : ℤ) (h : (c : ℤ) + d = p) :
    Y m l p c d = (-1) ^ c * p.choose c := by
  by_cases hc : c ≤ p
  · obtain ⟨b, rfl⟩ : ∃ b : ℕ, d = b := ⟨d.toNat, by omega⟩
    exact Y_zero (by omega)
  · rw [Y_out _ _ _ (by omega), Nat.choose_eq_zero_of_lt (by omega)]; simp

lemma Y_base_neg (m l p : ℕ) {c d : ℤ} (hc : c < 0) : Y m l p c d = 0 := Y_out _ _ _ (Or.inl hc)

/-- **Racah's sums as one sum with one sign**: for `a + b = p + q`,
`q! Y(a, b) = ∑_(k ≤ a) (-1)^(a-k) binom(q,k) binom(p,a-k) up(m+p-a, k) up(l+p-b, q-k)`. -/
theorem Y_lowering_closed (m l p q a b : ℕ) (h : a + b = p + q) :
    (q.factorial : ℤ) * Y m l p a b = ∑ k ∈ Finset.range (q + 1), (q.choose k : ℤ) *
      (up (m + p - a) k * up (l + p - b) (q - k) *
        if k ≤ a then (-1) ^ (a - k) * (p.choose (a - k) : ℤ) else 0) := by
  rw [Y_lowering m l p q a b (by exact_mod_cast h)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  congr 2
  split_ifs with hka
  · rw [show (a : ℤ) - k = ((a - k : ℕ) : ℤ) by omega]
    exact Y_base m l p (a - k) _ (by omega)
  · exact Y_base_neg m l p (by omega)

/-- **The lowering form of Racah's vectors**: for `a + b = p + q`,
`racahV(a, b) = a! (n₁-a)! b! (n₂-b)! / (p! (n₁-p)! (n₂-p)! q!) ∑_(k ≤ a) (-1)^(a-k) binom(q,k) binom(p,a-k)
up(n₁-a, k) up(n₂-b, q-k)`. -/
theorem racahV_lowering {n₁ n₂ p : ℕ} (h₁ : p ≤ n₁) (h₂ : p ≤ n₂) (q : ℕ) (x : Idx n₁ n₂)
    (hx : (x.1 : ℕ) + x.2 = p + q) :
    racahV n₁ n₂ p q x = fa n₁ x.1 * fa n₂ x.2 /
      (p.factorial * (n₁ - p).factorial * (n₂ - p).factorial * q.factorial : ℕ) *
      ((∑ k ∈ Finset.range (q + 1), (q.choose k : ℤ) *
        (up ((n₁ : ℤ) - x.1) k * up ((n₂ : ℤ) - x.2) (q - k) *
          if k ≤ x.1 then (-1) ^ ((x.1 : ℕ) - k) * (p.choose ((x.1 : ℕ) - k) : ℤ) else 0) : ℤ) : ℚ) := by
  have hY := Y_lowering_closed (n₁ - p) (n₂ - p) p q x.1 x.2 hx
  rw [show ((n₁ - p : ℕ) : ℤ) + p = n₁ by omega, show ((n₂ - p : ℕ) : ℤ) + p = n₂ by omega] at hY
  rw [racahV_eq h₁ h₂, ite_eq_left hx, ← hY]
  have hq : (q.factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp

end RacahGeneral
