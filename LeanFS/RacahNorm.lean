import LeanFS.RacahGeneral
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Normalization of Racah's coefficients, all spins

* `lower` : `f R_q = (q + 1) R_(q+1)`.
* `norm_ratio` : `⟨R_q, R_q⟩ = ⟨R_0, R_0⟩ binom(N, q)`.
* `norm` : `⟨R_q, R_q⟩ = normK binom(N, q)`.
* `cgSq_eq` : Racah's signed square is that of the normalized component.
-/

open Matrix Kronecker

namespace RacahGeneral

open Su2Coupling Su2Corep

variable {n₁ n₂ p : ℕ}

lemma fa_down {n a : ℕ} (h : 0 < a) (h' : a ≤ n) :
    (a : ℚ) * fa n (a - 1) = (n - a + 1) * fa n a := by
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  have := fa_up (n := n) (a := k) (by omega)
  push_cast
  linear_combination -this

/-- **`f R_q = (q + 1) R_(q+1)`**, all spins. -/
theorem lower (h₁ : p ≤ n₁) (h₂ : p ≤ n₂) (q : ℕ) : F n₁ n₂ *ᵥ racahV n₁ n₂ p q
    = ((q : ℚ) + 1) • racahV n₁ n₂ p (q + 1) := by
  ext ⟨a, b⟩
  rw [F_apply, Pi.smul_apply, smul_eq_mul]
  simp only [racahV_eq h₁ h₂]
  by_cases hg : (a : ℕ) + b = p + (q + 1)
  · rw [ite_eq_left hg]
    have hY := congrArg (fun k : ℤ => (k : ℚ)) (Y_lower (n₁ - p) (n₂ - p) p a b)
    push_cast [Nat.cast_sub h₁, Nat.cast_sub h₂] at hY
    set K : ℚ := ((p.factorial * (n₁ - p).factorial * (n₂ - p).factorial : ℕ) : ℚ)
    have hgq : ((a : ℕ) : ℚ) + (b : ℕ) = p + q + 1 := by exact_mod_cast hg
    trans ((n₁ : ℚ) - (a : ℕ) + 1) * (fa n₁ a * fa n₂ b * (Y (n₁ - p) (n₂ - p) p (a - 1) b / K)) +
      ((n₂ : ℚ) - (b : ℕ) + 1) * (fa n₁ a * fa n₂ b * (Y (n₁ - p) (n₂ - p) p a (b - 1) / K))
    · congr 1
      · by_cases h : 0 < (a : ℕ)
        · rw [ite_eq_left h, ite_eq_left (by omega), Nat.cast_sub h]; push_cast
          linear_combination (fa n₂ b * (Y (n₁ - p) (n₂ - p) p (a - 1) b / K)) *
            fa_down h (by omega : (a : ℕ) ≤ n₁)
        · rw [ite_eq_right h, Y_out _ _ _ (by omega)]; simp
      · by_cases h : 0 < (b : ℕ)
        · rw [ite_eq_left h, ite_eq_left (by omega), Nat.cast_sub h]; push_cast
          linear_combination (fa n₁ a * (Y (n₁ - p) (n₂ - p) p a (b - 1) / K)) *
            fa_down h (by omega : (b : ℕ) ≤ n₂)
        · rw [ite_eq_right h, Y_out _ _ _ (by omega)]; simp
    · linear_combination (fa n₁ a * fa n₂ b / K) * hY +
        (fa n₁ a * fa n₂ b * Y (n₁ - p) (n₂ - p) p a b / K) * hgq
  · rw [ite_eq_right hg, mul_zero]
    split_ifs <;> first | (exfalso; omega) | simp

/-! ### The form -/

/-- The invariant form on the product. -/
def ip (u v : Idx n₁ n₂ → ℚ) : ℚ := u ⬝ᵥ ((G n₁ ⊗ₖ G n₂) *ᵥ v)

lemma ip_eq (u v : Idx n₁ n₂ → ℚ) :
    ip u v = ∑ x : Idx n₁ n₂, (n₁.choose x.1 * n₂.choose x.2 : ℕ) * (u x * v x) := by
  rw [ip, G, G, diagonal_kronecker_diagonal, dotProduct]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mulVec_diagonal]
  push_cast; ring

lemma E_adjoint (u v : Idx n₁ n₂ → ℚ) : ip (E n₁ n₂ *ᵥ u) v = ip u (F n₁ n₂ *ᵥ v) := by
  have h : (E n₁ n₂)ᵀ * (G n₁ ⊗ₖ G n₂) = (G n₁ ⊗ₖ G n₂) * F n₁ n₂ := by
    simp only [E, F, Su2Coupling.cop, transpose_add, ← kroneckerMap_transpose, transpose_one, Matrix.add_mul,
      Matrix.mul_add, ← mul_kronecker_mul, form_adjoint, Matrix.one_mul, Matrix.mul_one]
  rw [ip, ip, mulVec_mulVec, ← h, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose]

/-- **The normalization constant does not depend on `M`.** -/
theorem norm_ratio (h₁ : p ≤ n₁) (h₂ : p ≤ n₂) (q : ℕ) (hq : q ≤ n₁ + n₂ - 2 * p) :
    ip (racahV n₁ n₂ p q) (racahV n₁ n₂ p q)
      = ip (racahV n₁ n₂ p 0) (racahV n₁ n₂ p 0) * ((n₁ + n₂ - 2 * p).choose q : ℕ) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h := E_adjoint (racahV n₁ n₂ p (q + 1)) (racahV n₁ n₂ p q)
    rw [raise h₁ h₂, lower h₁ h₂] at h
    simp only [ip, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at h ih ⊢
    rw [ih (by omega)] at h
    have hc : (((n₁ + n₂ - 2 * p).choose (q + 1) : ℕ) : ℚ) * (q + 1)
        = ((n₁ + n₂ - 2 * p).choose q : ℕ) * ((n₁ : ℚ) + n₂ - 2 * p - q) := by
      have := Nat.choose_succ_right_eq (n₁ + n₂ - 2 * p) q
      have e : ((n₁ + n₂ - 2 * p - q : ℕ) : ℚ) = (n₁ : ℚ) + n₂ - 2 * p - q := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      rw [← e]; exact_mod_cast this
    have hq0 : (q : ℚ) + 1 ≠ 0 := by positivity
    refine mul_left_cancel₀ hq0 ?_
    rw [← h]
    linear_combination (-(racahV n₁ n₂ p 0 ⬝ᵥ ((G n₁ ⊗ₖ G n₂) *ᵥ racahV n₁ n₂ p 0))) * hc

/-! ### The value -/

lemma vandermonde (m l p : ℕ) : ∑ x ∈ Finset.antidiagonal p,
    (m + x.2).choose m * (l + x.1).choose l = (m + l + 1 + p).choose p := by
  have h := congrArg (fun u => PowerSeries.coeff p u.val)
    (PowerSeries.invOneSubPow_add (S := ℤ) (l + 1) (m + 1))
  simp only [Units.val_mul] at h
  rw [show l + 1 + (m + 1) = (m + l + 1) + 1 by ring,
    PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
    PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
    PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mul] at h
  simp only [PowerSeries.coeff_mk] at h
  rw [← Nat.choose_symm_add] 
  zify
  rw [h]
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

lemma sum_idx (f : ℕ → ℕ → ℚ) (h₁ : p ≤ n₁) (h₂ : p ≤ n₂) :
    ∑ x : Idx n₁ n₂, (if (x.1 : ℕ) + x.2 = p then f x.1 x.2 else 0)
      = ∑ x ∈ Finset.antidiagonal p, f x.1 x.2 := by
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl fun (i : Fin (n₁ + 1)) _ => Fin.sum_univ_eq_sum_range
    (fun b => if (i : ℕ) + b = p then f i b else 0) (n₂ + 1)]
  rw [Fin.sum_univ_eq_sum_range
    (fun a => ∑ b ∈ Finset.range (n₂ + 1), if a + b = p then f a b else 0) (n₁ + 1),
    ← Finset.sum_product', ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_antidiagonal]
  omega

lemma Y_zero {m l p a b : ℕ} (h : a + b = p) : Y m l p a b = (-1) ^ a * p.choose a := by
  rw [Y, Finset.sum_eq_single a]
  · simp [ch, show (b : ℤ) + a - p = 0 by omega]
  · intro z _ hz
    rcases lt_or_gt_of_ne hz with h' | h'
    · rw [show ch l ((b : ℤ) + z - p) = 0 from ite_eq_right (by omega), mul_zero]
    · rw [show ch m ((a : ℤ) - z) = 0 from ite_eq_right (by omega)]; simp
  · intro h'; exact absurd (Finset.mem_range.mpr (by omega)) h'

lemma norm_zero (h₁ : p ≤ n₁) (h₂ : p ≤ n₂) :
    ip (racahV n₁ n₂ p 0) (racahV n₁ n₂ p 0) = normK n₁ n₂ p := by
  set C : ℚ := (n₁.factorial * n₂.factorial : ℚ) / ((n₁ - p).factorial * (n₂ - p).factorial)
  have e : ∀ x : Idx n₁ n₂, ((n₁.choose x.1 * n₂.choose x.2 : ℕ) : ℚ) *
      (racahV n₁ n₂ p 0 x * racahV n₁ n₂ p 0 x) = if (x.1 : ℕ) + x.2 = p then
        (fun a b : ℕ => C * (((n₁ - p + b).choose (n₁ - p) * (n₂ - p + a).choose (n₂ - p) : ℕ) : ℚ))
          x.1 x.2 else 0 := fun ⟨a, b⟩ => by
    rw [racahV_eq h₁ h₂]
    by_cases h : (a : ℕ) + b = p
    · rw [ite_eq_left (by omega), ite_eq_left h, Y_zero h]
      have ha : (a : ℕ) ≤ n₁ := by omega
      have hb : (b : ℕ) ≤ n₂ := by omega
      have hs : ((-1 : ℚ) ^ (a : ℕ)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
      push_cast
      rw [Nat.cast_choose ℚ ha, Nat.cast_choose ℚ hb, Nat.cast_choose ℚ (by omega : (a : ℕ) ≤ p),
        Nat.cast_add_choose, Nat.cast_add_choose, show p - (a : ℕ) = b by omega,
        show n₁ - p + (b : ℕ) = n₁ - a by omega, show n₂ - p + (a : ℕ) = n₂ - b by omega, fa, fa]
      simp only [C]
      field_simp
      linear_combination hs
    · rw [ite_eq_right (by omega), ite_eq_right h]; simp
  rw [ip_eq, Finset.sum_congr rfl fun x _ => e x, sum_idx (fun a b : ℕ => C *
    (((n₁ - p + b).choose (n₁ - p) * (n₂ - p + a).choose (n₂ - p) : ℕ) : ℚ)) h₁ h₂, ← Finset.mul_sum, ← Nat.cast_sum,
    vandermonde, normK, Nat.cast_choose ℚ (Nat.le_add_left p _), Nat.add_sub_cancel,
    show n₁ - p + (n₂ - p) + 1 = n₁ + n₂ - 2 * p + 1 by omega,
    show n₁ + n₂ - 2 * p + 1 + p = n₁ + n₂ - p + 1 by omega, Nat.factorial_succ (n₁ + n₂ - 2 * p)]
  simp only [C]
  push_cast
  field_simp

/-- **Normalization**, all spins. -/
theorem norm (h₁ : p ≤ n₁) (h₂ : p ≤ n₂) (q : ℕ) (hq : q ≤ n₁ + n₂ - 2 * p) :
    ∑ x : Idx n₁ n₂, (n₁.choose x.1 * n₂.choose x.2 : ℕ) * racahV n₁ n₂ p q x ^ 2
      = normK n₁ n₂ p * ((n₁ + n₂ - 2 * p).choose q : ℕ) := by
  rw [← norm_zero h₁ h₂, ← norm_ratio h₁ h₂ q hq, ip_eq]
  simp only [sq]

/-- **Racah's formula is the normalized coefficient**, with its sign, all spins. -/
theorem cgSq_eq (q : ℕ) (hq : q ≤ n₁ + n₂ - 2 * p)
    (a : Fin (n₁ + 1)) (b : Fin (n₂ + 1)) :
    cgSq n₁ n₂ p a b q * (normK n₁ n₂ p * ((n₁ + n₂ - 2 * p).choose q : ℕ)) =
      racahV n₁ n₂ p q (a, b) * |racahV n₁ n₂ p q (a, b)| *
        (n₁.choose a * n₂.choose b : ℕ) := by
  simp only [cgSq, racahV]
  split_ifs
  · rw [abs_mul, Nat.abs_cast, racahRad, normK]
    push_cast
    rw [Nat.cast_choose ℚ (by omega : (a : ℕ) ≤ n₁), Nat.cast_choose ℚ (by omega : (b : ℕ) ≤ n₂),
      Nat.cast_choose ℚ hq]
    field_simp
  · simp

/-- Racah's squares sum to one. -/
theorem sum_cgSq (h₁ : p ≤ n₁) (h₂ : p ≤ n₂) (q : ℕ) (hq : q ≤ n₁ + n₂ - 2 * p) :
    ∑ x : Idx n₁ n₂, |cgSq n₁ n₂ p x.1 x.2 q| = 1 := by
  have hK : 0 < normK n₁ n₂ p * ((n₁ + n₂ - 2 * p).choose q : ℕ) := by
    have := Nat.choose_pos hq
    unfold normK
    positivity
  refine mul_right_cancel₀ hK.ne' ?_
  rw [one_mul, Finset.sum_mul]
  refine Eq.trans ?_ (norm h₁ h₂ q hq)
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← abs_of_pos hK, ← abs_mul, cgSq_eq q hq x.1 x.2, abs_mul, abs_mul, abs_abs,
    Nat.abs_cast, ← sq, sq_abs, mul_comm]

end RacahGeneral
