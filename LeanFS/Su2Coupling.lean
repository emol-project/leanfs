import LeanFS.Sl2Rep
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Data.Nat.Choose.Basic

/-!
# SU(2) coupling `n₁/2 ⊗ n₂/2` without square roots (feasibility study)

Conventions: `n = 2j`, basis index `k = j - m`, so `m = n/2 - k`. The total spin is
`N/2` with `N = n₁ + n₂ - 2p`.

The matrices of `Sl2Rep` say that `v_k = f^k v_0 / k!`, i.e. `v_k = binom(n,k) x^(n-k) y^k`.
For the form with `f` the adjoint of `e`, the basis is orthogonal with
`⟨v_k, v_k⟩ = binom(n,k)` (`form_adjoint`). So `|j m⟩ = v_k / √binom(n,k)`.

* All `n₁ n₂ p`: an explicit highest weight vector, its weight, and its Casimir value;
  uniqueness up to a scalar.
* `n₁, n₂ ≤ 4`: Racah's formula (Phys. Rev. 62, 438 (1942), Eq. (16)), checked against the coupled representation.
-/

open Matrix Kronecker

namespace Su2Coupling

open Sl2Rep

/-- The product index `(a, b)` of `v_a ⊗ v_b`. -/
abbrev Idx (n₁ n₂ : ℕ) := Fin (n₁ + 1) × Fin (n₂ + 1)

/-- Action on the tensor product: `X ⊗ 1 + 1 ⊗ Y`. -/
def cop {n₁ n₂ : ℕ} (X : Matrix (Fin (n₁ + 1)) (Fin (n₁ + 1)) ℚ)
    (Y : Matrix (Fin (n₂ + 1)) (Fin (n₂ + 1)) ℚ) : Matrix (Idx n₁ n₂) (Idx n₁ n₂) ℚ :=
  X ⊗ₖ 1 + 1 ⊗ₖ Y

variable (n₁ n₂ : ℕ)

def H := cop (hM n₁) (hM n₂)
def E := cop (eM n₁) (eM n₂)
def F := cop (fM n₁) (fM n₂)

/-- The coproduct respects commutators. -/
lemma cop_comm {n₁ n₂ : ℕ} (X X' : Matrix (Fin (n₁ + 1)) (Fin (n₁ + 1)) ℚ)
    (Y Y' : Matrix (Fin (n₂ + 1)) (Fin (n₂ + 1)) ℚ) :
    cop X Y * cop X' Y' - cop X' Y' * cop X Y
      = cop (X * X' - X' * X) (Y * Y' - Y' * Y) := by
  simp only [cop, Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, sub_eq_add_neg, Matrix.add_kronecker,
    Matrix.kronecker_add]
  ext i j
  simp [Matrix.kroneckerMap_apply]
  ring

theorem E_F : E n₁ n₂ * F n₁ n₂ - F n₁ n₂ * E n₁ n₂ = H n₁ n₂ := by
  simp only [E, F, H, cop_comm, e_f]

/-- `4 J² = h² + 2h + 4 f e` on the tensor product. -/
def Cas := H n₁ n₂ * H n₁ n₂ + (2 : ℚ) • H n₁ n₂ + (4 : ℚ) • (F n₁ n₂ * E n₁ n₂)

/-- A highest weight vector of weight `N` has `4 J² = N (N + 2)`. -/
theorem cas_of_highest (w : Idx n₁ n₂ → ℚ) (N : ℚ) (he : E n₁ n₂ *ᵥ w = 0)
    (hh : H n₁ n₂ *ᵥ w = N • w) : Cas n₁ n₂ *ᵥ w = (N * (N + 2)) • w := by
  simp only [Cas, Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, he, hh,
    Matrix.mulVec_smul, Matrix.mulVec_zero, smul_zero]
  module

/-- Explicit highest weight vector: `∑ (-1)^a (n₁-a)! (n₂-b)! v_a ⊗ v_b`, `a + b = p`. -/
def hw (p : ℕ) : Idx n₁ n₂ → ℚ := fun x =>
  if (x.1 : ℕ) + x.2 = p then
    (-1) ^ (x.1 : ℕ) * ((n₁ - x.1).factorial : ℚ) * ((n₂ - x.2).factorial : ℚ) else 0

lemma H_apply (w : Idx n₁ n₂ → ℚ) (x : Idx n₁ n₂) :
    (H n₁ n₂ *ᵥ w) x = ((n₁ : ℚ) + n₂ - 2 * ((x.1 : ℕ) + (x.2 : ℕ))) * w x := by
  simp only [H, cop, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.add_apply,
    Matrix.kroneckerMap_apply, hM, Matrix.one_apply, add_mul, Finset.sum_add_distrib]
  simp [ite_mul, mul_ite, Finset.sum_ite_eq]
  ring

/-- `hw p` has weight `n₁ + n₂ - 2p`. -/
theorem H_hw (p : ℕ) : H n₁ n₂ *ᵥ hw n₁ n₂ p = ((n₁ : ℚ) + n₂ - 2 * p) • hw n₁ n₂ p := by
  ext x
  rw [H_apply, Pi.smul_apply, smul_eq_mul]
  simp only [hw]
  split_ifs with h
  · rw [← h]; push_cast; ring
  · simp

/-- Row `i` of `eM n` picks the entry `i + 1`. -/
lemma sum_eM (n : ℕ) (g : Fin (n + 1) → ℚ) (i : Fin (n + 1)) :
    ∑ k, eM n i k * g k =
      if h : (i : ℕ) < n then ((n : ℚ) - (i : ℕ)) * g ⟨i + 1, by omega⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, by omega⟩]
    · simp [eM]
    · intro k _ hk
      simp only [eM]
      rw [ite_eq_right (fun h => hk (Fin.ext h)), zero_mul]
    · simp
  · refine Finset.sum_eq_zero fun k _ => ?_
    simp only [eM]
    rw [ite_eq_right (by omega), zero_mul]

lemma E_apply (w : Idx n₁ n₂ → ℚ) (a : Fin (n₁ + 1)) (b : Fin (n₂ + 1)) :
    (E n₁ n₂ *ᵥ w) (a, b) =
      (if h : (a : ℕ) < n₁ then ((n₁ : ℚ) - (a : ℕ)) * w (⟨a + 1, by omega⟩, b) else 0) +
      (if h : (b : ℕ) < n₂ then ((n₂ : ℚ) - (b : ℕ)) * w (a, ⟨b + 1, by omega⟩) else 0) := by
  rw [← sum_eM n₁ (fun k => w (k, b)), ← sum_eM n₂ (fun k => w (a, k))]
  simp only [E, cop, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.add_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, add_mul, Finset.sum_add_distrib]
  simp [ite_mul, mul_ite, Finset.sum_ite_eq]

/-- `hw p` is killed by `e`, for all `n₁ n₂` and all `p ≤ min n₁ n₂`. -/
theorem E_hw (p : ℕ) (h₁ : p ≤ n₁) (h₂ : p ≤ n₂) : E n₁ n₂ *ᵥ hw n₁ n₂ p = 0 := by
  ext ⟨a, b⟩
  rw [E_apply, Pi.zero_apply]
  simp only [hw]
  by_cases hab : (a : ℕ) + b + 1 = p
  · have ha : (a : ℕ) < n₁ := by omega
    have hb : (b : ℕ) < n₂ := by omega
    rw [dite_eq_left ha, dite_eq_left hb, ite_eq_left (by omega), ite_eq_left (by omega)]
    obtain ⟨c, hc⟩ : ∃ c, n₁ = a + 1 + c := ⟨n₁ - a - 1, by omega⟩
    obtain ⟨d, hd⟩ : ∃ d, n₂ = b + 1 + d := ⟨n₂ - b - 1, by omega⟩
    have e1 : n₁ - ((a : ℕ) + 1) = c := by omega
    have e2 : n₁ - (a : ℕ) = c + 1 := by omega
    have e3 : n₂ - ((b : ℕ) + 1) = d := by omega
    have e4 : n₂ - (b : ℕ) = d + 1 := by omega
    have q1 : (n₁ : ℚ) - (a : ℕ) = c + 1 := by
      have : (n₁ : ℚ) = a + 1 + c := by exact_mod_cast hc
      rw [this]; ring
    have q2 : (n₂ : ℚ) - (b : ℕ) = d + 1 := by
      have : (n₂ : ℚ) = b + 1 + d := by exact_mod_cast hd
      rw [this]; ring
    simp only [e1, e2, e3, e4, q1, q2, Nat.factorial_succ, pow_succ]
    push_cast
    ring
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp

theorem hw_ne_zero (p : ℕ) (h₂ : p ≤ n₂) : hw n₁ n₂ p ≠ 0 := by
  intro h
  have := congrFun h (⟨0, by omega⟩, ⟨p, by omega⟩)
  simp [hw, Nat.factorial_ne_zero] at this

/-- `4 J²` on `hw p` is `N (N + 2)` with `N = n₁ + n₂ - 2p`, i.e. `J (J + 1)` with `J = N/2`. -/
theorem cas_hw (p : ℕ) (h₁ : p ≤ n₁) (h₂ : p ≤ n₂) :
    Cas n₁ n₂ *ᵥ hw n₁ n₂ p =
      (((n₁ : ℚ) + n₂ - 2 * p) * ((n₁ : ℚ) + n₂ - 2 * p + 2)) • hw n₁ n₂ p :=
  cas_of_highest _ _ _ _ (E_hw n₁ n₂ p h₁ h₂) (H_hw n₁ n₂ p)

/-- Uniqueness: a vector killed by `e`, supported on `a + b = p`, is zero as soon as its
`a = 0` component is. So a highest weight vector is fixed by that one number, whose sign
is the whole phase freedom (Condon–Shortley: it is positive). -/
theorem highest_eq_zero (p : ℕ) (w : Idx n₁ n₂ → ℚ)
    (hs : ∀ x : Idx n₁ n₂, (x.1 : ℕ) + x.2 ≠ p → w x = 0) (he : E n₁ n₂ *ᵥ w = 0)
    (h0 : ∀ b, w (0, b) = 0) : w = 0 := by
  have key : ∀ m : ℕ, ∀ (a : Fin (n₁ + 1)) (b : Fin (n₂ + 1)), (a : ℕ) = m → w (a, b) = 0 := by
    intro m
    induction m with
    | zero => intro a b ha; rw [show a = 0 from Fin.ext ha]; exact h0 b
    | succ m ih =>
      intro a b ha
      by_cases hab : (a : ℕ) + b = p
      · have hm : m < n₁ := by have := a.2; omega
        have h := congrFun he (⟨m, by omega⟩, b)
        rw [E_apply, Pi.zero_apply, dite_eq_left hm] at h
        have hz : ∀ b', w (⟨m, by omega⟩, b') = 0 := fun b' => ih _ b' rfl
        simp only [hz, mul_zero, dite_eq_ite, ite_self, add_zero] at h
        have hne : (n₁ : ℚ) - (m : ℕ) ≠ 0 := by
          have : (m : ℚ) < n₁ := by exact_mod_cast hm
          linarith
        have : a = ⟨m + 1, by omega⟩ := Fin.ext ha
        rw [this]
        exact (mul_eq_zero.mp h).resolve_left hne
      · exact hs _ hab
  ext ⟨a, b⟩
  exact key a a b rfl

/-! ## The invariant form -/

/-- `⟨v_k, v_l⟩ = binom(n,k) δ`. -/
def G (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
  Matrix.diagonal fun k => (n.choose k : ℚ)

/-- `f` is the adjoint of `e` for the form `G`, for every `n`. -/
theorem form_adjoint (n : ℕ) : (eM n)ᵀ * G n = G n * fM n := by
  ext i j
  rw [G, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Matrix.transpose_apply, eM, fM]
  split_ifs with h
  · have hj : (j : ℕ) ≤ n := by have := j.2; omega
    have := Nat.choose_succ_right_eq n (j : ℕ)
    have hq : ((n.choose ((j : ℕ) + 1) : ℕ) : ℚ) * ((j : ℕ) + 1)
        = (n.choose (j : ℕ) : ℚ) * ((n : ℚ) - (j : ℕ)) := by
      rw [← Nat.cast_sub hj]; exact_mod_cast this
    rw [h, hq]; ring
  · simp

/-! ## Racah's formula -/

/-- The alternating sum in Racah's formula, with `j₁-m₁ = a`, `j₂-m₂ = b`, `j₁+j₂-J = p`. -/
def racahSum (n₁ n₂ p a b : ℕ) : ℚ :=
  ∑ z ∈ Finset.range (p + 1),
    if z ≤ a ∧ z + b ≤ n₂ ∧ p + a ≤ n₁ + z ∧ p ≤ b + z then
      (-1) ^ z / (z.factorial * (p - z).factorial * (a - z).factorial *
        (n₂ - b - z).factorial * (n₁ + z - p - a).factorial * (b + z - p).factorial : ℕ)
    else 0

/-- The radicand in Racah's formula, with `J - M = q`. -/
def racahRad (n₁ n₂ p a b q : ℕ) : ℚ :=
  (((n₁ + n₂ - 2 * p + 1) * (n₁ - p).factorial * (n₂ - p).factorial * p.factorial *
    (n₁ + n₂ - 2 * p - q).factorial * q.factorial * a.factorial * (n₁ - a).factorial *
    b.factorial * (n₂ - b).factorial : ℕ) : ℚ) / (n₁ + n₂ - p + 1).factorial

/-- Signed square `C |C|` of the Clebsch–Gordan coefficient, by Racah's formula. -/
def cgSq (n₁ n₂ p a b q : ℕ) : ℚ :=
  if a + b = p + q then
    racahSum n₁ n₂ p a b * |racahSum n₁ n₂ p a b| * racahRad n₁ n₂ p a b q else 0

/-- Racah's coefficients in the unnormalized bases (rational): the image of the basis
vector `v_q` (`q = J - M`) of the spin-`N/2` representation. -/
def racahV (n₁ n₂ p q : ℕ) : Idx n₁ n₂ → ℚ := fun x =>
  if (x.1 : ℕ) + x.2 = p + q then
    ((x.1 : ℕ).factorial * (n₁ - x.1).factorial * (x.2 : ℕ).factorial *
      (n₂ - x.2).factorial : ℕ) * racahSum n₁ n₂ p x.1 x.2 else 0

/-- Norm factor: `⟨R_q, R_q⟩ = normK * binom(N, q)`. -/
def normK (n₁ n₂ p : ℕ) : ℚ :=
  ((n₁.factorial * n₂.factorial * (n₁ + n₂ - p + 1).factorial : ℕ) : ℚ) /
    (p.factorial * (n₁ - p).factorial * (n₂ - p).factorial *
      (n₁ + n₂ - 2 * p).factorial * (n₁ + n₂ - 2 * p + 1) : ℕ)

/-- Row `i` of `fM n` picks the entry `i - 1`. -/
lemma sum_fM (n : ℕ) (g : Fin (n + 1) → ℚ) (i : Fin (n + 1)) :
    ∑ k, fM n i k * g k =
      if 0 < (i : ℕ) then ((i : ℕ) : ℚ) * g ⟨i - 1, by omega⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨(i : ℕ) - 1, by omega⟩]
    · simp only [fM]
      rw [ite_eq_left (by omega)]
      push_cast [Nat.cast_sub (by omega : 1 ≤ (i : ℕ))]
      ring
    · intro k _ hk
      simp only [fM]
      rw [ite_eq_right (fun h => hk (Fin.ext (by simp; omega))), zero_mul]
    · simp
  · refine Finset.sum_eq_zero fun k _ => ?_
    simp only [fM]
    rw [ite_eq_right (by omega), zero_mul]

lemma F_apply (w : Idx n₁ n₂ → ℚ) (a : Fin (n₁ + 1)) (b : Fin (n₂ + 1)) :
    (F n₁ n₂ *ᵥ w) (a, b) =
      (if 0 < (a : ℕ) then ((a : ℕ) : ℚ) * w (⟨a - 1, by omega⟩, b) else 0) +
      (if 0 < (b : ℕ) then ((b : ℕ) : ℚ) * w (a, ⟨b - 1, by omega⟩) else 0) := by
  rw [← sum_fM n₁ (fun k => w (k, b)), ← sum_fM n₂ (fun k => w (a, k))]
  simp only [F, cop, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.add_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, add_mul, Finset.sum_add_distrib]
  simp [ite_mul, mul_ite, Finset.sum_ite_eq]

/-- Lowering: `f R_q = (q + 1) R_(q+1)`, the same as `f v_q` in `Sl2Rep`. -/
theorem racah_lower : ∀ n₁ < 5, ∀ n₂ < 5, ∀ p ≤ min n₁ n₂, ∀ q ≤ n₁ + n₂ - 2 * p,
    F n₁ n₂ *ᵥ racahV n₁ n₂ p q = ((q : ℚ) + 1) • racahV n₁ n₂ p (q + 1) := by
  have h : ∀ n₁ < 5, ∀ n₂ < 5, ∀ p ≤ min n₁ n₂, ∀ q ≤ n₁ + n₂ - 2 * p,
      ∀ (a : Fin (n₁ + 1)) (b : Fin (n₂ + 1)),
      (if 0 < (a : ℕ) then ((a : ℕ) : ℚ) * racahV n₁ n₂ p q (⟨a - 1, by omega⟩, b) else 0) +
      (if 0 < (b : ℕ) then ((b : ℕ) : ℚ) * racahV n₁ n₂ p q (a, ⟨b - 1, by omega⟩) else 0)
        = ((q : ℚ) + 1) * racahV n₁ n₂ p (q + 1) (a, b) := by
    decide +kernel
  intro n₁ h₁ n₂ h₂ p hp q hq
  ext ⟨a, b⟩
  rw [F_apply, h n₁ h₁ n₂ h₂ p hp q hq a b, Pi.smul_apply, smul_eq_mul]

/-- The lowering ladder ends: `R_(N+1) = 0`. -/
theorem racah_end : ∀ n₁ < 5, ∀ n₂ < 5, ∀ p ≤ min n₁ n₂, ∀ x : Idx n₁ n₂,
    racahV n₁ n₂ p (n₁ + n₂ - 2 * p + 1) x = 0 := by
  decide +kernel

/-- Raising: `e R_0 = 0` and `e R_(q+1) = (N - q) R_q`, the same as in `Sl2Rep`. -/
theorem racah_raise : ∀ n₁ < 5, ∀ n₂ < 5, ∀ p ≤ min n₁ n₂,
    E n₁ n₂ *ᵥ racahV n₁ n₂ p 0 = 0 ∧ ∀ q < n₁ + n₂ - 2 * p,
    E n₁ n₂ *ᵥ racahV n₁ n₂ p (q + 1)
      = ((n₁ : ℚ) + n₂ - 2 * p - q) • racahV n₁ n₂ p q := by
  have h : ∀ n₁ < 5, ∀ n₂ < 5, ∀ p ≤ min n₁ n₂, ∀ q ≤ n₁ + n₂ - 2 * p,
      ∀ (a : Fin (n₁ + 1)) (b : Fin (n₂ + 1)),
      (if h : (a : ℕ) < n₁ then
        ((n₁ : ℚ) - (a : ℕ)) * racahV n₁ n₂ p q (⟨a + 1, by omega⟩, b) else 0) +
      (if h : (b : ℕ) < n₂ then
        ((n₂ : ℚ) - (b : ℕ)) * racahV n₁ n₂ p q (a, ⟨b + 1, by omega⟩) else 0)
        = if q = 0 then 0 else
          ((n₁ : ℚ) + n₂ - 2 * p - q + 1) * racahV n₁ n₂ p (q - 1) (a, b) := by
    decide +kernel
  intro n₁ h₁ n₂ h₂ p hp
  refine ⟨?_, fun q hq => ?_⟩
  · ext ⟨a, b⟩
    rw [E_apply, h n₁ h₁ n₂ h₂ p hp 0 (by omega) a b]
    simp
  · ext ⟨a, b⟩
    rw [E_apply, h n₁ h₁ n₂ h₂ p hp (q + 1) (by omega) a b, Pi.smul_apply, smul_eq_mul]
    simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
    push_cast
    ring

/-- Columns of different `M` are orthogonal (all `n₁ n₂ p`). -/
theorem racah_orth (p q q' : ℕ) (h : q ≠ q') (x : Idx n₁ n₂) :
    racahV n₁ n₂ p q x * racahV n₁ n₂ p q' x = 0 := by
  simp only [racahV]
  by_cases h1 : (x.1 : ℕ) + x.2 = p + q
  · rw [ite_eq_right (c := (x.1 : ℕ) + x.2 = p + q') (by omega), mul_zero]
  · rw [ite_eq_right h1, zero_mul]

/-- One factor `normK` for all `M`: `R` is an isometry up to that factor. -/
theorem racah_norm : ∀ n₁ < 5, ∀ n₂ < 5, ∀ p ≤ min n₁ n₂, ∀ q ≤ n₁ + n₂ - 2 * p,
    ∑ x : Idx n₁ n₂, (n₁.choose x.1 * n₂.choose x.2 : ℕ) * racahV n₁ n₂ p q x ^ 2
      = normK n₁ n₂ p * ((n₁ + n₂ - 2 * p).choose q : ℕ) := by
  decide +kernel

/-- Condon–Shortley: `⟨j₁ j₁, j₂ J-j₁ | J J⟩ > 0`. -/
theorem racah_condonShortley : ∀ n₁ < 5, ∀ n₂ < 5, ∀ p ≤ min n₁ n₂,
    0 < cgSq n₁ n₂ p 0 p 0 := by
  decide +kernel

/-- Racah's signed square is the signed square of the normalized component of `R_q`. -/
theorem cgSq_eq : ∀ n₁ < 5, ∀ n₂ < 5, ∀ p ≤ min n₁ n₂, ∀ q ≤ n₁ + n₂ - 2 * p,
    ∀ (a : Fin (n₁ + 1)) (b : Fin (n₂ + 1)),
    cgSq n₁ n₂ p a b q * (normK n₁ n₂ p * ((n₁ + n₂ - 2 * p).choose q : ℕ)) =
      racahV n₁ n₂ p q (a, b) * |racahV n₁ n₂ p q (a, b)| *
        (n₁.choose a * n₂.choose b : ℕ) := by
  decide +kernel

end Su2Coupling
