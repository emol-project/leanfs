import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# The spin-`n/2` representation of sl₂ with rational entries (feasibility study)

Basis `v_k = binom(n,k) x^(n-k) y^k = f^k v_0 / k!`, `k = 0, …, n` (no square roots appear):
* `h v_k = (n - 2k) v_k`  (`h = 2 J_z`)
* `e v_k = (n - k + 1) v_(k-1)`  (raising)
* `f v_k = (k + 1) v_(k+1)`  (lowering)

We prove the sl₂ relations for **every** `n`, and two facts about changes of basis
(phase or normalization conventions):
* the relations survive any change of basis (`conj_relations`), and
* the characteristic polynomial (hence the spectrum) of any matrix is unchanged
  (`charpoly_conj`).
-/

open Matrix

namespace Sl2Rep

variable (n : ℕ)

/-- `h = 2 J_z`. -/
def hM : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
  fun i j => if i = j then (n : ℚ) - 2 * (i : ℕ) else 0

/-- Raising operator: entry `(i, i+1)` is `n - i`. -/
def eM : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
  fun i j => if (j : ℕ) = (i : ℕ) + 1 then (n : ℚ) - (i : ℕ) else 0

/-- Lowering operator: entry `(j+1, j)` is `j + 1`. -/
def fM : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
  fun i j => if (i : ℕ) = (j : ℕ) + 1 then ((j : ℕ) : ℚ) + 1 else 0

lemma hM_mul (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) (i j) :
    (hM n * A) i j = ((n : ℚ) - 2 * (i : ℕ)) * A i j := by
  simp [hM, Matrix.mul_apply, ite_mul]

lemma mul_hM (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) (i j) :
    (A * hM n) i j = A i j * ((n : ℚ) - 2 * (j : ℕ)) := by
  simp [hM, Matrix.mul_apply, mul_ite]

theorem h_e : hM n * eM n - eM n * hM n = (2 : ℚ) • eM n := by
  ext i j
  rw [Matrix.sub_apply, hM_mul, mul_hM]
  simp only [eM, Matrix.smul_apply, smul_eq_mul]
  split_ifs with h
  · rw [h]; push_cast; ring
  · ring

theorem h_f : hM n * fM n - fM n * hM n = -((2 : ℚ) • fM n) := by
  ext i j
  rw [Matrix.sub_apply, hM_mul, mul_hM]
  simp only [fM, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs with h
  · rw [h]; push_cast; ring
  · ring

/-- The only nonzero term of `(e f) i j` is `k = i + 1`. -/
lemma ef_apply (i j : Fin (n + 1)) :
    (eM n * fM n) i j =
      if i = j ∧ (i : ℕ) < n then ((n : ℚ) - (i : ℕ)) * ((i : ℕ) + 1) else 0 := by
  rw [Matrix.mul_apply]
  by_cases hi : (i : ℕ) < n
  · rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, by omega⟩]
    · simp only [eM, fM]
      by_cases hij : i = j
      · subst hij; simp [hi]
      · have : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
        simp [this, hij]
    · intro k _ hk
      simp only [eM]
      rw [ite_eq_right (fun h => hk (Fin.ext h)), zero_mul]
    · simp
  · rw [Finset.sum_eq_zero]
    · simp [hi]
    · intro k _
      simp only [eM]
      rw [ite_eq_right (by omega), zero_mul]

/-- The only nonzero term of `(f e) i j` is `k = i - 1`. -/
lemma fe_apply (i j : Fin (n + 1)) :
    (fM n * eM n) i j =
      if i = j ∧ 0 < (i : ℕ) then ((i : ℕ) : ℚ) * ((n : ℚ) - (i : ℕ) + 1) else 0 := by
  rw [Matrix.mul_apply]
  by_cases hi : 0 < (i : ℕ)
  · rw [Finset.sum_eq_single ⟨(i : ℕ) - 1, by omega⟩]
    · simp only [eM, fM]
      have e1 : (i : ℕ) = (i : ℕ) - 1 + 1 := by omega
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left e1, ite_eq_left e1, ite_eq_left ⟨rfl, hi⟩]
        push_cast [Nat.cast_sub (by omega : 1 ≤ (i : ℕ))]
        ring
      · have : ¬ ((j : ℕ) = (i : ℕ) - 1 + 1) := fun h => hij (Fin.ext (by omega))
        simp [this, hij]
    · intro k _ hk
      simp only [fM]
      rw [ite_eq_right (fun h => hk (Fin.ext (by simp; omega))), zero_mul]
    · simp
  · rw [Finset.sum_eq_zero]
    · simp [hi]
    · intro k _
      simp only [fM]
      rw [ite_eq_right (by omega), zero_mul]

theorem e_f : eM n * fM n - fM n * eM n = hM n := by
  ext i j
  rw [Matrix.sub_apply, ef_apply, fe_apply]
  simp only [hM]
  by_cases hij : i = j
  · subst hij
    by_cases h1 : (i : ℕ) < n
    · by_cases h2 : 0 < (i : ℕ)
      · simp only [h1, h2, and_self, ite_true]
        ring
      · have h0 : (i : ℕ) = 0 := by omega
        simp only [h1, h2, and_self, and_false, ite_true, ite_false]
        rw [h0]; push_cast; ring
    · have hn : (i : ℕ) = n := by have := i.2; omega
      by_cases h2 : 0 < (i : ℕ)
      · simp only [h1, h2, and_self, and_false, ite_true, ite_false]
        rw [hn]; ring
      · have h0 : (i : ℕ) = 0 := by omega
        have : n = 0 := by omega
        simp [h0, this]
  · simp [hij]

/-- Changing the basis by any invertible `P` (a phase or normalization convention;
`P'` is its inverse) keeps the sl₂ relations. -/
theorem conj_relations (P P' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) (hP : P' * P = 1) :
    let c := fun A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ => P * A * P'
    c (hM n) * c (eM n) - c (eM n) * c (hM n) = (2 : ℚ) • c (eM n) ∧
    c (hM n) * c (fM n) - c (fM n) * c (hM n) = -((2 : ℚ) • c (fM n)) ∧
    c (eM n) * c (fM n) - c (fM n) * c (eM n) = c (hM n) := by
  intro c
  have key : ∀ A B, c A * c B = c (A * B) := by
    intro A B
    have : P * A * P' * (P * B * P') = P * A * (P' * P) * B * P' := by
      simp only [Matrix.mul_assoc]
    show P * A * P' * (P * B * P') = P * (A * B) * P'
    rw [this, hP, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  have csub : ∀ A B, c A - c B = c (A - B) := by
    intro A B; simp only [c, Matrix.mul_sub, Matrix.sub_mul]
  have csmul : ∀ (r : ℚ) A, r • c A = c (r • A) := by
    intro r A; simp only [c, Matrix.mul_smul, Matrix.smul_mul]
  have cneg : ∀ A, -c A = c (-A) := by
    intro A; simp only [c, Matrix.mul_neg, Matrix.neg_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [key, key, csub, h_e, csmul]
  · rw [key, key, csub, h_f, csmul, cneg]
  · rw [key, key, csub, e_f]

/-- The spectrum does not depend on the convention: `charpoly (D M D⁻¹) = charpoly M`. -/
theorem charpoly_conj {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K]
    (D : (Matrix ι ι K)ˣ) (M : Matrix ι ι K) :
    ((D : Matrix ι ι K) * M * (D : Matrix ι ι K)⁻¹).charpoly = M.charpoly :=
  Matrix.charpoly_units_conj D M

end Sl2Rep
