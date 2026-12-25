import LeanFS.NineStd

/-!
# The 9j as a rational number times one square root

Racah's 6j is `racah6 * √(Δ Δ Δ Δ)` with `racah6` and the `Δ = tri` rational (`sixj`). In Edmonds' sum
`Σ_k (-1)^(2k) [k] {a b c; f i k} {d e f; b k h} {g h i; k a d}` each of the three triangles that contain `k` occurs in
two of the 6j, so the square roots of the terms are the same for every `k`:
* `racah6T` : `racah6` set to zero when one of the four triangles fails (the rational part of `sixjT`, `sixjT_eq`).
* `ninejQ`, `ninejRad` : rational numbers, computable; `ninejStd_eq`, `ninej_eq_Q` : **the 9j is
  `ninejQ * √ninejRad`**, `ninejRad` the product of `Δ` over the rows and the columns.
So the factors of Sasaki's recursion (`stepU`) are of the form `c √n` with `c`, `n` rational, and can be computed.
-/

open Finset

namespace RacahGeneral

open Su2Corep Su2Coupling

/-- The rational part of the 6j with the triangle conditions. -/
def racah6T (a b c d e f : ℕ) : ℚ :=
  if IsTri a b c ∧ IsTri a e f ∧ IsTri d b f ∧ IsTri d e c then racah6 a b c d e f else 0

lemma sixjT_eq (a b c d e f : ℕ) :
    sixjT a b c d e f = (racah6T a b c d e f : ℝ) * √((tri a b c * tri a e f * tri d b f * tri d e c : ℚ) : ℝ) := by
  by_cases h : IsTri a b c ∧ IsTri a e f ∧ IsTri d b f ∧ IsTri d e c
  · simp [sixjT, racah6T, h, sixj]
  · simp [sixjT, racah6T, h]

/-- **The rational part of the 9j** `{a b c; d e f; g h i}`. -/
def ninejQ (a b c d e f g h i : ℕ) : ℚ :=
  ∑ k ∈ range (d + h + 1), (-1) ^ k * ((k + 1 : ℕ) : ℚ) * racah6T a b c f i k * racah6T d e f b k h *
    racah6T g h i k a d * (tri a i k * tri f b k * tri d k h)

/-- **The radicand of the 9j**: `Δ` of the three rows and the three columns. -/
def ninejRad (a b c d e f g h i : ℕ) : ℚ :=
  tri a b c * tri f i c * tri d e f * tri b e h * tri g h i * tri g a d

lemma triQ_rot (x y z : ℕ) : tri y z x = tri x y z := by
  rw [tri, tri, show (y + x - z) / 2 = (x + y - z) / 2 by omega, show (z + x - y) / 2 = (x + z - y) / 2 by omega,
    show (y + z + x) / 2 = (x + y + z) / 2 by omega]
  ring

lemma sqrt_nine {A C D E G H x y z : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hD : 0 ≤ D) (hE : 0 ≤ E) (_hG : 0 ≤ G)
    (_hH : 0 ≤ H) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    √(A * x * y * C) * √(D * z * E * y) * √(G * H * z * x) = x * y * z * √(A * C * D * E * G * H) := by
  rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
    show A * x * y * C * (D * z * E * y) * (G * H * z * x) = (x * y * z) ^ 2 * (A * C * D * E * G * H) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- **Edmonds' 9j is `ninejQ * √ninejRad`.** -/
theorem ninejStd_eq (a b c d e f g h i : ℕ) :
    ninejStd a b c d e f g h i = (ninejQ a b c d e f g h i : ℝ) * √(ninejRad a b c d e f g h i : ℝ) := by
  have t0 : ∀ x y z : ℕ, (0 : ℝ) ≤ ((tri x y z : ℚ) : ℝ) := fun x y z => by exact_mod_cast tri_nonneg x y z
  rw [ninejStd, ninejQ, Rat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sixjT_eq, sixjT_eq, sixjT_eq, show tri b k f = tri f b k from triQ_rot f b k,
    show tri k h d = tri d k h from triQ_rot d k h, show tri k a i = tri a i k from (triQ_rot k a i).symm, ninejRad]
  have hs := sqrt_nine (t0 a b c) (t0 f i c) (t0 d e f) (t0 b e h) (t0 g h i) (t0 g a d) (t0 a i k) (t0 f b k)
    (t0 d k h)
  push_cast at hs ⊢
  linear_combination ((-1) ^ k * ((k : ℝ) + 1) * (racah6T a b c f i k : ℝ) * (racah6T d e f b k h : ℝ) *
    (racah6T g h i k a d : ℝ)) * hs

/-- **The 9j of the couplings is `ninejQ * √ninejRad`**, when its rows and columns are triangles. -/
theorem ninej_eq_Q {a b c d e f g h i : ℕ} (h₁ : IsTri a b c) (h₂ : IsTri d e f) (h₃ : IsTri g h i)
    (h₄ : IsTri a d g) (h₅ : IsTri b e h) (h₆ : IsTri c f i) :
    ninej a b c d e f g h i = (ninejQ a b c d e f g h i : ℝ) * √(ninejRad a b c d e f g h i : ℝ) := by
  rw [ninej_eq_std h₁ h₂ h₃ h₄ h₅ h₆, ninejStd_eq]

end RacahGeneral
