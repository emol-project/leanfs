import LeanFS.NinePath
import LeanFS.HopSixJ

/-!
# The 9j of SU(2) as a double sum of 6j symbols (stage B3)

`nine_sum` with the values of SU(2): `IsRecL` and `IsRecW` are 6j expressions (`xL_sixj`, `wVal_sixj`) and the
exchange of a coupling is `(-1)^p` (`swap_value`). The norms `μ` of the inner couplings cancel; what remains is
the ratio of the norms of the two trees.
* `nine_term` : one term of the sum.
* `nine_sixj` : **the 9-Γ of four spins** `e₁ e₂ e₃ e₄` (doubled), from `(12)(34)` (channels `x`, `z`) to `(13)(24)`
  (channels `x'`, `z'`) in the target `u`, is
  `μ(e₁e₂;x) μ(e₃e₄;z) μ(xz;u) / (μ(e₁e₃;x') μ(e₂e₄;z') μ(x'z';u)) √((x+1)(z+1)(x'+1)(z'+1))`
  `Σ_y Σ_w (-1)^((x+e₃+e₄+u)/2 + (x'+e₂+e₄+u)/2 + (e₂+e₃-w)/2) (y+1)(w+1)`
  `{x e₃ y; e₄ u z} {e₁ e₂ x; e₃ y w} {e₁ e₃ x'; e₂ y w} {x' e₂ y; e₄ u z'}`.
  The sums run over the labels, so only `y`, `w` allowed by the couplings occur.
-/

open TensorProduct Corep

namespace RacahGeneral

open Su2Corep Su2Coupling

/-- **One term of the 9j sum**: the five recoupling numbers of `nine_sum` for SU(2). -/
lemma nine_term {e₁ e₂ e₃ e₄ u x z x' z' y w : ℕ} (r : Lab e₁ e₂ x) (s : Lab e₃ e₄ z) (t : Lab x z u)
    (r' : Lab e₁ e₃ x') (s' : Lab e₂ e₄ z') (t' : Lab x' z' u) (q' : Lab x' e₂ y) (p : Lab y e₄ u)
    (q : Lab x e₃ y) (l : Lab e₂ e₃ w) (m : Lab e₁ w y) (l' : Lab e₃ e₂ w) :
    (-1) ^ ((x' + e₂ + e₄ + u) / 2) * √(((y + 1) * (z' + 1) : ℕ) : ℝ) * sixj x' e₂ y e₄ u z' *
        (mu x' e₂ q'.1 * mu y e₄ p.1 / (mu x' z' t'.1 * mu e₂ e₄ s'.1)) *
      ((-1) ^ ((e₁ + e₃ + e₂ + y) / 2) * √(((x' + 1) * (w + 1) : ℕ) : ℝ) * sixj e₁ e₃ x' e₂ y w *
        (mu e₃ e₂ l'.1 * mu e₁ w m.1 / (mu x' e₂ q'.1 * mu e₁ e₃ r'.1))) *
      (-1) ^ (l.1 : ℕ) *
      ((-1) ^ ((e₁ + e₂ + e₃ + y) / 2) * √(((x + 1) * (w + 1) : ℕ) : ℝ) * sixj e₁ e₂ x e₃ y w *
        (mu e₁ e₂ r.1 * mu x e₃ q.1 / (mu e₁ w m.1 * mu e₂ e₃ l.1))) *
      ((-1) ^ ((x + e₃ + e₄ + u) / 2) * √(((y + 1) * (z + 1) : ℕ) : ℝ) * sixj x e₃ y e₄ u z *
        (mu e₃ e₄ s.1 * mu x z t.1 / (mu y e₄ p.1 * mu x e₃ q.1)))
    = mu e₁ e₂ r.1 * mu e₃ e₄ s.1 * mu x z t.1 / (mu e₁ e₃ r'.1 * mu e₂ e₄ s'.1 * mu x' z' t'.1) *
      √(((x + 1) * (z + 1) * (x' + 1) * (z' + 1) : ℕ) : ℝ) *
      ((-1) ^ ((x + e₃ + e₄ + u) / 2 + (x' + e₂ + e₄ + u) / 2 + (l.1 : ℕ)) * ((y + 1 : ℕ) : ℝ) *
        ((w + 1 : ℕ) : ℝ) * sixj x e₃ y e₄ u z * sixj e₁ e₂ x e₃ y w * sixj e₁ e₃ x' e₂ y w *
          sixj x' e₂ y e₄ u z') := by
  have hl : (l'.1 : ℕ) = l.1 := by
    have h1 := lab_le l
    have h2 := lab_le l'
    omega
  rw [show e₁ + e₃ + e₂ + y = e₁ + e₂ + e₃ + y by ring, mu_comm e₃ e₂, hl, pow_add, pow_add]
  rcases neg_one_pow_eq_or ℝ ((e₁ + e₂ + e₃ + y) / 2) with hσ | hσ <;> rw [hσ] <;>
  · push_cast
    have hs : ∀ n : ℕ, 0 ≤ (n : ℝ) + 1 := fun n => by positivity
    rw [Real.sqrt_mul (hs _), Real.sqrt_mul (hs _), Real.sqrt_mul (hs _), Real.sqrt_mul (hs _),
      Real.sqrt_mul (mul_nonneg (mul_nonneg (hs _) (hs _)) (hs _)), Real.sqrt_mul (mul_nonneg (hs _) (hs _)),
      Real.sqrt_mul (hs _)]
    have := mu_pos e₁ e₂ r.1; have := mu_pos e₃ e₄ s.1; have := mu_pos x z t.1
    have := mu_pos e₁ e₃ r'.1; have := mu_pos e₂ e₄ s'.1; have := mu_pos x' z' t'.1
    have := mu_pos x' e₂ q'.1; have := mu_pos y e₄ p.1; have := mu_pos x e₃ q.1
    have := mu_pos e₂ e₃ l.1; have := mu_pos e₁ w m.1
    have hq : ∀ n : ℕ, √((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 := fun n => Real.sq_sqrt (hs n)
    have hy := hq y; have hw := hq w
    generalize √((y : ℝ) + 1) = sy at *
    generalize √((w : ℝ) + 1) = sw at *
    rw [← hy, ← hw]
    field_simp

/-- **The 9j of SU(2) as a double sum of 6j symbols**, in the normalization of the Lean couplings. -/
theorem nine_sixj (e₁ e₂ e₃ e₄ u : ℕ) {x z x' z' : ℕ} (r : Lab e₁ e₂ x) (s : Lab e₃ e₄ z) (t : Lab x z u)
    (r' : Lab e₁ e₃ x') (s' : Lab e₂ e₄ z') (t' : Lab x' z' u) (v : V u) :
    (nine sysSU2.distinct (sysSU2.data9 e₁ e₂ e₃ e₄) u ⟨x', r', z', s', t'⟩ ⟨x, r, z, s, t⟩).1 v
      = ((mu e₁ e₂ r.1 * mu e₃ e₄ s.1 * mu x z t.1 / (mu e₁ e₃ r'.1 * mu e₂ e₄ s'.1 * mu x' z' t'.1) *
          √(((x + 1) * (z + 1) * (x' + 1) * (z' + 1) : ℕ) : ℝ) *
          ∑ b : Σ y, Lab x' e₂ y, ∑ _p : Lab b.1 e₄ u, ∑ _q : Lab x e₃ b.1, ∑ j : Σ w, Lab e₂ e₃ w,
            ∑ _m : Lab e₁ j.1 b.1, ∑ _l : Lab e₃ e₂ j.1,
              (-1) ^ ((x + e₃ + e₄ + u) / 2 + (x' + e₂ + e₄ + u) / 2 + (j.2.1 : ℕ)) * ((b.1 + 1 : ℕ) : ℝ) *
                ((j.1 + 1 : ℕ) : ℝ) * sixj x e₃ b.1 e₄ u z * sixj e₁ e₂ x e₃ b.1 j.1 *
                  sixj e₁ e₃ x' e₂ b.1 j.1 * sixj x' e₂ b.1 e₄ u z' : ℝ) : ℂ) • v := by
  have h₁ : ∀ y (q : Lab x e₃ y) (p : Lab y e₄ u), sysSU2.IsRecL q p s t
      ((-1) ^ ((x + e₃ + e₄ + u) / 2) * √(((y + 1) * (z + 1) : ℕ) : ℝ) * sixj x e₃ y e₄ u z *
        (mu e₃ e₄ s.1 * mu x z t.1 / (mu y e₄ p.1 * mu x e₃ q.1))) := fun y q p => by
    have h := isRecL q p s t
    rwa [xL_sixj] at h
  have hW : ∀ y (q : Lab x e₃ y) w (l : Lab e₂ e₃ w) (m : Lab e₁ w y), sysSU2.IsRecW r l m q
      ((-1) ^ ((e₁ + e₂ + e₃ + y) / 2) * √(((x + 1) * (w + 1) : ℕ) : ℝ) * sixj e₁ e₂ x e₃ y w *
        (mu e₁ e₂ r.1 * mu x e₃ q.1 / (mu e₁ w m.1 * mu e₂ e₃ l.1))) := fun y q w l m => by
    have h := isRecW r l m q
    rwa [wVal_sixj] at h
  have hs : ∀ w (l : Lab e₂ e₃ w) (l' : Lab e₃ e₂ w), sysSU2.IsSwap l l' ((-1) ^ (l.1 : ℕ)) := fun w l l' => by
    obtain ⟨σ, h⟩ := sysSU2.exists_swap l l'
    rwa [swap_value l l' h] at h
  have hκ : ∀ y (q' : Lab x' e₂ y) w (l' : Lab e₃ e₂ w) (m : Lab e₁ w y), sysSU2.IsRecL r' q' l' m
      ((-1) ^ ((e₁ + e₃ + e₂ + y) / 2) * √(((x' + 1) * (w + 1) : ℕ) : ℝ) * sixj e₁ e₃ x' e₂ y w *
        (mu e₃ e₂ l'.1 * mu e₁ w m.1 / (mu x' e₂ q'.1 * mu e₁ e₃ r'.1))) := fun y q' w l' m => by
    have h := isRecL r' q' l' m
    rwa [xL_sixj] at h
  have hW' : ∀ y (q' : Lab x' e₂ y) (p : Lab y e₄ u), sysSU2.IsRecW q' s' t' p
      ((-1) ^ ((x' + e₂ + e₄ + u) / 2) * √(((y + 1) * (z' + 1) : ℕ) : ℝ) * sixj x' e₂ y e₄ u z' *
        (mu x' e₂ q'.1 * mu y e₄ p.1 / (mu x' z' t'.1 * mu e₂ e₄ s'.1))) := fun y q' p => by
    have h := isRecW q' s' t' p
    rwa [wVal_sixj] at h
  rw [sysSU2.nine_sum u r s t r' s' t' h₁ hW hs hκ hW' v]
  congr 2
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l' _ =>
      nine_term r s t r' s' t' b.2 p q j.2 m l'

end RacahGeneral
