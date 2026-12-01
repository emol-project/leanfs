import LeanFS.YSixJ

/-!
# The recoupling numbers and the one-electron transfer by 6j symbols

* `recL_sixj`, `recR_sixj`, `recW_sixj`, `recY_sixj` : any real number with the defining property of `X_L`, `X_R`, `W`,
  `Y` (`IsRecL`, …) is the 6j expression.
* `sqrt_nuJ` : `√ν = μ √(J+1) / (√(m+1) √(J₀+1))`.
* `hop_coef_sixj`, `hop_nk_sixj` : the one-electron transfer between two shells `nκ`, `n'κ` (`hop_nk`) with the
  recoupling written by 6j symbols, `√((x+1)(y+1)) (e+1) / (μ(e,x;x') μ(e,y;y')) ∑ (-1)^… (z₀+1) {e x x'; y z z₀} {e y
  y'; x z z₀}`.
-/

open TensorProduct exteriorPower Corep

namespace RacahGeneral

open Finset Su2Coupling Su2Corep

theorem recL_sixj {e x y x' z₀ z : ℕ} {p₁ : Lab e x x'} {q : Lab x' y z} {p₀ : Lab x y z₀} {p : Lab e z₀ z} {κ : ℝ}
    (h : sysSU2.IsRecL p₁ q p₀ p κ) : κ = (-1) ^ ((e + x + y + z) / 2) * √(((x' + 1) * (z₀ + 1) : ℕ) : ℝ) *
      sixj e x x' y z z₀ * (mu x y p₀.1 * mu e z₀ p.1 / (mu x' y q.1 * mu e x p₁.1)) := by
  rw [recL_value h, xL_sixj]

theorem recR_sixj {e x y y' z₀ z : ℕ} {p₁ : Lab e y y'} {q : Lab x y' z} {p₀ : Lab x y z₀} {p : Lab e z₀ z} {κ : ℝ}
    (h : sysSU2.IsRecR p₁ q p₀ p κ) : κ = (-1) ^ ((e + x + y' + z₀) / 2) * √(((y' + 1) * (z₀ + 1) : ℕ) : ℝ) *
      sixj e y y' x z z₀ * (mu x y p₀.1 * mu e z₀ p.1 / (mu x y' q.1 * mu e y p₁.1)) := by
  rw [recR_value h, xR_sixj]

theorem recW_sixj {e₁ e₂ π z₀ z₁ z : ℕ} {l : Lab e₁ e₂ π} {p' : Lab e₂ z₀ z₁} {p : Lab e₁ z₁ z} {q : Lab π z₀ z}
    {w : ℝ} (h : sysSU2.IsRecW l p' p q w) : w = (-1) ^ ((e₁ + e₂ + z₀ + z) / 2) * √(((π + 1) * (z₁ + 1) : ℕ) : ℝ) *
      sixj e₁ e₂ π z₀ z z₁ * (mu e₁ e₂ l.1 * mu π z₀ q.1 / (mu e₁ z₁ p.1 * mu e₂ z₀ p'.1)) := by
  rw [recW_value h, wVal_sixj]

theorem recY_sixj {k a b c d π : ℕ} {p₁ : Lab k c a} {p₂ : Lab k d b} {q : Lab c d π} {p : Lab a b π} {y : ℝ}
    (h : sysSU2.IsRecY (mono 0 0) p₁ p₂ q p y) :
    y = (-1) ^ ((k + a + d + π) / 2) * √((((a + 1) * (b + 1) : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) *
      sixj a b π d c k * (mu c d q.1 * mu k k k / (mu k c p₁.1 * mu k d p₂.1 * mu a b p.1)) := by
  rw [recY_value h, yVal_sixj]

lemma nuJ_mu {m J₀ J : ℕ} (p : Lab m J₀ J) :
    nuJ p = mu m J₀ p.1 ^ 2 * ((J : ℝ) + 1) / (((m : ℝ) + 1) * ((J₀ : ℝ) + 1)) := by
  rw [nuJ_eq, mu_sq]

lemma sqrt_nuJ {m J₀ J : ℕ} (p : Lab m J₀ J) :
    √(nuJ p) = mu m J₀ p.1 * √((J : ℝ) + 1) / (√((m : ℝ) + 1) * √((J₀ : ℝ) + 1)) := by
  rw [nuJ_mu, Real.sqrt_div' _ (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_sq (mu_pos _ _ _).le]

/-- One term of the sum of `hop_nk`, by 6j symbols. -/
lemma hop_term {e x y x' y' z₀ z : ℕ} (p₁ : Lab e x x') (p₂ : Lab e y y') (q : Lab x' y z) (q' : Lab x y' z)
    (p₀ : Lab x y z₀) (p : Lab e z₀ z) :
    √(nuJ q) * √(nuJ q') * ((xL p₁ q p₀ p : ℝ) * (xR p₂ q' p₀ p : ℝ) / (nuJ p₀ * nuJ p)) =
      √(((x : ℝ) + 1) * ((y : ℝ) + 1)) * ((e : ℝ) + 1) / (mu e x p₁.1 * mu e y p₂.1) *
        ((-1) ^ ((e + x + y + z) / 2 + (e + x + y' + z₀) / 2) * ((z₀ : ℝ) + 1) *
          sixj e x x' y z z₀ * sixj e y y' x z z₀) := by
  rw [xL_sixj, xR_sixj, sqrt_nuJ, sqrt_nuJ, nuJ_mu, nuJ_mu, pow_add]
  push_cast
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  have := mu_pos e x p₁.1; have := mu_pos e y p₂.1; have := mu_pos x' y q.1; have := mu_pos x y' q'.1
  have := mu_pos x y p₀.1; have := mu_pos e z₀ p.1
  have hs : ∀ n : ℕ, √((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 := fun n => Real.sq_sqrt (by positivity)
  have hp : ∀ n : ℕ, 0 < √((n : ℝ) + 1) := fun n => Real.sqrt_pos.mpr (by positivity)
  have := hp e; have := hp x; have := hp y; have := hp x'; have := hp y'; have := hp z₀; have := hp z
  have h0 := hs z₀; have h1 := hs z; have h2 := hs x; have h3 := hs y; have h4 := hs e; have h5 := hs x'
  have h6 := hs y'
  generalize √((z₀ : ℝ) + 1) = s₀ at *
  generalize √((z : ℝ) + 1) = s₁ at *
  generalize √((x : ℝ) + 1) = s₂ at *
  generalize √((y : ℝ) + 1) = s₃ at *
  generalize √((e : ℝ) + 1) = s₄ at *
  generalize √((x' : ℝ) + 1) = s₅ at *
  generalize √((y' : ℝ) + 1) = s₆ at *
  rw [← h0, ← h1, ← h2, ← h3, ← h4]
  field_simp

open Sys (LP) in
/-- **The coefficient of `hop_nk` by 6j symbols.** -/
theorem hop_coef_sixj (κ : ℤ) {x x' y y' z : ℕ × ZMod 2} (q : LP Lab x' y z) (q' : LP Lab x y' z)
    (p₁ : LP Lab (nk κ) x x') (p₂ : LP Lab (nk κ) y y') :
    √(nuJ q.1) * √(nuJ q'.1) * ∑ j : Σ z₀, LP Lab x y z₀, ∑ p : LP Lab (nk κ) j.1 z,
        (xL p₁.1 q.1 j.2.1 p.1 : ℝ) * (xR p₂.1 q'.1 j.2.1 p.1 : ℝ) / (nuJ j.2.1 * nuJ p.1) =
      √(((x.1 : ℝ) + 1) * ((y.1 : ℝ) + 1)) * (((nk κ).1 : ℝ) + 1) / (mu (nk κ).1 x.1 p₁.1.1 * mu (nk κ).1 y.1 p₂.1.1) *
        ∑ j : Σ z₀, LP Lab x y z₀, ∑ _p : LP Lab (nk κ) j.1 z,
          (-1) ^ (((nk κ).1 + x.1 + y.1 + z.1) / 2 + ((nk κ).1 + x.1 + y'.1 + j.1.1) / 2) * ((j.1.1 : ℝ) + 1) *
            sixj (nk κ).1 x.1 x'.1 y.1 z.1 j.1.1 * sixj (nk κ).1 y.1 y'.1 x.1 z.1 j.1.1 := by
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ => hop_term p₁.1 p₂.1 q.1 q'.1 j.2.1 p.1

open Sys (LP) in
/-- **One electron between two shells `nκ`, `n'κ`, by 6j symbols**: `hop_nk` with the recoupling numbers written as
`√((x+1)(y+1)) (e+1) / (μ(e,x;x') μ(e,y;y')) ∑_(z₀) (-1)^… (z₀+1) {e x x'; y z z₀} {e y y'; x z z₀}`, `e = (nk κ).1`. -/
theorem hop_nk_sixj (κ : ℤ) {RE RF : ℕ → ℕ × ZMod 2 → Type} [∀ k x, Fintype (RE k x)] [∀ k x, DecidableEq (RE k x)]
    [∀ k, Fintype (Σ x, RE k x)] [∀ k x, Fintype (RF k x)] [∀ k x, DecidableEq (RF k x)] [∀ k, Fintype (Σ x, RF k x)]
    {DE : ∀ k, Decomp (extCor gradP (Sys.parτ spin (nk κ)) k) (Sys.parτ spin) (RE k)}
    {DF : ∀ l, Decomp (extCor gradP (Sys.parτ spin (nk κ)) l) (Sys.parτ spin) (RF l)}
    (hE : ∀ k, sysJP.IsGram (co 0) (extForm (bl (nk κ).1) k) (DE k) fun _ => 1)
    (hF : ∀ l, sysJP.IsGram (co 0) (extForm (bl (nk κ).1) l) (DF l) fun _ => 1)
    {N : ∀ x y J, Matrix (LP Lab x y J) (LP Lab x y J) ℝ}
    (hN : ∀ x y, sysJP.IsGram (co 0) (tForm (sysJP.bil (co 0) x) (sysJP.bil (co 0) y)) (sysJP.coup x y) (N x y))
    {n : ℕ} (i : Occ n) {x x' y y' z : ℕ × ZMod 2} (r : RE i.1.1 x) (r' : RE (i.1.1 + 1) x') (s : RF i.1.2 y)
    (s' : RF (i.1.2 + 1) y') (q : LP Lab x' y z) (q' : LP Lab x y' z) {p₁ : LP Lab (nk κ) x x'}
        {p₂ : LP Lab (nk κ) y y'}
    {c : Matrix (RE (i.1.1 + 1) x') (RE i.1.1 x) ℝ} {c' : Matrix (RF (i.1.2 + 1) y') (RF i.1.2 y) ℝ}
    (hc : sysJP.IsCfp (DE i.1.1) (DE (i.1.1 + 1)) x x' p₁ c) (hc' : sysJP.IsCfp (DF i.1.2) (DF (i.1.2 + 1)) y y' p₂ c')
    (b : ℝ) (w : V z.1) :
    (sysJP.ncsf N DE DF (fun _ _ _ => sysSU2.par_nuPos unit_SU2 (nuPos _) _ _ _ (hN _ _) _ _) (n + 1)).a z
      ⟨Sys.succL i, x', r', y, s, q⟩ (oneBody n ((b : ℂ) • LinearMap.inl ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _)
        ((sysJP.ncsf N DE DF (fun _ _ _ => sysSU2.par_nuPos unit_SU2 (nuPos _) _ _ _ (hN _ _) _ _) (n + 1)).b z
          ⟨Sys.succR i, x, r, y', s', q'⟩ w))
      = ((b * (-1) ^ i.1.1 * c r' r * c' s' s *
          (√(((x.1 : ℝ) + 1) * ((y.1 : ℝ) + 1)) * (((nk κ).1 : ℝ) + 1) /
            (mu (nk κ).1 x.1 p₁.1.1 * mu (nk κ).1 y.1 p₂.1.1) *
          ∑ j : Σ z₀, LP Lab x y z₀, ∑ _p : LP Lab (nk κ) j.1 z,
            (-1) ^ (((nk κ).1 + x.1 + y.1 + z.1) / 2 + ((nk κ).1 + x.1 + y'.1 + j.1.1) / 2) * ((j.1.1 : ℝ) + 1) *
              sixj (nk κ).1 x.1 x'.1 y.1 z.1 j.1.1 * sixj (nk κ).1 y.1 y'.1 x.1 z.1 j.1.1) : ℝ) : ℂ) • w := by
  rw [hop_nk κ hE hF hN i r r' s s' q q' hc hc' b w, ← hop_coef_sixj]
  congr 2
  ring

end RacahGeneral
