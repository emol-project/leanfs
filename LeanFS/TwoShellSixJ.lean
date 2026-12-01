import LeanFS.TwoShellCoulomb

/-!
# The Coulomb interaction between two shells by 6j symbols

`coulomb_two_shell` for spins (`e = 2j`), with `Y` and `W` by 6j symbols and `N = ν`:
* `yHat` : `(-1)^((k+x₁+x₄+π)/2) √((x₁+1)(x₂+1)/(k+1)) {x₁ x₂ π; x₄ x₃ k} μ(k,k;k) / (μ(k,x₃;x₁) μ(k,x₄;x₂))`.
* `pairHat` : `Ĉ = ∑ c c √(z₁+1) {x y π; z₀ z z₁} / (μ(x,z₁;z) μ(y,z₀;z₁))`, the coefficient of adding a pair.
* `coulomb_two_shell_sixj` : **the element is
  `∑_(i,j) [∑ₐ Rₐ ∑ r₁ r₂ yHat] ∑_(m) (-1)^… (π+1)(z₀+1)(x₃+1)(x₄+1)/(z+1) Ĉᵢ(t) Ĉⱼ(s)`**, in any orthonormal
  conventions with time reversal, for any radial numbers `Rₐ` and reduced elements `r`.
-/

open TensorProduct exteriorPower Corep

namespace RacahGeneral

open Finset Su2Coupling Su2Corep

/-- The angular factor of the scalar product, without the pair normalizations. -/
noncomputable def yHat {k x₁ x₂ x₃ x₄ : ℕ} (π : ℕ) (p₁ : Lab k x₃ x₁) (p₂ : Lab k x₄ x₂) : ℝ :=
  (-1) ^ ((k + x₁ + x₄ + π) / 2) * √((((x₁ + 1) * (x₂ + 1) : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * sixj x₁ x₂ π x₄ x₃ k *
    (mu k k k / (mu k x₃ p₁.1 * mu k x₄ p₂.1))

/-- `W` by a 6j symbol. -/
noncomputable def wHat (z : ℕ) : ∀ x y π z₀, Lab x y π → Lab π z₀ z → ∀ z₁, Lab y z₀ z₁ → Lab x z₁ z → ℝ :=
  fun x y π z₀ l q z₁ p' p => (-1) ^ ((x + y + z₀ + z) / 2) * √(((π + 1) * (z₁ + 1) : ℕ) : ℝ) *
    sixj x y π z₀ z z₁ * (mu x y l.1 * mu π z₀ q.1 / (mu x z₁ p.1 * mu y z₀ p'.1))

variable {Q R R₁ R' : ℕ → Type} [Fintype (Σ x, R₁ x)]

/-- **The coefficient of adding a pair, by 6j symbols.** -/
noncomputable def pairHat {z : ℕ} (c₁ : ∀ x, Q x → ∀ z₁, Lab x z₁ z → Matrix (R' z) (R₁ z₁) ℝ)
    (c₂ : ∀ x, Q x → ∀ z₀ z₁, Lab x z₀ z₁ → Matrix (R₁ z₁) (R z₀) ℝ) {π : ℕ} (a : Σ x, Q x × Σ y, Q y × Lab x y π)
    (t : R' z) (m : Σ x, R x) : ℝ :=
  ∑ j : Σ x, R₁ x, ∑ p' : Lab a.2.2.1 m.1 j.1, ∑ p : Lab a.1 j.1 z,
    c₁ a.1 a.2.1 j.1 p t j.2 * c₂ a.2.2.1 a.2.2.2.1 m.1 j.1 p' j.2 m.2 *
      (√((j.1 : ℝ) + 1) * sixj a.1 a.2.2.1 π m.1 z j.1 / (mu a.1 j.1 p.1 * mu a.2.2.1 m.1 p'.1))

lemma pairCoef_sixj {z : ℕ} (c₁ : ∀ x, Q x → ∀ z₁, Lab x z₁ z → Matrix (R' z) (R₁ z₁) ℝ)
    (c₂ : ∀ x, Q x → ∀ z₀ z₁, Lab x z₀ z₁ → Matrix (R₁ z₁) (R z₀) ℝ) {π : ℕ} (a : Σ x, Q x × Σ y, Q y × Lab x y π)
    (t : R' z) (m : Σ x, R x) (q : Lab π m.1 z) :
    Sys.pairCoef c₁ c₂ (wHat z) a t m q = (-1) ^ ((a.1 + a.2.2.1 + m.1 + z) / 2) * √((π : ℝ) + 1) *
      mu a.1 a.2.2.1 a.2.2.2.2.1 * mu π m.1 q.1 * pairHat c₁ c₂ a t m := by
  unfold Sys.pairCoef pairHat wHat
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p' _ => Finset.sum_congr rfl fun p _ => ?_
  push_cast
  rw [Real.sqrt_mul (by positivity)]
  ring

/-- `Y` by `yHat`. -/
lemma y_split {k x₁ x₂ x₃ x₄ π : ℕ} (p₁ : Lab k x₃ x₁) (p₂ : Lab k x₄ x₂) (q : Lab x₃ x₄ π) (p : Lab x₁ x₂ π) :
    (-1) ^ ((k + x₁ + x₄ + π) / 2) * √((((x₁ + 1) * (x₂ + 1) : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) *
        sixj x₁ x₂ π x₄ x₃ k * (mu x₃ x₄ q.1 * mu k k k / (mu k x₃ p₁.1 * mu k x₄ p₂.1 * mu x₁ x₂ p.1)) =
      yHat π p₁ p₂ * (mu x₃ x₄ q.1 / mu x₁ x₂ p.1) := by
  unfold yHat
  ring

/-- One term of the element. -/
lemma term_two {x₁ x₂ x₃ x₄ π z₀ z : ℕ} (l : Lab x₁ x₂ π) (l' : Lab x₃ x₄ π) (q : Lab π z₀ z)
    (Rv r₁ r₂ yv H H' : ℝ) :
    Rv * (r₁ * r₂ * (yv * (mu x₃ x₄ l'.1 / mu x₁ x₂ l.1))) *
        ((-1) ^ ((x₁ + x₂ + z₀ + z) / 2) * √((π : ℝ) + 1) * mu x₁ x₂ l.1 * mu π z₀ q.1 * H *
          ((-1) ^ ((x₃ + x₄ + z₀ + z) / 2) * √((π : ℝ) + 1) * mu x₃ x₄ l'.1 * mu π z₀ q.1 * H') /
          (nuJ q * nuJ l')) =
      Rv * (r₁ * r₂ * yv) * ((-1) ^ ((x₁ + x₂ + z₀ + z) / 2 + (x₃ + x₄ + z₀ + z) / 2) * ((π : ℝ) + 1) *
        ((z₀ : ℝ) + 1) * ((x₃ : ℝ) + 1) * ((x₄ : ℝ) + 1) / ((z : ℝ) + 1) * H * H') := by
  rw [nuJ_mu, nuJ_mu, pow_add]
  have := mu_pos x₁ x₂ l.1; have := mu_pos x₃ x₄ l'.1; have := mu_pos π z₀ q.1
  have hs : √((π : ℝ) + 1) ^ 2 = (π : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have : (0 : ℝ) < (π : ℝ) + 1 := by positivity
  have : (0 : ℝ) < (z : ℝ) + 1 := by positivity
  have : (0 : ℝ) < (z₀ : ℝ) + 1 := by positivity
  have : (0 : ℝ) < (x₃ : ℝ) + 1 := by positivity
  have : (0 : ℝ) < (x₄ : ℝ) + 1 := by positivity
  generalize √((π : ℝ) + 1) = s at *
  rw [← hs]
  field_simp

/-- The pairs of orbitals of two shells coupled to `π`. -/
abbrev OrbPair (e₁ e₂ π : ℕ) := Σ x, (Σ b : Bool, {_j : Fin 1 // Sys.shellOf e₁ e₂ b = x}) ×
  Σ y, (Σ b : Bool, {_j : Fin 1 // Sys.shellOf e₁ e₂ b = y}) × Lab x y π

/-- The positivity of `ν` for the CSFs of spins. -/
lemma nuC_pos {RE RF : ℕ → ℕ → Type} [∀ k x, Fintype (RE k x)] [∀ k x, Fintype (RF k x)]
    {N : ∀ x y J, Matrix (Lab x y J) (Lab x y J) ℝ}
    (hN : ∀ x y, sysSU2.IsGram (co 0) (tForm (bl x) (bl y)) (sysSU2.coup x y) (N x y)) :
    ∀ (n : ℕ) z (i : Sys.CsfLab Lab RE RF n z), 0 < Sys.nuC N i :=
  fun _ z i => nuPos i.2.1 i.2.2.2.1 (N i.2.1 i.2.2.2.1) (hN _ _) z i.2.2.2.2.2

/-- **The Coulomb interaction between orthonormal CSFs of two shells `j₁ⁿ¹ j₂ⁿ²`, by 6j symbols**
(`coulomb_two_shell` for spins). `Rₐ` are the radial numbers, `r₁ₐ b b'`, `r₂ₐ b b'` the reduced elements of the two
tensor operators of each term from shell `b'` to shell `b`, `c₁`, `c₂` the coefficients of adding one orbital
(`ncsf_left`, `ncsf_right`), in any orthonormal conventions with time reversal. -/
theorem coulomb_two_shell_sixj {e₁ e₂ n : ℕ} {RE RF : ℕ → ℕ → Type} [∀ k x, Fintype (RE k x)]
    [∀ k x, DecidableEq (RE k x)] [∀ k, Fintype (Σ x, RE k x)] [∀ k x, Fintype (RF k x)] [∀ k x, DecidableEq (RF k x)]
    [∀ k, Fintype (Σ x, RF k x)] {DE : ∀ k, Decomp (extCor grading (spin e₁) k) spin (RE k)}
    {DF : ∀ l, Decomp (extCor grading (spin e₂) l) spin (RF l)}
    (hE : ∀ k, sysSU2.IsGram (co 0) (extForm (bl e₁) k) (DE k) fun _ => 1)
    (hF : ∀ l, sysSU2.IsGram (co 0) (extForm (bl e₂) l) (DF l) fun _ => 1)
    {N : ∀ x y J, Matrix (Lab x y J) (Lab x y J) ℝ}
    (hN : ∀ x y, sysSU2.IsGram (co 0) (tForm (bl x) (bl y)) (sysSU2.coup x y) (N x y))
    {A : Type} [Fintype A] (kk : A → ℕ) (Rk : A → ℝ) (r₁ r₂ : A → Bool → Bool → ℝ) {z : ℕ}
    {c₁ : ∀ x, (Σ b : Bool, {_j : Fin 1 // Sys.shellOf e₁ e₂ b = x}) → ∀ z₁, Lab x z₁ z →
      Matrix (Sys.CsfLab Lab RE RF (n + 2) z) (Sys.CsfLab Lab RE RF (n + 1) z₁) ℝ}
    (hc₁ : ∀ x o z₁ p, sysSU2.IsCreate ((Sys.orbDecomp (τ := spin) e₁ e₂).b x o)
      (sysSU2.ncsf N DE DF (nuC_pos hN) (n + 1)) (sysSU2.ncsf N DE DF (nuC_pos hN) (n + 2)) z₁ z p (c₁ x o z₁ p))
    {c₂ : ∀ x, (Σ b : Bool, {_j : Fin 1 // Sys.shellOf e₁ e₂ b = x}) → ∀ z₀ z₁, Lab x z₀ z₁ →
      Matrix (Sys.CsfLab Lab RE RF (n + 1) z₁) (Sys.CsfLab Lab RE RF n z₀) ℝ}
    (hc₂ : ∀ x o z₀ z₁ p, sysSU2.IsCreate ((Sys.orbDecomp (τ := spin) e₁ e₂).b x o)
      (sysSU2.ncsf N DE DF (nuC_pos hN) n) (sysSU2.ncsf N DE DF (nuC_pos hN) (n + 1)) z₀ z₁ p (c₂ x o z₀ z₁ p))
    (t s : Sys.CsfLab Lab RE RF (n + 2) z) (w : V z) :
    (sysSU2.ncsf N DE DF (nuC_pos hN) (n + 2)).a z t (twoBody n (∑ a, (Rk a : ℂ) •
      sysSU2.spΩ (mono 0 0) (sysSU2.shellT (kk a) (r₁ a)) (sysSU2.shellT (kk a) (r₂ a)))
        ((sysSU2.ncsf N DE DF (nuC_pos hN) (n + 2)).b z s w)) =
      ((∑ i : Σ π, OrbPair e₁ e₂ π, ∑ j : OrbPair e₁ e₂ i.1,
        (∑ a, Rk a * ∑ p₁ : Lab (kk a) j.1 i.2.1, ∑ p₂ : Lab (kk a) j.2.2.1 i.2.2.2.1,
          r₁ a i.2.2.1.1 j.2.1.1 * r₂ a i.2.2.2.2.1.1 j.2.2.2.1.1 * yHat i.1 p₁ p₂) *
        ∑ m : Σ x, Sys.CsfLab Lab RE RF n x, ∑ _q : Lab i.1 m.1 z,
          (-1) ^ ((i.2.1 + i.2.2.2.1 + m.1 + z) / 2 + (j.1 + j.2.2.1 + m.1 + z) / 2) * ((i.1 : ℝ) + 1) *
            ((m.1 : ℝ) + 1) * ((j.1 : ℝ) + 1) * ((j.2.2.1 : ℝ) + 1) / ((z : ℝ) + 1) *
            pairHat c₁ c₂ i.2 t m * pairHat c₁ c₂ j s m : ℝ) : ℂ) • w := by
  have hy : ∀ a x₁ x₂ x₃ x₄ π (p₁ : Lab (kk a) x₃ x₁) (p₂ : Lab (kk a) x₄ x₂) (q : Lab x₃ x₄ π) (p : Lab x₁ x₂ π),
      sysSU2.IsRecY (mono 0 0) p₁ p₂ q p (yHat π p₁ p₂ * (mu x₃ x₄ q.1 / mu x₁ x₂ p.1)) := by
    intro a x₁ x₂ x₃ x₄ π p₁ p₂ q p
    obtain ⟨y, h⟩ := sysSU2.exists_recY u₀_inv p₁ p₂ q p
    have e := recY_sixj h
    subst e
    rwa [y_split] at h
  have hW : ∀ x y π z₀ (l : Lab x y π) (q : Lab π z₀ z) z₁ (p' : Lab y z₀ z₁) (p : Lab x z₁ z),
      sysSU2.IsRecW l p' p q (wHat z x y π z₀ l q z₁ p' p) := by
    intro x y π z₀ l q z₁ p' p
    obtain ⟨v, h⟩ := sysSU2.exists_recW l p' p q
    have e := recW_sixj h
    subst e
    exact h
  rw [sysSU2.coulomb_two_shell (nuC_pos hN) unit_SU2 nuPos u₀_inv hE hF hN Rk r₁ r₂
    (y := fun a {x₁ x₂ x₃ x₄ π} p₁ p₂ q p => yHat π p₁ p₂ * (mu x₃ x₄ q.1 / mu x₁ x₂ p.1)) hy hc₁ hc₂ hW t s w]
  have hN' : ∀ x y J (p : Lab x y J), N x y J p p = nuJ p := fun x y J p => nu_SU2 (hN x y) p
  simp only [hN', pairCoef_sixj]
  refine congrArg (fun x : ℝ => (x : ℂ) • w) ?_
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => term_two _ _ q _ _ _ _ _ _

end RacahGeneral
