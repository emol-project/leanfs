import LeanFS.StdBasis
import LeanFS.TwoShellJJ

/-!
# Coulomb's `j₁ j₂ J` in Edmonds' conventions

* `omega_std` : the invariant of `k ⊗ k` is `Ωk = ∑_q (-1)^q |k q⟩ ⊗ |k, k-q⟩` (`q = k/2 - m`) in the standard basis.
* `dotStd`, `spΩ_std` : **Lean's scalar product is the textbook one** `T·U = ∑_m (-1)^m T_m U_(-m)` up to
  `(-1)^(k/2)` (even `k`, integer rank).
* `mu_kkk` : `μ(k,k;k) = √(k+1)`.
* `yHat_edmonds` : with the reduced elements `rOfE ρ` of Edmonds' elements `ρ` (`StdBasis`), the pair element `r₁ r₂ Ŷ`
  is Edmonds' (7.1.6), `(-1)^(k/2) (-1)^(j₃+j₂+J) {j₁ j₂ J; j₄ j₃ k} ⟨j₁‖T‖j₃⟩ ⟨j₂‖U‖j₄⟩`.
* **`coulomb_jj_edmonds`** : for `V = ∑ₐ Rₐ Tₐ·Uₐ` (textbook scalar products, Edmonds' reduced elements `ρ`) the
  element of `j₁ j₂ J` is `G(12,12) + G(21,21) - σ (G(12,21) + G(21,12))` with Edmonds' `G` (`gE`), in any orthonormal
  conventions of the CSFs, with time reversal. For `1/r₁₂`, `Tₐ = Uₐ = Cᵏ` and `ρ` is `⟨j‖Cᵏ‖j'⟩`; the index `a`
  runs over `(k, b₁, b₂, b₃, b₄)` with `ρ₁ₐ`, `ρ₂ₐ` restricted to the blocks `(b₁ b₃)`, `(b₂ b₄)` and
  `Rₐ = Rᵏ(b₁b₂;b₃b₄) / 2` (`TwoShellCoulomb`), so that `G(12,12) + G(21,21)` is the `Fᵏ` term and
  `G(12,21) + G(21,12)` the `Gᵏ` term. Without the `1/2` the element is twice the energy: `twoBody` is `∑_{i≠j}`.
* **`coulomb_two_shell_edmonds`** : the same for orthonormal CSFs of two shells `j₁ⁿ¹ j₂ⁿ²` (`coulomb_two_shell_sixj`
  with Edmonds' pair element, `pair_edmonds`).
-/

open TensorProduct Corep

namespace RacahGeneral

open Finset Su2Coupling Su2Corep

/-- **The invariant of `k ⊗ k` in the standard basis**: `Ωk = ∑_q (-1)^q |q⟩ ⊗ |k - q⟩`. -/
theorem omega_std (k : ℕ) :
    sysSU2.Ωk (mono 0 0) k = ∑ a : Fin (k + 1), ((-1 : ℂ) ^ (a : ℕ)) • (std k a ⊗ₜ std k a.rev) := by
  have hΩ : sysSU2.Ωk (mono 0 0) k = (coup k k).b 0 (lab0 k) (mono 0 0) := rfl
  have e1 : ((lab0 k).1 : ℕ) = k := rfl
  rw [hΩ, b_top, e1, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have ha : (a : ℕ) ≤ k := by omega
  have hr : (a.rev : ℕ) = k - a := by rw [Fin.val_rev]; omega
  rw [Finset.sum_eq_single a.rev (fun b _ hb => by
      rw [racahV_off (a, b) (fun h => hb (Fin.ext (by simp only at h; omega))), zero_mul, Rat.cast_zero, zero_smul])
      (by simp),
    racah_zero a a.rev (by omega), std, std, TensorProduct.smul_tmul_smul]
  simp only [smul_smul]
  congr 1
  have hs : ((√(k.choose a : ℝ) : ℝ) : ℂ) * ((√(k.choose a.rev : ℝ) : ℝ) : ℂ) = (k.choose a : ℂ) := by
    rw [← Complex.ofReal_mul, hr, Nat.choose_symm ha, Real.mul_self_sqrt (Nat.cast_nonneg _)]; simp
  rw [mul_assoc, hs, kf, show k + k - 2 * k = 0 by omega, Nat.factorial_zero]
  push_cast
  rw [hr, Nat.choose_symm ha, Nat.cast_choose ℂ ha]
  have : ((k - (a : ℕ)).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have : ((a : ℕ).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have : ((k.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

/-- **The textbook scalar product** `T·U = ∑_m (-1)^m T_m U_(-m)` of two operators of rank `k/2` on `Ω`, with
`T_m = t₁(|k q⟩ ⊗ ·)`, `m = k/2 - q`, `k` even. -/
noncomputable def dotStd {Ω : Type*} [AddCommGroup Ω] [Module ℂ Ω] (k : ℕ) (t₁ t₂ : V k ⊗[ℂ] Ω →ₗ[ℂ] Ω) :
    Ω ⊗[ℂ] Ω →ₗ[ℂ] Ω ⊗[ℂ] Ω :=
  ∑ a : Fin (k + 1), ((-1 : ℂ) ^ (k / 2 + a)) •
    TensorProduct.map (t₁ ∘ₗ TensorProduct.mk ℂ _ _ (std k a)) (t₂ ∘ₗ TensorProduct.mk ℂ _ _ (std k a.rev))

/-- **Lean's scalar product is `(-1)^(k/2)` times the textbook one.** -/
theorem spΩ_std {Ω : Type*} [AddCommGroup Ω] [Module ℂ Ω] {k : ℕ} (t₁ t₂ : V k ⊗[ℂ] Ω →ₗ[ℂ] Ω) :
    sysSU2.spΩ (mono 0 0) t₁ t₂ = ((-1 : ℂ) ^ (k / 2)) • dotStd k t₁ t₂ := by
  refine TensorProduct.ext' fun x y => ?_
  simp only [Sys.spΩ, dotStd, LinearMap.comp_apply, TensorProduct.mk_apply, LinearEquiv.coe_coe, omega_std,
    map_sum, map_smul, LinearMap.smul_apply, LinearMap.sum_apply,
    TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.map_tmul, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  rw [← pow_add, ← add_assoc, ← two_mul, pow_add, pow_mul]
  norm_num

/-- `∑ₐ Rₐ Tₐ·Uₐ` with textbook scalar products, by Lean's scalar product: `Rₐ` becomes `(-1)^(k/2) Rₐ`. -/
lemma sum_dotStd {Ω : Type*} [AddCommGroup Ω] [Module ℂ Ω] {A : Type} [Fintype A] (kk : A → ℕ) (Rt : A → ℝ)
    (t₁ t₂ : ∀ a, V (kk a) ⊗[ℂ] Ω →ₗ[ℂ] Ω) :
    ∑ a, (Rt a : ℂ) • dotStd (kk a) (t₁ a) (t₂ a) =
      ∑ a, (((-1) ^ (kk a / 2) * Rt a : ℝ) : ℂ) • sysSU2.spΩ (mono 0 0) (t₁ a) (t₂ a) := by
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [spΩ_std, smul_smul]
  congr 1
  push_cast
  rw [mul_comm _ (Rt a : ℂ), mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num

/-- `μ(k,k;k) = √(k+1)`. -/
lemma mu_kkk (k : ℕ) : mu k k k = √((k + 1 : ℕ) : ℝ) := by
  have h : (normK k k k : ℝ) = ((k.factorial : ℝ)) ^ 2 * (k + 1 : ℕ) := by
    simp only [normK, show k + k - 2 * k = 0 by omega, show k + k - k + 1 = k + 1 by omega, Nat.sub_self,
      Nat.factorial_zero]
    push_cast
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  rw [mu, h, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), kf, show k + k - 2 * k = 0 by omega,
    Nat.factorial_zero]
  push_cast
  field_simp

/-- **The pair element in Edmonds' conventions** (Edmonds (7.1.6)). -/
theorem yHat_edmonds {k x₁ x₂ x₃ x₄ : ℕ} (hk : Even k) (z : ℕ) (p₁ : Lab k x₃ x₁) (p₂ : Lab k x₄ x₂) (ρ₁ ρ₂ : ℝ) :
    (-1) ^ (k / 2) * (rOfE k x₃ x₁ ρ₁ * rOfE k x₄ x₂ ρ₂ * yHat z p₁ p₂) =
      ρ₁ * ρ₂ * ((-1) ^ ((x₃ + x₂ + z) / 2) * sixj x₁ x₂ z x₄ x₃ k) := by
  obtain ⟨-, -, h₁⟩ := lab_le p₁
  obtain ⟨-, -, h₂⟩ := lab_le p₂
  obtain ⟨κ, hκ⟩ := hk
  have hs : ((-1 : ℝ)) ^ (k / 2) * ((-1) ^ (p₁.1 : ℕ) * ((-1) ^ (p₂.1 : ℕ) * (-1) ^ ((k + x₁ + x₄ + z) / 2))) =
      (-1) ^ ((x₃ + x₂ + z) / 2) := by
    rw [← pow_add, ← pow_add, ← pow_add,
      show k / 2 + (p₁.1 + (p₂.1 + (k + x₁ + x₄ + z) / 2)) = (x₃ + x₂ + z) / 2 + 2 * (p₂.1 + κ) by omega,
      pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  have hsq : √((((x₁ + 1) * (x₂ + 1) : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) =
      √((x₁ + 1 : ℕ) : ℝ) * √((x₂ + 1 : ℕ) : ℝ) / √((k + 1 : ℕ) : ℝ) := by
    rw [Real.sqrt_div' _ (by positivity), Nat.cast_mul, Real.sqrt_mul (by positivity)]
  rw [← hs, rOfE, rOfE, lab_half p₁, lab_half p₂, yHat, hsq, mu_kkk]
  have := mu_pos k x₃ p₁.1
  have := mu_pos k x₄ p₂.1
  have : 0 < √((x₁ + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have : 0 < √((x₂ + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have : 0 < √((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  field_simp

/-- **The pair element in Edmonds' conventions** between the pairs of orbitals `(b₁ b₂)` and `(b₃ b₄)`, coupled to
`J`: `∑ₐ Rₐ (-1)^(j₃+j₂+J) {j₁ j₂ J; j₄ j₃ k} ρ₁ₐ(b₁ b₃) ρ₂ₐ(b₂ b₄)` (zero unless the triangles hold). -/
noncomputable def gE {A : Type} [Fintype A] (e₁ e₂ z : ℕ) (kk : A → ℕ) (Rt : A → ℝ) (ρ₁ ρ₂ : A → Bool → Bool → ℝ)
    (b₁ b₂ b₃ b₄ : Bool) : ℝ :=
  ∑ a, Rt a * ∑ _p₁ : Lab (kk a) (Sys.shellOf e₁ e₂ b₃) (Sys.shellOf e₁ e₂ b₁),
    ∑ _p₂ : Lab (kk a) (Sys.shellOf e₁ e₂ b₄) (Sys.shellOf e₁ e₂ b₂), ρ₁ a b₁ b₃ * ρ₂ a b₂ b₄ *
      ((-1) ^ ((Sys.shellOf e₁ e₂ b₃ + Sys.shellOf e₁ e₂ b₂ + z) / 2) *
        sixj (Sys.shellOf e₁ e₂ b₁) (Sys.shellOf e₁ e₂ b₂) z (Sys.shellOf e₁ e₂ b₄) (Sys.shellOf e₁ e₂ b₃) (kk a))

/-- The reduced elements relative to `coup` of the shell operators with Edmonds' elements `ρ`. -/
noncomputable def rShell (e₁ e₂ k : ℕ) (ρ : Bool → Bool → ℝ) : Bool → Bool → ℝ :=
  fun b b' => rOfE k (Sys.shellOf e₁ e₂ b') (Sys.shellOf e₁ e₂ b) (ρ b b')

lemma gBar_edmonds {A : Type} [Fintype A] {e₁ e₂ z : ℕ} {kk : A → ℕ} (hk : ∀ a, Even (kk a)) (Rt : A → ℝ)
    (ρ₁ ρ₂ : A → Bool → Bool → ℝ) (b₁ b₂ b₃ b₄ : Bool) :
    gBar e₁ e₂ z kk (fun a => (-1) ^ (kk a / 2) * Rt a) (fun a => rShell e₁ e₂ (kk a) (ρ₁ a))
      (fun a => rShell e₁ e₂ (kk a) (ρ₂ a)) b₁ b₂ b₃ b₄ = gE e₁ e₂ z kk Rt ρ₁ ρ₂ b₁ b₂ b₃ b₄ := by
  unfold gBar gE
  dsimp only
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_comm ((-1 : ℝ) ^ (kk a / 2)) (Rt a), mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun p₁ _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun p₂ _ => yHat_edmonds (hk a) z p₁ p₂ _ _

variable {e₁ e₂ : ℕ} {RE RF : ℕ → ℕ → Type} [∀ k x, Fintype (RE k x)] [∀ k x, DecidableEq (RE k x)]
  [∀ k, Fintype (Σ x, RE k x)] [∀ k x, Fintype (RF k x)] [∀ k x, DecidableEq (RF k x)] [∀ k, Fintype (Σ x, RF k x)]
  {DE : ∀ k, Decomp (extCor grading (spin e₁) k) spin (RE k)}
  {DF : ∀ l, Decomp (extCor grading (spin e₂) l) spin (RF l)}
  {N : ∀ x y J, Matrix (Lab x y J) (Lab x y J) ℝ}
  (hN : ∀ x y, sysSU2.IsGram (co 0) (tForm (bl x) (bl y)) (sysSU2.coup x y) (N x y))

include hN in
/-- **One electron in each of two shells, `j₁ j₂ J`, in Edmonds' conventions**: for `V = ∑ₐ Rₐ Tₐ·Uₐ` with textbook
scalar products (`dotStd`, even `k`) and shell operators whose blocks have Edmonds' elements `ρ` (`rShell`,
`edmonds_coupA`, `rec_of_edmonds`), the element is `G(12,12) + G(21,21) - σ (G(12,21) + G(21,12))`,
`σ = (-1)^(e₁+e₂+(e₁+e₂+J)/2)`, `G = gE` (Edmonds (7.1.6)), in any orthonormal conventions of the CSFs. -/
theorem coulomb_jj_edmonds (hE : ∀ k, sysSU2.IsGram (co 0) (extForm (bl e₁) k) (DE k) fun _ => 1)
    (hF : ∀ l, sysSU2.IsGram (co 0) (extForm (bl e₂) l) (DF l) fun _ => 1)
    {A : Type} [Fintype A] (kk : A → ℕ) (hk : ∀ a, Even (kk a)) (Rt : A → ℝ) (ρ₁ ρ₂ : A → Bool → Bool → ℝ) {z : ℕ}
    {c₁ : ∀ x, (Σ b : Bool, {_j : Fin 1 // Sys.shellOf e₁ e₂ b = x}) → ∀ z₁, Lab x z₁ z →
      Matrix (Sys.CsfLab Lab RE RF 2 z) (Sys.CsfLab Lab RE RF 1 z₁) ℝ}
    (hc₁ : ∀ x o z₁ p, sysSU2.IsCreate ((Sys.orbDecomp (τ := spin) e₁ e₂).b x o)
      (sysSU2.ncsf N DE DF (nuC_pos hN) 1) (sysSU2.ncsf N DE DF (nuC_pos hN) 2) z₁ z p (c₁ x o z₁ p))
    {c₂ : ∀ x, (Σ b : Bool, {_j : Fin 1 // Sys.shellOf e₁ e₂ b = x}) → ∀ z₀ z₁, Lab x z₀ z₁ →
      Matrix (Sys.CsfLab Lab RE RF 1 z₁) (Sys.CsfLab Lab RE RF 0 z₀) ℝ}
    (hc₂ : ∀ x o z₀ z₁ p, sysSU2.IsCreate ((Sys.orbDecomp (τ := spin) e₁ e₂).b x o)
      (sysSU2.ncsf N DE DF (nuC_pos hN) 0) (sysSU2.ncsf N DE DF (nuC_pos hN) 1) z₀ z₁ p (c₂ x o z₀ z₁ p))
    (rE : RE 1 e₁) (sF : RF 1 e₂) (q : Lab e₁ e₂ z) (w : V z) :
    (sysSU2.ncsf N DE DF (nuC_pos hN) 2).a z ⟨Sys.succL (Sys.succR occ0), e₁, rE, e₂, sF, q⟩
      (twoBody 0 (∑ a, (Rt a : ℂ) • dotStd (kk a) (sysSU2.shellT (kk a) (rShell e₁ e₂ (kk a) (ρ₁ a)))
          (sysSU2.shellT (kk a) (rShell e₁ e₂ (kk a) (ρ₂ a))))
        ((sysSU2.ncsf N DE DF (nuC_pos hN) 2).b z ⟨Sys.succL (Sys.succR occ0), e₁, rE, e₂, sF, q⟩ w)) =
      ((gE e₁ e₂ z kk Rt ρ₁ ρ₂ false true false true + gE e₁ e₂ z kk Rt ρ₁ ρ₂ true false true false -
        (-1) ^ (e₁ + e₂ + (e₁ + e₂ + z) / 2) * (gE e₁ e₂ z kk Rt ρ₁ ρ₂ false true true false +
          gE e₁ e₂ z kk Rt ρ₁ ρ₂ true false false true) : ℝ) : ℂ) • w := by
  rw [sum_dotStd kk Rt, coulomb_jj hN hE hF kk (fun a => (-1) ^ (kk a / 2) * Rt a) (fun a => rShell e₁ e₂ (kk a) (ρ₁ a))
    (fun a => rShell e₁ e₂ (kk a) (ρ₂ a)) hc₁ hc₂ rE sF q w]
  simp only [gBar_edmonds hk]

/-- The pair element of `coulomb_two_shell_sixj` in Edmonds' conventions, for pairs of orbitals of two shells. -/
lemma pair_edmonds {A : Type} [Fintype A] {kk : A → ℕ} (hk : ∀ a, Even (kk a)) (Rt : A → ℝ)
    (ρ₁ ρ₂ : A → Bool → Bool → ℝ) (i : Σ π, OrbPair e₁ e₂ π) (j : OrbPair e₁ e₂ i.1) :
    ∑ a, (-1) ^ (kk a / 2) * Rt a * ∑ p₁ : Lab (kk a) j.1 i.2.1, ∑ p₂ : Lab (kk a) j.2.2.1 i.2.2.2.1,
      rShell e₁ e₂ (kk a) (ρ₁ a) i.2.2.1.1 j.2.1.1 * rShell e₁ e₂ (kk a) (ρ₂ a) i.2.2.2.2.1.1 j.2.2.2.1.1 *
        yHat i.1 p₁ p₂ =
    ∑ a, Rt a * ∑ _p₁ : Lab (kk a) j.1 i.2.1, ∑ _p₂ : Lab (kk a) j.2.2.1 i.2.2.2.1,
      ρ₁ a i.2.2.1.1 j.2.1.1 * ρ₂ a i.2.2.2.2.1.1 j.2.2.2.1.1 *
        ((-1) ^ ((j.1 + i.2.2.2.1 + i.1) / 2) * sixj i.2.1 i.2.2.2.1 i.1 j.2.2.1 j.1 (kk a)) := by
  obtain ⟨π, x, ⟨b₁, _, h₁⟩, y, ⟨b₂, _, h₂⟩, l⟩ := i
  obtain ⟨x₃, ⟨b₃, _, h₃⟩, x₄, ⟨b₄, _, h₄⟩, l'⟩ := j
  subst h₁ h₂ h₃ h₄
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_comm ((-1 : ℝ) ^ (kk a / 2)) (Rt a), mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun p₁ _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun p₂ _ => yHat_edmonds (hk a) π p₁ p₂ _ _

include hN in
/-- **The Coulomb interaction between orthonormal CSFs of two shells `j₁ⁿ¹ j₂ⁿ²`, in Edmonds' conventions**: for
`V = ∑ₐ Rₐ Tₐ·Uₐ` with textbook scalar products (`dotStd`, even `k`) and shell operators whose blocks have Edmonds'
elements `ρ` (`rShell`, `rec_of_edmonds`), `coulomb_two_shell_sixj` holds with the pair element
`∑ₐ Rₐ ρ₁ ρ₂ (-1)^(j₃+j₂+π) {j₁ j₂ π; j₄ j₃ k}` (Edmonds (7.1.6)), in any orthonormal conventions with time
reversal. -/
theorem coulomb_two_shell_edmonds {n : ℕ} (hE : ∀ k, sysSU2.IsGram (co 0) (extForm (bl e₁) k) (DE k) fun _ => 1)
    (hF : ∀ l, sysSU2.IsGram (co 0) (extForm (bl e₂) l) (DF l) fun _ => 1)
    {A : Type} [Fintype A] (kk : A → ℕ) (hk : ∀ a, Even (kk a)) (Rt : A → ℝ) (ρ₁ ρ₂ : A → Bool → Bool → ℝ) {z : ℕ}
    {c₁ : ∀ x, (Σ b : Bool, {_j : Fin 1 // Sys.shellOf e₁ e₂ b = x}) → ∀ z₁, Lab x z₁ z →
      Matrix (Sys.CsfLab Lab RE RF (n + 2) z) (Sys.CsfLab Lab RE RF (n + 1) z₁) ℝ}
    (hc₁ : ∀ x o z₁ p, sysSU2.IsCreate ((Sys.orbDecomp (τ := spin) e₁ e₂).b x o)
      (sysSU2.ncsf N DE DF (nuC_pos hN) (n + 1)) (sysSU2.ncsf N DE DF (nuC_pos hN) (n + 2)) z₁ z p (c₁ x o z₁ p))
    {c₂ : ∀ x, (Σ b : Bool, {_j : Fin 1 // Sys.shellOf e₁ e₂ b = x}) → ∀ z₀ z₁, Lab x z₀ z₁ →
      Matrix (Sys.CsfLab Lab RE RF (n + 1) z₁) (Sys.CsfLab Lab RE RF n z₀) ℝ}
    (hc₂ : ∀ x o z₀ z₁ p, sysSU2.IsCreate ((Sys.orbDecomp (τ := spin) e₁ e₂).b x o)
      (sysSU2.ncsf N DE DF (nuC_pos hN) n) (sysSU2.ncsf N DE DF (nuC_pos hN) (n + 1)) z₀ z₁ p (c₂ x o z₀ z₁ p))
    (t s : Sys.CsfLab Lab RE RF (n + 2) z) (w : V z) :
    (sysSU2.ncsf N DE DF (nuC_pos hN) (n + 2)).a z t (twoBody n (∑ a, (Rt a : ℂ) •
      dotStd (kk a) (sysSU2.shellT (kk a) (rShell e₁ e₂ (kk a) (ρ₁ a)))
        (sysSU2.shellT (kk a) (rShell e₁ e₂ (kk a) (ρ₂ a))))
        ((sysSU2.ncsf N DE DF (nuC_pos hN) (n + 2)).b z s w)) =
      ((∑ i : Σ π, OrbPair e₁ e₂ π, ∑ j : OrbPair e₁ e₂ i.1,
        (∑ a, Rt a * ∑ _p₁ : Lab (kk a) j.1 i.2.1, ∑ _p₂ : Lab (kk a) j.2.2.1 i.2.2.2.1,
          ρ₁ a i.2.2.1.1 j.2.1.1 * ρ₂ a i.2.2.2.2.1.1 j.2.2.2.1.1 *
            ((-1) ^ ((j.1 + i.2.2.2.1 + i.1) / 2) * sixj i.2.1 i.2.2.2.1 i.1 j.2.2.1 j.1 (kk a))) *
        ∑ m : Σ x, Sys.CsfLab Lab RE RF n x, ∑ _q : Lab i.1 m.1 z,
          (-1) ^ ((i.2.1 + i.2.2.2.1 + m.1 + z) / 2 + (j.1 + j.2.2.1 + m.1 + z) / 2) * ((i.1 : ℝ) + 1) *
            ((m.1 : ℝ) + 1) * ((j.1 : ℝ) + 1) * ((j.2.2.1 : ℝ) + 1) / ((z : ℝ) + 1) *
            pairHat c₁ c₂ i.2 t m * pairHat c₁ c₂ j s m : ℝ) : ℂ) • w := by
  rw [sum_dotStd kk Rt, coulomb_two_shell_sixj hE hF hN kk (fun a => (-1) ^ (kk a / 2) * Rt a)
    (fun a => rShell e₁ e₂ (kk a) (ρ₁ a)) (fun a => rShell e₁ e₂ (kk a) (ρ₂ a)) hc₁ hc₂ t s w]
  simp only [pair_edmonds hk]

end RacahGeneral
