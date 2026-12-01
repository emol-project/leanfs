import LeanFS.StdBasis
import LeanFS.HopSixJ

/-!
# An operator on the orbital part of `j = l ± 1/2` (Edmonds (7.1.8))

The orbital of `j = x/2` is the channel `x` of `V a ⊗ V 1` (`a = 2l`, spin `1/2`), coupled by `coup a 1`. In the
standard bases `μ · coup.a` is the Clebsch–Gordan projection (`coupA_std`) and `μ⁻¹ · coup.b` the unit embedding.
* `liftL` : an operator `t : V k ⊗ V a' → V a` of the orbital part, on `V k ⊗ (V a' ⊗ V 1)`.
* `tJ` : the operator between the orbitals `j' = x'/2` and `j = x/2`, `μ(a,1;x) coup.a ∘ liftL t ∘ μ(a',1;x')⁻¹ coup.b`.
* **`spin_orbit`** : if `t` has Edmonds' element `⟨l‖t‖l'⟩ = ρ`, then `tJ` has Edmonds' element
  `(-1)^E √((x+1)(x'+1)) {k a' a; 1 x x'} ρ`, `E = (k+a'-a)/2 + (k+a'+1+x)/2 + (k+x'-x)/2`. This is Edmonds (7.1.8),
  `(-1)^(l+s+j'+k) √((2j+1)(2j'+1)) {l j s; j' l' k} ⟨l‖T‖l'⟩` (the 6j symbols are the same by their symmetries; checked
  numerically in `check_spin_orbit.py`).

With `⟨l‖Cᵏ‖l'⟩ = (-1)^l √((2l+1)(2l'+1)) (l k l'; 0 0 0)` (a property of spherical harmonics, not formalized here) this
gives `⟨j‖Cᵏ‖j'⟩ = (-1)^(j+1/2) √((2j+1)(2j'+1)) (j j' k; -1/2 1/2 0)` for `l + k + l'` even and `0` otherwise (Grant
(2007)), also checked numerically there; it is the `ρ` of `coulomb_jj_edmonds`, `coulomb_two_shell_explicit`.
-/

open TensorProduct Corep

namespace RacahGeneral

open Su2Coupling Su2Corep

/-- An operator of the orbital part, acting on orbital ⊗ spin. -/
noncomputable def liftL {k a a' : ℕ} (t : V k ⊗[ℂ] V a' →ₗ[ℂ] V a) : V k ⊗[ℂ] (V a' ⊗[ℂ] V 1) →ₗ[ℂ] V a ⊗[ℂ] V 1 :=
  t.rTensor (V 1) ∘ₗ (TensorProduct.assoc ℂ _ _ _).symm.toLinearMap

/-- **The operator between the orbitals `j' = x'/2` and `j = x/2`.** -/
noncomputable def tJ {k a a' x x' : ℕ} (t : V k ⊗[ℂ] V a' →ₗ[ℂ] V a) (p : Lab a 1 x) (q : Lab a' 1 x') :
    V k ⊗[ℂ] V x' →ₗ[ℂ] V x :=
  ((mu a 1 p.1 / mu a' 1 q.1 : ℝ) : ℂ) •
    ((coup a 1).a x p ∘ₗ liftL t ∘ₗ ((coup a' 1).b x' q).lTensor (V k))

lemma liftL_apply {k a a' : ℕ} (t : V k ⊗[ℂ] V a' →ₗ[ℂ] V a) (v : V k) (w : V a' ⊗[ℂ] V 1) :
    liftL t (v ⊗ₜ w) = ((t ∘ₗ TensorProduct.mk ℂ _ _ v).rTensor (V 1)) w := by
  induction w using TensorProduct.inductionOn with
  | add w w' hw hw' => rw [TensorProduct.tmul_add, map_add, hw, hw', map_add]
  | tmul y s => rfl

variable {k a a' x x' : ℕ}

/-- **Edmonds (7.1.8)**: the reduced element of an operator on the orbital part, between `j = l ± 1/2`. -/
theorem spin_orbit (p₁ : Lab k a' a) (p : Lab a 1 x) (q : Lab a' 1 x') (pj : Lab k x' x) {r ρ : ℝ}
    (ht : IsEdmonds (((r : ℝ) : ℂ) • (coup k a').a a p₁) ρ) :
    IsEdmonds (tJ (((r : ℝ) : ℂ) • (coup k a').a a p₁) p q)
      ((-1) ^ ((k + a' - a) / 2 + (k + a' + 1 + x) / 2 + (k + x' - x) / 2) * √(((x + 1) * (x' + 1) : ℕ) : ℝ) *
        sixj k a' a 1 x x' * ρ) := by
  have hr := rec_of_edmonds p₁ ht
  obtain ⟨κ, hκ⟩ := sysSU2.exists_recL p₁ p q pj
  have hκv := recL_sixj hκ
  have htJ : tJ (((r : ℝ) : ℂ) • (coup k a').a a p₁) p q =
      ((mu a 1 p.1 / mu a' 1 q.1 * r * κ : ℝ) : ℂ) • (coup k x').a x pj := by
    refine TensorProduct.ext' fun v u => ?_
    have e := hκ v u
    have hc : ∀ x y, sysSU2.coup x y = coup x y := fun _ _ => rfl
    simp only [hc] at e
    simp only [tJ, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.lTensor_tmul, liftL_apply] at e ⊢
    rw [show (((r : ℂ) • (coup k a').a a p₁) ∘ₗ TensorProduct.mk ℂ _ _ v) =
      (r : ℂ) • ((coup k a').a a p₁ ∘ₗ TensorProduct.mk ℂ _ _ v) from rfl, LinearMap.rTensor_smul,
      LinearMap.smul_apply, map_smul]
    change _ • (_ • (coup a 1).a x p ((((coup k a').a a p₁ ∘ₗ TensorProduct.mk ℂ _ _ v).rTensor (V 1))
      ((coup a' 1).b x' q u))) = _
    rw [e, smul_smul, smul_smul]
    push_cast
    ring_nf
  have hρ : mu a 1 p.1 / mu a' 1 q.1 * r * κ = rOfE k x' x
      ((-1) ^ ((k + a' - a) / 2 + (k + a' + 1 + x) / 2 + (k + x' - x) / 2) * √(((x + 1) * (x' + 1) : ℕ) : ℝ) *
        sixj k a' a 1 x x' * ρ) := by
    rw [hr, hκv, rOfE, rOfE, lab_half p₁, lab_half pj]
    have := mu_pos a 1 p.1; have := mu_pos a' 1 q.1; have := mu_pos k a' p₁.1; have := mu_pos k x' pj.1
    have ha : (0 : ℝ) < √((a + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hx : (0 : ℝ) < √((x + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hx' : (0 : ℝ) < √((x' + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    rw [Nat.cast_mul, Real.sqrt_mul (by positivity), Nat.cast_mul, Real.sqrt_mul (by positivity),
      pow_add, pow_add]
    rcases neg_one_pow_eq_or ℝ (pj.1 : ℕ) with h | h <;> rw [h] <;> field_simp
  rw [htJ, hρ]
  exact edmonds_coupA pj _

end RacahGeneral
