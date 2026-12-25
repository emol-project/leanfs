import LeanFS.OrbShell

/-!
# Reduced integrals of operators with a rank change with the shells on the labels only (hexpr R30)

`OrbShell.two_electron_sum` is the scalar two-electron case for one place. Here the same for any quantity that is
linear in the shell of one place, and the one-electron case with a rank in both places:

* `reduced_sum` : if a quantity `L` is linear in the shell `f` of one place, and for every shell `χ μ` it is the
  reduced number `c μ` times one fixed tensor `w` (the coupling of the table: the same `κ`, the same copy, the same
  components for all `μ`), then for `f = ∑ C μ • χ μ` it is `(∑ C μ c μ) • w`. Applied place by place this gives
  `x′(ab|cd) = ∑ C_μa C_νb C_ρc C_σd x(μν|ρσ)` for every rank `(κ₁ κ₂) κ` and every copy.
* `one_body_rank_sum` : the one-electron integrals `b (fa xᵢ) (o q (fd yₗ))` of an operator `o q` with components
  `q` (any rank): if for all `μ ν` they are `λ μ ν` times the fixed coupling `B q i l`, then for
  `fa = ∑ Ca μ • χ μ`, `fd = ∑ Cd ν • ψ ν` they are `(∑ Ca μ Cd ν λ μ ν) B q i l`.

What is needed: the new shell is a combination of the old ones **as maps** `X → V` (`∑ C μ • χ μ`, so the coefficient is
the same for every component, and the old shells have the irrep of the new one with the basis of the table), with real
`C`. With coefficients that depend on the component the new orbitals are not a shell (`checks/check_rank_transform.py`,
control).
-/

open scoped TensorProduct

namespace OrbShell

/-- **Linear in the shell of one place**: `L (∑ C μ • χ μ) = (∑ C μ c μ) • w`. -/
theorem reduced_sum {ι M W : Type*} [Fintype ι] [AddCommGroup M] [Module ℝ M] [AddCommGroup W] [Module ℝ W]
    (L : M →ₗ[ℝ] W) (χ : ι → M) (C c : ι → ℝ) (w : W) (h : ∀ μ, L (χ μ) = c μ • w) :
    L (∑ μ, C μ • χ μ) = (∑ μ, C μ * c μ) • w := by
  rw [map_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun μ _ => by rw [map_smul, h, smul_smul]

/-- **One electron, any rank, both places.** -/
theorem one_body_rank_sum {ι ι' X Y V K : Type*} [Fintype ι] [Fintype ι'] [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [AddCommGroup V] [Module ℝ V] (b : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (o : K → V →ₗ[ℝ] V)
    (χ : ι → X →ₗ[ℝ] V) (ψ : ι' → Y →ₗ[ℝ] V) (lam : ι → ι' → ℝ) (B : K → X → Y → ℝ)
    (h : ∀ μ ν q x y, b (χ μ x) (o q (ψ ν y)) = lam μ ν * B q x y) (Ca : ι → ℝ) (Cd : ι' → ℝ) (q : K) (x : X)
    (y : Y) :
    b ((∑ μ, Ca μ • χ μ) x) (o q ((∑ ν, Cd ν • ψ ν) y)) = (∑ μ, ∑ ν, Ca μ * Cd ν * lam μ ν) * B q x y := by
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, smul_eq_mul, h, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring

end OrbShell
