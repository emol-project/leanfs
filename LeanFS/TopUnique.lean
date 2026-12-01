import LeanFS.Coulomb

/-!
# The closed shell: `θ` is unique up to a real number

* `top_unique` : an intertwiner `⋀ᴺ → X o` is a real multiple of an injective one.
* `pairMat_scale` : so the matrix `P` of holes changes only by that number: the hole theorems do not depend on `θ`.
-/

open TensorProduct exteriorPower Corep

namespace Sys

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} [DecidableEq C] {X : C → Type*}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {L : C → C → C → Type*} [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)]
variable [∀ x y, Fintype (Σ z, L x y z)] (S : Sys τ L) {hg : IsGrading anti} {e : C} {N : ℕ}

/-- **`θ` is unique up to a real number.** -/
theorem top_unique (hN : Module.finrank ℂ (X e) = N) {θ θ' : ⋀[ℂ]^N (X e) →ₗ[ℂ] X S.o}
    (hθ : Comm (extCor hg (τ e) N) (τ S.o) θ) (hi : Function.Injective θ) (hθ' : Comm (extCor hg (τ e) N) (τ S.o) θ') :
    ∃ r : ℝ, ∀ w, θ' w = (r : ℂ) • θ w := by
  have := S.fin e
  have hne : (⊥ : Submodule ℂ (X S.o)) ≠ LinearMap.range θ := fun h => by
    have h1 : Module.finrank ℂ (⋀[ℂ]^N (X e)) = 1 := by rw [exteriorPower.finrank_eq, hN, Nat.choose_self]
    have : Nontrivial (⋀[ℂ]^N (X e)) := Module.nontrivial_of_finrank_eq_succ h1
    obtain ⟨w, hw⟩ := exists_ne (0 : ⋀[ℂ]^N (X e))
    have : θ w ∈ (⊥ : Submodule ℂ (X S.o)) := h ▸ LinearMap.mem_range_self θ w
    exact hw (hi ((Submodule.mem_bot ℂ).mp this |>.trans (map_zero θ).symm))
  have hs : Function.Surjective θ := by
    rcases (S.distinct.1 S.o).2 (LinearMap.range θ) (fun g v hv => by
      obtain ⟨w, rfl⟩ := hv; exact ⟨_, hθ g w⟩) with h | h
    · exact absurd h.symm hne
    · exact LinearMap.range_eq_top.mp h
  let E := LinearEquiv.ofBijective θ ⟨hi, hs⟩
  have hE : Comm (τ S.o) (extCor hg (τ e) N) E.symm.toLinearMap := Comm.symm (f := E) hθ
  obtain ⟨r, hr⟩ := S.real (Comm.comp hθ' hE)
  refine ⟨r, fun w => ?_⟩
  have := hr (θ w)
  rwa [LinearMap.comp_apply, show E.symm.toLinearMap (θ w) = w from E.symm_apply_apply w] at this

/-- **The matrix of holes for another `θ`** is `r P`. -/
theorem pairMat_scale {k l : ℕ} (h : k + l = N) {R R' : C → Type*} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)]
    [Fintype (Σ x, R x)] [∀ x, Fintype (R' x)] [∀ x, DecidableEq (R' x)] [Fintype (Σ x, R' x)]
    {D : Decomp (extCor hg (τ e) k) τ R} {D' : Decomp (extCor hg (τ e) l) τ R'} {θ θ' : ⋀[ℂ]^N (X e) →ₗ[ℂ] X S.o}
    {r : ℝ} (hr : ∀ w, θ' w = (r : ℂ) • θ w) {P : ∀ J, Matrix (R J) (R' J) ℝ} (hP : S.IsPair θ h D D' P) :
    S.IsPair θ' h D D' fun J => r • P J := by
  refine ⟨fun J a b u w => ?_, fun J J' hJ a b u w => ?_⟩
  · rw [hr, hP.1, smul_smul]; beta_reduce; rw [Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  · rw [hr, hP.2 J J' hJ, smul_zero]

end Sys
