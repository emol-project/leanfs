import LeanFS.NinePath
import LeanFS.TensorOp

/-!
# Exchange of the factors of a coupled product (stage E1)

Rule 3 of the reduction of two-electron operators (hexpr, spin2e): for tensor operators that (anti)commute,
`A (1 ⊗ B) = σ B (1 ⊗ A)` (on different orbitals `σ = (-1)^(n_A n_B)`, `n` the numbers of creators and
annihilators), the coupled products in the two orders differ by `σ` and by the exchange number of the coupling:
`(A B)^c = σ s (B A)^c`, and for SU(2) `s = (-1)^p` (doubled spins: `(-1)^((a+b-c)/2)`).
* `Sys.cprod_swap` : the exchange for `Sys`; `RacahGeneral.cprod_swap_su2` : for SU(2).
Rule 4 (the exchange of the two pairs of a two-electron tensor, `O^{(k₁k₂)K}(pqrs) = (-1)^{k₁+k₂-K} O^{(k₂k₁)K}(rspq)`)
is `cprod_swap_su2` for the two commuting pair operators (`σ = 1`).
-/

open TensorProduct Corep

namespace Sys

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} [DecidableEq C] {X : C → Type*}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {L : C → C → C → Type*} [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)]
variable [∀ x y, Fintype (Σ z, L x y z)] (S : Sys τ L)
variable {W : Type*} [AddCommGroup W] [Module ℂ W] {ω : Cor anti W}

/-- **Exchange of the factors of a coupled product**: `(A B)^c = σ s (B A)^c`. -/
theorem cprod_swap {a b c : C} (A : TOp τ a ω ω) (B : TOp τ b ω ω) {σ : ℂ}
    (hAB : ∀ xa xb w, A.1 (xa ⊗ₜ B.1 (xb ⊗ₜ w)) = σ • B.1 (xb ⊗ₜ A.1 (xa ⊗ₜ w)))
    (s : L a b c) (s' : L b a c) {sw : ℝ} (hs : S.IsSwap s s' sw) :
    (cprod (S.coup a b) c s A B).1 = (σ * sw) • (cprod (S.coup b a) c s' B A).1 := by
  have hu : ∀ t : (X a ⊗[ℂ] X b) ⊗[ℂ] W,
      uprod A B t = σ • uprod B A ((TensorProduct.comm ℂ (X a) (X b)).toLinearMap.rTensor W t) := fun t => by
    induction t using TensorProduct.inductionOn with
    | add t t' h h' => simp only [map_add, h, h', smul_add]
    | tmul p w =>
      induction p using TensorProduct.inductionOn with
      | add p p' h h' => simp only [TensorProduct.add_tmul, map_add, h, h', smul_add]
      | tmul xa xb => exact hAB xa xb w
  have hb : ∀ v, TensorProduct.comm ℂ (X a) (X b) ((S.coup a b).b c s v) = (sw : ℂ) • (S.coup b a).b c s' v :=
    fun v => by
      rw [IsSwap.comm_b (s := fun _ => sw) (fun q => by rw [S.uniq q s']; exact hs) v,
        Finset.sum_eq_single s' (fun q _ hq => absurd (S.uniq q s') hq) (by simp)]
  refine TensorProduct.ext' fun v w => ?_
  rw [cprod_tmul, hu, LinearMap.rTensor_tmul, LinearEquiv.coe_coe, hb, ← TensorProduct.smul_tmul', map_smul,
    smul_smul, LinearMap.smul_apply]
  rfl

end Sys

namespace RacahGeneral

open Su2Corep Su2Coupling

variable {W : Type*} [AddCommGroup W] [Module ℂ W] {ω : Cor anti W}

/-- **For SU(2)**: `(A B)^c = σ (-1)^p (B A)^c`, `p` the label of `a ⊗ b → c`. -/
theorem cprod_swap_su2 {a b c : ℕ} (A : TOp spin a ω ω) (B : TOp spin b ω ω) {σ : ℂ}
    (hAB : ∀ xa xb w, A.1 (xa ⊗ₜ B.1 (xb ⊗ₜ w)) = σ • B.1 (xb ⊗ₜ A.1 (xa ⊗ₜ w)))
    (s : Lab a b c) (s' : Lab b a c) :
    (cprod (coup a b) c s A B).1 = (σ * (-1) ^ (s.1 : ℕ)) • (cprod (coup b a) c s' B A).1 := by
  obtain ⟨sw, hs⟩ := sysSU2.exists_swap s s'
  have h := sysSU2.cprod_swap A B hAB s s' hs
  rw [swap_value s s' hs] at h
  push_cast at h
  exact h

end RacahGeneral
