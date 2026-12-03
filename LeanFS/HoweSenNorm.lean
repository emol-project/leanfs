import LeanFS.HoweHoleNorm
import LeanFS.ShellSen

/-!
# Howe duality: the gauge of holes in the seniority conventions `senConv` (stage 209)

`Sys.pairMat_norm` (stage 205) takes as hypotheses that the embeddings of a convention of `v + 2a` electrons are the
normalized states `f_a = Lᵃ / √(P_{2d}(a))` of primitive embeddings of `v` electrons. The conventions `senConv` of
`ShellSen` (stage 165) are built that way (`senConv_prim`, `senConv_b_up`); this file joins the two.

* `inv_of_lin` : an invariant form of a linear `Cor` in the form `holeD` takes.
* **`Sys.pairMat_senConv`** : in the conventions `senConv` below half filling, for primitive labels `r, s` of `v`
  electrons, **`P'(up r a, up s a) = (-1)ᵃ P(r, s)`** for the matrices of the gauge of holes of `v + 2a` and of `v`
  electrons.
-/

open TensorProduct exteriorPower

namespace Corep

lemma inv_of_lin {G : Type*} [Group G] {anti : G → Bool} {E : Type*} [AddCommGroup E] [Module ℂ E]
    {ρ : Cor anti E} {β : Bil E} (hinv : Inv ρ β) (hlin : ∀ g, anti g = false) :
    ∀ g u w, β (ρ.op g u) (ρ.op g w) = β u w := fun g u w => by
  rw [hinv, hlin]; rfl

end Corep

namespace Sys

open Corep

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} [DecidableEq C] {X : C → Type}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {L : C → C → C → Type*} [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)]
variable [∀ x y, Fintype (Σ z, L x y z)] (S : Sys τ L)
variable {hg : IsGrading anti} {c : C} {β : Bil (X c)} {N : ℕ} [FiniteDimensional ℂ (X c)]
variable (eb : Module.Basis (Fin N) ℂ (X c)) (bs : Fin N → X c) (hβ : ∀ u w, β w u = -β u w) (hn : Nondeg β)
variable (hd : ∀ i j, β (bs i) (eb j) = if i = j then 1 else 0) (hinv : Inv (τ c) β)
variable {RP0 RP1 : C → Type} {RPs : ℕ → C → Type}
  [∀ x, Fintype (RP0 x)] [∀ x, Fintype (RP1 x)] [∀ m x, Fintype (RPs m x)]
  [∀ x, DecidableEq (RP0 x)] [∀ x, DecidableEq (RP1 x)] [∀ m x, DecidableEq (RPs m x)]
  [Fintype (Σ x, RP0 x)] [Fintype (Σ x, RP1 x)] [∀ m, Fintype (Σ x, RPs m x)]
variable (DP0 : Decomp (extCor hg (τ c) 0) τ RP0) (DP1 : Decomp (extCor hg (τ c) 1) τ RP1)
  (DPs : ∀ m, Decomp (subCor (extCor hg (τ c) (m + 2)) _ (prim_inv eb bs hβ hn hd hinv (m := m))) τ (RPs m))

set_option hygiene false in
local notation "DE" => senConv eb bs hβ hn hd hinv DP0 DP1 DPs

/-- **The gauge of holes in the seniority conventions**: below half filling, for labels `r, s` of depth `0`
(primitive) of `v` electrons, the labels `up r a`, `up s a` of `v + 2a` electrons satisfy
`P'(up r a, up s a) = (-1)ᵃ P(r, s)`, `P`, `P'` the matrices of the wedge product in the conventions `senConv` and
their `holeD`. So in `senConv` the gauge is the sign `(-1)^((n - v)/2)` times the value for the primitive states. -/
theorem pairMat_senConv {Ωo a : ℕ} (hN : N = 2 * Ωo) (v : Fin (Ωo + 1)) (hv : 2 * (v : ℕ) ≤ N)
    (hva : 2 * ((v : ℕ) + 2 * a) ≤ N) (hlin : ∀ g, anti g = false) {θ : ⋀[ℂ]^N (X c) →ₗ[ℂ] X S.o}
    {P : ∀ J, Matrix (senLab RP0 RP1 RPs v J) (senLab RP0 RP1 RPs v J) ℝ}
    {P' : ∀ J, Matrix (senLab RP0 RP1 RPs (v + 2 * a) J) (senLab RP0 RP1 RPs (v + 2 * a) J) ℝ}
    (hP : S.IsPair θ (Nat.add_sub_cancel' (by omega : (v : ℕ) ≤ N)) (DE v hv)
      (holeD eb bs hβ hn hd hg (τ c) hN (by omega) hlin (inv_of_lin hinv hlin) (DE v hv)) P)
    (hP' : S.IsPair θ (Nat.add_sub_cancel' (by omega : (v : ℕ) + 2 * a ≤ N)) (DE (v + 2 * a) hva)
      (holeD eb bs hβ hn hd hg (τ c) hN (by omega) hlin (inv_of_lin hinv hlin) (DE (v + 2 * a) hva)) P')
    (J : C) (r s : senLab RP0 RP1 RPs v J) (hr : senLab.dep v r = 0) (hs : senLab.dep v s = 0) :
    P' J (senLab.up r a) (senLab.up s a) = (-1) ^ a * P J r s := by
  have hvO : (v : ℕ) ≤ Ωo := by omega
  have hA : (N : ℝ) - 2 * ((v : ℕ) : ℝ) = 2 * ((Ωo - v : ℕ) : ℝ) := by
    rw [Nat.cast_sub hvO, hN]; push_cast; ring
  have prim : ∀ t : senLab RP0 RP1 RPs v J, senLab.dep v t = 0 → ∀ u, ∃ p : primS eb bs β v,
      (((DE v hv).b J t u : ⋀[ℂ]^(v : ℕ) (X c)) : ExteriorAlgebra ℂ (X c)) = p := fun t ht u =>
    ⟨⟨_, (mem_primS eb bs).mpr ⟨((DE v hv).b J t u).2, senConv_prim eb bs hβ hn hd hinv DP0 DP1 DPs hv t ht u⟩⟩, rfl⟩
  refine S.pairMat_norm eb bs hβ hn hd hN v (by omega) (by omega) hlin (inv_of_lin hinv hlin) (DE v hv)
    (DE (v + 2 * a) hva) hP hP' (by omega) J r s _ _ (prim r hr) (prim s hs) (fun u => ?_) (fun u => ?_)
  · rw [senConv_b_up eb bs hβ hn hd hinv DP0 DP1 DPs hv r hr u a hva, hA]
  · rw [senConv_b_up eb bs hβ hn hd hinv DP0 DP1 DPs hv s hs u a hva, hA]

end Sys
