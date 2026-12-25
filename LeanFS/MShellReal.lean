import LeanFS.MShellStep
import LeanFS.TimeConj

/-!
# The factor of one step: the real form for `MSys`, the link to `Sys`, the conjugate system (relativistic stage, 3)

`MShellStep` proves the factor of one step and the chain of shells for a `CMSys` (complex numbers, multiplicity).
* `CMSys.eq_of_smul` : a number is determined by its action on a channel;
* **`MSys.conj_nineC`**, **`MSys.stepVal_real`**, **`MSys.hTowerVal_real`** : for a system with `D = ℝ` and
  multiplicity (`MSys`, through `MSys.toC`) the entries of the 9-Γ are real, so are the factors of the steps and
  their products over the shells when the reduced elements of the shells are real. With `CMSys.shell_tower_red`
  this is SE sections 4 and 6 with copy labels and real numbers, for `I`, `Ih` and the 13 double groups of
  `TabSys.TMTable`;
* **`Sys.nineC_toC`**, **`Sys.stepVal_toC`** : without multiplicity the complex factor of one step of
  `S.toM.toC` is the real one of `Sys` (`Sys.stepVal`): `Sys.red_step` is the case of one copy;
* **`CMSys.nineC_conjS`** : in the conjugate system by time reversal (`TimeConj`, `CMSys.conjS`) the entries of the
  9-Γ that enter the factor of one step are the complex conjugates of those of `S` at the channels `σ x`.
-/

open TensorProduct exteriorPower Corep ComplexConjugate

namespace CMSys

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type} [DecidableEq C] {X : C → Type*}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {L : C → C → C → Type} [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)]
variable [∀ x y, Fintype (Σ z, L x y z)] (S : CMSys τ L)

include S in
/-- A number is determined by its action on a channel (the channels are nonzero). -/
lemma eq_of_smul {u : C} {c d : ℂ} (h : ∀ v : X u, c • v = d • v) : c = d := by
  obtain ⟨w₀, hw₀⟩ := @exists_ne _ (S.distinct.1 u).1 (0 : X u)
  exact smul_left_injective ℂ hw₀ (h w₀)

variable (σ : C ≃ C) (θ : ∀ x, X (σ x) ≃ₛₗ[starRingEnd ℂ] X x)
variable (hθ : ∀ x g v, θ x ((τ (σ x)).op g v) = (τ x).op g (θ x v))

/-- **The 9-Γ in the factor of one step of the conjugate system** are the complex conjugates of those of `S` at the
channels `σ x`. -/
theorem nineC_conjS (a b f Φ u g : C) (ta : conjL σ L a f g) (Ψ' : C) (tb : conjL σ L b Φ Ψ')
    (t' : conjL σ L g Ψ' u) (θ' : C) (s : conjL σ L a b θ') (Φk : C) (tk : conjL σ L f Φ Φk)
    (top : conjL σ L θ' Φk u) :
    (S.conjS σ θ hθ).nineC a b f Φ u g ta Ψ' tb t' θ' s Φk tk top
      = conj (S.nineC (σ a) (σ b) (σ f) (σ Φ) (σ u) (σ g) ta (σ Ψ') tb t' (σ θ') s (σ Φk) tk top) := by
  refine (S.conjS σ θ hθ).eq_of_smul (u := u) fun (v : X u) => ?_
  rw [← nineC_spec]
  exact S.conj_nine σ θ hθ a b f Φ u s tk top ta tb t' _ (S.nineC_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) v

end CMSys

namespace MSys

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type} [DecidableEq C] {X : C → Type*}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {L : C → C → C → Type} [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)]
variable [∀ x y, Fintype (Σ z, L x y z)] (S : MSys τ L)

/-- **For `D = ℝ` the entries of the 9-Γ are real**, also with multiplicity. -/
theorem conj_nineC (a b f Φ u g : C) (ta : L a f g) (Ψ' : C) (tb : L b Φ Ψ') (t' : L g Ψ' u) (θ : C)
    (s : L a b θ) (Φk : C) (tk : L f Φ Φk) (top : L θ Φk u) :
    conj (S.toC.nineC a b f Φ u g ta Ψ' tb t' θ s Φk tk top) = S.toC.nineC a b f Φ u g ta Ψ' tb t' θ s Φk tk top := by
  obtain ⟨c, hc⟩ := S.real (nine S.distinct (S.toC.data9 a b f Φ) u ⟨g, ta, Ψ', tb, t'⟩ ⟨θ, s, Φk, tk, top⟩).2
  have e : S.toC.nineC a b f Φ u g ta Ψ' tb t' θ s Φk tk top = c :=
    S.toC.eq_of_smul fun v => by rw [← CMSys.nineC_spec]; exact hc v
  rw [e, Complex.conj_ofReal]

section Step

variable {RE RF : ℕ → C → Type*}
variable {a b : C}

/-- **The factor of one step is real** when the reduced elements of the two parts are. -/
theorem stepVal_real {θ : C} (s : L a b θ) (pB : ℕ) {vA : ∀ k k' (y : C), RE k' y → ∀ x, RE k x → L a x y → ℂ}
    {vB : ∀ l l' (y : C), RF l' y → ∀ x, RF l x → L b x y → ℂ}
    (hvA : ∀ k k' y r' x s t, conj (vA k k' y r' x s t) = vA k k' y r' x s t)
    (hvB : ∀ l l' y r' x s t, conj (vB l l' y r' x s t) = vB l l' y r' x s t) :
    ∀ n n' Ψk r Φk q top, conj (S.toC.stepVal s pB vA vB n n' Ψk r Φk q top) = S.toC.stepVal s pB vA vB n n' Ψk r Φk q top
  | _, _, Ψk, ⟨_j, g, r', Ψ', s', t'⟩, Φk, ⟨i, f, s₀, Φ, s₂, tk⟩, top => by
    simp only [CMSys.stepVal, map_mul, map_sum, map_pow, map_neg, map_one, hvA, hvB, conj_nineC]

end Step

section Tower

variable {RE : ℕ → ℕ → C → Type}
variable {a : ℕ → C} {θ : ℕ → C} (s : ∀ m, L (a (m + 1)) (θ m) (θ (m + 1))) (pB : ℕ → ℕ)

/-- **The product over the shells is real** when the reduced elements of the shells are. -/
theorem hTowerVal_real {vA : ∀ j k k' (y : C), RE j k' y → ∀ x, RE j k x → L (a j) x y → ℂ}
    {vB₀ : ∀ k k' (y : C), RE 0 k' y → ∀ x, RE 0 k x → L (θ 0) x y → ℂ}
    (hvA : ∀ j k k' y r' x s t, conj (vA j k k' y r' x s t) = vA j k k' y r' x s t)
    (hvB₀ : ∀ k k' y r' x s t, conj (vB₀ k k' y r' x s t) = vB₀ k k' y r' x s t) :
    ∀ m l l' y r' x q t, conj (S.toC.hTowerVal s pB vA vB₀ m l l' y r' x q t) = S.toC.hTowerVal s pB vA vB₀ m l l' y r' x q t
  | 0 => hvB₀
  | m + 1 => S.stepVal_real (s m) (pB m) (hvA (m + 1)) (hTowerVal_real hvA hvB₀ m)

end Tower

end MSys

namespace Sys

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type} [DecidableEq C] {X : C → Type*}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {L : C → C → C → Type} [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)]
variable [∀ x y, Fintype (Σ z, L x y z)] (S : Sys τ L)

/-- The complex entry of the 9-Γ of `S.toM.toC` is the real one of `Sys`. -/
theorem nineC_toC (a b f Φ u g : C) (ta : L a f g) (Ψ' : C) (tb : L b Φ Ψ') (t' : L g Ψ' u) (θ : C)
    (s : L a b θ) (Φk : C) (tk : L f Φ Φk) (top : L θ Φk u) :
    S.toM.toC.nineC a b f Φ u g ta Ψ' tb t' θ s Φk tk top = S.nineR a b f Φ u g ta Ψ' tb t' θ s Φk tk top :=
  S.toM.toC.eq_of_smul fun v => by rw [← CMSys.nineC_spec, ← nineR_spec]; rfl

variable {RE RF : ℕ → C → Type*}
variable {a b : C}

/-- **Without multiplicity the factor of one step with copies is that of `Sys`.** -/
theorem stepVal_toC {θ : C} (s : L a b θ) (pB : ℕ) (vA : ∀ k k' (y : C), RE k' y → ∀ x, RE k x → L a x y → ℝ)
    (vB : ∀ l l' (y : C), RF l' y → ∀ x, RF l x → L b x y → ℝ) :
    ∀ n n' Ψk r Φk q top, S.toM.toC.stepVal s pB
        (fun k k' y r' x s t => (vA k k' y r' x s t : ℂ)) (fun l l' y r' x s t => (vB l l' y r' x s t : ℂ))
        n n' Ψk r Φk q top = (S.stepVal s pB vA vB n n' Ψk r Φk q top : ℂ)
  | _, _, Ψk, ⟨_j, g, r', Ψ', s', t'⟩, Φk, ⟨i, f, s₀, Φ, s₂, tk⟩, top => by
    simp only [CMSys.stepVal, Sys.stepVal, nineC_toC]
    push_cast
    rfl

end Sys
