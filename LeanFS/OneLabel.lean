import LeanFS.Vacuum

/-!
# A space that is one channel has one label in every convention

If `W ≅ X e` commuting with the group and the channels are `Distinct`, every `Decomp` of `W` has exactly one label,
of channel `e` (`Decomp.label_eq`, `Decomp.label_unique`, `Decomp.label_nonempty`). Hence sums over its labels
have one term (`Decomp.sum_one`). This applies to no electrons (`⋀⁰ ≅ X 0`, `Decomp.isoOfOne`) and to one
electron (`⋀¹ E ≅ E`).
-/

open TensorProduct exteriorPower

namespace Corep

variable {G : Type*} [Group G] {anti : G → Bool} {W : Type*} [AddCommGroup W] [Module ℂ W]
variable {C : Type*} {X : C → Type*} [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)]
variable {τ : ∀ x, Cor anti (X x)} {ω : Cor anti W}
variable {R : C → Type*} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]
variable (D : Decomp ω τ R) (hτ : Distinct τ) {e : C} (u : X e ≃ₗ[ℂ] W) (hu : Comm (τ e) ω u.toLinearMap)
include D hτ hu

/-- `a ∘ u` is invertible for every label. -/
lemma Decomp.bij_label {x : C} (r : R x) : Function.Bijective (D.a x r ∘ₗ u.toLinearMap) := by
  rcases schur (hτ.1 e) (hτ.1 x) _ ((D.ha x r).comp hu) with h | h
  · exfalso
    have := (hτ.1 x).1
    obtain ⟨v, hv⟩ := exists_ne (0 : X x)
    have h₁ := D.orth x r r v
    simp only [↓reduceIte] at h₁
    have h₂ : D.a x r (D.b x r v) = (D.a x r ∘ₗ u.toLinearMap) (u.symm (D.b x r v)) := by simp
    rw [h₂, h] at h₁
    exact hv h₁.symm
  · exact h

/-- **Every label is of channel `e`.** -/
lemma Decomp.label_eq {x : C} (r : R x) : x = e := by
  by_contra hne
  exact hτ.2 e x (fun h => hne h.symm) _ ((D.ha x r).comp hu) (D.bij_label hτ u hu r)

/-- **There is at most one label.** -/
lemma Decomp.label_unique (r s : R e) : r = s := by
  by_contra hrs
  have := (hτ.1 e).1
  obtain ⟨v, hv⟩ := exists_ne (0 : X e)
  have h₁ := D.orth e r s v
  simp only [hrs, ↓reduceIte] at h₁
  have h₂ : D.a e r (D.b e s v) = (D.a e r ∘ₗ u.toLinearMap) (u.symm (D.b e s v)) := by simp
  rw [h₂, ← map_zero (D.a e r ∘ₗ u.toLinearMap)] at h₁
  have h₃ := (D.bij_label hτ u hu r).1 h₁
  rw [map_eq_zero_iff _ u.symm.injective] at h₃
  have h₄ := D.orth e s s v
  simp only [↓reduceIte, h₃, map_zero] at h₄
  exact hv h₄.symm

/-- **There is a label.** -/
lemma Decomp.label_nonempty : Nonempty (R e) := by
  by_contra hn
  have := (hτ.1 e).1
  obtain ⟨v, hv⟩ := exists_ne (0 : X e)
  have hE : IsEmpty (Σ x, R x) := ⟨fun i => hn ⟨D.label_eq hτ u hu i.2 ▸ i.2⟩⟩
  have h := D.complete (u v)
  rw [Fintype.sum_empty] at h
  exact hv (u.injective (h.symm.trans u.map_zero.symm))

/-- **A sum over the labels has one term.** -/
lemma Decomp.sum_one {M : Type*} [AddCommMonoid M] (f : (Σ x, R x) → M) (r : R e) : ∑ i, f i = f ⟨e, r⟩ := by
  refine Fintype.sum_eq_single _ fun i hi => absurd ?_ hi
  obtain ⟨x, s⟩ := i
  obtain rfl := D.label_eq hτ u hu s
  rw [D.label_unique hτ u hu s r]

omit D hτ hu

variable [DecidableEq C]

/-- A space with one label is isomorphic to its channel. -/
noncomputable def Decomp.isoOfOne {e : C} (D : Decomp ω τ fun x => {_i : Fin 1 // e = x}) : X e ≃ₗ[ℂ] W :=
  LinearEquiv.ofLinearMap (D.b e ⟨0, rfl⟩) (D.a e ⟨0, rfl⟩)
    (LinearMap.ext fun w => by
      have h := D.complete w
      rw [Fintype.sum_eq_single (⟨e, ⟨0, rfl⟩⟩ : Σ x, {_i : Fin 1 // e = x}) fun i hi => by
        obtain ⟨x, ⟨j, rfl⟩⟩ := i
        exact absurd (by rw [Subsingleton.elim j 0]) hi] at h
      exact h)
    (LinearMap.ext fun v => by simpa using D.orth e ⟨0, rfl⟩ ⟨0, rfl⟩ v)

lemma Decomp.comm_isoOfOne {e : C} (D : Decomp ω τ fun x => {_i : Fin 1 // e = x}) :
    Comm (τ e) ω (D.isoOfOne).toLinearMap := D.hb e ⟨0, rfl⟩

end Corep
