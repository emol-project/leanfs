import Mathlib.Tactic

/-!
# Sums over a set with a group action, from representatives

The integrals of an integral program are labelled by quartets of blocks of functions; a finite group `G` acts on the
quartets. A number such as `X^κ(ab; cd)` is a sum over all quartets of a function that is invariant under `G`; a matrix
such as the Coulomb matrix `J` is a sum over all quartets of contributions `J x` that the group moves along with `x`.
Both may be computed from a **skeleton**, a weighted sum over a few quartets, if the weights have mean one over the
group at every point (`Weight`). For the representatives `Q₀` of the orbits of `G × W` (`W` the permutations of the
labels of `(pq|rs)`) the weight `|orbit| / |W Q₀|` on the quartets `W Q₀`, zero elsewhere, has this property
(docs/SHELL_ENGINE.md, section 17; checked by `checks/check_orbit_reps.py`).

* `Weight` : `∑ g, ω (g • y) = |G|` for every `y` (equivalently: the sum of `ω` over every orbit is its size).
* `skel_sum` : `∑ x, J x = |G|⁻¹ • ∑ g, g • ∑ x, ω x • J x` for an equivariant `J` (the skeleton, then symmetrized).
* `skel_sum_inv` : `∑ x, ω x * φ x = ∑ x, φ x` for an invariant `φ` (the skeleton alone).
* `skel_sum_avg` : the same for any `φ` after its mean over the group; `sum_eq_zero_of_odd`, `avg_eq_zero_of_odd` : a
  `φ` that one element turns into `−φ` has full sum and mean zero (`G × C_i` with the labels of `G`, section 17, item 2).
-/

open Finset

namespace OrbSum

variable {G α M : Type*} [Group G] [Fintype G] [Fintype α] [MulAction G α]

/-- The weights `ω` have mean one over the group at every point. -/
def Weight (G : Type*) [Group G] [Fintype G] [MulAction G α] (ω : α → ℝ) : Prop :=
  ∀ y : α, ∑ g : G, ω (g • y) = Fintype.card G

omit [Fintype α] in
lemma sum_inv_comp (ω : α → ℝ) (y : α) : ∑ g : G, ω (g⁻¹ • y) = ∑ g : G, ω (g • y) :=
  Fintype.sum_equiv (Equiv.inv G) _ _ (fun _ => rfl)

lemma card_ne_zero' : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero

omit [Fintype G] in
/-- Reindexing a sum by the action of one element. -/
lemma sum_translate {N : Type*} [AddCommMonoid N] (f : α → N) (g : G) :
    ∑ x, f (g • x) = ∑ x, f x :=
  Fintype.sum_equiv (MulAction.toPerm g) _ _ (fun _ => rfl)

variable [AddCommGroup M] [Module ℝ M] [DistribMulAction G M] [SMulCommClass G ℝ M]

/-- **The skeleton, symmetrized.** If `J (g • x) = g • J x` and the weights have mean one, the sum of all `J x` is the
mean over the group of the image of the weighted sum. For the Coulomb and exchange matrices: `J̃` from the weighted
representatives, then `J = |G|⁻¹ ∑ ρ(g)ᵀ J̃ ρ(g)`. -/
theorem skel_sum (J : α → M) (hJ : ∀ (g : G) x, J (g • x) = g • J x) (ω : α → ℝ) (hω : Weight G ω) :
    (Fintype.card G : ℝ)⁻¹ • ∑ g : G, g • ∑ x, ω x • J x = ∑ x, J x := by
  have key : ∑ g : G, g • ∑ x, ω x • J x = ∑ y, (Fintype.card G : ℝ) • J y := by
    calc ∑ g : G, g • ∑ x, ω x • J x
        = ∑ g : G, ∑ x, ω x • J (g • x) := by
          refine sum_congr rfl fun g _ => ?_
          rw [smul_sum]
          refine sum_congr rfl fun x _ => ?_
          rw [hJ, smul_comm]
      _ = ∑ g : G, ∑ y, ω (g⁻¹ • y) • J y := by
          refine sum_congr rfl fun g _ => ?_
          rw [← sum_translate (fun y => ω (g⁻¹ • y) • J y) g]
          simp
      _ = ∑ y, (∑ g : G, ω (g⁻¹ • y)) • J y := by
          rw [sum_comm]
          refine sum_congr rfl fun y _ => ?_
          rw [sum_smul]
      _ = ∑ y, (Fintype.card G : ℝ) • J y := by
          refine sum_congr rfl fun y _ => ?_
          rw [sum_inv_comp, hω y]
  rw [key, ← smul_sum, smul_smul, inv_mul_cancel₀ card_ne_zero', one_smul]

/-- **The skeleton alone.** For an invariant `φ` (the contraction of the integrals of one quartet with a tensor made
of intertwiners, as in `X^κ(ab; cd)` or `h(a, d)`) the weighted sum is the full sum. -/
theorem skel_sum_inv (φ : α → ℝ) (hφ : ∀ (g : G) x, φ (g • x) = φ x) (ω : α → ℝ) (hω : Weight G ω) :
    ∑ x, ω x * φ x = ∑ x, φ x := by
  have h : (Fintype.card G : ℝ) * ∑ x, ω x * φ x = (Fintype.card G : ℝ) * ∑ x, φ x := by
    calc (Fintype.card G : ℝ) * ∑ x, ω x * φ x
        = ∑ g : G, ∑ x, ω x * φ (g • x) := by
          simp only [hφ, sum_const, card_univ, nsmul_eq_mul]
      _ = ∑ g : G, ∑ y, ω (g⁻¹ • y) * φ y := by
          refine sum_congr rfl fun g _ => ?_
          rw [← sum_translate (fun y => ω (g⁻¹ • y) * φ y) g]
          simp
      _ = ∑ y, (∑ g : G, ω (g⁻¹ • y)) * φ y := by
          rw [sum_comm]
          refine sum_congr rfl fun y _ => ?_
          rw [sum_mul]
      _ = (Fintype.card G : ℝ) * ∑ x, φ x := by
          rw [mul_sum]
          refine sum_congr rfl fun y _ => ?_
          rw [sum_inv_comp, hω y]
  exact mul_left_cancel₀ card_ne_zero' h

/-- **The skeleton of the group mean.** For any `φ`, invariant or not, the weighted sum of its mean over the group is the
full sum. `skel_sum_inv` is the case of an invariant `φ`, whose mean is itself. -/
theorem skel_sum_avg (φ : α → ℝ) (ω : α → ℝ) (hω : Weight G ω) :
    ∑ x, ω x * ((Fintype.card G : ℝ)⁻¹ * ∑ g : G, φ (g • x)) = ∑ x, φ x := by
  have h : ∑ x, ω x * ∑ g : G, φ (g • x) = (Fintype.card G : ℝ) * ∑ x, φ x := by
    calc ∑ x, ω x * ∑ g : G, φ (g • x)
        = ∑ g : G, ∑ x, ω x * φ (g • x) := by
          rw [sum_comm]
          refine sum_congr rfl fun x _ => ?_
          rw [mul_sum]
      _ = ∑ g : G, ∑ y, ω (g⁻¹ • y) * φ y := by
          refine sum_congr rfl fun g _ => ?_
          rw [← sum_translate (fun y => ω (g⁻¹ • y) * φ y) g]
          simp
      _ = ∑ y, (∑ g : G, ω (g⁻¹ • y)) * φ y := by
          rw [sum_comm]
          refine sum_congr rfl fun y _ => ?_
          rw [sum_mul]
      _ = (Fintype.card G : ℝ) * ∑ x, φ x := by
          rw [mul_sum]
          refine sum_congr rfl fun y _ => ?_
          rw [sum_inv_comp, hω y]
  calc ∑ x, ω x * ((Fintype.card G : ℝ)⁻¹ * ∑ g : G, φ (g • x))
      = (Fintype.card G : ℝ)⁻¹ * ∑ x, ω x * ∑ g : G, φ (g • x) := by
        rw [mul_sum]
        refine sum_congr rfl fun x _ => ?_
        ring
    _ = ∑ x, φ x := by
        rw [h, ← mul_assoc, inv_mul_cancel₀ card_ne_zero', one_mul]

omit [Fintype G] in
/-- **A sum that changes sign under one element is zero.** For `G × C_i` with the labels of `G`, the inversion multiplies
the summand of `X^κ(ab; cd)` by `p_a p_b p_c p_d`; when this is `−1`, the full sum is zero. -/
theorem sum_eq_zero_of_odd (φ : α → ℝ) (g₀ : G) (h : ∀ x, φ (g₀ • x) = -φ x) : ∑ x, φ x = 0 := by
  have e := sum_translate φ g₀
  simp only [h, sum_neg_distrib] at e
  linarith

omit [Fintype α] in
/-- The mean over the group of such a `φ` is zero at every point; so the skeleton of the mean (`skel_sum_avg`) is zero,
while the skeleton of `φ` itself (`∑ x, ω x * φ x`) need not be. -/
theorem avg_eq_zero_of_odd (φ : α → ℝ) (g₀ : G) (h : ∀ x, φ (g₀ • x) = -φ x) (x : α) :
    ∑ g : G, φ (g • x) = 0 := by
  have e : ∑ g : G, φ ((g₀ * g) • x) = ∑ g : G, φ (g • x) :=
    Fintype.sum_equiv (Equiv.mulLeft g₀) _ _ (fun _ => rfl)
  simp only [mul_smul, h, sum_neg_distrib] at e
  linarith

end OrbSum
