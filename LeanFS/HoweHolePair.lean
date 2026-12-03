import LeanFS.HoweSenConv

/-!
# Howe duality, S6 (part 4): the value of the gauge of holes on one seniority

* `holeC d a = (-1)ᵃ cc(d, a) / cc(d, d - a)` : the coefficient of the particle-hole pairing.
* **`hole_pair_same`** : for `p, q ∈ P_v`, `d = Ωo - v`, `Lᵃ p ∧ ω(Lᵃ q) = holeC d a · p ∧ L^d q`
  (`hole_pair` with `b = 1`).
* **`Sys.pairMat_Lshift`** : if the embeddings `r', s'` of a convention `D'` of `k + 2t` electrons are `Lᵗ` of the
  embeddings `r, s` of `D` (`k = v + 2a` electrons, seniority `v`), the matrices `P`, `P'` of the gauge of holes
  (`holeD`, `pairMat`) satisfy `holeC d a · P' r' s' = holeC d (a + t) · P r s`. With `a = 0`: the value for `k`
  electrons from the value for the primitive states.
-/

open TensorProduct exteriorPower ComplexConjugate

namespace Corep

/-- **The coefficient of the particle-hole pairing**: `(-1)ᵃ cc(d, a) / cc(d, d - a)`. -/
noncomputable def holeC (d a : ℕ) : ℂ := (-1) ^ a * cc d a * (cc d (d - a))⁻¹

lemma holeC_ne {d a : ℕ} (h : a ≤ d) : holeC d a ≠ 0 :=
  mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (cc_ne h)) (inv_ne_zero (cc_ne (by omega)))

section Same

variable {E : Type} [AddCommGroup E] [Module ℂ E]
variable {β : Bil E} {N : ℕ} (e : Module.Basis (Fin N) ℂ E) (bs : Fin N → E)
variable (hβ : ∀ u w, β w u = -β u w) (hn : Nondeg β) (hd : ∀ i j, β (bs i) (e j) = if i = j then 1 else 0)

/-- **The particle-hole pairing on one seniority**: `Lᵃ p ∧ ω(Lᵃ q) = holeC d a · p ∧ L^d q`, `d = Ωo - v`. -/
theorem hole_pair_same {Ωo : ℕ} (hN : N = 2 * Ωo) (v : Fin (Ωo + 1)) (p q : primS e bs β v) (a : ℕ)
    (ha : a ≤ Ωo - v) :
    (Lp e bs)^[a] (p : ExteriorAlgebra ℂ E) *
        qsGrp e bs hβ hn hd hN (weylQ 1 (by simp)) ((Lp e bs)^[a] (q : ExteriorAlgebra ℂ E)) =
      holeC (Ωo - v) a • ((p : ExteriorAlgebra ℂ E) * (Lp e bs)^[Ωo - v] (q : ExteriorAlgebra ℂ E)) := by
  have h := hole_pair e bs hβ hn hd hN (b := 1) (by simp) v v p q a ⟨a, by omega⟩ rfl
  have hr : ((Fin.rev (⟨a, by omega⟩ : Fin (Ωo - v + 1)) : Fin (Ωo - v + 1)) : ℕ) = Ωo - v - a := by
    rw [Fin.val_rev]; dsimp only; omega
  simp only [↓reduceIte, hr] at h
  rw [h]
  congr 1
  simp [holeC]

end Same

end Corep

namespace Sys

open Corep

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} [DecidableEq C] {X : C → Type}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {L : C → C → C → Type*} [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)]
variable [∀ x y, Fintype (Σ z, L x y z)] (S : Sys τ L)
variable {hg : IsGrading anti} {c : C} {β : Bil (X c)} {N : ℕ} (eb : Module.Basis (Fin N) ℂ (X c))
variable (bs : Fin N → X c) (hβ : ∀ u w, β w u = -β u w) (hn : Nondeg β)
variable (hd : ∀ i j, β (bs i) (eb j) = if i = j then 1 else 0)
variable {R R' : C → Type*} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]
variable [∀ x, Fintype (R' x)] [∀ x, DecidableEq (R' x)] [Fintype (Σ x, R' x)]

/-- **The gauge of holes along `L`**: if the embeddings `r', s'` of `D'` (`k + 2t` electrons) are `Lᵗ` of the
embeddings `r, s` of `D` (`k = v + 2a` electrons), and those have seniority `v`, then
`holeC d a · P' r' s' = holeC d (a + t) · P r s`, `d = Ωo - v`, for the matrices of the wedge product in the
conventions `D`, `holeD D` and `D'`, `holeD D'`. -/
theorem pairMat_Lshift {Ωo k t : ℕ} (hN : N = 2 * Ωo) (hkN : k ≤ N) (hkN' : k + 2 * t ≤ N)
    (hlin : ∀ g, anti g = false) (hinv : ∀ g u v, β ((τ c).op g u) ((τ c).op g v) = β u v)
    {θ : ⋀[ℂ]^N (X c) →ₗ[ℂ] X S.o} (D : Decomp (extCor hg (τ c) k) τ R)
    (D' : Decomp (extCor hg (τ c) (k + 2 * t)) τ R') {P : ∀ J, Matrix (R J) (R J) ℝ}
    {P' : ∀ J, Matrix (R' J) (R' J) ℝ}
    (hP : S.IsPair θ (Nat.add_sub_cancel' hkN) D (holeD eb bs hβ hn hd hg (τ c) hN hkN hlin hinv D) P)
    (hP' : S.IsPair θ (Nat.add_sub_cancel' hkN') D' (holeD eb bs hβ hn hd hg (τ c) hN hkN' hlin hinv D') P')
    (v : Fin (Ωo + 1)) (a : ℕ) (hat : a + t ≤ Ωo - v) (J : C) (r s : R J) (r' s' : R' J)
    (hr : ∀ u, ∃ p : primS eb bs β v, ((D.b J r u : ⋀[ℂ]^k (X c)) : ExteriorAlgebra ℂ (X c)) =
      (Lp eb bs)^[a] (p : ExteriorAlgebra ℂ (X c)))
    (hs : ∀ u, ∃ p : primS eb bs β v, ((D.b J s u : ⋀[ℂ]^k (X c)) : ExteriorAlgebra ℂ (X c)) =
      (Lp eb bs)^[a] (p : ExteriorAlgebra ℂ (X c)))
    (hr' : ∀ u, ((D'.b J r' u : ⋀[ℂ]^(k + 2 * t) (X c)) : ExteriorAlgebra ℂ (X c)) =
      (Lp eb bs)^[t] (D.b J r u : ExteriorAlgebra ℂ (X c)))
    (hs' : ∀ u, ((D'.b J s' u : ⋀[ℂ]^(k + 2 * t) (X c)) : ExteriorAlgebra ℂ (X c)) =
      (Lp eb bs)^[t] (D.b J s u : ExteriorAlgebra ℂ (X c))) :
    holeC (Ωo - v) a * (P' J r' s' : ℂ) = holeC (Ωo - v) (a + t) * (P J r s : ℂ) := by
  obtain ⟨u, w, hne⟩ : ∃ u w, S.form J (u ⊗ₜ w) ≠ 0 := by
    by_contra hcon
    exact S.form_ne J fun z y => by_contra fun h => hcon ⟨z, y, h⟩
  obtain ⟨p, hp⟩ := hr u
  obtain ⟨q, hq⟩ := hs w
  have key : holeC (Ωo - v) a • Su2Corep.pair (Nat.add_sub_cancel' hkN') (D'.b J r' u)
      ((holeD eb bs hβ hn hd hg (τ c) hN hkN' hlin hinv D').b J s' w) =
      holeC (Ωo - v) (a + t) • Su2Corep.pair (Nat.add_sub_cancel' hkN) (D.b J r u)
      ((holeD eb bs hβ hn hd hg (τ c) hN hkN hlin hinv D).b J s w) := by
    apply Subtype.ext
    rw [Submodule.coe_smul, Submodule.coe_smul, Su2Corep.pair_coe, Su2Corep.pair_coe, holeD_b, holeD_b, hr', hs',
      hp, hq, ← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm t a,
      hole_pair_same eb bs hβ hn hd hN v p q (a + t) hat, hole_pair_same eb bs hβ hn hd hN v p q a (by omega),
      smul_smul, smul_smul, mul_comm]
  have h := congrArg θ key
  rw [map_smul, map_smul, hP'.1 J r' s' u w, hP.1 J r s u w, smul_smul, smul_smul] at h
  exact smul_left_injective ℂ hne h

end Sys
