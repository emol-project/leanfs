import LeanFS.HoweHolePair
import LeanFS.QuasiSpinNorm

/-!
# Howe duality, S6 (part 5): the gauge of holes in the normalized quasi-spin basis

On one seniority `v` of a shell with `N = 2Ωo` spin-orbitals put `d = Ωo - v`, so that `A = N - 2v = 2d` and the
normalized states are `f_a(p) = Lᵃ p / √(P_{2d}(a))` (`fst`, `ladP`, stage 159).

* `cc_self`, `ladP_cc`, `cc_self_split` : `cc(a, a) = 2ᵃ a!`, **`P_{2d}(a) = cc(d, a) cc(a, a)`**,
  `cc(d, d) = cc(d, d - a) cc(a, a)`.
* **`holeC_ladP`** : `holeC(d, a) / P_{2d}(a) = (-1)ᵃ holeC(d, 0)`.
* **`hole_pair_norm`** : for `p, q ∈ P_v`, **`f_a(p) ∧ ω(f_a(q)) = (-1)ᵃ p ∧ ω(q)`**.
* **`Sys.pairMat_norm`** : if the embeddings `r', s'` of a convention `D'` of `v + 2a` electrons are `f_a` of the
  embeddings `r, s` of a convention `D` of the primitive states of `v` electrons, the matrices of the gauge of holes
  satisfy **`P' r' s' = (-1)ᵃ P r s`**: in the normalized basis the gauge is the sign `(-1)^((n - v)/2)` times the
  value for the primitive states, which does not depend on the number `n = v + 2a` of electrons.
-/

open TensorProduct exteriorPower ComplexConjugate

namespace Corep

/-! ### The coefficients -/

lemma cc_self (a : ℕ) : cc a a = 2 ^ a * (a.factorial : ℂ) := by
  rw [cc, Nat.descFactorial_self]

/-- `P_{2d}(a) = cc(d, a) cc(a, a)`. -/
lemma ladP_cc (d a : ℕ) : ((ladP (2 * (d : ℝ)) a : ℝ) : ℂ) = cc d a * cc a a := by
  induction a with
  | zero => simp [ladP, cc]
  | succ a ih =>
    rw [ladP_succ, Complex.ofReal_mul, ih, cc_succ, cc_self, cc_self, Nat.factorial_succ]
    push_cast
    ring

/-- `cc(d, d) = cc(d, d - a) cc(a, a)`. -/
lemma cc_self_split {d a : ℕ} (ha : a ≤ d) : cc d d = cc d (d - a) * cc a a := by
  have h := Nat.factorial_mul_descFactorial (show d - a ≤ d by omega)
  rw [Nat.sub_sub_self ha] at h
  rw [cc_self, cc_self, cc, ← h, show d = d - a + a by omega, pow_add]
  rw [show d - a + a - a = d - a by omega]
  push_cast
  ring

/-- **The coefficient of the pairing in the normalized basis**: `holeC(d, a) / P_{2d}(a) = (-1)ᵃ holeC(d, 0)`. -/
lemma holeC_ladP {d a : ℕ} (ha : a ≤ d) :
    holeC d a * (((ladP (2 * (d : ℝ)) a : ℝ) : ℂ))⁻¹ = (-1) ^ a * holeC d 0 := by
  have h1 := cc_ne ha
  have h2 := cc_ne (show d - a ≤ d by omega)
  have h3 := cc_ne (le_refl a)
  rw [ladP_cc, holeC, holeC, Nat.sub_zero, cc_self_split ha]
  simp only [pow_zero, one_mul]
  rw [show cc d 0 = 1 by simp [cc]]
  field_simp

lemma nfac_mul_self {d a : ℕ} (ha : a ≤ d) :
    nfac (2 * (d : ℝ)) a * nfac (2 * (d : ℝ)) a = (((ladP (2 * (d : ℝ)) a : ℝ) : ℂ))⁻¹ := by
  have hp : 0 < ladP (2 * (d : ℝ)) a := ladP_pos (by have : (a : ℝ) ≤ d := by exact_mod_cast ha
                                                     linarith)
  rw [nfac, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hp.le, Complex.ofReal_inv]

/-! ### The pairing of normalized states -/

section Norm

variable {E : Type} [AddCommGroup E] [Module ℂ E]
variable {β : Bil E} {N : ℕ} (e : Module.Basis (Fin N) ℂ E) (bs : Fin N → E)
variable (hβ : ∀ u w, β w u = -β u w) (hn : Nondeg β) (hd : ∀ i j, β (bs i) (e j) = if i = j then 1 else 0)

/-- **The particle-hole pairing in the normalized basis**: for `p, q ∈ P_v` and `d = Ωo - v`,
`f_a(p) ∧ ω(f_a(q)) = (-1)ᵃ p ∧ ω(q)`, `f_a = Lᵃ / √(P_{2d}(a))`. -/
theorem hole_pair_norm {Ωo : ℕ} (hN : N = 2 * Ωo) (v : Fin (Ωo + 1)) (p q : primS e bs β v) (a : ℕ)
    (ha : a ≤ Ωo - v) :
    fst e bs (2 * ((Ωo - v : ℕ) : ℝ)) a (p : ExteriorAlgebra ℂ E) *
        qsGrp e bs hβ hn hd hN (weylQ 1 (by simp)) (fst e bs (2 * ((Ωo - v : ℕ) : ℝ)) a (q : ExteriorAlgebra ℂ E)) =
      ((-1) ^ a : ℂ) • ((p : ExteriorAlgebra ℂ E) *
        qsGrp e bs hβ hn hd hN (weylQ 1 (by simp)) (q : ExteriorAlgebra ℂ E)) := by
  have h0 := hole_pair_same e bs hβ hn hd hN v p q 0 (Nat.zero_le _)
  simp only [Function.iterate_zero, id_eq] at h0
  rw [fst, fst, map_smul, smul_mul_smul_comm, hole_pair_same e bs hβ hn hd hN v p q a ha, h0, smul_smul,
    smul_smul, nfac_mul_self ha, mul_comm _ (holeC _ a), holeC_ladP ha]

end Norm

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

/-- **The gauge of holes in the normalized basis**: if the embeddings `r, s` of a convention `D` of `v` electrons
are primitive (in `P_v`) and the embeddings `r', s'` of `D'` (`v + 2a` electrons) are their normalized
`f_a = Lᵃ / √(P_{2d}(a))`, `d = Ωo - v`, then `P' r' s' = (-1)ᵃ P r s` for the matrices of the wedge product in the
conventions `D`, `holeD D` and `D'`, `holeD D'`. -/
theorem pairMat_norm {Ωo a : ℕ} (hN : N = 2 * Ωo) (v : Fin (Ωo + 1)) (hvN : (v : ℕ) ≤ N)
    (hvN' : (v : ℕ) + 2 * a ≤ N) (hlin : ∀ g, anti g = false)
    (hinv : ∀ g u v, β ((τ c).op g u) ((τ c).op g v) = β u v)
    {θ : ⋀[ℂ]^N (X c) →ₗ[ℂ] X S.o} (D : Decomp (extCor hg (τ c) v) τ R)
    (D' : Decomp (extCor hg (τ c) (v + 2 * a)) τ R') {P : ∀ J, Matrix (R J) (R J) ℝ}
    {P' : ∀ J, Matrix (R' J) (R' J) ℝ}
    (hP : S.IsPair θ (Nat.add_sub_cancel' hvN) D (holeD eb bs hβ hn hd hg (τ c) hN hvN hlin hinv D) P)
    (hP' : S.IsPair θ (Nat.add_sub_cancel' hvN') D' (holeD eb bs hβ hn hd hg (τ c) hN hvN' hlin hinv D') P')
    (ha : a ≤ Ωo - v) (J : C) (r s : R J) (r' s' : R' J)
    (hr : ∀ u, ∃ p : primS eb bs β v, ((D.b J r u : ⋀[ℂ]^v (X c)) : ExteriorAlgebra ℂ (X c)) = p)
    (hs : ∀ u, ∃ p : primS eb bs β v, ((D.b J s u : ⋀[ℂ]^v (X c)) : ExteriorAlgebra ℂ (X c)) = p)
    (hr' : ∀ u, ((D'.b J r' u : ⋀[ℂ]^(v + 2 * a) (X c)) : ExteriorAlgebra ℂ (X c)) =
      fst eb bs (2 * ((Ωo - v : ℕ) : ℝ)) a (D.b J r u : ExteriorAlgebra ℂ (X c)))
    (hs' : ∀ u, ((D'.b J s' u : ⋀[ℂ]^(v + 2 * a) (X c)) : ExteriorAlgebra ℂ (X c)) =
      fst eb bs (2 * ((Ωo - v : ℕ) : ℝ)) a (D.b J s u : ExteriorAlgebra ℂ (X c))) :
    P' J r' s' = (-1) ^ a * P J r s := by
  obtain ⟨u, w, hne⟩ : ∃ u w, S.form J (u ⊗ₜ w) ≠ 0 := by
    by_contra hcon
    exact S.form_ne J fun z y => by_contra fun h => hcon ⟨z, y, h⟩
  obtain ⟨p, hp⟩ := hr u
  obtain ⟨q, hq⟩ := hs w
  have key : Su2Corep.pair (Nat.add_sub_cancel' hvN') (D'.b J r' u)
      ((holeD eb bs hβ hn hd hg (τ c) hN hvN' hlin hinv D').b J s' w) =
      ((-1) ^ a : ℂ) • Su2Corep.pair (Nat.add_sub_cancel' hvN) (D.b J r u)
      ((holeD eb bs hβ hn hd hg (τ c) hN hvN hlin hinv D).b J s w) := by
    apply Subtype.ext
    rw [Submodule.coe_smul, Su2Corep.pair_coe, Su2Corep.pair_coe, holeD_b, holeD_b, hr', hs', hp, hq,
      hole_pair_norm eb bs hβ hn hd hN v p q a ha]
  have h := congrArg θ key
  rw [map_smul, hP'.1 J r' s' u w, hP.1 J r s u w, smul_smul] at h
  have h' := smul_left_injective ℂ hne h
  exact_mod_cast h'

end Sys
