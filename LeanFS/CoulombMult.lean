import LeanFS.IStarON
import LeanFS.TwoBodyM

/-!
# The Coulomb interaction in the shells `Uⁿ` of `O*` and `G′ⁿ`, `I′ⁿ` of `I*` (stage 220; C2, C3)

Any invariant two-body operator `∑_{i ≠ j} g(i, j)` (the Coulomb interaction projected on the shell, or any other)
between states of `eⁿ⁺²`, with multiplicity: **in orthonormal gauges of any conventions its element is
`∑_π ∑_(a, b) G_π(a, b) ∑_(z₀, r, q) c_(πa, q)(t, r) c_(πb, q)(s, r)`**, with `G` the matrix of `g` on the pairs and
`c` the coefficients of adding a pair (`Corep.two_body_ON`), as `cfp_U` and `cfp_shell` are for one electron.

* `OStar.HQ x y` : the Hermitian form of `x ⊗ y` from the forms `hO`; positive (`HQ_pos`) and invariant (`HQ_inv`).
* **`OStar.coulomb_U`** : the element in `Uⁿ`, `n ≥ 2`.
* **`IStar.coulomb_shellI`** : the same for any shell of `I*` (`G′`, `I′`), with the forms `HPI x y`.

Only the pairs in `⋀² e` contribute (`create₂` antisymmetrizes). `check_coulomb_mult.py`: `⋀² U = A₁ + E + T₂` and
`⋀² G′ = A + H` are multiplicity free, `⋀² I′ = A + G + 2H`; the invariant two-body operators on `U²`, `G′²` and on
`I′²`, `I′³` span spaces of dimension `3`, `2` and `6` (complex), so with time reversal (`D = ℝ`, real symmetric `G`)
the interaction in `Uⁿ` has 3 parameters, in `G′ⁿ` 2 and in `I′ⁿ` 5 (for `j = 3/2` in SU(2) it has 2).
-/

open TensorProduct

namespace OStar

open Corep Su2Corep SpinRestrict RacahGeneral

/-- The Hermitian form of `x ⊗ y`. -/
noncomputable abbrev HQ (x y : Ch) :=
  hermOf ((τO x).tprod (τO y)) (tForm (βO x) (βO y)) tO⁻¹ (anti_inv gradingT tO_anti)

theorem HQ_pos (x y : Ch) : IsPosHerm (HQ x y) :=
  posHerm_tprod (hg := gradingT) (bO x) (bO y) (hbO x) (hbO y) tO_anti

theorem HQ_inv (x y : Ch) : InvS ((τO x).tprod (τO y)) (HQ x y) :=
  hermOf_inv (tForm_inv (βO_inv x) (βO_inv y)) _ tO_comm

/-- **The Coulomb interaction in `Uⁿ⁺²`, with multiplicity**: any conventions of `⋀ⁿ U`, `⋀ⁿ⁺² U`, of the pairs and of
the couplings `π ⊗ z₀` have orthonormal gauges, and in them the element of any invariant two-body operator is
`∑ G c c`. -/
theorem coulomb_U (n : ℕ) {R R' P : Ch → Type*} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)]
    [Fintype (Σ x, R x)] [∀ x, Fintype (R' x)] [∀ x, DecidableEq (R' x)] [Fintype (Σ x, R' x)]
    [∀ x, Fintype (P x)] [∀ x, DecidableEq (P x)] [Fintype (Σ x, P x)] {Lq : Ch → Ch → Ch → Type*}
    [∀ x y z, Fintype (Lq x y z)] [∀ x y z, DecidableEq (Lq x y z)] [∀ x y, Fintype (Σ z, Lq x y z)]
    (D₀ : Decomp (extCor gradingT (τO .u) n) τO R) (D : Decomp (extCor gradingT (τO .u) (n + 2)) τO R')
    (K : Decomp ((τO .u).tprod (τO .u)) τO P) (Q : ∀ x y, Decomp ((τO x).tprod (τO y)) τO (Lq x y)) :
    ∃ (D₀' : Decomp (extCor gradingT (τO .u) n) τO R) (D' : Decomp (extCor gradingT (τO .u) (n + 2)) τO R')
      (K' : Decomp ((τO .u).tprod (τO .u)) τO P) (Q' : ∀ x y, Decomp ((τO x).tprod (τO y)) τO (Lq x y)),
      IsONH hO (HN n) D₀' ∧ IsONH hO (HN (n + 2)) D' ∧ IsONH hO (HQ .u .u) K' ∧ (∀ x y, IsONH hO (HQ x y) (Q' x y)) ∧
      ∀ {g : XO .u ⊗[ℂ] XO .u →ₗ[ℂ] XO .u ⊗[ℂ] XO .u}, Comm ((τO .u).tprod (τO .u)) ((τO .u).tprod (τO .u)) g →
        ∀ {Gm : ∀ π, Matrix (P π) (P π) ℝ}, Sys.IsPairMat K' g Gm → ∀ (z : Ch)
        (c : ∀ π, P π → ∀ z₀, Lq π z₀ z → Matrix (R' z) (R z₀) ℝ), (∀ π a z₀, IsCreate₂M Q' K' D₀' D' a z₀ z (c π a z₀)) →
        ∀ t s (w : XO z), D'.a z t (twoBody n g (D'.b z s w)) = ((∑ i : Σ π, P π, ∑ b, Gm i.1 i.2 b *
          ∑ m : Σ x, R x, ∑ q : Lq i.1 m.1 z, c i.1 i.2 m.1 q t m.2 * c i.1 b m.1 q s m.2 : ℝ) : ℂ) • w := by
  obtain ⟨D₀', h₀⟩ := exists_onO (HN_pos n) (HN_inv n) D₀
  obtain ⟨D', h⟩ := exists_onO (HN_pos (n + 2)) (HN_inv (n + 2)) D
  obtain ⟨K', hK⟩ := exists_onO (HQ_pos .u .u) (HQ_inv .u .u) K
  choose Q' hQ using fun x y => exists_onO (HQ_pos x y) (HQ_inv x y) (Q x y)
  refine ⟨D₀', D', K', Q', h₀, h, hK, hQ, fun hg' _ hG z c hc t s w => ?_⟩
  exact two_body_ON endo_real distinct (hK.isGramM tO_anti (hermOf_op _ _ _)) (h₀.isGramM tO_anti (hermOf_op _ _ _))
    (h.isGramM tO_anti (hermOf_op _ _ _)) (fun x y => (hQ x y).isGramM tO_anti (hermOf_op _ _ _)) (βO_ne z) hg' hG hc
    t s w

end OStar

namespace IStar

open Corep Su2Corep SpinRestrict RacahGeneral

/-- **The Coulomb interaction in a shell `eⁿ⁺²` of `I*`** (`G′`, `I′`, or any channel), with multiplicity: any
conventions have orthonormal gauges, and in them the element of any invariant two-body operator is `∑ G c c`. -/
theorem coulomb_shellI (e : Ch) (n : ℕ) {R R' P : Ch → Type*} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)]
    [Fintype (Σ x, R x)] [∀ x, Fintype (R' x)] [∀ x, DecidableEq (R' x)] [Fintype (Σ x, R' x)]
    [∀ x, Fintype (P x)] [∀ x, DecidableEq (P x)] [Fintype (Σ x, P x)] {Lq : Ch → Ch → Ch → Type*}
    [∀ x y z, Fintype (Lq x y z)] [∀ x y z, DecidableEq (Lq x y z)] [∀ x y, Fintype (Σ z, Lq x y z)]
    (D₀ : Decomp (extCor gradingT (τI e) n) τI R) (D : Decomp (extCor gradingT (τI e) (n + 2)) τI R')
    (K : Decomp ((τI e).tprod (τI e)) τI P) (Q : ∀ x y, Decomp ((τI x).tprod (τI y)) τI (Lq x y)) :
    ∃ (D₀' : Decomp (extCor gradingT (τI e) n) τI R) (D' : Decomp (extCor gradingT (τI e) (n + 2)) τI R')
      (K' : Decomp ((τI e).tprod (τI e)) τI P) (Q' : ∀ x y, Decomp ((τI x).tprod (τI y)) τI (Lq x y)),
      IsONH hI (HNI e n) D₀' ∧ IsONH hI (HNI e (n + 2)) D' ∧ IsONH hI (HPI e e) K' ∧
      (∀ x y, IsONH hI (HPI x y) (Q' x y)) ∧
      ∀ {g : XI e ⊗[ℂ] XI e →ₗ[ℂ] XI e ⊗[ℂ] XI e}, Comm ((τI e).tprod (τI e)) ((τI e).tprod (τI e)) g →
        ∀ {Gm : ∀ π, Matrix (P π) (P π) ℝ}, Sys.IsPairMat K' g Gm → ∀ (z : Ch)
        (c : ∀ π, P π → ∀ z₀, Lq π z₀ z → Matrix (R' z) (R z₀) ℝ), (∀ π a z₀, IsCreate₂M Q' K' D₀' D' a z₀ z (c π a z₀)) →
        ∀ t s (w : XI z), D'.a z t (twoBody n g (D'.b z s w)) = ((∑ i : Σ π, P π, ∑ b, Gm i.1 i.2 b *
          ∑ m : Σ x, R x, ∑ q : Lq i.1 m.1 z, c i.1 i.2 m.1 q t m.2 * c i.1 b m.1 q s m.2 : ℝ) : ℂ) • w := by
  obtain ⟨D₀', h₀⟩ := exists_onI (HNI_pos e n) (HNI_inv e n) D₀
  obtain ⟨D', h⟩ := exists_onI (HNI_pos e (n + 2)) (HNI_inv e (n + 2)) D
  obtain ⟨K', hK⟩ := exists_onI (HPI_pos e e) (HPI_inv e e) K
  choose Q' hQ using fun x y => exists_onI (HPI_pos x y) (HPI_inv x y) (Q x y)
  refine ⟨D₀', D', K', Q', h₀, h, hK, hQ, fun hg' _ hG z c hc t s w => ?_⟩
  exact two_body_ON endo_real distinct (hK.isGramM tI_anti (hermOf_op _ _ _)) (h₀.isGramM tI_anti (hermOf_op _ _ _))
    (h.isGramM tI_anti (hermOf_op _ _ _)) (fun x y => (hQ x y).isGramM tI_anti (hermOf_op _ _ _)) (βI_ne z) hg' hG hc
    t s w

end IStar
