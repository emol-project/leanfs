import LeanFS.HoweOuter
import LeanFS.CatHowe

/-!
# Howe duality in the category, with time reversal (stage 215)

`CatHowe` (stage K6) puts the shell `⋀E` in the category of `SpG β × SU(2)_Q` without antilinear elements
(`shellObj`). `HoweOuter` (stage 207) has the shell with its spatial group `G₀ × Z₄` (one antilinear time
reversal `T`) and the quasi-spin group as one corepresentation `howeT` of `Pr G₀ SU(2)`, whose time reversal is
`qsGrp(J) ∘ t`. This file puts that in the category of `Pr G₀ SU(2)` with one time reversal (`outerT`, `CatOuter`):

* `pObjT m` : `P_m` with the shell group (`primCor`); `vObjT d` : spin `d/2` with time reversal (`spinS`).
* **`shellObjT`** : **`⋀E` for `Pr G₀ SU(2)`**, `G₀` acting as the shell group, `SU(2)` as `qsGrp` and time reversal
  as `qsGrp(J) ∘ t` (`shellObjT_inl`, `shellObjT_inr`, `shellObjT_tr`).
* **`howeIsoT`** : **`⋀E ≅ ⨁_m P_m ⊠ V(Ωo - m)`** in this category, from `howeΨ` (`comm_howeΨe`).
* **`simple_howeFamT`**, **`distinct_howeFamT`** : if each `P_m` is irreducible under `G₀`, the summands are simple
  and pairwise non-isomorphic (`distinct_howeOut`): `howeIsoT` is the decomposition of `⋀E` into channels.
-/

open CategoryTheory Limits TensorProduct exteriorPower Su2Corep

namespace Corep

section CatT

variable {E : Type} [AddCommGroup E] [Module ℂ E]
variable {β : Bil E} {N : ℕ} (e : Module.Basis (Fin N) ℂ E) (bs : Fin N → E)
variable (hβ : ∀ u w, β w u = -β u w) (hn : Nondeg β) (hd : ∀ i j, β (bs i) (e j) = if i = j then 1 else 0)
variable {G₀ : Type} [Group G₀] (ρ : Cor (antiT (G₀ := G₀)) E) (hinv : Inv ρ β) {Ωo : ℕ} (hN : N = 2 * Ωo)

/-- `P_m` with the shell group, time reversal included. -/
noncomputable def pObjT (m : Fin (Ωo + 1)) : CorCat.{0} (antiT (G₀ := G₀)) :=
  { V := primS e bs β m
    fin := by have := finExt e bs hβ hn hd hN; infer_instance
    ρ := primCor e bs hβ hn hd ρ hinv hN m }

/-- Spin `d/2` with time reversal. -/
noncomputable def vObjT (d : ℕ) : CorCat.{0} (antiT (G₀ := SU2)) := ⟨V d, spinS d⟩

/-- The family `P_m ⊠ V(Ωo - m)` with one time reversal. -/
noncomputable abbrev howeFamT : Fin (Ωo + 1) → CorCat.{0} (antiPr (G₀ := G₀) (H₀ := SU2)) :=
  fun m => (CorCat.outerT (G₀ := G₀) (H₀ := SU2)).obj (pObjT e bs hβ hn hd ρ hinv hN m, vObjT (Ωo - m))

/-- **The shell `⋀E` for `Pr G₀ SU(2)`, with one time reversal.** -/
noncomputable def shellObjT : CorCat.{0} (antiPr (G₀ := G₀) (H₀ := SU2)) :=
  { V := ExteriorAlgebra ℂ E, fin := finExt e bs hβ hn hd hN, ρ := howeT e bs hβ hn hd ρ hinv hN }

lemma shellObjT_inl (g : G₀) (x : ExteriorAlgebra ℂ E) :
    (shellObjT e bs hβ hn hd ρ hinv hN).ρ.op (inl g) x = extAll gradingT ρ (g, 1) x :=
  howeT_inl e bs hβ hn hd ρ hinv hN g x

lemma shellObjT_inr (h : SU2) (x : ExteriorAlgebra ℂ E) :
    (shellObjT e bs hβ hn hd ρ hinv hN).ρ.op (inr h) x = qsGrp e bs hβ hn hd hN h x :=
  howeT_inr e bs hβ hn hd ρ hinv hN h x

lemma shellObjT_tr (x : ExteriorAlgebra ℂ E) :
    (shellObjT e bs hβ hn hd ρ hinv hN).ρ.op trP x =
      qsGrp e bs hβ hn hd hN (weylQ 1 (by simp)) (extAll gradingT ρ (1, Multiplicative.ofAdd 1) x) :=
  howeT_tr e bs hβ hn hd ρ hinv hN x

/-- `Ψ` is an intertwiner from `⊕_m P_m ⊠ V(Ωo - m)` to the shell, with time reversal. -/
theorem howe_commT :
    Comm (CorCat.piObj (howeFamT e bs hβ hn hd ρ hinv hN)).ρ (shellObjT e bs hβ hn hd ρ hinv hN).ρ
      (howeΨe e bs hβ hn hd hN).toLinearMap :=
  comm_howeΨe e bs hβ hn hd ρ hinv hN

/-- **Howe duality in the category, with time reversal**: `⋀E ≅ ⨁_m P_m ⊠ V(Ωo - m)` for `Pr G₀ SU(2)`. -/
noncomputable def howeIsoT : shellObjT e bs hβ hn hd ρ hinv hN ≅ ⨁ howeFamT e bs hβ hn hd ρ hinv hN :=
  (CorCat.isoOfEquiv (X := CorCat.piObj (howeFamT e bs hβ hn hd ρ hinv hN))
    (Y := shellObjT e bs hβ hn hd ρ hinv hN) (howeΨe e bs hβ hn hd hN) (howe_commT e bs hβ hn hd ρ hinv hN)).symm ≪≫
    biproduct.uniqueUpToIso _ (isBilimitOfTotal _ (CorCat.piBicone_total _))

/-- **The summands are simple** when each `P_m` is irreducible under `G₀`. -/
theorem simple_howeFamT (hPl : ∀ m, IrrLin (primCor e bs hβ hn hd ρ hinv hN m)) (m : Fin (Ωo + 1)) :
    Simple (howeFamT e bs hβ hn hd ρ hinv hN m) :=
  CorCat.simple_outerT (X := pObjT e bs hβ hn hd ρ hinv hN m) (Y := vObjT (Ωo - m)) (hPl m) (irrLin_spinS _)

/-- **The summands are pairwise non-isomorphic channels** when each `P_m` is irreducible under `G₀`. -/
theorem distinct_howeFamT (hPl : ∀ m, IrrLin (primCor e bs hβ hn hd ρ hinv hN m)) :
    Distinct fun m => (howeFamT e bs hβ hn hd ρ hinv hN m).ρ := by
  have := finExt e bs hβ hn hd hN
  exact distinct_howeOut e bs hβ hn hd ρ hinv hN hPl

end CatT

end Corep
