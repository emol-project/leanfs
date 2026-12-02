import LeanFS.ParNine
import LeanFS.TStarCoup
import LeanFS.DicOddCoup

/-!
# Complex systems with inversion: `T_h` and `D_nd`, `n` odd (stage 178)

The inversion commutes with everything and does not act on the spin, so a complex system of couplings (`CMSys`,
`D = ℂ`, no antilinear element) of `G*` gives one of `G* × C_i` with the channels `(x, π)` and the same couplings
(`CMSys.par`), exactly as `MSys.par` does for `D = ℝ`.

* `CMSys.par_isRecL`, `par_isRecW`, `par_isSwap` : **the complex recoupling numbers of `G × C_i` are those of `G`**;
  **`CMSys.par_nine`** : so are the 9-Γ.
* **`TStar.csysTh`** : the double group of `T_h` (`T* × C_i`); **`LinMol.DicO.csysOd`** : the double group of `D_nd`,
  `n = 2p + 1` (`D_n* × C_i`). With them the groups with cores `D_n*` and `T*` all have systems of couplings
  (`PointGroups`); for `O*` and `I*` the couplings are in LeanFS only in part.
-/

open TensorProduct Corep

variable {G : Type*} [Group G] {anti : G → Bool}
variable {C : Type*} [DecidableEq C] {X : C → Type*} [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)]
  {τ : ∀ x, Cor anti (X x)}
variable {L : C → C → C → Type*} [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)]
  [∀ x y, Fintype (Σ z, L x y z)]

namespace CMSys

variable (S : CMSys τ L)

/-- The couplings with parity of a complex system. -/
noncomputable def parCoup (x y : C × ZMod 2) :
    Decomp (X := fun z : C × ZMod 2 => X z.1) ((Sys.parτ τ x).tprod (Sys.parτ τ y)) (Sys.parτ τ) (Sys.LP L x y) where
  a z l := (S.coup x.1 y.1).a z.1 l.1
  b z l := (S.coup x.1 y.1).b z.1 l.1
  ha z l g t := by
    change (S.coup x.1 y.1).a z.1 l.1 (((Corep.par x.2 _).tprod (Corep.par y.2 _)).op g t) = _
    rw [par_tprod]
    exact Comm.par ((S.coup x.1 y.1).ha z.1 l.1) l.2.symm g t
  hb z l g v := by
    change _ = ((Corep.par x.2 _).tprod (Corep.par y.2 _)).op g _
    rw [par_tprod]
    exact Comm.par ((S.coup x.1 y.1).hb z.1 l.1) l.2 g v
  complete w := by
    rw [← (Sys.lpEquiv L x y).sum_comp]
    exact (S.coup x.1 y.1).complete w
  orth z l l' v := by
    refine ((S.coup x.1 y.1).orth z.1 l.1 l'.1 v).trans ?_
    by_cases h : l = l'
    · rw [ite_eq_left h, ite_eq_left (congrArg Subtype.val h)]
    · rw [ite_eq_right h, ite_eq_right fun q => h (Subtype.ext q)]

/-- **A complex system with parity.** -/
noncomputable def par : CMSys (X := fun x : C × ZMod 2 => X x.1) (Sys.parτ τ) (Sys.LP L) where
  distinct := by
    refine ⟨fun x => par_irreducible x.2 (S.distinct.1 x.1), fun x y h f hf hb => ?_⟩
    by_cases hp : x.2 = y.2
    · exact S.distinct.2 x.1 y.1 (fun q => h (Prod.ext q hp)) f (Comm.unpar hf) hb
    · have h0 := Comm.par_ne hp hf
      have := (S.distinct.1 x.1).1
      obtain ⟨v, hv⟩ := exists_ne (0 : X x.1)
      exact hv (hb.1 (by rw [h0]; rfl))
  scal hf := S.scal (Comm.unpar hf)
  coup := S.parCoup

/-- **The complex 6-Γ with parities are those of `G`.** -/
theorem par_isRecL {e x y x' z₀ z : C × ZMod 2} {p₁ : Sys.LP L e x x'} {q : Sys.LP L x' y z}
    {p₀ : Sys.LP L x y z₀} {p : Sys.LP L e z₀ z} {κ : ℂ} :
    S.par.IsRecL p₁ q p₀ p κ ↔ S.IsRecL p₁.1 q.1 p₀.1 p.1 κ := Iff.rfl

theorem par_isRecW {e₁ e₂ π z₀ z₁ z : C × ZMod 2} {l : Sys.LP L e₁ e₂ π} {p' : Sys.LP L e₂ z₀ z₁}
    {p : Sys.LP L e₁ z₁ z} {q : Sys.LP L π z₀ z} {w : ℂ} : S.par.IsRecW l p' p q w ↔ S.IsRecW l.1 p'.1 p.1 q.1 w :=
  Iff.rfl

theorem par_isSwap {x y z : C × ZMod 2} {p : Sys.LP L x y z} {q : Sys.LP L y x z} {s : ℂ} :
    S.par.IsSwap p q s ↔ S.IsSwap p.1 q.1 s := Iff.rfl

/-- **The complex 9-Γ with parities and multiplicity are those of `G`.** -/
theorem par_nine (e₁ e₂ e₃ e₄ u : C × ZMod 2) {x z x' z' : C × ZMod 2} (r : Sys.LP L e₁ e₂ x)
    (s : Sys.LP L e₃ e₄ z) (t : Sys.LP L x z u) (r' : Sys.LP L e₁ e₃ x') (s' : Sys.LP L e₂ e₄ z')
    (t' : Sys.LP L x' z' u) :
    (nine S.par.distinct (S.par.data9 e₁ e₂ e₃ e₄) u ⟨x', r', z', s', t'⟩ ⟨x, r, z, s, t⟩).1 =
      (nine S.distinct (S.data9 e₁.1 e₂.1 e₃.1 e₄.1) u.1 ⟨x'.1, r'.1, z'.1, s'.1, t'.1⟩ ⟨x.1, r.1, z.1, s.1, t.1⟩).1 :=
  rfl

end CMSys

namespace TStar

/-- **The double group of `T_h`**: `T* × C_i`, the channels of `T*` with parity `g` (`0`) or `u` (`1`). -/
noncomputable abbrev csysTh := csysT.par

/-- The 9-Γ of `T_h` are those of `T*`. -/
theorem nine_Th (e₁ e₂ e₃ e₄ u : Ch × ZMod 2) {x z x' z' : Ch × ZMod 2} (r : Sys.LP LT e₁ e₂ x)
    (s : Sys.LP LT e₃ e₄ z) (t : Sys.LP LT x z u) (r' : Sys.LP LT e₁ e₃ x') (s' : Sys.LP LT e₂ e₄ z')
    (t' : Sys.LP LT x' z' u) :
    (nine csysTh.distinct (csysTh.data9 e₁ e₂ e₃ e₄) u ⟨x', r', z', s', t'⟩ ⟨x, r, z, s, t⟩).1 =
      (nine csysT.distinct (csysT.data9 e₁.1 e₂.1 e₃.1 e₄.1) u.1 ⟨x'.1, r'.1, z'.1, s'.1, t'.1⟩
        ⟨x.1, r.1, z.1, s.1, t.1⟩).1 :=
  csysT.par_nine e₁ e₂ e₃ e₄ u r s t r' s' t'

end TStar

namespace LinMol.DicO

/-- **The double group of `D_nd`, `n = 2p + 1`**: `D_n* × C_i`. -/
noncomputable abbrev csysOd (p : ℕ) := (csysO p).par

/-- The 9-Γ of `D_nd`, `n` odd, are those of `D_n*`. -/
theorem nine_Od (p : ℕ) (e₁ e₂ e₃ e₄ u : ChO p × ZMod 2) {x z x' z' : ChO p × ZMod 2}
    (r : Sys.LP (LO p) e₁ e₂ x) (s : Sys.LP (LO p) e₃ e₄ z) (t : Sys.LP (LO p) x z u)
    (r' : Sys.LP (LO p) e₁ e₃ x') (s' : Sys.LP (LO p) e₂ e₄ z') (t' : Sys.LP (LO p) x' z' u) :
    (nine (csysOd p).distinct ((csysOd p).data9 e₁ e₂ e₃ e₄) u ⟨x', r', z', s', t'⟩ ⟨x, r, z, s, t⟩).1 =
      (nine (csysO p).distinct ((csysO p).data9 e₁.1 e₂.1 e₃.1 e₄.1) u.1 ⟨x'.1, r'.1, z'.1, s'.1, t'.1⟩
        ⟨x.1, r.1, z.1, s.1, t.1⟩).1 :=
  (csysO p).par_nine e₁ e₂ e₃ e₄ u r s t r' s' t'

end LinMol.DicO
