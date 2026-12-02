import LeanFS.Parity
import LeanFS.PullSys
import LeanFS.LinSix

/-!
# Groups with inversion: the 6-Γ and the 9-Γ with parity labels (stage 171, K2)

The inversion commutes with everything and does not act on the spin, so the double group of `G × C_i` is `G* × C_i`
(`Inv₂`), and its channels are `(x, π)` (`Sys.par`, `Parity`): the channel `x` of `G` with `I = (-1)^π`. The couplings
`(x, π), (y, π') → (z, π + π')` are those of `G` (`Sys.LP`); other parities have none.

* **`Sys.par_isRecL`, `par_isRecR`, `par_isRecW`, `par_isSwap`** : **the 6-Γ of `G × C_i` are those of `G`** (the
  factor of `C_i` is `1`); **`Sys.par_nine`**, `par_exchange` : **so are the 9-Γ** and the exchanges.
* `MSys.par` : the same for systems with multiplicity (`MSys.parCoup`), with `MSys.par_isRecL`, `par_isRecW`,
  `par_isSwap`, **`MSys.par_nine`**.
* `LinMol.sysLinP` : the double group of `D_∞h` (linear molecules with a centre of inversion), `Σ_g^±`, `Σ_u^±`,
  `(E_m)_g`, `(E_m)_u`; its 6-Γ and 9-Γ are those of `LinSix` (`LinMol.recL_linP`).

So the point groups `D_nh` (even `n`), `D_nd` (odd `n`), `T_h`, `O_h`, `I_h` reduce to `D_n`, `T`, `O`, `I` once
these have their systems of couplings (`Sys` or `MSys`).
-/

open TensorProduct Corep

variable {G : Type*} [Group G] {anti : G → Bool}
variable {C : Type*} [DecidableEq C] {X : C → Type*} [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)]
  {τ : ∀ x, Cor anti (X x)}
variable {L : C → C → C → Type*} [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)]
  [∀ x y, Fintype (Σ z, L x y z)]

namespace Sys

variable (S : Sys τ L)

/-- **The 6-Γ with parities are those of `G`** (`IsRecL`). -/
theorem par_isRecL {e x y x' z₀ z : C × ZMod 2} {p₁ : LP L e x x'} {q : LP L x' y z} {p₀ : LP L x y z₀}
    {p : LP L e z₀ z} {κ : ℝ} : S.par.IsRecL p₁ q p₀ p κ ↔ S.IsRecL p₁.1 q.1 p₀.1 p.1 κ := Iff.rfl

theorem par_isRecR {e x y y' z₀ z : C × ZMod 2} {p₁ : LP L e y y'} {q : LP L x y' z} {p₀ : LP L x y z₀}
    {p : LP L e z₀ z} {κ : ℝ} : S.par.IsRecR p₁ q p₀ p κ ↔ S.IsRecR p₁.1 q.1 p₀.1 p.1 κ := Iff.rfl

theorem par_isRecW {e₁ e₂ π z₀ z₁ z : C × ZMod 2} {l : LP L e₁ e₂ π} {p' : LP L e₂ z₀ z₁} {p : LP L e₁ z₁ z}
    {q : LP L π z₀ z} {w : ℝ} : S.par.IsRecW l p' p q w ↔ S.IsRecW l.1 p'.1 p.1 q.1 w := Iff.rfl

theorem par_isSwap {x y z : C × ZMod 2} {p : LP L x y z} {q : LP L y x z} {s : ℝ} :
    S.par.IsSwap p q s ↔ S.IsSwap p.1 q.1 s := Iff.rfl

/-- **The 9-Γ with parities are those of `G`.** -/
theorem par_nine (e₁ e₂ e₃ e₄ u : C × ZMod 2) {x z x' z' : C × ZMod 2} (r : LP L e₁ e₂ x) (s : LP L e₃ e₄ z)
    (t : LP L x z u) (r' : LP L e₁ e₃ x') (s' : LP L e₂ e₄ z') (t' : LP L x' z' u) :
    (nine S.par.distinct (S.par.data9 e₁ e₂ e₃ e₄) u ⟨x', r', z', s', t'⟩ ⟨x, r, z, s, t⟩).1 =
      (nine S.distinct (S.data9 e₁.1 e₂.1 e₃.1 e₄.1) u.1 ⟨x'.1, r'.1, z'.1, s'.1, t'.1⟩ ⟨x.1, r.1, z.1, s.1, t.1⟩).1 :=
  rfl

/-- The exchanges with parities are those of `G`. -/
theorem par_exchange (e₁ e₂ e₃ y : C × ZMod 2) {x x' : C × ZMod 2} (r : LP L e₁ e₂ x) (q : LP L x e₃ y)
    (r' : LP L e₁ e₃ x') (q' : LP L x' e₂ y) :
    (S.par.exchange e₁ e₂ e₃ y ⟨x', r', q'⟩ ⟨x, r, q⟩).1 =
      (S.exchange e₁.1 e₂.1 e₃.1 y.1 ⟨x'.1, r'.1, q'.1⟩ ⟨x.1, r.1, q.1⟩).1 := rfl

end Sys

namespace MSys

variable (S : MSys τ L)

/-- The couplings with parity, with multiplicity. -/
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

/-- **A system with multiplicity, with parity.** -/
noncomputable def par : MSys (X := fun x : C × ZMod 2 => X x.1) (Sys.parτ τ) (Sys.LP L) where
  distinct := by
    refine ⟨fun x => par_irreducible x.2 (S.distinct.1 x.1), fun x y h f hf hb => ?_⟩
    by_cases hp : x.2 = y.2
    · exact S.distinct.2 x.1 y.1 (fun q => h (Prod.ext q hp)) f (Comm.unpar hf) hb
    · have h0 := Comm.par_ne hp hf
      have := (S.distinct.1 x.1).1
      obtain ⟨v, hv⟩ := exists_ne (0 : X x.1)
      exact hv (hb.1 (by rw [h0]; rfl))
  real hf := S.real (Comm.unpar hf)
  coup := S.parCoup

theorem par_isRecL {e x y x' z₀ z : C × ZMod 2} {p₁ : Sys.LP L e x x'} {q : Sys.LP L x' y z}
    {p₀ : Sys.LP L x y z₀} {p : Sys.LP L e z₀ z} {κ : ℝ} :
    S.par.IsRecL p₁ q p₀ p κ ↔ S.IsRecL p₁.1 q.1 p₀.1 p.1 κ := Iff.rfl

theorem par_isRecW {e₁ e₂ π z₀ z₁ z : C × ZMod 2} {l : Sys.LP L e₁ e₂ π} {p' : Sys.LP L e₂ z₀ z₁}
    {p : Sys.LP L e₁ z₁ z} {q : Sys.LP L π z₀ z} {w : ℝ} : S.par.IsRecW l p' p q w ↔ S.IsRecW l.1 p'.1 p.1 q.1 w :=
  Iff.rfl

theorem par_isSwap {x y z : C × ZMod 2} {p : Sys.LP L x y z} {q : Sys.LP L y x z} {s : ℝ} :
    S.par.IsSwap p q s ↔ S.IsSwap p.1 q.1 s := Iff.rfl

/-- **The 9-Γ with parities and multiplicity are those of `G`.** -/
theorem par_nine (e₁ e₂ e₃ e₄ u : C × ZMod 2) {x z x' z' : C × ZMod 2} (r : Sys.LP L e₁ e₂ x)
    (s : Sys.LP L e₃ e₄ z) (t : Sys.LP L x z u) (r' : Sys.LP L e₁ e₃ x') (s' : Sys.LP L e₂ e₄ z')
    (t' : Sys.LP L x' z' u) :
    (nine S.par.distinct (S.par.data9 e₁ e₂ e₃ e₄) u ⟨x', r', z', s', t'⟩ ⟨x, r, z, s, t⟩).1 =
      (nine S.distinct (S.data9 e₁.1 e₂.1 e₃.1 e₄.1) u.1 ⟨x'.1, r'.1, z'.1, s'.1, t'.1⟩ ⟨x.1, r.1, z.1, s.1, t.1⟩).1 :=
  rfl

end MSys

namespace LinMol

/-- **The double group of `D_∞h`**: the channels of a linear molecule with parity `g` (`0`) or `u` (`1`). -/
noncomputable abbrev sysLinP := sysLin.par

/-- **The 6-Γ of `D_∞h`** in closed form: those of `recL_lin`, for the allowed parities. -/
theorem recL_linP {e x y x' z₀ z : Ch × ZMod 2} {p₁ : Sys.LP LinMol.L e x x'} {q : Sys.LP LinMol.L x' y z}
    {p₀ : Sys.LP LinMol.L x y z₀} {p : Sys.LP LinMol.L e z₀ z} {κ : ℝ} (h : sysLinP.IsRecL p₁ q p₀ p κ) (ε : ℤ) {μ : ℤ}
    (hμ : μ ∈ Wt z₀.1) (hν : ε + μ ∈ Wt z.1) :
    (κ : ℂ) * cA e.1 z₀.1 z.1 ε μ = ∑ β ∈ Wt x.1, ∑ γ ∈ Wt y.1,
      (if β + γ = μ then cB x.1 y.1 z₀.1 β γ else 0) * cA e.1 x.1 x'.1 ε β * cA x'.1 y.1 z.1 (ε + β) γ :=
  recL_lin ((sysLin.par_isRecL).mp h) ε hμ hν

end LinMol
