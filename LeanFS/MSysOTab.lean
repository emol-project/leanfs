import LeanFS.MShellHole
import LeanFS.MSysSpinTab

/-!
# The tables with multiplicity as systems with a closed-shell channel (relativistic stage, step 3b)

`MSysO` (`MShellHole`) needs a one-dimensional channel `o` that `x ⊗ y` contains iff `y = x`. For a table with
multiplicity this is three finite facts on the table: `d o = 1`, `m x x o > 0`, `m x y o > 0 → x = y`; they are
checked by `decide` in the kernel, table by table. That `o` then occurs **once** is the theorem
`MSys.uniq_of_finrank_one`, not a fact of the table.

* `MTable.msysO`, `TMTable.msysO` : the table alone; `MTable.sysSpinO`, `TMTable.sysSpinO` : the table with spin,
  closed-shell channel `(o, 0)`.
* `TabSys.I.msysO`, `TabSys.Ih.msysO` and their `sysSpinO`; the same for the 13 double groups of `TabSysTime`
  (`o = 0`, the identity irrep, in every table).

With them the hole and CFP theorems of `MShellHole` (`MSysO.cfp_hole`, `MSysO.terms_equal`, ...) hold for the shells
of `I`, `Ih` and of the 13 double groups, with and without spin.
-/

open Corep Su2Corep TensorProduct

namespace TabSys

namespace MTable

variable (T : MTable)

/-- **A table with multiplicity and a closed-shell channel `o`.** -/
noncomputable def msysO (o : Fin T.n) (hd : T.d o = 1) (hl : ∀ x, 0 < T.m x x o)
    (he : ∀ x y, 0 < T.m x y o → x = y) : MSysO T.τ T.L :=
  { T.msys with
    o := o
    dim_o := by rw [Module.finrank_fin_fun, hd]
    lab0 := fun x => ⟨0, hl x⟩
    eq_of_lab := fun {x y} p => he x y (Nat.zero_lt_of_lt p.2)
    fin := fun _ => inferInstance }

/-- **The table with spin**, closed-shell channel `(o, 0)`. -/
noncomputable def sysSpinO (o : Fin T.n) (hd : T.d o = 1) (hl : ∀ x, 0 < T.m x x o)
    (he : ∀ x y, 0 < T.m x y o → x = y) :
    MSysO (fun p : Fin T.n × ℕ => (T.τ p.1).outer (spinS p.2)) (fun x y => PL (T.L x.1 y.1) (Lab x.2 y.2)) :=
  { T.sysSpin with
    o := (o, sysS.o)
    dim_o := by rw [Module.finrank_tensorProduct, Module.finrank_fin_fun, hd, finrank_V]; rfl
    lab0 := fun x => (⟨0, hl x.1⟩, sysS.lab0 x.2)
    eq_of_lab := fun {x y} p => Prod.ext (he x.1 y.1 (Nat.zero_lt_of_lt p.1.2)) (sysS.eq_of_lab p.2)
    fin := fun _ => inferInstance }

end MTable

namespace TMTable

variable (T : TMTable)

/-- **A table with time-reversal matrices and a closed-shell channel `o`.** -/
noncomputable def msysO (o : Fin T.n) (hd : T.d o = 1) (hl : ∀ x, 0 < T.m x x o)
    (he : ∀ x y, 0 < T.m x y o → x = y) : MSysO T.τ T.L :=
  { T.msys with
    o := o
    dim_o := by rw [Module.finrank_fin_fun, hd]
    lab0 := fun x => ⟨0, hl x⟩
    eq_of_lab := fun {x y} p => he x y (Nat.zero_lt_of_lt p.2)
    fin := fun _ => inferInstance }

/-- **The table with spin**, closed-shell channel `(o, 0)`. -/
noncomputable def sysSpinO (o : Fin T.n) (hd : T.d o = 1) (hl : ∀ x, 0 < T.m x x o)
    (he : ∀ x y, 0 < T.m x y o → x = y) :
    MSysO (fun p : Fin T.n × ℕ => (T.τ p.1).outer (spinS p.2)) (fun x y => PL (T.L x.1 y.1) (Lab x.2 y.2)) :=
  { T.sysSpin with
    o := (o, sysS.o)
    dim_o := by rw [Module.finrank_tensorProduct, Module.finrank_fin_fun, hd, finrank_V]; rfl
    lab0 := fun x => (⟨0, hl x.1⟩, sysS.lab0 x.2)
    eq_of_lab := fun {x y} p => Prod.ext (he x.1 y.1 (Nat.zero_lt_of_lt p.1.2)) (sysS.eq_of_lab p.2)
    fin := fun _ => inferInstance }

end TMTable

/-- `I`: the closed-shell channel is the identity irrep `0` (three facts, `decide`). -/
noncomputable def I.msysO := (MQTab.toMTable I.facts).msysO ⟨0, by decide⟩ (by decide) (by decide) (by decide)

/-- `I` with spin. -/
noncomputable def I.sysSpinO := (MQTab.toMTable I.facts).sysSpinO ⟨0, by decide⟩ (by decide) (by decide) (by decide)

/-- `Ih`: the closed-shell channel is the identity irrep `0` (three facts, `decide`). -/
noncomputable def Ih.msysO := (MQTab.toMTable Ih.facts).msysO ⟨0, by decide⟩ (by decide) (by decide) (by decide)

/-- `Ih` with spin. -/
noncomputable def Ih.sysSpinO := (MQTab.toMTable Ih.facts).sysSpinO ⟨0, by decide⟩ (by decide) (by decide) (by decide)

/-- `C2vStar`: the closed-shell channel is the identity irrep `0` (three facts, `decide`). -/
noncomputable def C2vStar.msysO := (MTQTab.toTMTable C2vStar.facts).msysO ⟨0, by decide⟩ (by decide) (by decide) (by decide)

/-- `C2vStar` with spin. -/
noncomputable def C2vStar.sysSpinO := (MTQTab.toTMTable C2vStar.facts).sysSpinO ⟨0, by decide⟩ (by decide) (by decide) (by decide)

/-- `D2Star`: the closed-shell channel is the identity irrep `0` (three facts, `decide`). -/
noncomputable def D2Star.msysO := (MTQTab.toTMTable D2Star.facts).msysO ⟨0, by decide⟩ (by decide) (by decide) (by decide)

/-- `D2Star` with spin. -/
noncomputable def D2Star.sysSpinO := (MTQTab.toTMTable D2Star.facts).sysSpinO ⟨0, by decide⟩ (by decide) (by decide) (by decide)

/-- `C4vStar`: the closed-shell channel is the identity irrep `0` (three facts, `decide`). -/
noncomputable def C4vStar.msysO := (MTQTab.toTMTable C4vStar.facts).msysO ⟨0, by decide⟩ (by decide) (by decide) (by decide)

/-- `C4vStar` with spin. -/
noncomputable def C4vStar.sysSpinO := (MTQTab.toTMTable C4vStar.facts).sysSpinO ⟨0, by decide⟩ (by decide) (by decide) (by decide)

/-- `D2dStar`: the closed-shell channel is the identity irrep `0` (three facts, `decide`). -/
noncomputable def D2dStar.msysO := (MTQTab.toTMTable D2dStar.facts).msysO ⟨0, by decide⟩ (by decide) (by decide) (by decide)

/-- `D2dStar` with spin. -/
noncomputable def D2dStar.sysSpinO := (MTQTab.toTMTable D2dStar.facts).sysSpinO ⟨0, by decide⟩ (by decide) (by decide) (by decide)

/-- `C6vStar`: the closed-shell channel is the identity irrep `0` (three facts, `decide`). -/
noncomputable def C6vStar.msysO := (MTQTab.toTMTable C6vStar.facts).msysO ⟨0, by decide⟩ (by decide) (by decide) (by decide)

/-- `C6vStar` with spin. -/
noncomputable def C6vStar.sysSpinO := (MTQTab.toTMTable C6vStar.facts).sysSpinO ⟨0, by decide⟩ (by decide) (by decide) (by decide)

/-- `D3hStar`: the closed-shell channel is the identity irrep `0` (three facts, `decide`). -/
noncomputable def D3hStar.msysO := (MTQTab.toTMTable D3hStar.facts).msysO ⟨0, by decide⟩ (by decide) (by decide) (by decide)

/-- `D3hStar` with spin. -/
noncomputable def D3hStar.sysSpinO := (MTQTab.toTMTable D3hStar.facts).sysSpinO ⟨0, by decide⟩ (by decide) (by decide) (by decide)

/-- `D6Star`: the closed-shell channel is the identity irrep `0` (three facts, `decide`). -/
noncomputable def D6Star.msysO := (MTQTab.toTMTable D6Star.facts).msysO ⟨0, by decide⟩ (by decide) (by decide) (by decide)

/-- `D6Star` with spin. -/
noncomputable def D6Star.sysSpinO := (MTQTab.toTMTable D6Star.facts).sysSpinO ⟨0, by decide⟩ (by decide) (by decide) (by decide)

/-- `D2hStar`: the closed-shell channel is the identity irrep `0` (three facts, `decide`). -/
noncomputable def D2hStar.msysO := (MTQTab.toTMTable D2hStar.facts).msysO ⟨0, by decide⟩ (by decide) (by decide) (by decide)

/-- `D2hStar` with spin. -/
noncomputable def D2hStar.sysSpinO := (MTQTab.toTMTable D2hStar.facts).sysSpinO ⟨0, by decide⟩ (by decide) (by decide) (by decide)

/-- `D4hStar`: the closed-shell channel is the identity irrep `0` (three facts, `decide`). -/
noncomputable def D4hStar.msysO := (MTQTab.toTMTable D4hStar.facts).msysO ⟨0, by decide⟩ (by decide) (by decide) (by decide)

/-- `D4hStar` with spin. -/
noncomputable def D4hStar.sysSpinO := (MTQTab.toTMTable D4hStar.facts).sysSpinO ⟨0, by decide⟩ (by decide) (by decide) (by decide)

set_option maxRecDepth 8000 in
/-- `D6hStar`: the closed-shell channel is the identity irrep `0` (three facts, `decide`). -/
noncomputable def D6hStar.msysO := (MTQTab.toTMTable D6hStar.facts).msysO ⟨0, by decide⟩ (by decide) (by decide) (by decide)

set_option maxRecDepth 8000 in
/-- `D6hStar` with spin. -/
noncomputable def D6hStar.sysSpinO := (MTQTab.toTMTable D6hStar.facts).sysSpinO ⟨0, by decide⟩ (by decide) (by decide) (by decide)

/-- `OStar`: the closed-shell channel is the identity irrep `0` (three facts, `decide`). -/
noncomputable def OStar.msysO := (MTQTab.toTMTable OStar.facts).msysO ⟨0, by decide⟩ (by decide) (by decide) (by decide)

/-- `OStar` with spin. -/
noncomputable def OStar.sysSpinO := (MTQTab.toTMTable OStar.facts).sysSpinO ⟨0, by decide⟩ (by decide) (by decide) (by decide)

/-- `TdStar`: the closed-shell channel is the identity irrep `0` (three facts, `decide`). -/
noncomputable def TdStar.msysO := (MTQTab.toTMTable TdStar.facts).msysO ⟨0, by decide⟩ (by decide) (by decide) (by decide)

/-- `TdStar` with spin. -/
noncomputable def TdStar.sysSpinO := (MTQTab.toTMTable TdStar.facts).sysSpinO ⟨0, by decide⟩ (by decide) (by decide) (by decide)

set_option maxRecDepth 8000 in
/-- `OhStar`: the closed-shell channel is the identity irrep `0` (three facts, `decide`). -/
noncomputable def OhStar.msysO := (MTQTab.toTMTable OhStar.facts).msysO ⟨0, by decide⟩ (by decide) (by decide) (by decide)

set_option maxRecDepth 8000 in
/-- `OhStar` with spin. -/
noncomputable def OhStar.sysSpinO := (MTQTab.toTMTable OhStar.facts).sysSpinO ⟨0, by decide⟩ (by decide) (by decide) (by decide)

end TabSys
