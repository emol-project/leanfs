import LeanFS.MSysOuter
import LeanFS.TabSysI
import LeanFS.TabSysIh
import LeanFS.TabSysC2vStar
import LeanFS.TabSysD2Star
import LeanFS.TabSysC4vStar
import LeanFS.TabSysD2dStar
import LeanFS.TabSysC6vStar
import LeanFS.TabSysD3hStar
import LeanFS.TabSysD6Star
import LeanFS.TabSysD2hStar
import LeanFS.TabSysD4hStar
import LeanFS.TabSysD6hStar
import LeanFS.TabSysOStar
import LeanFS.TabSysTdStar
import LeanFS.TabSysOhStar

/-!
# The tables with multiplicity times spin (relativistic stage, step 3)

`I`, `Ih` (`TabSys.MTable.sysSpin`, `G × SU(2)`) and the 13 double groups whose irreps all have a
time-reversal matrix (`TabSys.TMTable.sysSpin`, `G* × SU(2)`, with `T² = ±1` channel by channel) as an
`MSys`: the theorems on shells, CSFs and chains with copy labels (`MShellStep`, `MShellReal`) hold for them.
A hand-written module over the generated ones (`tools/gen_lean_tabsys.py`), so that these need not be rebuilt.
-/

/-- **The `MSys` of `I × SU(2)`**: channels `(x, 2S)`, copies the pairs of copies. -/
noncomputable def TabSys.I.sysSpin := (TabSys.MQTab.toMTable TabSys.I.facts).sysSpin

/-- **The `MSys` of `Ih × SU(2)`**: channels `(x, 2S)`, copies the pairs of copies. -/
noncomputable def TabSys.Ih.sysSpin := (TabSys.MQTab.toMTable TabSys.Ih.facts).sysSpin

/-- **The `MSys` of `C2v* × SU(2)`**: channels `(x, 2S)`, copies the pairs of copies. -/
noncomputable def TabSys.C2vStar.sysSpin := (TabSys.MTQTab.toTMTable TabSys.C2vStar.facts).sysSpin

/-- **The `MSys` of `D2* × SU(2)`**: channels `(x, 2S)`, copies the pairs of copies. -/
noncomputable def TabSys.D2Star.sysSpin := (TabSys.MTQTab.toTMTable TabSys.D2Star.facts).sysSpin

/-- **The `MSys` of `C4v* × SU(2)`**: channels `(x, 2S)`, copies the pairs of copies. -/
noncomputable def TabSys.C4vStar.sysSpin := (TabSys.MTQTab.toTMTable TabSys.C4vStar.facts).sysSpin

/-- **The `MSys` of `D2d* × SU(2)`**: channels `(x, 2S)`, copies the pairs of copies. -/
noncomputable def TabSys.D2dStar.sysSpin := (TabSys.MTQTab.toTMTable TabSys.D2dStar.facts).sysSpin

/-- **The `MSys` of `C6v* × SU(2)`**: channels `(x, 2S)`, copies the pairs of copies. -/
noncomputable def TabSys.C6vStar.sysSpin := (TabSys.MTQTab.toTMTable TabSys.C6vStar.facts).sysSpin

/-- **The `MSys` of `D3h* × SU(2)`**: channels `(x, 2S)`, copies the pairs of copies. -/
noncomputable def TabSys.D3hStar.sysSpin := (TabSys.MTQTab.toTMTable TabSys.D3hStar.facts).sysSpin

/-- **The `MSys` of `D6* × SU(2)`**: channels `(x, 2S)`, copies the pairs of copies. -/
noncomputable def TabSys.D6Star.sysSpin := (TabSys.MTQTab.toTMTable TabSys.D6Star.facts).sysSpin

/-- **The `MSys` of `D2h* × SU(2)`**: channels `(x, 2S)`, copies the pairs of copies. -/
noncomputable def TabSys.D2hStar.sysSpin := (TabSys.MTQTab.toTMTable TabSys.D2hStar.facts).sysSpin

/-- **The `MSys` of `D4h* × SU(2)`**: channels `(x, 2S)`, copies the pairs of copies. -/
noncomputable def TabSys.D4hStar.sysSpin := (TabSys.MTQTab.toTMTable TabSys.D4hStar.facts).sysSpin

/-- **The `MSys` of `D6h* × SU(2)`**: channels `(x, 2S)`, copies the pairs of copies. -/
noncomputable def TabSys.D6hStar.sysSpin := (TabSys.MTQTab.toTMTable TabSys.D6hStar.facts).sysSpin

/-- **The `MSys` of `O* × SU(2)`**: channels `(x, 2S)`, copies the pairs of copies. -/
noncomputable def TabSys.OStar.sysSpin := (TabSys.MTQTab.toTMTable TabSys.OStar.facts).sysSpin

/-- **The `MSys` of `Td* × SU(2)`**: channels `(x, 2S)`, copies the pairs of copies. -/
noncomputable def TabSys.TdStar.sysSpin := (TabSys.MTQTab.toTMTable TabSys.TdStar.facts).sysSpin

/-- **The `MSys` of `Oh* × SU(2)`**: channels `(x, 2S)`, copies the pairs of copies. -/
noncomputable def TabSys.OhStar.sysSpin := (TabSys.MTQTab.toTMTable TabSys.OhStar.facts).sysSpin
