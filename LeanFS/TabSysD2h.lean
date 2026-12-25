import LeanFS.TabSysQ
import LeanFS.TabSysSpin
import LeanFS.TabD2hRep
import LeanFS.TabSysC6v

/-!
# The table `D2h.json` is a system of couplings (hexpr R19 (c), the bridge)

Written by `tools/gen_lean_tabsys.py`. The certificates `TabD2hRep` (the homomorphism, a faithful family of
irreps) and the checks of `TabSysQ`, run here by the kernel on the data `TabD2hData`, make the table a
`TabSys.QTab` with all its facts; so `Table.sys` gives a `Sys` whose channels are the irreps Ag, B1g, B3g, B2g, Au, B1u, B3u, B2u of `D2h`
with time reversal, and whose couplings are the matrices of the table.
(It imports `TabSysC6v` only so that the heavy modules are built one after another.)

* `table` : the data; `facts` : what the certificates and the checks prove;
* **`sys`** : the `Sys` of the table; **`sysSpin`** : the `Sys` of `D2h × SU(2)`.
-/

namespace TabSys.D2h

open TabCertQ TabCertQ.D2h

/-- The dimensions of Ag, B1g, B3g, B2g, Au, B1u, B3u, B2u. -/
def d : Fin 8 → ℕ := ![1, 1, 1, 1, 1, 1, 1, 1]

/-- The irreps, times `1`. -/
def r : ∀ x : Fin 8, Fin 8 → MV (d x) (d x)
  | 0 => r0
  | 1 => r1
  | 2 => r2
  | 3 => r3
  | 4 => r4
  | 5 => r5
  | 6 => r6
  | 7 => r7

/-- The channels of `x ⊗ y`. -/
def m (x y z : Fin 8) : Bool :=
  [(0, 0, 0), (0, 1, 1), (0, 2, 2), (0, 3, 3), (0, 4, 4), (0, 5, 5), (0, 6, 6), (0, 7, 7), (1, 0, 1), (1, 1, 0), (1, 2, 3), (1, 3, 2), (1, 4, 5), (1, 5, 4), (1, 6, 7), (1, 7, 6), (2, 0, 2), (2, 1, 3), (2, 2, 0), (2, 3, 1), (2, 4, 6), (2, 5, 7), (2, 6, 4), (2, 7, 5), (3, 0, 3), (3, 1, 2), (3, 2, 1), (3, 3, 0), (3, 4, 7), (3, 5, 6), (3, 6, 5), (3, 7, 4), (4, 0, 4), (4, 1, 5), (4, 2, 6), (4, 3, 7), (4, 4, 0), (4, 5, 1), (4, 6, 2), (4, 7, 3), (5, 0, 5), (5, 1, 4), (5, 2, 7), (5, 3, 6), (5, 4, 1), (5, 5, 0), (5, 6, 3), (5, 7, 2), (6, 0, 6), (6, 1, 7), (6, 2, 4), (6, 3, 5), (6, 4, 2), (6, 5, 3), (6, 6, 0), (6, 7, 1), (7, 0, 7), (7, 1, 6), (7, 2, 5), (7, 3, 4), (7, 4, 3), (7, 5, 2), (7, 6, 1), (7, 7, 0)].contains (x.val, y.val, z.val)

/-- The couplings, times `1`; zero off the channels. -/
def c : ∀ x y z : Fin 8, MV (d x * d y) (d z)
  | 0, 0, 0 => c0_0_0
  | 0, 1, 1 => c0_1_1
  | 0, 2, 2 => c0_2_2
  | 0, 3, 3 => c0_3_3
  | 0, 4, 4 => c0_4_4
  | 0, 5, 5 => c0_5_5
  | 0, 6, 6 => c0_6_6
  | 0, 7, 7 => c0_7_7
  | 1, 0, 1 => c1_0_1
  | 1, 1, 0 => c1_1_0
  | 1, 2, 3 => c1_2_3
  | 1, 3, 2 => c1_3_2
  | 1, 4, 5 => c1_4_5
  | 1, 5, 4 => c1_5_4
  | 1, 6, 7 => c1_6_7
  | 1, 7, 6 => c1_7_6
  | 2, 0, 2 => c2_0_2
  | 2, 1, 3 => c2_1_3
  | 2, 2, 0 => c2_2_0
  | 2, 3, 1 => c2_3_1
  | 2, 4, 6 => c2_4_6
  | 2, 5, 7 => c2_5_7
  | 2, 6, 4 => c2_6_4
  | 2, 7, 5 => c2_7_5
  | 3, 0, 3 => c3_0_3
  | 3, 1, 2 => c3_1_2
  | 3, 2, 1 => c3_2_1
  | 3, 3, 0 => c3_3_0
  | 3, 4, 7 => c3_4_7
  | 3, 5, 6 => c3_5_6
  | 3, 6, 5 => c3_6_5
  | 3, 7, 4 => c3_7_4
  | 4, 0, 4 => c4_0_4
  | 4, 1, 5 => c4_1_5
  | 4, 2, 6 => c4_2_6
  | 4, 3, 7 => c4_3_7
  | 4, 4, 0 => c4_4_0
  | 4, 5, 1 => c4_5_1
  | 4, 6, 2 => c4_6_2
  | 4, 7, 3 => c4_7_3
  | 5, 0, 5 => c5_0_5
  | 5, 1, 4 => c5_1_4
  | 5, 2, 7 => c5_2_7
  | 5, 3, 6 => c5_3_6
  | 5, 4, 1 => c5_4_1
  | 5, 5, 0 => c5_5_0
  | 5, 6, 3 => c5_6_3
  | 5, 7, 2 => c5_7_2
  | 6, 0, 6 => c6_0_6
  | 6, 1, 7 => c6_1_7
  | 6, 2, 4 => c6_2_4
  | 6, 3, 5 => c6_3_5
  | 6, 4, 2 => c6_4_2
  | 6, 5, 3 => c6_5_3
  | 6, 6, 0 => c6_6_0
  | 6, 7, 1 => c6_7_1
  | 7, 0, 7 => c7_0_7
  | 7, 1, 6 => c7_1_6
  | 7, 2, 5 => c7_2_5
  | 7, 3, 4 => c7_3_4
  | 7, 4, 3 => c7_4_3
  | 7, 5, 2 => c7_5_2
  | 7, 6, 1 => c7_6_1
  | 7, 7, 0 => c7_7_0
  | _, _, _ => fun _ _ => V.z

/-- The inverses. -/
def inv (g : Fin 8) : Fin 8 := (List.finRange 8).find? (fun h => mul h g = gE) |>.getD gE

/-- **The table `D2h`.** -/
def table : QTab where
  N := 8
  mul := mul
  e := gE
  inv := inv
  n := 8
  d := d
  s := 1
  r := r
  m := m
  c := c
  o := 0

theorem one_ok : table.oneCheck = true := by decide +kernel
theorem inv_ok : table.invCheck = true := by decide +kernel
theorem id_ok : table.idCheck = true := by decide +kernel
theorem real_ok : table.realCheck = true := by decide +kernel
theorem burn_ok : table.burnCheck = true := by decide +kernel
theorem chi_ok : table.chiCheckQ = true := by decide +kernel
theorem cgReal_ok : table.cgRealCheck = true := by decide +kernel
theorem iso_ok : table.isoCheck = true := by decide +kernel
theorem lab_ok : table.labCheck = true := by decide +kernel
theorem dim_ok : table.dimCheck = true := by decide +kernel

/-- The couplings of `Ag ⊗ y` intertwine (`cg_0_<y>_<z>` of the certificate). -/
theorem cg0 : ∀ y z : Fin table.n, table.m ⟨0, by decide⟩ y z = true → ∀ g,
    QTab.CGP (Mof (table.r ⟨0, by decide⟩ g)) (Mof (table.r y g)) (Mof (table.c ⟨0, by decide⟩ y z))
      (Mof (table.r z g)) table.s := by
  intro y z
  change Fin 8 at y; change Fin 8 at z
  fin_cases y <;> fin_cases z
  · intro _ g; have hc := QTab.CGP.mk ((cg_0_0_0).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_0_1_1).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_0_2_2).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_0_3_3).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_0_4_4).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_0_5_5).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_0_6_6).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_0_7_7).1 g); exact hc

/-- The couplings of `B1g ⊗ y` intertwine (`cg_1_<y>_<z>` of the certificate). -/
theorem cg1 : ∀ y z : Fin table.n, table.m ⟨1, by decide⟩ y z = true → ∀ g,
    QTab.CGP (Mof (table.r ⟨1, by decide⟩ g)) (Mof (table.r y g)) (Mof (table.c ⟨1, by decide⟩ y z))
      (Mof (table.r z g)) table.s := by
  intro y z
  change Fin 8 at y; change Fin 8 at z
  fin_cases y <;> fin_cases z
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_1_0_1).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_1_1_0).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_1_2_3).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_1_3_2).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_1_4_5).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_1_5_4).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_1_6_7).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_1_7_6).1 g); exact hc
  · exact fun hm => absurd hm (by decide)

/-- The couplings of `B3g ⊗ y` intertwine (`cg_2_<y>_<z>` of the certificate). -/
theorem cg2 : ∀ y z : Fin table.n, table.m ⟨2, by decide⟩ y z = true → ∀ g,
    QTab.CGP (Mof (table.r ⟨2, by decide⟩ g)) (Mof (table.r y g)) (Mof (table.c ⟨2, by decide⟩ y z))
      (Mof (table.r z g)) table.s := by
  intro y z
  change Fin 8 at y; change Fin 8 at z
  fin_cases y <;> fin_cases z
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_2_0_2).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_2_1_3).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_2_2_0).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_2_3_1).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_2_4_6).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_2_5_7).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_2_6_4).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_2_7_5).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)

/-- The couplings of `B2g ⊗ y` intertwine (`cg_3_<y>_<z>` of the certificate). -/
theorem cg3 : ∀ y z : Fin table.n, table.m ⟨3, by decide⟩ y z = true → ∀ g,
    QTab.CGP (Mof (table.r ⟨3, by decide⟩ g)) (Mof (table.r y g)) (Mof (table.c ⟨3, by decide⟩ y z))
      (Mof (table.r z g)) table.s := by
  intro y z
  change Fin 8 at y; change Fin 8 at z
  fin_cases y <;> fin_cases z
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_3_0_3).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_3_1_2).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_3_2_1).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_3_3_0).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_3_4_7).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_3_5_6).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_3_6_5).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_3_7_4).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)

/-- The couplings of `Au ⊗ y` intertwine (`cg_4_<y>_<z>` of the certificate). -/
theorem cg4 : ∀ y z : Fin table.n, table.m ⟨4, by decide⟩ y z = true → ∀ g,
    QTab.CGP (Mof (table.r ⟨4, by decide⟩ g)) (Mof (table.r y g)) (Mof (table.c ⟨4, by decide⟩ y z))
      (Mof (table.r z g)) table.s := by
  intro y z
  change Fin 8 at y; change Fin 8 at z
  fin_cases y <;> fin_cases z
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_4_0_4).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_4_1_5).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_4_2_6).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_4_3_7).1 g); exact hc
  · intro _ g; have hc := QTab.CGP.mk ((cg_4_4_0).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_4_5_1).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_4_6_2).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_4_7_3).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)

/-- The couplings of `B1u ⊗ y` intertwine (`cg_5_<y>_<z>` of the certificate). -/
theorem cg5 : ∀ y z : Fin table.n, table.m ⟨5, by decide⟩ y z = true → ∀ g,
    QTab.CGP (Mof (table.r ⟨5, by decide⟩ g)) (Mof (table.r y g)) (Mof (table.c ⟨5, by decide⟩ y z))
      (Mof (table.r z g)) table.s := by
  intro y z
  change Fin 8 at y; change Fin 8 at z
  fin_cases y <;> fin_cases z
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_5_0_5).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_5_1_4).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_5_2_7).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_5_3_6).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_5_4_1).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_5_5_0).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_5_6_3).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_5_7_2).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)

/-- The couplings of `B3u ⊗ y` intertwine (`cg_6_<y>_<z>` of the certificate). -/
theorem cg6 : ∀ y z : Fin table.n, table.m ⟨6, by decide⟩ y z = true → ∀ g,
    QTab.CGP (Mof (table.r ⟨6, by decide⟩ g)) (Mof (table.r y g)) (Mof (table.c ⟨6, by decide⟩ y z))
      (Mof (table.r z g)) table.s := by
  intro y z
  change Fin 8 at y; change Fin 8 at z
  fin_cases y <;> fin_cases z
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_6_0_6).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_6_1_7).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_6_2_4).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_6_3_5).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_6_4_2).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_6_5_3).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_6_6_0).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_6_7_1).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)

/-- The couplings of `B2u ⊗ y` intertwine (`cg_7_<y>_<z>` of the certificate). -/
theorem cg7 : ∀ y z : Fin table.n, table.m ⟨7, by decide⟩ y z = true → ∀ g,
    QTab.CGP (Mof (table.r ⟨7, by decide⟩ g)) (Mof (table.r y g)) (Mof (table.c ⟨7, by decide⟩ y z))
      (Mof (table.r z g)) table.s := by
  intro y z
  change Fin 8 at y; change Fin 8 at z
  fin_cases y <;> fin_cases z
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_7_0_7).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_7_1_6).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_7_2_5).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_7_3_4).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_7_4_3).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_7_5_2).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_7_6_1).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_7_7_0).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)

/-- **What the certificates and the checks prove.** -/
theorem facts : table.Facts where
  s_ne := by decide
  hom x g h := by
    change Fin 8 at x
    fin_cases x
    exacts [(rep_0 g h).1, (rep_1 g h).1, (rep_2 g h).1, (rep_3 g h).1, (rep_4 g h).1, (rep_5 g h).1, (rep_6 g h).1, (rep_7 g h).1]
  faith g h hx := faithful g h (hx (1 : Fin 8)) (hx (2 : Fin 8)) (hx (4 : Fin 8))
  unit x g := by
    change Fin 8 at x
    fin_cases x
    exacts [(rep_0 g g).2, (rep_1 g g).2, (rep_2 g g).2, (rep_3 g g).2, (rep_4 g g).2, (rep_5 g g).2, (rep_6 g g).2, (rep_7 g g).2]
  cg x y z := by
    change Fin 8 at x
    fin_cases x
    exacts [cg0 y z, cg1 y z, cg2 y z, cg3 y z, cg4 y z, cg5 y z, cg6 y z, cg7 y z]
  one := one_ok
  inv := inv_ok
  id := id_ok
  real := real_ok
  burn := burn_ok
  chi := chi_ok
  cgReal := cgReal_ok
  iso := iso_ok
  lab := lab_ok
  dim := dim_ok

/-- **The `Sys` of the table `D2h`**, with time reversal: the theorems on shells, CSFs and chains hold for it. -/
noncomputable def sys : Sys (QTab.toTable facts).τ (QTab.toTable facts).L := QTab.sys facts

/-- **The `Sys` of `D2h × SU(2)`**: channels `(x, 2S)`, couplings the products of those of the table and of
SU(2). -/
noncomputable def sysSpin := (QTab.toTable facts).sysSpin

end TabSys.D2h
