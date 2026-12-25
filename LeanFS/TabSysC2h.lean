import LeanFS.TabSysQ
import LeanFS.TabSysSpin
import LeanFS.TabC2hRep

/-!
# The table `C2h.json` is a system of couplings (hexpr R19 (c), the bridge)

Written by `tools/gen_lean_tabsys.py`. The certificates `TabC2hRep` (the homomorphism, a faithful family of
irreps) and the checks of `TabSysQ`, run here by the kernel on the data `TabC2hData`, make the table a
`TabSys.QTab` with all its facts; so `Table.sys` gives a `Sys` whose channels are the irreps Ag, Bg, Au, Bu of `C2h`
with time reversal, and whose couplings are the matrices of the table.

* `table` : the data; `facts` : what the certificates and the checks prove;
* **`sys`** : the `Sys` of the table; **`sysSpin`** : the `Sys` of `C2h × SU(2)`.
-/

namespace TabSys.C2h

open TabCertQ TabCertQ.C2h

/-- The dimensions of Ag, Bg, Au, Bu. -/
def d : Fin 4 → ℕ := ![1, 1, 1, 1]

/-- The irreps, times `1`. -/
def r : ∀ x : Fin 4, Fin 4 → MV (d x) (d x)
  | 0 => r0
  | 1 => r1
  | 2 => r2
  | 3 => r3

/-- The channels of `x ⊗ y`. -/
def m (x y z : Fin 4) : Bool :=
  [(0, 0, 0), (0, 1, 1), (0, 2, 2), (0, 3, 3), (1, 0, 1), (1, 1, 0), (1, 2, 3), (1, 3, 2), (2, 0, 2), (2, 1, 3), (2, 2, 0), (2, 3, 1), (3, 0, 3), (3, 1, 2), (3, 2, 1), (3, 3, 0)].contains (x.val, y.val, z.val)

/-- The couplings, times `1`; zero off the channels. -/
def c : ∀ x y z : Fin 4, MV (d x * d y) (d z)
  | 0, 0, 0 => c0_0_0
  | 0, 1, 1 => c0_1_1
  | 0, 2, 2 => c0_2_2
  | 0, 3, 3 => c0_3_3
  | 1, 0, 1 => c1_0_1
  | 1, 1, 0 => c1_1_0
  | 1, 2, 3 => c1_2_3
  | 1, 3, 2 => c1_3_2
  | 2, 0, 2 => c2_0_2
  | 2, 1, 3 => c2_1_3
  | 2, 2, 0 => c2_2_0
  | 2, 3, 1 => c2_3_1
  | 3, 0, 3 => c3_0_3
  | 3, 1, 2 => c3_1_2
  | 3, 2, 1 => c3_2_1
  | 3, 3, 0 => c3_3_0
  | _, _, _ => fun _ _ => V.z

/-- The inverses. -/
def inv (g : Fin 4) : Fin 4 := (List.finRange 4).find? (fun h => mul h g = gE) |>.getD gE

/-- **The table `C2h`.** -/
def table : QTab where
  N := 4
  mul := mul
  e := gE
  inv := inv
  n := 4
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
  change Fin 4 at y; change Fin 4 at z
  fin_cases y <;> fin_cases z
  · intro _ g; have hc := QTab.CGP.mk ((cg_0_0_0).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_0_1_1).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_0_2_2).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_0_3_3).1 g); exact hc

/-- The couplings of `Bg ⊗ y` intertwine (`cg_1_<y>_<z>` of the certificate). -/
theorem cg1 : ∀ y z : Fin table.n, table.m ⟨1, by decide⟩ y z = true → ∀ g,
    QTab.CGP (Mof (table.r ⟨1, by decide⟩ g)) (Mof (table.r y g)) (Mof (table.c ⟨1, by decide⟩ y z))
      (Mof (table.r z g)) table.s := by
  intro y z
  change Fin 4 at y; change Fin 4 at z
  fin_cases y <;> fin_cases z
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_1_0_1).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_1_1_0).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_1_2_3).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_1_3_2).1 g); exact hc
  · exact fun hm => absurd hm (by decide)

/-- The couplings of `Au ⊗ y` intertwine (`cg_2_<y>_<z>` of the certificate). -/
theorem cg2 : ∀ y z : Fin table.n, table.m ⟨2, by decide⟩ y z = true → ∀ g,
    QTab.CGP (Mof (table.r ⟨2, by decide⟩ g)) (Mof (table.r y g)) (Mof (table.c ⟨2, by decide⟩ y z))
      (Mof (table.r z g)) table.s := by
  intro y z
  change Fin 4 at y; change Fin 4 at z
  fin_cases y <;> fin_cases z
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_2_0_2).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_2_1_3).1 g); exact hc
  · intro _ g; have hc := QTab.CGP.mk ((cg_2_2_0).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_2_3_1).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)

/-- The couplings of `Bu ⊗ y` intertwine (`cg_3_<y>_<z>` of the certificate). -/
theorem cg3 : ∀ y z : Fin table.n, table.m ⟨3, by decide⟩ y z = true → ∀ g,
    QTab.CGP (Mof (table.r ⟨3, by decide⟩ g)) (Mof (table.r y g)) (Mof (table.c ⟨3, by decide⟩ y z))
      (Mof (table.r z g)) table.s := by
  intro y z
  change Fin 4 at y; change Fin 4 at z
  fin_cases y <;> fin_cases z
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_3_0_3).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_3_1_2).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_3_2_1).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · intro _ g; have hc := QTab.CGP.mk ((cg_3_3_0).1 g); exact hc
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)
  · exact fun hm => absurd hm (by decide)

/-- **What the certificates and the checks prove.** -/
theorem facts : table.Facts where
  s_ne := by decide
  hom x g h := by
    change Fin 4 at x
    fin_cases x
    exacts [(rep_0 g h).1, (rep_1 g h).1, (rep_2 g h).1, (rep_3 g h).1]
  faith g h hx := faithful g h (hx (1 : Fin 4)) (hx (2 : Fin 4))
  unit x g := by
    change Fin 4 at x
    fin_cases x
    exacts [(rep_0 g g).2, (rep_1 g g).2, (rep_2 g g).2, (rep_3 g g).2]
  cg x y z := by
    change Fin 4 at x
    fin_cases x
    exacts [cg0 y z, cg1 y z, cg2 y z, cg3 y z]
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

/-- **The `Sys` of the table `C2h`**, with time reversal: the theorems on shells, CSFs and chains hold for it. -/
noncomputable def sys : Sys (QTab.toTable facts).τ (QTab.toTable facts).L := QTab.sys facts

/-- **The `Sys` of `C2h × SU(2)`**: channels `(x, 2S)`, couplings the products of those of the table and of
SU(2). -/
noncomputable def sysSpin := (QTab.toTable facts).sysSpin

end TabSys.C2h
