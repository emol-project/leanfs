import LeanFS.TabSysD6hStarCg6

/-!
# The double group `D6h_double.json` with time reversal is a system of couplings (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`. The certificates `TabD6hStarRep` (the homomorphism, a faithful family of
irreps), the theorems `cg_<x>_<y>_<z>` (one conjunct per copy) and the checks of `TabSysTimeQ`, run by the kernel
here and in `TabSysD6hStarBurn<k>`, `TabSysD6hStarRow<k>` on the data `TabSysD6hStarTab`, make the table a `TabSys.MTQTab` with
all its facts;
so `TMTable.msys` gives an `MSys` (`D = ℝ`) whose channels are the irreps A1g, A2g, E1g, E2g, B1g, B2g, E1/2g, E3/2g, E5/2g, A1u, A2u, E1u, E2u, B1u, B2u, E1/2u, E3/2u, E5/2u of `D6h*` with time reversal
`v ↦ A v̄` (the matrices `T` of the table), and whose couplings are the matrices of the table, in real form.

* `facts` : what the certificates and the checks prove;
* **`msys`** : the `MSys` of the table.
-/

namespace TabSys.D6hStar

open TabCertQ TabCertQ.D6hStar

/-- `tcommCheck`, from the rows. -/
theorem tcomm_ok : table.tcommCheck = true := table.tcomm_of_rows fun x => by
  change Fin 18 at x
  fin_cases x
  exacts [tcomm_0, tcomm_1, tcomm_2, tcomm_3, tcomm_4, tcomm_5, tcomm_6, tcomm_7, tcomm_8, tcomm_9, tcomm_10, tcomm_11, tcomm_12, tcomm_13, tcomm_14, tcomm_15, tcomm_16, tcomm_17]

/-- `cgTCheck`, from the rows. -/
theorem cgT_ok : table.cgTCheck = true := table.cgT_of_rows fun x => by
  change Fin 18 at x
  fin_cases x
  exacts [cgT_0, cgT_1, cgT_2, cgT_3, cgT_4, cgT_5, cgT_6, cgT_7, cgT_8, cgT_9, cgT_10, cgT_11, cgT_12, cgT_13, cgT_14, cgT_15, cgT_16, cgT_17]

/-- `isoCheck`, from the rows. -/
theorem iso_ok : table.isoCheck = true := MQTab.iso_of_rows (Q := table.toMQTab) fun x => by
  change Fin 18 at x
  fin_cases x
  exacts [iso_0, iso_1, iso_2, iso_3, iso_4, iso_5, iso_6, iso_7, iso_8, iso_9, iso_10, iso_11, iso_12, iso_13, iso_14, iso_15, iso_16, iso_17]

/-- `nuCheck`, from the rows. -/
theorem nu_ok : table.nuCheck = true := MQTab.nu_of_rows (Q := table.toMQTab) fun x => by
  change Fin 18 at x
  fin_cases x
  exacts [nu_0, nu_1, nu_2, nu_3, nu_4, nu_5, nu_6, nu_7, nu_8, nu_9, nu_10, nu_11, nu_12, nu_13, nu_14, nu_15, nu_16, nu_17]

/-- `dimCheck`, from the rows. -/
theorem dim_ok : table.dimCheck = true := MQTab.dim_of_rows (Q := table.toMQTab) fun x => by
  change Fin 18 at x
  fin_cases x
  exacts [dim_0, dim_1, dim_2, dim_3, dim_4, dim_5, dim_6, dim_7, dim_8, dim_9, dim_10, dim_11, dim_12, dim_13, dim_14, dim_15, dim_16, dim_17]

theorem burnR0 : ∀ i, table.burnRow ⟨0, by decide⟩ i = true := by
  intro i
  change Fin 1 at i
  fin_cases i
  exacts [burn_0_0]

theorem burnR1 : ∀ i, table.burnRow ⟨1, by decide⟩ i = true := by
  intro i
  change Fin 1 at i
  fin_cases i
  exacts [burn_1_0]

theorem burnR2 : ∀ i, table.burnRow ⟨2, by decide⟩ i = true := by
  intro i
  change Fin 2 at i
  fin_cases i
  exacts [burn_2_0, burn_2_1]

theorem burnR3 : ∀ i, table.burnRow ⟨3, by decide⟩ i = true := by
  intro i
  change Fin 2 at i
  fin_cases i
  exacts [burn_3_0, burn_3_1]

theorem burnR4 : ∀ i, table.burnRow ⟨4, by decide⟩ i = true := by
  intro i
  change Fin 1 at i
  fin_cases i
  exacts [burn_4_0]

theorem burnR5 : ∀ i, table.burnRow ⟨5, by decide⟩ i = true := by
  intro i
  change Fin 1 at i
  fin_cases i
  exacts [burn_5_0]

theorem burnR6 : ∀ i, table.burnRow ⟨6, by decide⟩ i = true := by
  intro i
  change Fin 2 at i
  fin_cases i
  exacts [burn_6_0, burn_6_1]

theorem burnR7 : ∀ i, table.burnRow ⟨7, by decide⟩ i = true := by
  intro i
  change Fin 2 at i
  fin_cases i
  exacts [burn_7_0, burn_7_1]

theorem burnR8 : ∀ i, table.burnRow ⟨8, by decide⟩ i = true := by
  intro i
  change Fin 2 at i
  fin_cases i
  exacts [burn_8_0, burn_8_1]

theorem burnR9 : ∀ i, table.burnRow ⟨9, by decide⟩ i = true := by
  intro i
  change Fin 1 at i
  fin_cases i
  exacts [burn_9_0]

theorem burnR10 : ∀ i, table.burnRow ⟨10, by decide⟩ i = true := by
  intro i
  change Fin 1 at i
  fin_cases i
  exacts [burn_10_0]

theorem burnR11 : ∀ i, table.burnRow ⟨11, by decide⟩ i = true := by
  intro i
  change Fin 2 at i
  fin_cases i
  exacts [burn_11_0, burn_11_1]

theorem burnR12 : ∀ i, table.burnRow ⟨12, by decide⟩ i = true := by
  intro i
  change Fin 2 at i
  fin_cases i
  exacts [burn_12_0, burn_12_1]

theorem burnR13 : ∀ i, table.burnRow ⟨13, by decide⟩ i = true := by
  intro i
  change Fin 1 at i
  fin_cases i
  exacts [burn_13_0]

theorem burnR14 : ∀ i, table.burnRow ⟨14, by decide⟩ i = true := by
  intro i
  change Fin 1 at i
  fin_cases i
  exacts [burn_14_0]

theorem burnR15 : ∀ i, table.burnRow ⟨15, by decide⟩ i = true := by
  intro i
  change Fin 2 at i
  fin_cases i
  exacts [burn_15_0, burn_15_1]

theorem burnR16 : ∀ i, table.burnRow ⟨16, by decide⟩ i = true := by
  intro i
  change Fin 2 at i
  fin_cases i
  exacts [burn_16_0, burn_16_1]

theorem burnR17 : ∀ i, table.burnRow ⟨17, by decide⟩ i = true := by
  intro i
  change Fin 2 at i
  fin_cases i
  exacts [burn_17_0, burn_17_1]

/-- Burnside, from the rows. -/
theorem burn_ok : table.burnCheck = true := by
  refine allF_of_forall fun x => ?_
  change Fin 18 at x
  fin_cases x
  exacts [allF_of_forall burnR0, allF_of_forall burnR1, allF_of_forall burnR2, allF_of_forall burnR3, allF_of_forall burnR4, allF_of_forall burnR5, allF_of_forall burnR6, allF_of_forall burnR7, allF_of_forall burnR8, allF_of_forall burnR9, allF_of_forall burnR10, allF_of_forall burnR11, allF_of_forall burnR12, allF_of_forall burnR13, allF_of_forall burnR14, allF_of_forall burnR15, allF_of_forall burnR16, allF_of_forall burnR17]

/-- **What the certificates and the checks prove.** -/
theorem facts : table.Facts where
  s_ne := by decide
  hom x g h := by
    change Fin 18 at x
    fin_cases x
    exacts [(rep_0 g h).1, (rep_1 g h).1, (rep_2 g h).1, (rep_3 g h).1, (rep_4 g h).1, (rep_5 g h).1, (rep_6 g h).1, (rep_7 g h).1, (rep_8 g h).1, (rep_9 g h).1, (rep_10 g h).1, (rep_11 g h).1, (rep_12 g h).1, (rep_13 g h).1, (rep_14 g h).1, (rep_15 g h).1, (rep_16 g h).1, (rep_17 g h).1]
  faith g h hx := faithful g h (hx (6 : Fin 18)) (hx (9 : Fin 18))
  unit x g := by
    change Fin 18 at x
    fin_cases x
    exacts [(rep_0 g g).2, (rep_1 g g).2, (rep_2 g g).2, (rep_3 g g).2, (rep_4 g g).2, (rep_5 g g).2, (rep_6 g g).2, (rep_7 g g).2, (rep_8 g g).2, (rep_9 g g).2, (rep_10 g g).2, (rep_11 g g).2, (rep_12 g g).2, (rep_13 g g).2, (rep_14 g g).2, (rep_15 g g).2, (rep_16 g g).2, (rep_17 g g).2]
  cg x y z := by
    change Fin 18 at x
    fin_cases x
    exacts [cg0 y z, cg1 y z, cg2 y z, cg3 y z, cg4 y z, cg5 y z, cg6 y z, cg7 y z, cg8 y z, cg9 y z, cg10 y z, cg11 y z, cg12 y z, cg13 y z, cg14 y z, cg15 y z, cg16 y z, cg17 y z]
  one := one_ok
  inv := inv_ok
  id := id_ok
  chi := chi_ok
  tsq := tsq_ok
  tcomm := tcomm_ok
  cgT := cgT_ok
  iso := iso_ok
  nu := nu_ok
  dim := dim_ok
  burn := burn_ok

/-- **The `MSys` of the double group `D6h*`** with time reversal (`D = ℝ`): the recoupling numbers and the
9-Γ with multiplicity (`NineMult`) hold for it. -/
noncomputable def msys : MSys (MTQTab.toTMTable facts).τ (MTQTab.toTMTable facts).L := MTQTab.msys facts

end TabSys.D6hStar
