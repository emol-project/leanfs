import LeanFS.TabSysC6hStarCg7

/-!
# The table `C6h_double.json` with complex irreps is a complex system of couplings (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`. The certificates `TabC6hStarRep` (the homomorphism, a faithful family of
irreps), the theorems `cg_<x>_<y>_<z>` (one conjunct per copy) and the checks of `TabSysCxQ`, run by the kernel
here and in `TabSysC6hStarBurn<k>`, `TabSysC6hStarRow<k>` on the data `TabSysC6hStarTab`, make the table a `TabSys.MCQTab` with
all its facts;
so `CMTable.cmsys` gives a `CMSys` (`D = ℂ`, without time reversal) whose channels are the irreps Ag, E1g(2), E1g(1), E2g(1), E2g(2), Bg, A1/2g(2), A1/2g(1), A3/2g(2), A3/2g(1), A5/2g(2), A5/2g(1), Au, E1u(2), E1u(1), E2u(1), E2u(2), Bu, A1/2u(2), A1/2u(1), A3/2u(2), A3/2u(1), A5/2u(2), A5/2u(1), and
whose couplings are the matrices of the table; `CTTable.cmsysT` is its conjugate by time reversal (`TimeConj`).

* `facts` : what the certificates and the checks prove;
* **`cmsys`** : the `CMSys` of the table; **`cmsysT`** : its conjugate by time reversal.
-/

namespace TabSys.C6hStar

open TabCertQ TabCertQ.C6hStar

/-- `bCheck`, from the rows. -/
theorem bc_ok : table.bCheck = true := table.b_of_rows fun x => by
  change Fin 24 at x
  fin_cases x
  exacts [bc_0, bc_1, bc_2, bc_3, bc_4, bc_5, bc_6, bc_7, bc_8, bc_9, bc_10, bc_11, bc_12, bc_13, bc_14, bc_15, bc_16, bc_17, bc_18, bc_19, bc_20, bc_21, bc_22, bc_23]

/-- `isoCheck`, from the rows. -/
theorem iso_ok : table.isoCheck = true := MQTab.iso_of_rows (Q := table.toMQTab) fun x => by
  change Fin 24 at x
  fin_cases x
  exacts [iso_0, iso_1, iso_2, iso_3, iso_4, iso_5, iso_6, iso_7, iso_8, iso_9, iso_10, iso_11, iso_12, iso_13, iso_14, iso_15, iso_16, iso_17, iso_18, iso_19, iso_20, iso_21, iso_22, iso_23]

/-- `nuCheck`, from the rows. -/
theorem nu_ok : table.nuCheck = true := MQTab.nu_of_rows (Q := table.toMQTab) fun x => by
  change Fin 24 at x
  fin_cases x
  exacts [nu_0, nu_1, nu_2, nu_3, nu_4, nu_5, nu_6, nu_7, nu_8, nu_9, nu_10, nu_11, nu_12, nu_13, nu_14, nu_15, nu_16, nu_17, nu_18, nu_19, nu_20, nu_21, nu_22, nu_23]

/-- `dimCheck`, from the rows. -/
theorem dim_ok : table.dimCheck = true := MQTab.dim_of_rows (Q := table.toMQTab) fun x => by
  change Fin 24 at x
  fin_cases x
  exacts [dim_0, dim_1, dim_2, dim_3, dim_4, dim_5, dim_6, dim_7, dim_8, dim_9, dim_10, dim_11, dim_12, dim_13, dim_14, dim_15, dim_16, dim_17, dim_18, dim_19, dim_20, dim_21, dim_22, dim_23]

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
  change Fin 1 at i
  fin_cases i
  exacts [burn_2_0]

theorem burnR3 : ∀ i, table.burnRow ⟨3, by decide⟩ i = true := by
  intro i
  change Fin 1 at i
  fin_cases i
  exacts [burn_3_0]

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
  change Fin 1 at i
  fin_cases i
  exacts [burn_6_0]

theorem burnR7 : ∀ i, table.burnRow ⟨7, by decide⟩ i = true := by
  intro i
  change Fin 1 at i
  fin_cases i
  exacts [burn_7_0]

theorem burnR8 : ∀ i, table.burnRow ⟨8, by decide⟩ i = true := by
  intro i
  change Fin 1 at i
  fin_cases i
  exacts [burn_8_0]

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
  change Fin 1 at i
  fin_cases i
  exacts [burn_11_0]

theorem burnR12 : ∀ i, table.burnRow ⟨12, by decide⟩ i = true := by
  intro i
  change Fin 1 at i
  fin_cases i
  exacts [burn_12_0]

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
  change Fin 1 at i
  fin_cases i
  exacts [burn_15_0]

theorem burnR16 : ∀ i, table.burnRow ⟨16, by decide⟩ i = true := by
  intro i
  change Fin 1 at i
  fin_cases i
  exacts [burn_16_0]

theorem burnR17 : ∀ i, table.burnRow ⟨17, by decide⟩ i = true := by
  intro i
  change Fin 1 at i
  fin_cases i
  exacts [burn_17_0]

theorem burnR18 : ∀ i, table.burnRow ⟨18, by decide⟩ i = true := by
  intro i
  change Fin 1 at i
  fin_cases i
  exacts [burn_18_0]

theorem burnR19 : ∀ i, table.burnRow ⟨19, by decide⟩ i = true := by
  intro i
  change Fin 1 at i
  fin_cases i
  exacts [burn_19_0]

theorem burnR20 : ∀ i, table.burnRow ⟨20, by decide⟩ i = true := by
  intro i
  change Fin 1 at i
  fin_cases i
  exacts [burn_20_0]

theorem burnR21 : ∀ i, table.burnRow ⟨21, by decide⟩ i = true := by
  intro i
  change Fin 1 at i
  fin_cases i
  exacts [burn_21_0]

theorem burnR22 : ∀ i, table.burnRow ⟨22, by decide⟩ i = true := by
  intro i
  change Fin 1 at i
  fin_cases i
  exacts [burn_22_0]

theorem burnR23 : ∀ i, table.burnRow ⟨23, by decide⟩ i = true := by
  intro i
  change Fin 1 at i
  fin_cases i
  exacts [burn_23_0]

/-- Burnside, from the rows. -/
theorem burn_ok : table.burnCheck = true := by
  refine allF_of_forall fun x => ?_
  change Fin 24 at x
  fin_cases x
  exacts [allF_of_forall burnR0, allF_of_forall burnR1, allF_of_forall burnR2, allF_of_forall burnR3, allF_of_forall burnR4, allF_of_forall burnR5, allF_of_forall burnR6, allF_of_forall burnR7, allF_of_forall burnR8, allF_of_forall burnR9, allF_of_forall burnR10, allF_of_forall burnR11, allF_of_forall burnR12, allF_of_forall burnR13, allF_of_forall burnR14, allF_of_forall burnR15, allF_of_forall burnR16, allF_of_forall burnR17, allF_of_forall burnR18, allF_of_forall burnR19, allF_of_forall burnR20, allF_of_forall burnR21, allF_of_forall burnR22, allF_of_forall burnR23]

/-- **What the certificates and the checks prove.** -/
theorem facts : table.Facts where
  s_ne := by decide
  hom x g h := by
    change Fin 24 at x
    fin_cases x
    exacts [(rep_0 g h).1, (rep_1 g h).1, (rep_2 g h).1, (rep_3 g h).1, (rep_4 g h).1, (rep_5 g h).1, (rep_6 g h).1, (rep_7 g h).1, (rep_8 g h).1, (rep_9 g h).1, (rep_10 g h).1, (rep_11 g h).1, (rep_12 g h).1, (rep_13 g h).1, (rep_14 g h).1, (rep_15 g h).1, (rep_16 g h).1, (rep_17 g h).1, (rep_18 g h).1, (rep_19 g h).1, (rep_20 g h).1, (rep_21 g h).1, (rep_22 g h).1, (rep_23 g h).1]
  faith g h hx := faithful g h (hx (6 : Fin 24)) (hx (12 : Fin 24))
  unit x g := by
    change Fin 24 at x
    fin_cases x
    exacts [(rep_0 g g).2, (rep_1 g g).2, (rep_2 g g).2, (rep_3 g g).2, (rep_4 g g).2, (rep_5 g g).2, (rep_6 g g).2, (rep_7 g g).2, (rep_8 g g).2, (rep_9 g g).2, (rep_10 g g).2, (rep_11 g g).2, (rep_12 g g).2, (rep_13 g g).2, (rep_14 g g).2, (rep_15 g g).2, (rep_16 g g).2, (rep_17 g g).2, (rep_18 g g).2, (rep_19 g g).2, (rep_20 g g).2, (rep_21 g g).2, (rep_22 g g).2, (rep_23 g g).2]
  cg x y z := by
    change Fin 24 at x
    fin_cases x
    exacts [cg0 y z, cg1 y z, cg2 y z, cg3 y z, cg4 y z, cg5 y z, cg6 y z, cg7 y z, cg8 y z, cg9 y z, cg10 y z, cg11 y z, cg12 y z, cg13 y z, cg14 y z, cg15 y z, cg16 y z, cg17 y z, cg18 y z, cg19 y z, cg20 y z, cg21 y z, cg22 y z, cg23 y z]
  one := one_ok
  inv := inv_ok
  id := id_ok
  chi := chi_ok
  σσ := σσ_ok
  bUnit := bUnit_ok
  bc := bc_ok
  iso := iso_ok
  nu := nu_ok
  dim := dim_ok
  burn := burn_ok

/-- **The `CMSys` of `C6h_double`** (`D = ℂ`, without time reversal): the complex recoupling numbers and the 9-Γ
(`CNine`) hold for it. -/
noncomputable def cmsys := MCQTab.cmsys facts

/-- **Its conjugate by time reversal** (`TimeConj`): the numbers at `x, y, …` are the complex conjugates of those
of `cmsys` at the conjugate irreps. -/
noncomputable def cmsysT := MCQTab.cmsysT facts

end TabSys.C6hStar
