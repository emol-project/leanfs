import LeanFS.TabSysC2hStarCg0

/-!
# The table `C2h_double.json` with complex irreps is a complex system of couplings (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`. The certificates `TabC2hStarRep` (the homomorphism, a faithful family of
irreps), the theorems `cg_<x>_<y>_<z>` (one conjunct per copy) and the checks of `TabSysCxQ`, run by the kernel
here and in `TabSysC2hStarBurn<k>`, `TabSysC2hStarRow<k>` on the data `TabSysC2hStarTab`, make the table a `TabSys.MCQTab` with
all its facts;
so `CMTable.cmsys` gives a `CMSys` (`D = ℂ`, without time reversal) whose channels are the irreps Ag, Bg, A1/2g(2), A1/2g(1), Au, Bu, A1/2u(2), A1/2u(1), and
whose couplings are the matrices of the table; `CTTable.cmsysT` is its conjugate by time reversal (`TimeConj`).

* `facts` : what the certificates and the checks prove;
* **`cmsys`** : the `CMSys` of the table; **`cmsysT`** : its conjugate by time reversal.
-/

namespace TabSys.C2hStar

open TabCertQ TabCertQ.C2hStar

/-- `bCheck`, from the rows. -/
theorem bc_ok : table.bCheck = true := table.b_of_rows fun x => by
  change Fin 8 at x
  fin_cases x
  exacts [bc_0, bc_1, bc_2, bc_3, bc_4, bc_5, bc_6, bc_7]

/-- `isoCheck`, from the rows. -/
theorem iso_ok : table.isoCheck = true := MQTab.iso_of_rows (Q := table.toMQTab) fun x => by
  change Fin 8 at x
  fin_cases x
  exacts [iso_0, iso_1, iso_2, iso_3, iso_4, iso_5, iso_6, iso_7]

/-- `nuCheck`, from the rows. -/
theorem nu_ok : table.nuCheck = true := MQTab.nu_of_rows (Q := table.toMQTab) fun x => by
  change Fin 8 at x
  fin_cases x
  exacts [nu_0, nu_1, nu_2, nu_3, nu_4, nu_5, nu_6, nu_7]

/-- `dimCheck`, from the rows. -/
theorem dim_ok : table.dimCheck = true := MQTab.dim_of_rows (Q := table.toMQTab) fun x => by
  change Fin 8 at x
  fin_cases x
  exacts [dim_0, dim_1, dim_2, dim_3, dim_4, dim_5, dim_6, dim_7]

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

/-- Burnside, from the rows. -/
theorem burn_ok : table.burnCheck = true := by
  refine allF_of_forall fun x => ?_
  change Fin 8 at x
  fin_cases x
  exacts [allF_of_forall burnR0, allF_of_forall burnR1, allF_of_forall burnR2, allF_of_forall burnR3, allF_of_forall burnR4, allF_of_forall burnR5, allF_of_forall burnR6, allF_of_forall burnR7]

/-- **What the certificates and the checks prove.** -/
theorem facts : table.Facts where
  s_ne := by decide
  hom x g h := by
    change Fin 8 at x
    fin_cases x
    exacts [(rep_0 g h).1, (rep_1 g h).1, (rep_2 g h).1, (rep_3 g h).1, (rep_4 g h).1, (rep_5 g h).1, (rep_6 g h).1, (rep_7 g h).1]
  faith g h hx := faithful g h (hx (2 : Fin 8)) (hx (4 : Fin 8))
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
  chi := chi_ok
  σσ := σσ_ok
  bUnit := bUnit_ok
  bc := bc_ok
  iso := iso_ok
  nu := nu_ok
  dim := dim_ok
  burn := burn_ok

/-- **The `CMSys` of `C2h_double`** (`D = ℂ`, without time reversal): the complex recoupling numbers and the 9-Γ
(`CNine`) hold for it. -/
noncomputable def cmsys := MCQTab.cmsys facts

/-- **Its conjugate by time reversal** (`TimeConj`): the numbers at `x, y, …` are the complex conjugates of those
of `cmsys` at the conjugate irreps. -/
noncomputable def cmsysT := MCQTab.cmsysT facts

end TabSys.C2hStar
