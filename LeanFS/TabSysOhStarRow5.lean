import LeanFS.TabSysOhStarRow4

/-!
# The checks by rows for the table `OhStar`, part 5 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`. The rows E1/2u of `tcommRow`, `cgTRow`, `isoRow`, `nuRow`, `dimRow`, each checked by the kernel; the rows are split
into modules to keep the memory of one module small.
-/

namespace TabSys.OhStar

set_option maxHeartbeats 0 in
theorem tcomm_13 : table.tcommRow ⟨13, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cgT_13 : table.cgTRow ⟨13, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem iso_13 : table.isoRow ⟨13, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem nu_13 : table.nuRow ⟨13, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem dim_13 : table.dimRow ⟨13, by decide⟩ = true := by decide +kernel

end TabSys.OhStar
