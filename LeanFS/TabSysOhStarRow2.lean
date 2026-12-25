import LeanFS.TabSysOhStarRow1

/-!
# The checks by rows for the table `OhStar`, part 2 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`. The rows G3/2g of `tcommRow`, `cgTRow`, `isoRow`, `nuRow`, `dimRow`, each checked by the kernel; the rows are split
into modules to keep the memory of one module small.
-/

namespace TabSys.OhStar

set_option maxHeartbeats 0 in
theorem tcomm_6 : table.tcommRow ⟨6, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cgT_6 : table.cgTRow ⟨6, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem iso_6 : table.isoRow ⟨6, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem nu_6 : table.nuRow ⟨6, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem dim_6 : table.dimRow ⟨6, by decide⟩ = true := by decide +kernel

end TabSys.OhStar
