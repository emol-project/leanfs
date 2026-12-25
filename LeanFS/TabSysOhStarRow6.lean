import LeanFS.TabSysOhStarRow5

/-!
# The checks by rows for the table `OhStar`, part 6 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`. The rows G3/2u of `tcommRow`, `cgTRow`, `isoRow`, `nuRow`, `dimRow`, each checked by the kernel; the rows are split
into modules to keep the memory of one module small.
-/

namespace TabSys.OhStar

set_option maxHeartbeats 0 in
theorem tcomm_14 : table.tcommRow ⟨14, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cgT_14 : table.cgTRow ⟨14, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem iso_14 : table.isoRow ⟨14, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem nu_14 : table.nuRow ⟨14, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem dim_14 : table.dimRow ⟨14, by decide⟩ = true := by decide +kernel

end TabSys.OhStar
