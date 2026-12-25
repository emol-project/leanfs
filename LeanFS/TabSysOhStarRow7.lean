import LeanFS.TabSysOhStarRow6

/-!
# The checks by rows for the table `OhStar`, part 7 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`. The rows E5/2u of `tcommRow`, `cgTRow`, `isoRow`, `nuRow`, `dimRow`, each checked by the kernel; the rows are split
into modules to keep the memory of one module small.
-/

namespace TabSys.OhStar

set_option maxHeartbeats 0 in
theorem tcomm_15 : table.tcommRow ⟨15, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cgT_15 : table.cgTRow ⟨15, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem iso_15 : table.isoRow ⟨15, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem nu_15 : table.nuRow ⟨15, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem dim_15 : table.dimRow ⟨15, by decide⟩ = true := by decide +kernel

end TabSys.OhStar
