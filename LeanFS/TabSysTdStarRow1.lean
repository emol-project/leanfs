import LeanFS.TabSysTdStarRow0

/-!
# The checks by rows for the table `TdStar`, part 1 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`. The rows G3/2, E5/2 of `tcommRow`, `cgTRow`, `isoRow`, `nuRow`, `dimRow`, each checked by the kernel; the rows are split
into modules to keep the memory of one module small.
-/

namespace TabSys.TdStar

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

set_option maxHeartbeats 0 in
theorem tcomm_7 : table.tcommRow ⟨7, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cgT_7 : table.cgTRow ⟨7, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem iso_7 : table.isoRow ⟨7, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem nu_7 : table.nuRow ⟨7, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem dim_7 : table.dimRow ⟨7, by decide⟩ = true := by decide +kernel

end TabSys.TdStar
