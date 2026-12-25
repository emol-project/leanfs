import LeanFS.TabSysOhStarRow2

/-!
# The checks by rows for the table `OhStar`, part 3 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`. The rows E5/2g, A1u, T1u of `tcommRow`, `cgTRow`, `isoRow`, `nuRow`, `dimRow`, each checked by the kernel; the rows are split
into modules to keep the memory of one module small.
-/

namespace TabSys.OhStar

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

set_option maxHeartbeats 0 in
theorem tcomm_8 : table.tcommRow ⟨8, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cgT_8 : table.cgTRow ⟨8, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem iso_8 : table.isoRow ⟨8, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem nu_8 : table.nuRow ⟨8, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem dim_8 : table.dimRow ⟨8, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem tcomm_9 : table.tcommRow ⟨9, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cgT_9 : table.cgTRow ⟨9, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem iso_9 : table.isoRow ⟨9, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem nu_9 : table.nuRow ⟨9, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem dim_9 : table.dimRow ⟨9, by decide⟩ = true := by decide +kernel

end TabSys.OhStar
