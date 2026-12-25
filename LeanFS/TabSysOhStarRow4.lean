import LeanFS.TabSysOhStarRow3

/-!
# The checks by rows for the table `OhStar`, part 4 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`. The rows Eu, T2u, A2u of `tcommRow`, `cgTRow`, `isoRow`, `nuRow`, `dimRow`, each checked by the kernel; the rows are split
into modules to keep the memory of one module small.
-/

namespace TabSys.OhStar

set_option maxHeartbeats 0 in
theorem tcomm_10 : table.tcommRow ⟨10, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cgT_10 : table.cgTRow ⟨10, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem iso_10 : table.isoRow ⟨10, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem nu_10 : table.nuRow ⟨10, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem dim_10 : table.dimRow ⟨10, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem tcomm_11 : table.tcommRow ⟨11, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cgT_11 : table.cgTRow ⟨11, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem iso_11 : table.isoRow ⟨11, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem nu_11 : table.nuRow ⟨11, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem dim_11 : table.dimRow ⟨11, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem tcomm_12 : table.tcommRow ⟨12, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cgT_12 : table.cgTRow ⟨12, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem iso_12 : table.isoRow ⟨12, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem nu_12 : table.nuRow ⟨12, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem dim_12 : table.dimRow ⟨12, by decide⟩ = true := by decide +kernel

end TabSys.OhStar
