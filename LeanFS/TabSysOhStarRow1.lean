import LeanFS.TabSysOhStarRow0

/-!
# The checks by rows for the table `OhStar`, part 1 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`. The rows T2g, A2g, E1/2g of `tcommRow`, `cgTRow`, `isoRow`, `nuRow`, `dimRow`, each checked by the kernel; the rows are split
into modules to keep the memory of one module small.
-/

namespace TabSys.OhStar

set_option maxHeartbeats 0 in
theorem tcomm_3 : table.tcommRow ⟨3, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cgT_3 : table.cgTRow ⟨3, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem iso_3 : table.isoRow ⟨3, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem nu_3 : table.nuRow ⟨3, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem dim_3 : table.dimRow ⟨3, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem tcomm_4 : table.tcommRow ⟨4, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cgT_4 : table.cgTRow ⟨4, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem iso_4 : table.isoRow ⟨4, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem nu_4 : table.nuRow ⟨4, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem dim_4 : table.dimRow ⟨4, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem tcomm_5 : table.tcommRow ⟨5, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cgT_5 : table.cgTRow ⟨5, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem iso_5 : table.isoRow ⟨5, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem nu_5 : table.nuRow ⟨5, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem dim_5 : table.dimRow ⟨5, by decide⟩ = true := by decide +kernel

end TabSys.OhStar
