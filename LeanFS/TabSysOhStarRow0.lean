import LeanFS.TabSysOhStarBurn6

/-!
# The checks by rows for the table `OhStar`, part 0 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`. The rows A1g, T1g, Eg of `tcommRow`, `cgTRow`, `isoRow`, `nuRow`, `dimRow`, each checked by the kernel; the rows are split
into modules to keep the memory of one module small.
-/

namespace TabSys.OhStar

set_option maxHeartbeats 0 in
theorem tcomm_0 : table.tcommRow ⟨0, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cgT_0 : table.cgTRow ⟨0, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem iso_0 : table.isoRow ⟨0, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem nu_0 : table.nuRow ⟨0, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem dim_0 : table.dimRow ⟨0, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem tcomm_1 : table.tcommRow ⟨1, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cgT_1 : table.cgTRow ⟨1, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem iso_1 : table.isoRow ⟨1, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem nu_1 : table.nuRow ⟨1, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem dim_1 : table.dimRow ⟨1, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem tcomm_2 : table.tcommRow ⟨2, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cgT_2 : table.cgTRow ⟨2, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem iso_2 : table.isoRow ⟨2, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem nu_2 : table.nuRow ⟨2, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem dim_2 : table.dimRow ⟨2, by decide⟩ = true := by decide +kernel

end TabSys.OhStar
