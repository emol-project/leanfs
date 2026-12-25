import LeanFS.TabSysC1StarBurn0

/-!
# The checks by rows for the table `C1Star`, part 0 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`. The rows A, A1/2 of `bRow`, `isoRow`, `nuRow`, `dimRow`, each checked by the kernel; the rows are split
into modules to keep the memory of one module small.
-/

namespace TabSys.C1Star

set_option maxHeartbeats 0 in
theorem bc_0 : table.bRow ⟨0, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem iso_0 : table.isoRow ⟨0, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem nu_0 : table.nuRow ⟨0, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem dim_0 : table.dimRow ⟨0, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem bc_1 : table.bRow ⟨1, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem iso_1 : table.isoRow ⟨1, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem nu_1 : table.nuRow ⟨1, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem dim_1 : table.dimRow ⟨1, by decide⟩ = true := by decide +kernel

end TabSys.C1Star
