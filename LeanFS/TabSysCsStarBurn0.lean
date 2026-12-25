import LeanFS.TabSysCsStarTab

/-!
# Burnside for the table `CsStar`, part 0 (hexpr R19 (c), the bridge)

Written by `tools/gen_lean_tabsys.py`. The rows (A', 0), (A", 0), (A1/2(2), 0), (A1/2(1), 0) of `burnCheck`, each checked by the kernel; the rows are
split into modules to keep the memory of one module small.
-/

namespace TabSys.CsStar

set_option maxHeartbeats 0 in
theorem burn_0_0 : table.burnRow ⟨0, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_1_0 : table.burnRow ⟨1, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_2_0 : table.burnRow ⟨2, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_3_0 : table.burnRow ⟨3, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

end TabSys.CsStar
