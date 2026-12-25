import LeanFS.TabSysC3vStarTab

/-!
# Burnside for the table `C3vStar`, part 0 (hexpr R19 (c), the bridge)

Written by `tools/gen_lean_tabsys.py`. The rows (A1, 0), (E, 0), (E, 1), (A2, 0), (E1/2, 0), (E1/2, 1), (A3/2(2), 0), (A3/2(1), 0) of `burnCheck`, each checked by the kernel; the rows are
split into modules to keep the memory of one module small.
-/

namespace TabSys.C3vStar

set_option maxHeartbeats 0 in
theorem burn_0_0 : table.burnRow ⟨0, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_1_0 : table.burnRow ⟨1, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_1_1 : table.burnRow ⟨1, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_2_0 : table.burnRow ⟨2, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_3_0 : table.burnRow ⟨3, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_3_1 : table.burnRow ⟨3, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_4_0 : table.burnRow ⟨4, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_5_0 : table.burnRow ⟨5, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

end TabSys.C3vStar
