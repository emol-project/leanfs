import LeanFS.TabSysD3hStarTab

/-!
# Burnside for the table `D3hStar`, part 0 (hexpr R19 (c), the bridge)

Written by `tools/gen_lean_tabsys.py`. The rows (A1', 0), (A2", 0), (E', 0), (E', 1), (E", 0), (E", 1), (A2', 0), (A1", 0), (E1/2, 0), (E1/2, 1), (E3/2, 0), (E3/2, 1), (E5/2, 0), (E5/2, 1) of `burnCheck`, each checked by the kernel; the rows are
split into modules to keep the memory of one module small.
-/

namespace TabSys.D3hStar

set_option maxHeartbeats 0 in
theorem burn_0_0 : table.burnRow ⟨0, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_1_0 : table.burnRow ⟨1, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_2_0 : table.burnRow ⟨2, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_2_1 : table.burnRow ⟨2, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_3_0 : table.burnRow ⟨3, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_3_1 : table.burnRow ⟨3, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_4_0 : table.burnRow ⟨4, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_5_0 : table.burnRow ⟨5, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_6_0 : table.burnRow ⟨6, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_6_1 : table.burnRow ⟨6, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_7_0 : table.burnRow ⟨7, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_7_1 : table.burnRow ⟨7, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_8_0 : table.burnRow ⟨8, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_8_1 : table.burnRow ⟨8, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

end TabSys.D3hStar
