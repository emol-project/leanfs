import LeanFS.TabSysS4StarTab

/-!
# Burnside for the table `S4Star`, part 0 (hexpr R19 (c), the bridge)

Written by `tools/gen_lean_tabsys.py`. The rows (A, 0), (B, 0), (E(2), 0), (E(1), 0), (A1/2(2), 0), (A1/2(1), 0), (A3/2(2), 0), (A3/2(1), 0) of `burnCheck`, each checked by the kernel; the rows are
split into modules to keep the memory of one module small.
-/

namespace TabSys.S4Star

set_option maxHeartbeats 0 in
theorem burn_0_0 : table.burnRow ⟨0, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_1_0 : table.burnRow ⟨1, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_2_0 : table.burnRow ⟨2, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_3_0 : table.burnRow ⟨3, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_4_0 : table.burnRow ⟨4, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_5_0 : table.burnRow ⟨5, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_6_0 : table.burnRow ⟨6, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_7_0 : table.burnRow ⟨7, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

end TabSys.S4Star
