import LeanFS.TabSysIBurn2

/-!
# Burnside for the table `I`, part 3 (hexpr R19 (c), the bridge)

Written by `tools/gen_lean_tabsys.py`. The rows (T2, 0), (T2, 1), (T2, 2), (G, 0), (G, 1) of `burnCheck`, each checked by the kernel; the rows are
split into modules to keep the memory of one module small.
-/

namespace TabSys.I

set_option maxHeartbeats 0 in
theorem burn_3_0 : table.burnRow ⟨3, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_3_1 : table.burnRow ⟨3, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_3_2 : table.burnRow ⟨3, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_4_0 : table.burnRow ⟨4, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_4_1 : table.burnRow ⟨4, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

end TabSys.I
