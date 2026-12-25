import LeanFS.TabSysTdStarBurn0

/-!
# Burnside for the table `TdStar`, part 1 (hexpr R19 (c), the bridge)

Written by `tools/gen_lean_tabsys.py`. The rows (G3/2, 1), (G3/2, 2), (G3/2, 3), (E5/2, 0), (E5/2, 1) of `burnCheck`, each checked by the kernel; the rows are
split into modules to keep the memory of one module small.
-/

namespace TabSys.TdStar

set_option maxHeartbeats 0 in
theorem burn_6_1 : table.burnRow ⟨6, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_6_2 : table.burnRow ⟨6, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_6_3 : table.burnRow ⟨6, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_7_0 : table.burnRow ⟨7, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_7_1 : table.burnRow ⟨7, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

end TabSys.TdStar
