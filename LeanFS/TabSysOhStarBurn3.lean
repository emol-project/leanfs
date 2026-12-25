import LeanFS.TabSysOhStarBurn2

/-!
# Burnside for the table `OhStar`, part 3 (hexpr R19 (c), the bridge)

Written by `tools/gen_lean_tabsys.py`. The rows (G3/2g, 3), (E5/2g, 0), (E5/2g, 1), (A1u, 0), (T1u, 0), (T1u, 1) of `burnCheck`, each checked by the kernel; the rows are
split into modules to keep the memory of one module small.
-/

namespace TabSys.OhStar

set_option maxHeartbeats 0 in
theorem burn_6_3 : table.burnRow ⟨6, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_7_0 : table.burnRow ⟨7, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_7_1 : table.burnRow ⟨7, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_8_0 : table.burnRow ⟨8, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_9_0 : table.burnRow ⟨9, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_9_1 : table.burnRow ⟨9, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

end TabSys.OhStar
