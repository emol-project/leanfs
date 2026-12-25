import LeanFS.TabSysOhStarBurn5

/-!
# Burnside for the table `OhStar`, part 6 (hexpr R19 (c), the bridge)

Written by `tools/gen_lean_tabsys.py`. The rows (G3/2u, 2), (G3/2u, 3), (E5/2u, 0), (E5/2u, 1) of `burnCheck`, each checked by the kernel; the rows are
split into modules to keep the memory of one module small.
-/

namespace TabSys.OhStar

set_option maxHeartbeats 0 in
theorem burn_14_2 : table.burnRow ⟨14, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_14_3 : table.burnRow ⟨14, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_15_0 : table.burnRow ⟨15, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_15_1 : table.burnRow ⟨15, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

end TabSys.OhStar
