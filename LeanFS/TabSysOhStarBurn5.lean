import LeanFS.TabSysOhStarBurn4

/-!
# Burnside for the table `OhStar`, part 5 (hexpr R19 (c), the bridge)

Written by `tools/gen_lean_tabsys.py`. The rows (G3/2u, 0), (G3/2u, 1) of `burnCheck`, each checked by the kernel; the rows are
split into modules to keep the memory of one module small.
-/

namespace TabSys.OhStar

set_option maxHeartbeats 0 in
theorem burn_14_0 : table.burnRow ⟨14, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_14_1 : table.burnRow ⟨14, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

end TabSys.OhStar
