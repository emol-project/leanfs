import LeanFS.TabSysOhStarBurn1

/-!
# Burnside for the table `OhStar`, part 2 (hexpr R19 (c), the bridge)

Written by `tools/gen_lean_tabsys.py`. The rows (G3/2g, 1), (G3/2g, 2) of `burnCheck`, each checked by the kernel; the rows are
split into modules to keep the memory of one module small.
-/

namespace TabSys.OhStar

set_option maxHeartbeats 0 in
theorem burn_6_1 : table.burnRow ⟨6, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_6_2 : table.burnRow ⟨6, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

end TabSys.OhStar
