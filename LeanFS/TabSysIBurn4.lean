import LeanFS.TabSysIBurn3

/-!
# Burnside for the table `I`, part 4 (hexpr R19 (c), the bridge)

Written by `tools/gen_lean_tabsys.py`. The rows (G, 2), (G, 3) of `burnCheck`, each checked by the kernel; the rows are
split into modules to keep the memory of one module small.
-/

namespace TabSys.I

set_option maxHeartbeats 0 in
theorem burn_4_2 : table.burnRow ⟨4, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_4_3 : table.burnRow ⟨4, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

end TabSys.I
