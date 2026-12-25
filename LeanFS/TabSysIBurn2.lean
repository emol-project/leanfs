import LeanFS.TabSysIBurn1

/-!
# Burnside for the table `I`, part 2 (hexpr R19 (c), the bridge)

Written by `tools/gen_lean_tabsys.py`. The rows (H, 3), (H, 4) of `burnCheck`, each checked by the kernel; the rows are
split into modules to keep the memory of one module small.
-/

namespace TabSys.I

set_option maxHeartbeats 0 in
theorem burn_2_3 : table.burnRow ⟨2, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_2_4 : table.burnRow ⟨2, by decide⟩ ⟨4, by decide⟩ = true := by decide +kernel

end TabSys.I
