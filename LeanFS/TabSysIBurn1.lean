import LeanFS.TabSysIBurn0

/-!
# Burnside for the table `I`, part 1 (hexpr R19 (c), the bridge)

Written by `tools/gen_lean_tabsys.py`. The rows (H, 1), (H, 2) of `burnCheck`, each checked by the kernel; the rows are
split into modules to keep the memory of one module small.
-/

namespace TabSys.I

set_option maxHeartbeats 0 in
theorem burn_2_1 : table.burnRow ⟨2, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_2_2 : table.burnRow ⟨2, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

end TabSys.I
