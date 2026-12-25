import LeanFS.TabSysIhBurn18

/-!
# Burnside for the table `Ih`, part 19 (hexpr R19 (c), the bridge)

Written by `tools/gen_lean_tabsys.py`. The rows (Gu, 1) of `burnCheck`, each checked by the kernel; the rows are
split into modules to keep the memory of one module small.
-/

namespace TabSys.Ih

set_option maxHeartbeats 0 in
theorem burn_9_1 : table.burnRow ⟨9, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

end TabSys.Ih
