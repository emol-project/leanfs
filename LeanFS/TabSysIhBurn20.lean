import LeanFS.TabSysIhBurn19

/-!
# Burnside for the table `Ih`, part 20 (hexpr R19 (c), the bridge)

Written by `tools/gen_lean_tabsys.py`. The rows (Gu, 2) of `burnCheck`, each checked by the kernel; the rows are
split into modules to keep the memory of one module small.
-/

namespace TabSys.Ih

set_option maxHeartbeats 0 in
theorem burn_9_2 : table.burnRow ⟨9, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

end TabSys.Ih
