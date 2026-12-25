import LeanFS.TabSysIhBurn12

/-!
# Burnside for the table `Ih`, part 13 (hexpr R19 (c), the bridge)

Written by `tools/gen_lean_tabsys.py`. The rows (Hu, 1) of `burnCheck`, each checked by the kernel; the rows are
split into modules to keep the memory of one module small.
-/

namespace TabSys.Ih

set_option maxHeartbeats 0 in
theorem burn_7_1 : table.burnRow ⟨7, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

end TabSys.Ih
