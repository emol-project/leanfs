import LeanFS.TabSysIhBurn14

/-!
# Burnside for the table `Ih`, part 15 (hexpr R19 (c), the bridge)

Written by `tools/gen_lean_tabsys.py`. The rows (Hu, 3) of `burnCheck`, each checked by the kernel; the rows are
split into modules to keep the memory of one module small.
-/

namespace TabSys.Ih

set_option maxHeartbeats 0 in
theorem burn_7_3 : table.burnRow ⟨7, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

end TabSys.Ih
