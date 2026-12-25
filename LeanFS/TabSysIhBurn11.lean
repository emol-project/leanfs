import LeanFS.TabSysIhBurn10

/-!
# Burnside for the table `Ih`, part 11 (hexpr R19 (c), the bridge)

Written by `tools/gen_lean_tabsys.py`. The rows (T1u, 2) of `burnCheck`, each checked by the kernel; the rows are
split into modules to keep the memory of one module small.
-/

namespace TabSys.Ih

set_option maxHeartbeats 0 in
theorem burn_6_2 : table.burnRow ⟨6, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

end TabSys.Ih
