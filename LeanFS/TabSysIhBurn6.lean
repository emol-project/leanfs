import LeanFS.TabSysIhBurn5

/-!
# Burnside for the table `Ih`, part 6 (hexpr R19 (c), the bridge)

Written by `tools/gen_lean_tabsys.py`. The rows (T2g, 0), (T2g, 1), (T2g, 2) of `burnCheck`, each checked by the kernel; the rows are
split into modules to keep the memory of one module small.
-/

namespace TabSys.Ih

set_option maxHeartbeats 0 in
theorem burn_3_0 : table.burnRow ⟨3, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_3_1 : table.burnRow ⟨3, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_3_2 : table.burnRow ⟨3, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

end TabSys.Ih
