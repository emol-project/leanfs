import LeanFS.TabSysIhBurn0

/-!
# Burnside for the table `Ih`, part 1 (hexpr R19 (c), the bridge)

Written by `tools/gen_lean_tabsys.py`. The rows (Hg, 0) of `burnCheck`, each checked by the kernel; the rows are
split into modules to keep the memory of one module small.
-/

namespace TabSys.Ih

set_option maxHeartbeats 0 in
theorem burn_2_0 : table.burnRow ⟨2, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

end TabSys.Ih
