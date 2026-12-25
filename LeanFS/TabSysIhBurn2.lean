import LeanFS.TabSysIhBurn1

/-!
# Burnside for the table `Ih`, part 2 (hexpr R19 (c), the bridge)

Written by `tools/gen_lean_tabsys.py`. The rows (Hg, 1) of `burnCheck`, each checked by the kernel; the rows are
split into modules to keep the memory of one module small.
-/

namespace TabSys.Ih

set_option maxHeartbeats 0 in
theorem burn_2_1 : table.burnRow ⟨2, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

end TabSys.Ih
