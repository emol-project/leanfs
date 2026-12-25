import LeanFS.TabSysIhBurn3

/-!
# Burnside for the table `Ih`, part 4 (hexpr R19 (c), the bridge)

Written by `tools/gen_lean_tabsys.py`. The rows (Hg, 3) of `burnCheck`, each checked by the kernel; the rows are
split into modules to keep the memory of one module small.
-/

namespace TabSys.Ih

set_option maxHeartbeats 0 in
theorem burn_2_3 : table.burnRow ⟨2, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

end TabSys.Ih
