import LeanFS.TabSysIhBurn9

/-!
# Burnside for the table `Ih`, part 10 (hexpr R19 (c), the bridge)

Written by `tools/gen_lean_tabsys.py`. The rows (Gg, 3), (Au, 0), (T1u, 0), (T1u, 1) of `burnCheck`, each checked by the kernel; the rows are
split into modules to keep the memory of one module small.
-/

namespace TabSys.Ih

set_option maxHeartbeats 0 in
theorem burn_4_3 : table.burnRow ⟨4, by decide⟩ ⟨3, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_5_0 : table.burnRow ⟨5, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_6_0 : table.burnRow ⟨6, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_6_1 : table.burnRow ⟨6, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

end TabSys.Ih
