import LeanFS.TabSysOhStarBurn0

/-!
# Burnside for the table `OhStar`, part 1 (hexpr R19 (c), the bridge)

Written by `tools/gen_lean_tabsys.py`. The rows (T2g, 2), (A2g, 0), (E1/2g, 0), (E1/2g, 1), (G3/2g, 0) of `burnCheck`, each checked by the kernel; the rows are
split into modules to keep the memory of one module small.
-/

namespace TabSys.OhStar

set_option maxHeartbeats 0 in
theorem burn_3_2 : table.burnRow ⟨3, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_4_0 : table.burnRow ⟨4, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_5_0 : table.burnRow ⟨5, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_5_1 : table.burnRow ⟨5, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_6_0 : table.burnRow ⟨6, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

end TabSys.OhStar
