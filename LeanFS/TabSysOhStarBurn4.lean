import LeanFS.TabSysOhStarBurn3

/-!
# Burnside for the table `OhStar`, part 4 (hexpr R19 (c), the bridge)

Written by `tools/gen_lean_tabsys.py`. The rows (T1u, 2), (Eu, 0), (Eu, 1), (T2u, 0), (T2u, 1), (T2u, 2), (A2u, 0), (E1/2u, 0), (E1/2u, 1) of `burnCheck`, each checked by the kernel; the rows are
split into modules to keep the memory of one module small.
-/

namespace TabSys.OhStar

set_option maxHeartbeats 0 in
theorem burn_9_2 : table.burnRow ⟨9, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_10_0 : table.burnRow ⟨10, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_10_1 : table.burnRow ⟨10, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_11_0 : table.burnRow ⟨11, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_11_1 : table.burnRow ⟨11, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_11_2 : table.burnRow ⟨11, by decide⟩ ⟨2, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_12_0 : table.burnRow ⟨12, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_13_0 : table.burnRow ⟨13, by decide⟩ ⟨0, by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem burn_13_1 : table.burnRow ⟨13, by decide⟩ ⟨1, by decide⟩ = true := by decide +kernel

end TabSys.OhStar
