import LeanFS.TabSysTChk4

/-!
# A direct check of the table `T`, part 5 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`; part of the modules of `TabSysT`, split to keep the memory of one
module small.
-/

namespace TabSys.T

open TabCertQ TabCertQ.T

set_option maxHeartbeats 0 in
theorem bUnit_ok : table.bUnitCheck = true := by decide +kernel

end TabSys.T
