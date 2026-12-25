import LeanFS.TabSysS4StarChk4

/-!
# A direct check of the table `S4Star`, part 5 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`; part of the modules of `TabSysS4Star`, split to keep the memory of one
module small.
-/

namespace TabSys.S4Star

open TabCertQ TabCertQ.S4Star

set_option maxHeartbeats 0 in
theorem bUnit_ok : table.bUnitCheck = true := by decide +kernel

end TabSys.S4Star
