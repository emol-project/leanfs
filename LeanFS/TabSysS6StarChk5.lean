import LeanFS.TabSysS6StarChk4

/-!
# A direct check of the table `S6Star`, part 5 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`; part of the modules of `TabSysS6Star`, split to keep the memory of one
module small.
-/

namespace TabSys.S6Star

open TabCertQ TabCertQ.S6Star

set_option maxHeartbeats 0 in
theorem bUnit_ok : table.bUnitCheck = true := by decide +kernel

end TabSys.S6Star
