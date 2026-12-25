import LeanFS.TabSysC3StarChk4

/-!
# A direct check of the table `C3Star`, part 5 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`; part of the modules of `TabSysC3Star`, split to keep the memory of one
module small.
-/

namespace TabSys.C3Star

open TabCertQ TabCertQ.C3Star

set_option maxHeartbeats 0 in
theorem bUnit_ok : table.bUnitCheck = true := by decide +kernel

end TabSys.C3Star
