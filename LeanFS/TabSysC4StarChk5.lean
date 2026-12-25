import LeanFS.TabSysC4StarChk4

/-!
# A direct check of the table `C4Star`, part 5 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`; part of the modules of `TabSysC4Star`, split to keep the memory of one
module small.
-/

namespace TabSys.C4Star

open TabCertQ TabCertQ.C4Star

set_option maxHeartbeats 0 in
theorem bUnit_ok : table.bUnitCheck = true := by decide +kernel

end TabSys.C4Star
