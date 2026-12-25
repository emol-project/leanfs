import LeanFS.TabSysC1StarChk4

/-!
# A direct check of the table `C1Star`, part 5 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`; part of the modules of `TabSysC1Star`, split to keep the memory of one
module small.
-/

namespace TabSys.C1Star

open TabCertQ TabCertQ.C1Star

set_option maxHeartbeats 0 in
theorem bUnit_ok : table.bUnitCheck = true := by decide +kernel

end TabSys.C1Star
