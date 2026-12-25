import LeanFS.TabSysC2hStarChk4

/-!
# A direct check of the table `C2hStar`, part 5 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`; part of the modules of `TabSysC2hStar`, split to keep the memory of one
module small.
-/

namespace TabSys.C2hStar

open TabCertQ TabCertQ.C2hStar

set_option maxHeartbeats 0 in
theorem bUnit_ok : table.bUnitCheck = true := by decide +kernel

end TabSys.C2hStar
