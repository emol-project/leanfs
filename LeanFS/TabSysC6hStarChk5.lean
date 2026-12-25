import LeanFS.TabSysC6hStarChk4

/-!
# A direct check of the table `C6hStar`, part 5 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`; part of the modules of `TabSysC6hStar`, split to keep the memory of one
module small.
-/

namespace TabSys.C6hStar

open TabCertQ TabCertQ.C6hStar

set_option maxHeartbeats 0 in
theorem bUnit_ok : table.bUnitCheck = true := by decide +kernel

end TabSys.C6hStar
