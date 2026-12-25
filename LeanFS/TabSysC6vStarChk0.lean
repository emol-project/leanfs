import LeanFS.TabSysC6vStarRow0

/-!
# A direct check of the table `C6vStar`, part 0 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`; part of the modules of `TabSysC6vStar`, split to keep the memory of one
module small.
-/

namespace TabSys.C6vStar

open TabCertQ TabCertQ.C6vStar

set_option maxHeartbeats 0 in
theorem one_ok : table.oneCheck = true := by decide +kernel

end TabSys.C6vStar
