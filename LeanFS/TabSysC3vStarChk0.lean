import LeanFS.TabSysC3vStarRow0

/-!
# A direct check of the table `C3vStar`, part 0 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`; part of the modules of `TabSysC3vStar`, split to keep the memory of one
module small.
-/

namespace TabSys.C3vStar

open TabCertQ TabCertQ.C3vStar

set_option maxHeartbeats 0 in
theorem one_ok : table.oneCheck = true := by decide +kernel

end TabSys.C3vStar
