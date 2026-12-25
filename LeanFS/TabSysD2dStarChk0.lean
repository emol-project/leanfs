import LeanFS.TabSysD2dStarRow0

/-!
# A direct check of the table `D2dStar`, part 0 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`; part of the modules of `TabSysD2dStar`, split to keep the memory of one
module small.
-/

namespace TabSys.D2dStar

open TabCertQ TabCertQ.D2dStar

set_option maxHeartbeats 0 in
theorem one_ok : table.oneCheck = true := by decide +kernel

end TabSys.D2dStar
