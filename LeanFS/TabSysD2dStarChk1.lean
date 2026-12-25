import LeanFS.TabSysD2dStarChk0

/-!
# A direct check of the table `D2dStar`, part 1 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`; part of the modules of `TabSysD2dStar`, split to keep the memory of one
module small.
-/

namespace TabSys.D2dStar

open TabCertQ TabCertQ.D2dStar

set_option maxHeartbeats 0 in
theorem inv_ok : table.invCheck = true := by decide +kernel

end TabSys.D2dStar
