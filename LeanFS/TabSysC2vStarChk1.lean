import LeanFS.TabSysC2vStarChk0

/-!
# A direct check of the table `C2vStar`, part 1 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`; part of the modules of `TabSysC2vStar`, split to keep the memory of one
module small.
-/

namespace TabSys.C2vStar

open TabCertQ TabCertQ.C2vStar

set_option maxHeartbeats 0 in
theorem inv_ok : table.invCheck = true := by decide +kernel

end TabSys.C2vStar
