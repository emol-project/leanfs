import LeanFS.TabSysC4vStarChk3

/-!
# A direct check of the table `C4vStar`, part 4 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`; part of the modules of `TabSysC4vStar`, split to keep the memory of one
module small.
-/

namespace TabSys.C4vStar

open TabCertQ TabCertQ.C4vStar

set_option maxHeartbeats 0 in
theorem tsq_ok : table.tsqCheck = true := by decide +kernel

end TabSys.C4vStar
