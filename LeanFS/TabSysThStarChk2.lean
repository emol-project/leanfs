import LeanFS.TabSysThStarChk1

/-!
# A direct check of the table `ThStar`, part 2 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`; part of the modules of `TabSysThStar`, split to keep the memory of one
module small.
-/

namespace TabSys.ThStar

open TabCertQ TabCertQ.ThStar

set_option maxHeartbeats 0 in
theorem id_ok : table.idCheck = true := by decide +kernel

end TabSys.ThStar
