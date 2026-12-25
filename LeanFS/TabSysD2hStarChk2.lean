import LeanFS.TabSysD2hStarChk1

/-!
# A direct check of the table `D2hStar`, part 2 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`; part of the modules of `TabSysD2hStar`, split to keep the memory of one
module small.
-/

namespace TabSys.D2hStar

open TabCertQ TabCertQ.D2hStar

set_option maxHeartbeats 0 in
theorem id_ok : table.idCheck = true := by decide +kernel

end TabSys.D2hStar
