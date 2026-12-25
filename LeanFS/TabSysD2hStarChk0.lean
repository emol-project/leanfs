import LeanFS.TabSysD2hStarRow0

/-!
# A direct check of the table `D2hStar`, part 0 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`; part of the modules of `TabSysD2hStar`, split to keep the memory of one
module small.
-/

namespace TabSys.D2hStar

open TabCertQ TabCertQ.D2hStar

set_option maxHeartbeats 0 in
theorem one_ok : table.oneCheck = true := by decide +kernel

end TabSys.D2hStar
