import LeanFS.TabSysC4hStarRow0

/-!
# A direct check of the table `C4hStar`, part 0 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`; part of the modules of `TabSysC4hStar`, split to keep the memory of one
module small.
-/

namespace TabSys.C4hStar

open TabCertQ TabCertQ.C4hStar

set_option maxHeartbeats 0 in
theorem one_ok : table.oneCheck = true := by decide +kernel

end TabSys.C4hStar
