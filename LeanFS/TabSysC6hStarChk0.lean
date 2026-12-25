import LeanFS.TabSysC6hStarRow0

/-!
# A direct check of the table `C6hStar`, part 0 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`; part of the modules of `TabSysC6hStar`, split to keep the memory of one
module small.
-/

namespace TabSys.C6hStar

open TabCertQ TabCertQ.C6hStar

set_option maxHeartbeats 0 in
theorem one_ok : table.oneCheck = true := by decide +kernel

end TabSys.C6hStar
