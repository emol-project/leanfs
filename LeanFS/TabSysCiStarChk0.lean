import LeanFS.TabSysCiStarRow0

/-!
# A direct check of the table `CiStar`, part 0 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`; part of the modules of `TabSysCiStar`, split to keep the memory of one
module small.
-/

namespace TabSys.CiStar

open TabCertQ TabCertQ.CiStar

set_option maxHeartbeats 0 in
theorem one_ok : table.oneCheck = true := by decide +kernel

end TabSys.CiStar
