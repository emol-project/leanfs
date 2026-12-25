import LeanFS.TabSysC3hStarChk0

/-!
# A direct check of the table `C3hStar`, part 1 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`; part of the modules of `TabSysC3hStar`, split to keep the memory of one
module small.
-/

namespace TabSys.C3hStar

open TabCertQ TabCertQ.C3hStar

set_option maxHeartbeats 0 in
theorem inv_ok : table.invCheck = true := by decide +kernel

end TabSys.C3hStar
