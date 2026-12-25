import LeanFS.TabSysD4hStarChk0

/-!
# A direct check of the table `D4hStar`, part 1 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`; part of the modules of `TabSysD4hStar`, split to keep the memory of one
module small.
-/

namespace TabSys.D4hStar

open TabCertQ TabCertQ.D4hStar

set_option maxHeartbeats 0 in
theorem inv_ok : table.invCheck = true := by decide +kernel

end TabSys.D4hStar
