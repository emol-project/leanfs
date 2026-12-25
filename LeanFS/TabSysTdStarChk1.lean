import LeanFS.TabSysTdStarChk0

/-!
# A direct check of the table `TdStar`, part 1 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`; part of the modules of `TabSysTdStar`, split to keep the memory of one
module small.
-/

namespace TabSys.TdStar

open TabCertQ TabCertQ.TdStar

set_option maxHeartbeats 0 in
theorem inv_ok : table.invCheck = true := by decide +kernel

end TabSys.TdStar
