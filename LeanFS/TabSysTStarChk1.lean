import LeanFS.TabSysTStarChk0

/-!
# A direct check of the table `TStar`, part 1 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`; part of the modules of `TabSysTStar`, split to keep the memory of one
module small.
-/

namespace TabSys.TStar

open TabCertQ TabCertQ.TStar

set_option maxHeartbeats 0 in
theorem inv_ok : table.invCheck = true := by decide +kernel

end TabSys.TStar
