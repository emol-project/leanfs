import LeanFS.TabSysOStarChk0

/-!
# A direct check of the table `OStar`, part 1 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`; part of the modules of `TabSysOStar`, split to keep the memory of one
module small.
-/

namespace TabSys.OStar

open TabCertQ TabCertQ.OStar

set_option maxHeartbeats 0 in
theorem inv_ok : table.invCheck = true := by decide +kernel

end TabSys.OStar
