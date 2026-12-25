import LeanFS.TabSysC6hStarChk0

/-!
# A direct check of the table `C6hStar`, part 1 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`; part of the modules of `TabSysC6hStar`, split to keep the memory of one
module small.
-/

namespace TabSys.C6hStar

open TabCertQ TabCertQ.C6hStar

set_option maxHeartbeats 0 in
theorem inv_ok : table.invCheck = true := by decide +kernel

end TabSys.C6hStar
