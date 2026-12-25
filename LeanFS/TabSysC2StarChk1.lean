import LeanFS.TabSysC2StarChk0

/-!
# A direct check of the table `C2Star`, part 1 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`; part of the modules of `TabSysC2Star`, split to keep the memory of one
module small.
-/

namespace TabSys.C2Star

open TabCertQ TabCertQ.C2Star

set_option maxHeartbeats 0 in
theorem inv_ok : table.invCheck = true := by decide +kernel

end TabSys.C2Star
