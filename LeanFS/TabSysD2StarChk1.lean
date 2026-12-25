import LeanFS.TabSysD2StarChk0

/-!
# A direct check of the table `D2Star`, part 1 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`; part of the modules of `TabSysD2Star`, split to keep the memory of one
module small.
-/

namespace TabSys.D2Star

open TabCertQ TabCertQ.D2Star

set_option maxHeartbeats 0 in
theorem inv_ok : table.invCheck = true := by decide +kernel

end TabSys.D2Star
