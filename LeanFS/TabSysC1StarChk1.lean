import LeanFS.TabSysC1StarChk0

/-!
# A direct check of the table `C1Star`, part 1 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`; part of the modules of `TabSysC1Star`, split to keep the memory of one
module small.
-/

namespace TabSys.C1Star

open TabCertQ TabCertQ.C1Star

set_option maxHeartbeats 0 in
theorem inv_ok : table.invCheck = true := by decide +kernel

end TabSys.C1Star
