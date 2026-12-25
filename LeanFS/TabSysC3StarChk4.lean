import LeanFS.TabSysC3StarChk3

/-!
# A direct check of the table `C3Star`, part 4 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`; part of the modules of `TabSysC3Star`, split to keep the memory of one
module small.
-/

namespace TabSys.C3Star

open TabCertQ TabCertQ.C3Star

set_option maxHeartbeats 0 in
theorem σσ_ok : table.σCheck = true := by decide +kernel

end TabSys.C3Star
