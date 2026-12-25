import LeanFS.TabSysC4StarChk1

/-!
# A direct check of the table `C4Star`, part 2 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`; part of the modules of `TabSysC4Star`, split to keep the memory of one
module small.
-/

namespace TabSys.C4Star

open TabCertQ TabCertQ.C4Star

set_option maxHeartbeats 0 in
theorem id_ok : table.idCheck = true := by decide +kernel

end TabSys.C4Star
