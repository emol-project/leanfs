import LeanFS.TabSysD6StarChk1

/-!
# A direct check of the table `D6Star`, part 2 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`; part of the modules of `TabSysD6Star`, split to keep the memory of one
module small.
-/

namespace TabSys.D6Star

open TabCertQ TabCertQ.D6Star

set_option maxHeartbeats 0 in
theorem id_ok : table.idCheck = true := by decide +kernel

end TabSys.D6Star
