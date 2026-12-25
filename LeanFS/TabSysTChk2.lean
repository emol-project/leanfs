import LeanFS.TabSysTChk1

/-!
# A direct check of the table `T`, part 2 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`; part of the modules of `TabSysT`, split to keep the memory of one
module small.
-/

namespace TabSys.T

open TabCertQ TabCertQ.T

set_option maxHeartbeats 0 in
theorem id_ok : table.idCheck = true := by decide +kernel

end TabSys.T
