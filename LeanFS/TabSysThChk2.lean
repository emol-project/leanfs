import LeanFS.TabSysThChk1

/-!
# A direct check of the table `Th`, part 2 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`; part of the modules of `TabSysTh`, split to keep the memory of one
module small.
-/

namespace TabSys.Th

open TabCertQ TabCertQ.Th

set_option maxHeartbeats 0 in
theorem id_ok : table.idCheck = true := by decide +kernel

end TabSys.Th
