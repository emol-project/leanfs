import LeanFS.TabSysC6Chk1

/-!
# A direct check of the table `C6`, part 2 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`; part of the modules of `TabSysC6`, split to keep the memory of one
module small.
-/

namespace TabSys.C6

open TabCertQ TabCertQ.C6

set_option maxHeartbeats 0 in
theorem id_ok : table.idCheck = true := by decide +kernel

end TabSys.C6
