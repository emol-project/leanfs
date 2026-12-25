import LeanFS.TabSysS6Chk0

/-!
# A direct check of the table `S6`, part 1 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`; part of the modules of `TabSysS6`, split to keep the memory of one
module small.
-/

namespace TabSys.S6

open TabCertQ TabCertQ.S6

set_option maxHeartbeats 0 in
theorem inv_ok : table.invCheck = true := by decide +kernel

end TabSys.S6
