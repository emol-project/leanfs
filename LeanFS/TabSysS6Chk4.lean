import LeanFS.TabSysS6Chk3

/-!
# A direct check of the table `S6`, part 4 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`; part of the modules of `TabSysS6`, split to keep the memory of one
module small.
-/

namespace TabSys.S6

open TabCertQ TabCertQ.S6

set_option maxHeartbeats 0 in
theorem σσ_ok : table.σCheck = true := by decide +kernel

end TabSys.S6
