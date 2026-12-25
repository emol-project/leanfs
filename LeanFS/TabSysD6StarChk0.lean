import LeanFS.TabSysD6StarRow0

/-!
# A direct check of the table `D6Star`, part 0 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`; part of the modules of `TabSysD6Star`, split to keep the memory of one
module small.
-/

namespace TabSys.D6Star

open TabCertQ TabCertQ.D6Star

set_option maxHeartbeats 0 in
theorem one_ok : table.oneCheck = true := by decide +kernel

end TabSys.D6Star
