import LeanFS.TabSysC4Row0

/-!
# A direct check of the table `C4`, part 0 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`; part of the modules of `TabSysC4`, split to keep the memory of one
module small.
-/

namespace TabSys.C4

open TabCertQ TabCertQ.C4

set_option maxHeartbeats 0 in
theorem one_ok : table.oneCheck = true := by decide +kernel

end TabSys.C4
