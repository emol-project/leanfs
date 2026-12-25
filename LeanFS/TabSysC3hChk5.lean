import LeanFS.TabSysC3hChk4

/-!
# A direct check of the table `C3h`, part 5 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`; part of the modules of `TabSysC3h`, split to keep the memory of one
module small.
-/

namespace TabSys.C3h

open TabCertQ TabCertQ.C3h

set_option maxHeartbeats 0 in
theorem bUnit_ok : table.bUnitCheck = true := by decide +kernel

end TabSys.C3h
