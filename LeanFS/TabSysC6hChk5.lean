import LeanFS.TabSysC6hChk4

/-!
# A direct check of the table `C6h`, part 5 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`; part of the modules of `TabSysC6h`, split to keep the memory of one
module small.
-/

namespace TabSys.C6h

open TabCertQ TabCertQ.C6h

set_option maxHeartbeats 0 in
theorem bUnit_ok : table.bUnitCheck = true := by decide +kernel

end TabSys.C6h
