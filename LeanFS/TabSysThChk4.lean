import LeanFS.TabSysThChk3

/-!
# A direct check of the table `Th`, part 4 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`; part of the modules of `TabSysTh`, split to keep the memory of one
module small.
-/

namespace TabSys.Th

open TabCertQ TabCertQ.Th

set_option maxHeartbeats 0 in
theorem σσ_ok : table.σCheck = true := by decide +kernel

end TabSys.Th
