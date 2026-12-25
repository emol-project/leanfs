import LeanFS.TabSysThChk2

/-!
# A direct check of the table `Th`, part 3 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`; part of the modules of `TabSysTh`, split to keep the memory of one
module small.
-/

namespace TabSys.Th

open TabCertQ TabCertQ.Th

set_option maxHeartbeats 0 in
theorem chi_ok : table.chiCheckQ = true := by decide +kernel

end TabSys.Th
