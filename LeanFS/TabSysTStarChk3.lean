import LeanFS.TabSysTStarChk2

/-!
# A direct check of the table `TStar`, part 3 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`; part of the modules of `TabSysTStar`, split to keep the memory of one
module small.
-/

namespace TabSys.TStar

open TabCertQ TabCertQ.TStar

set_option maxHeartbeats 0 in
theorem chi_ok : table.chiCheckQ = true := by decide +kernel

end TabSys.TStar
