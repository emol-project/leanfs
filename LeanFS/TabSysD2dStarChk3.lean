import LeanFS.TabSysD2dStarChk2

/-!
# A direct check of the table `D2dStar`, part 3 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`; part of the modules of `TabSysD2dStar`, split to keep the memory of one
module small.
-/

namespace TabSys.D2dStar

open TabCertQ TabCertQ.D2dStar

set_option maxHeartbeats 0 in
theorem chi_ok : table.chiCheckQ = true := by decide +kernel

end TabSys.D2dStar
