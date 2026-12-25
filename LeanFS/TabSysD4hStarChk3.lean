import LeanFS.TabSysD4hStarChk2

/-!
# A direct check of the table `D4hStar`, part 3 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`; part of the modules of `TabSysD4hStar`, split to keep the memory of one
module small.
-/

namespace TabSys.D4hStar

open TabCertQ TabCertQ.D4hStar

set_option maxHeartbeats 0 in
theorem chi_ok : table.chiCheckQ = true := by decide +kernel

end TabSys.D4hStar
