import LeanFS.TabSysCiStarChk2

/-!
# A direct check of the table `CiStar`, part 3 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`; part of the modules of `TabSysCiStar`, split to keep the memory of one
module small.
-/

namespace TabSys.CiStar

open TabCertQ TabCertQ.CiStar

set_option maxHeartbeats 0 in
theorem chi_ok : table.chiCheckQ = true := by decide +kernel

end TabSys.CiStar
