import LeanFS.TabSysOhStarChk2

/-!
# A direct check of the table `OhStar`, part 3 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`; part of the modules of `TabSysOhStar`, split to keep the memory of one
module small.
-/

namespace TabSys.OhStar

open TabCertQ TabCertQ.OhStar

set_option maxHeartbeats 0 in
theorem chi_ok : table.chiCheckQ = true := by decide +kernel

end TabSys.OhStar
