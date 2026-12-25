import LeanFS.TabSysCsStarChk3

/-!
# A direct check of the table `CsStar`, part 4 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`; part of the modules of `TabSysCsStar`, split to keep the memory of one
module small.
-/

namespace TabSys.CsStar

open TabCertQ TabCertQ.CsStar

set_option maxHeartbeats 0 in
theorem σσ_ok : table.σCheck = true := by decide +kernel

end TabSys.CsStar
