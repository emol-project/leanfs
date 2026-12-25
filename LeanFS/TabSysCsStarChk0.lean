import LeanFS.TabSysCsStarRow0

/-!
# A direct check of the table `CsStar`, part 0 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`; part of the modules of `TabSysCsStar`, split to keep the memory of one
module small.
-/

namespace TabSys.CsStar

open TabCertQ TabCertQ.CsStar

set_option maxHeartbeats 0 in
theorem one_ok : table.oneCheck = true := by decide +kernel

end TabSys.CsStar
