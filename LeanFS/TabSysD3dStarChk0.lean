import LeanFS.TabSysD3dStarRow0

/-!
# A direct check of the table `D3dStar`, part 0 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`; part of the modules of `TabSysD3dStar`, split to keep the memory of one
module small.
-/

namespace TabSys.D3dStar

open TabCertQ TabCertQ.D3dStar

set_option maxHeartbeats 0 in
theorem one_ok : table.oneCheck = true := by decide +kernel

end TabSys.D3dStar
