import LeanFS.TabSysD3hStarChk3

/-!
# A direct check of the table `D3hStar`, part 4 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`; part of the modules of `TabSysD3hStar`, split to keep the memory of one
module small.
-/

namespace TabSys.D3hStar

open TabCertQ TabCertQ.D3hStar

set_option maxHeartbeats 0 in
theorem tsq_ok : table.tsqCheck = true := by decide +kernel

end TabSys.D3hStar
