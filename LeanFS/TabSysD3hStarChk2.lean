import LeanFS.TabSysD3hStarChk1

/-!
# A direct check of the table `D3hStar`, part 2 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`; part of the modules of `TabSysD3hStar`, split to keep the memory of one
module small.
-/

namespace TabSys.D3hStar

open TabCertQ TabCertQ.D3hStar

set_option maxHeartbeats 0 in
theorem id_ok : table.idCheck = true := by decide +kernel

end TabSys.D3hStar
