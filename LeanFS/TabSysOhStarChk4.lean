import LeanFS.TabSysOhStarChk3

/-!
# A direct check of the table `OhStar`, part 4 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`; part of the modules of `TabSysOhStar`, split to keep the memory of one
module small.
-/

namespace TabSys.OhStar

open TabCertQ TabCertQ.OhStar

set_option maxHeartbeats 0 in
theorem tsq_ok : table.tsqCheck = true := by decide +kernel

end TabSys.OhStar
