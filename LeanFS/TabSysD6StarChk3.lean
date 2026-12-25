import LeanFS.TabSysD6StarChk2

/-!
# A direct check of the table `D6Star`, part 3 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`; part of the modules of `TabSysD6Star`, split to keep the memory of one
module small.
-/

namespace TabSys.D6Star

open TabCertQ TabCertQ.D6Star

set_option maxHeartbeats 0 in
theorem chi_ok : table.chiCheckQ = true := by decide +kernel

end TabSys.D6Star
