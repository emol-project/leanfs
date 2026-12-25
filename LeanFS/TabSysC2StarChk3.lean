import LeanFS.TabSysC2StarChk2

/-!
# A direct check of the table `C2Star`, part 3 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`; part of the modules of `TabSysC2Star`, split to keep the memory of one
module small.
-/

namespace TabSys.C2Star

open TabCertQ TabCertQ.C2Star

set_option maxHeartbeats 0 in
theorem chi_ok : table.chiCheckQ = true := by decide +kernel

end TabSys.C2Star
