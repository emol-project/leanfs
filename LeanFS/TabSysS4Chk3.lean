import LeanFS.TabSysS4Chk2

/-!
# A direct check of the table `S4`, part 3 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`; part of the modules of `TabSysS4`, split to keep the memory of one
module small.
-/

namespace TabSys.S4

open TabCertQ TabCertQ.S4

set_option maxHeartbeats 0 in
theorem chi_ok : table.chiCheckQ = true := by decide +kernel

end TabSys.S4
