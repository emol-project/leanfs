import LeanFS.TabSysC4hChk0

/-!
# A direct check of the table `C4h`, part 1 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`; part of the modules of `TabSysC4h`, split to keep the memory of one
module small.
-/

namespace TabSys.C4h

open TabCertQ TabCertQ.C4h

set_option maxHeartbeats 0 in
theorem inv_ok : table.invCheck = true := by decide +kernel

end TabSys.C4h
