import LeanFS.TabSysC4hChk3

/-!
# A direct check of the table `C4h`, part 4 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`; part of the modules of `TabSysC4h`, split to keep the memory of one
module small.
-/

namespace TabSys.C4h

open TabCertQ TabCertQ.C4h

set_option maxHeartbeats 0 in
theorem σσ_ok : table.σCheck = true := by decide +kernel

end TabSys.C4h
