import LeanFS.TabSysC6hStarCg4
import LeanFS.TabC6hStarRep

/-!
# The intertwining of the copies of the table `C6hStar`, part 5 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`; part of the modules of `TabSysC6hStar`, split to keep the memory of one
module small.
-/

namespace TabSys.C6hStar

open TabCertQ TabCertQ.C6hStar

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The copies of `E2u(1) ⊗ y` intertwine (`cg_15_<y>_<z>` of the certificate). -/
theorem cg15 : ∀ y z (k : Fin (table.m ⟨15, by decide⟩ y z)) g,
    QTab.CGP (Mof (table.r ⟨15, by decide⟩ g)) (Mof (table.r y g)) (Mof (table.c ⟨15, by decide⟩ y z k))
      (Mof (table.r z g)) table.s := by
  intro y z
  change Fin 24 at y; change Fin 24 at z
  fin_cases y <;> fin_cases z
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_15_0_15).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_15_1_14).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_15_2_17).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_15_3_16).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_15_4_12).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_15_5_13).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_15_6_21).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_15_7_23).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_15_8_19).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_15_9_22).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_15_10_18).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_15_11_20).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_15_12_3).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_15_13_2).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_15_14_5).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_15_15_4).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_15_16_0).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_15_17_1).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_15_18_9).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_15_19_11).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_15_20_7).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_15_21_10).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_15_22_6).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_15_23_8).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The copies of `E2u(2) ⊗ y` intertwine (`cg_16_<y>_<z>` of the certificate). -/
theorem cg16 : ∀ y z (k : Fin (table.m ⟨16, by decide⟩ y z)) g,
    QTab.CGP (Mof (table.r ⟨16, by decide⟩ g)) (Mof (table.r y g)) (Mof (table.c ⟨16, by decide⟩ y z k))
      (Mof (table.r z g)) table.s := by
  intro y z
  change Fin 24 at y; change Fin 24 at z
  fin_cases y <;> fin_cases z
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_16_0_16).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_16_1_17).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_16_2_13).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_16_3_12).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_16_4_15).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_16_5_14).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_16_6_22).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_16_7_20).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_16_8_23).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_16_9_18).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_16_10_21).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_16_11_19).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_16_12_4).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_16_13_5).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_16_14_1).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_16_15_0).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_16_16_3).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_16_17_2).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_16_18_10).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_16_19_8).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_16_20_11).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_16_21_6).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_16_22_9).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_16_23_7).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The copies of `Bu ⊗ y` intertwine (`cg_17_<y>_<z>` of the certificate). -/
theorem cg17 : ∀ y z (k : Fin (table.m ⟨17, by decide⟩ y z)) g,
    QTab.CGP (Mof (table.r ⟨17, by decide⟩ g)) (Mof (table.r y g)) (Mof (table.c ⟨17, by decide⟩ y z k))
      (Mof (table.r z g)) table.s := by
  intro y z
  change Fin 24 at y; change Fin 24 at z
  fin_cases y <;> fin_cases z
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_17_0_17).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_17_1_15).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_17_2_16).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_17_3_13).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_17_4_14).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_17_5_12).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_17_6_23).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_17_7_22).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_17_8_21).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_17_9_20).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_17_10_19).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_17_11_18).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_17_12_5).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_17_13_3).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_17_14_4).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_17_15_1).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_17_16_2).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_17_17_0).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_17_18_11).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_17_19_10).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_17_20_9).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_17_21_8).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_17_22_7).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_17_23_6).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k

end TabSys.C6hStar
