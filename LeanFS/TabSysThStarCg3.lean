import LeanFS.TabSysThStarCg2
import LeanFS.TabThStarRep

/-!
# The intertwining of the copies of the table `ThStar`, part 3 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`; part of the modules of `TabSysThStar`, split to keep the memory of one
module small.
-/

namespace TabSys.ThStar

open TabCertQ TabCertQ.ThStar

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The copies of `Eu(1) ⊗ y` intertwine (`cg_9_<y>_<z>` of the certificate). -/
theorem cg9 : ∀ y z (k : Fin (table.m ⟨9, by decide⟩ y z)) g,
    QTab.CGP (Mof (table.r ⟨9, by decide⟩ g)) (Mof (table.r y g)) (Mof (table.c ⟨9, by decide⟩ y z k))
      (Mof (table.r z g)) table.s := by
  intro y z
  change Fin 14 at y; change Fin 14 at z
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
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_9_0_9).1 g); exact hc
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
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_9_1_8).1 g); exact hc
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
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_9_2_10).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_9_3_7).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_9_4_12).1 g); exact hc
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
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_9_5_13).1 g); exact hc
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
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_9_6_11).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_9_7_2).1 g); exact hc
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
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_9_8_1).1 g); exact hc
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
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_9_9_3).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_9_10_0).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_9_11_5).1 g); exact hc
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
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_9_12_6).1 g); exact hc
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
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_9_13_4).1 g); exact hc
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The copies of `Eu(2) ⊗ y` intertwine (`cg_10_<y>_<z>` of the certificate). -/
theorem cg10 : ∀ y z (k : Fin (table.m ⟨10, by decide⟩ y z)) g,
    QTab.CGP (Mof (table.r ⟨10, by decide⟩ g)) (Mof (table.r y g)) (Mof (table.c ⟨10, by decide⟩ y z k))
      (Mof (table.r z g)) table.s := by
  intro y z
  change Fin 14 at y; change Fin 14 at z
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
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_10_0_10).1 g); exact hc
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
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_10_1_8).1 g); exact hc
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
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_10_2_7).1 g); exact hc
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
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_10_3_9).1 g); exact hc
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
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_10_4_13).1 g); exact hc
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
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_10_5_11).1 g); exact hc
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
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_10_6_12).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_10_7_3).1 g); exact hc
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
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_10_8_1).1 g); exact hc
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
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_10_9_0).1 g); exact hc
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
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_10_10_2).1 g); exact hc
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
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_10_11_6).1 g); exact hc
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
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_10_12_4).1 g); exact hc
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
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_10_13_5).1 g); exact hc
    · change _ < 1 at hk; omega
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
/-- The copies of `E1/2u ⊗ y` intertwine (`cg_11_<y>_<z>` of the certificate). -/
theorem cg11 : ∀ y z (k : Fin (table.m ⟨11, by decide⟩ y z)) g,
    QTab.CGP (Mof (table.r ⟨11, by decide⟩ g)) (Mof (table.r y g)) (Mof (table.c ⟨11, by decide⟩ y z k))
      (Mof (table.r z g)) table.s := by
  intro y z
  change Fin 14 at y; change Fin 14 at z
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
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_11_0_11).1 g); exact hc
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
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_11_1_11).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_11_1_12).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_11_1_13).1 g); exact hc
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
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_11_2_12).1 g); exact hc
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
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_11_3_13).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_11_4_7).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_11_4_8).1 g); exact hc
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
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_11_5_8).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_11_5_9).1 g); exact hc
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
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_11_6_8).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_11_6_10).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_11_7_4).1 g); exact hc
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
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_11_8_4).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_11_8_5).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_11_8_6).1 g); exact hc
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
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_11_9_5).1 g); exact hc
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
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_11_10_6).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_11_11_0).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_11_11_1).1 g); exact hc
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
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_11_12_1).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_11_12_2).1 g); exact hc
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
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_11_13_1).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_11_13_3).1 g); exact hc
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

end TabSys.ThStar
