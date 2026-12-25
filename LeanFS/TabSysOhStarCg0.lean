import LeanFS.TabSysOhStarChk4
import LeanFS.TabOhStarRep

/-!
# The intertwining of the copies of the table `OhStar`, part 0 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`; part of the modules of `TabSysOhStar`, split to keep the memory of one
module small.
-/

namespace TabSys.OhStar

open TabCertQ TabCertQ.OhStar

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The copies of `A1g ⊗ y` intertwine (`cg_0_<y>_<z>` of the certificate). -/
theorem cg0 : ∀ y z (k : Fin (table.m ⟨0, by decide⟩ y z)) g,
    QTab.CGP (Mof (table.r ⟨0, by decide⟩ g)) (Mof (table.r y g)) (Mof (table.c ⟨0, by decide⟩ y z k))
      (Mof (table.r z g)) table.s := by
  intro y z
  change Fin 16 at y; change Fin 16 at z
  fin_cases y <;> fin_cases z
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_0_0_0).1 g); exact hc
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
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_0_1_1).1 g); exact hc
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
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_0_2_2).1 g); exact hc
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
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_0_3_3).1 g); exact hc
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
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_0_4_4).1 g); exact hc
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
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_0_5_5).1 g); exact hc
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
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_0_6_6).1 g); exact hc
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
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_0_7_7).1 g); exact hc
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
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_0_8_8).1 g); exact hc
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
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_0_9_9).1 g); exact hc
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
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_0_10_10).1 g); exact hc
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
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_0_11_11).1 g); exact hc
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
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_0_12_12).1 g); exact hc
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
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_0_13_13).1 g); exact hc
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
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_0_14_14).1 g); exact hc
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
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_0_15_15).1 g); exact hc
    · change _ < 1 at hk; omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The copies of `T1g ⊗ y` intertwine (`cg_1_<y>_<z>` of the certificate). -/
theorem cg1 : ∀ y z (k : Fin (table.m ⟨1, by decide⟩ y z)) g,
    QTab.CGP (Mof (table.r ⟨1, by decide⟩ g)) (Mof (table.r y g)) (Mof (table.c ⟨1, by decide⟩ y z k))
      (Mof (table.r z g)) table.s := by
  intro y z
  change Fin 16 at y; change Fin 16 at z
  fin_cases y <;> fin_cases z
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_1_0_1).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_1_1_0).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_1_1_1).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_1_1_2).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_1_1_3).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_1_2_1).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_1_2_3).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_1_3_1).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_1_3_2).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_1_3_3).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_1_3_4).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_1_4_3).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_1_5_5).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_1_5_6).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_1_6_5).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k g
    rcases k with ⟨_ | _ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_1_6_6).1 g); exact hc
    · have hc := QTab.CGP.mk ((cg_1_6_6).2.1 g); exact hc
    · change _ < 2 at hk; omega
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_1_6_7).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_1_7_6).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_1_7_7).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_1_8_9).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_1_9_8).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_1_9_9).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_1_9_10).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_1_9_11).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_1_10_9).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_1_10_11).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_1_11_9).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_1_11_10).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_1_11_11).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_1_11_12).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_1_12_11).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_1_13_13).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_1_13_14).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_1_14_13).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k g
    rcases k with ⟨_ | _ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_1_14_14).1 g); exact hc
    · have hc := QTab.CGP.mk ((cg_1_14_14).2.1 g); exact hc
    · change _ < 2 at hk; omega
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_1_14_15).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_1_15_14).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_1_15_15).1 g); exact hc
    · change _ < 1 at hk; omega

end TabSys.OhStar
