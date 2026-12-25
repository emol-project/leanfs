import LeanFS.TabSysD6hStarCg4
import LeanFS.TabD6hStarRep

/-!
# The intertwining of the copies of the table `D6hStar`, part 5 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`; part of the modules of `TabSysD6hStar`, split to keep the memory of one
module small.
-/

namespace TabSys.D6hStar

open TabCertQ TabCertQ.D6hStar

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The copies of `B1u ⊗ y` intertwine (`cg_13_<y>_<z>` of the certificate). -/
theorem cg13 : ∀ y z (k : Fin (table.m ⟨13, by decide⟩ y z)) g,
    QTab.CGP (Mof (table.r ⟨13, by decide⟩ g)) (Mof (table.r y g)) (Mof (table.c ⟨13, by decide⟩ y z k))
      (Mof (table.r z g)) table.s := by
  intro y z
  change Fin 18 at y; change Fin 18 at z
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
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_13_0_13).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_13_1_14).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_13_2_12).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_13_3_11).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_13_4_9).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_13_5_10).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_13_6_17).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_13_7_16).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_13_8_15).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k; exact Fin.elim0 k
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_13_9_4).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_13_10_5).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_13_11_3).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_13_12_2).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_13_13_0).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_13_14_1).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_13_15_8).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_13_16_7).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_13_17_6).1 g); exact hc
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The copies of `B2u ⊗ y` intertwine (`cg_14_<y>_<z>` of the certificate). -/
theorem cg14 : ∀ y z (k : Fin (table.m ⟨14, by decide⟩ y z)) g,
    QTab.CGP (Mof (table.r ⟨14, by decide⟩ g)) (Mof (table.r y g)) (Mof (table.c ⟨14, by decide⟩ y z k))
      (Mof (table.r z g)) table.s := by
  intro y z
  change Fin 18 at y; change Fin 18 at z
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
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_14_0_14).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_14_1_13).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_14_2_12).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_14_3_11).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_14_4_10).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_14_5_9).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_14_6_17).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_14_7_16).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_14_8_15).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_14_9_5).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_14_10_4).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_14_11_3).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_14_12_2).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_14_13_1).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_14_14_0).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_14_15_8).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_14_16_7).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_14_17_6).1 g); exact hc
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The copies of `E1/2u ⊗ y` intertwine (`cg_15_<y>_<z>` of the certificate). -/
theorem cg15 : ∀ y z (k : Fin (table.m ⟨15, by decide⟩ y z)) g,
    QTab.CGP (Mof (table.r ⟨15, by decide⟩ g)) (Mof (table.r y g)) (Mof (table.c ⟨15, by decide⟩ y z k))
      (Mof (table.r z g)) table.s := by
  intro y z
  change Fin 18 at y; change Fin 18 at z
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
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_15_1_15).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_15_2_15).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_15_2_16).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_15_3_16).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_15_3_17).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_15_4_17).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_15_5_17).1 g); exact hc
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
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_15_6_9).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_15_6_10).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_15_6_11).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_15_7_11).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_15_7_12).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_15_8_12).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_15_8_13).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_15_8_14).1 g); exact hc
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
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_15_9_6).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_15_10_6).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_15_11_6).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_15_11_7).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_15_12_7).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_15_12_8).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_15_13_8).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_15_14_8).1 g); exact hc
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
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_15_15_0).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_15_15_1).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_15_15_2).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_15_16_2).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_15_16_3).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_15_17_3).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_15_17_4).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_15_17_5).1 g); exact hc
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

end TabSys.D6hStar
