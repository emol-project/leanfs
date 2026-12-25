import LeanFS.TabSysOhStarCg6
import LeanFS.TabOhStarRep

/-!
# The intertwining of the copies of the table `OhStar`, part 7 (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`; part of the modules of `TabSysOhStar`, split to keep the memory of one
module small.
-/

namespace TabSys.OhStar

open TabCertQ TabCertQ.OhStar

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The copies of `E1/2u ⊗ y` intertwine (`cg_13_<y>_<z>` of the certificate). -/
theorem cg13 : ∀ y z (k : Fin (table.m ⟨13, by decide⟩ y z)) g,
    QTab.CGP (Mof (table.r ⟨13, by decide⟩ g)) (Mof (table.r y g)) (Mof (table.c ⟨13, by decide⟩ y z k))
      (Mof (table.r z g)) table.s := by
  intro y z
  change Fin 16 at y; change Fin 16 at z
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
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_13_1_13).1 g); exact hc
    · change _ < 1 at hk; omega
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
    · have hc := QTab.CGP.mk ((cg_13_2_14).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_13_3_14).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_13_3_15).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_13_4_15).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_13_5_8).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_13_5_9).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_13_6_9).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_13_6_10).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_13_6_11).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_13_7_11).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_13_7_12).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_13_8_5).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_13_9_5).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_13_9_6).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_13_10_6).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_13_11_6).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_13_11_7).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_13_12_7).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_13_13_0).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_13_13_1).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_13_14_1).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_13_14_2).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_13_14_3).1 g); exact hc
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
    · have hc := QTab.CGP.mk ((cg_13_15_3).1 g); exact hc
    · change _ < 1 at hk; omega
  · intro k g
    rcases k with ⟨_ | k, hk⟩
    · have hc := QTab.CGP.mk ((cg_13_15_4).1 g); exact hc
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

end TabSys.OhStar
