import LeanFS.So210Data

/-! # Facts for `(210)`: generators, brackets, heights (stage 248)

By `decide +kernel`, one theorem per basis vector (a fact for many vectors at once uses too much memory), recombined by `fin_cases`. -/

namespace G2Phi

open Matrix

theorem wZ_top : wZ 0 0 0 1 = 1 := by decide +kernel

theorem sE_so : ∀ j, (sE j)ᵀ * Bf + Bf * sE j = 0 := by decide +kernel

theorem sF_so : ∀ j, (sF j)ᵀ * Bf + Bf * sF j = 0 := by decide +kernel

theorem gB_EF : gb21 0 = sE 0 ∧ gb21 1 = sE 1 ∧ gb21 2 = sE 2 ∧ gb21 3 = sF 0 ∧ gb21 4 = sF 1 ∧ gb21 5 = sF 2 := by
  decide +kernel

theorem gB_br : ∀ b : Fin 21, 6 ≤ b.val → gxa b < b ∧ gxb b < b ∧ gxc b ≠ 0 ∧
    gxc b • gb21 b = gb21 (gxa b) * gb21 (gxb b) - gb21 (gxb b) * gb21 (gxa b) := by decide +kernel

theorem cX_gB : ∀ c, cxd c ≠ 0 ∧ cxd c • cX c = ∑ b, cxn c b • gb21 b := by decide +kernel

theorem E_up : ∀ j t m, ecf j t m ≠ 0 → ht105 t < ht105 (eix j t m) := by decide +kernel

theorem dd_ne : (∀ j t, edd j t ≠ 0) ∧ (∀ j t, fdd j t ≠ 0) ∧ (∀ k, gdd k ≠ 0) ∧ ∀ k, k ≠ 0 → rdiag k ≠ 0 := by
  decide +kernel

theorem gen_lt : ∀ k m, gcf k m ≠ 0 → gix k m < k := by decide +kernel


end G2Phi
