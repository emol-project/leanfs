import LeanFS.TabCertK8

/-!
# The check of `SixZ` row by row (stage B2)

(written by `tools/gen_lean_field.py` from `LeanFS/TabSixRow.lean`; do not edit)

For a large 6-Γ block the kernel check `TabCertK8.sixCheck` in one declaration needs much memory (the block
`(Γ₈ Γ₈ Γ₈ Γ₈)` of `O*`, 11 × 11 on `64 × 4` trees, about 5 GB above the imports). Here the same facts are
checked in pieces: `sixRow i` (row `i` of `s L = F R` and the inner products of `R i` with all `R j`) and
`unitCheck` (`F Fᴴ = s² 1`), each in its own declaration; `sixZ_of_rows` puts them together.
-/

namespace TabCertK8

/-- Row `i` of the check of `SixZ`: `s L i = (F R) i` and `tr (R iᴴ R j) = s⁴ d δ` for all `j`. -/
def sixRow {n N d : ℕ} (s : ℤ) (L R : Fin n → MV N d) (F : MV n n) (i : Fin n) : Bool :=
  eqW (scW s (L i)) (gaugeW F R i) &&
    allF n fun j => OQ.eq (ipW (R i) (R j)) (if i = j then OQ.lit (s ^ 4 * d) else V.z)

/-- The unitarity part of the check of `SixZ`: `F Fᴴ = s² 1`. -/
def unitCheck {n : ℕ} (s : ℤ) (F : MV n n) : Bool := eqW (mmW F (adjW F)) (scW (s ^ 2) oneW)

/-- **`SixZ` from its rows**: the same conclusion as `sixZ_of_check`, from one check per row and one for
unitarity. -/
theorem sixZ_of_rows {n N d : ℕ} {s : ℤ} {L R : Fin n → MV N d} {F : MV n n}
    (hu : unitCheck s F = true) (hr : ∀ i, sixRow s L R F i = true) :
    SixZ s (fun i => Mof (L i)) (fun i => Mof (R i)) (Mof F) := by
  refine ⟨fun i => ?_, ?_, fun i j => ?_⟩
  · have h := hr i
    simp only [sixRow, Bool.and_eq_true] at h
    rw [← Mof_sc, ← Mof_gauge]; exact eqW_sound h.1
  · rw [← Mof_adj, ← Mof_mm, ← Mof_one, ← Mof_sc]; exact eqW_sound hu
  · have h := hr i
    simp only [sixRow, Bool.and_eq_true] at h
    have e := dq_eq.1 (allF_sound h.2 j)
    rw [dq_ipW] at e
    rw [e]
    split_ifs
    · exact dq_lit _
    · exact dq_z

end TabCertK8
