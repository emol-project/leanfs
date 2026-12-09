import LeanFS.TabCertK5

/-!
# The orthogonality of the characters row by row (tables over `ℤ[√2, √5, √(10 + 2√5), i]`)

(written by `tools/gen_lean_field.py` from `LeanFS/TabChiRow.lean`; do not edit)

For a table with many irreps the kernel check `TabCertK5.chiCheck` in one declaration needs much memory (`T_h*`,
14 irreps on 48 elements: about 4.5 GB above the imports). Here row `x` of the check (`chiRow`, the products of
the character `x` with all the characters) is its own declaration; `chi_of_rows` gives the same conclusion as
`TabCertK5.chi_of_check`.
-/

namespace TabCertK5

/-- Row `x` of `chiCheck`: the character `x` against every character `y`. -/
def chiRow {N k : ℕ} (t : ℤ) (chi : Fin k → Fin N → V) (x : Fin k) : Bool :=
  allF k fun y => OQ.eq (sumV N fun g => OQ.mul (chi x g) (cjV (chi y g))) (if x = y then OQ.lit t else V.z)

/-- **The characters are orthogonal**, from one check per row. -/
theorem chi_of_rows {N k : ℕ} {t : ℤ} {chi : Fin k → Fin N → V} (h : ∀ x, chiRow t chi x = true)
    (x y : Fin k) : ∑ g, dq (chi x g) * cj (dq (chi y g)) = if x = y then (t : Zq) else 0 := by
  have e := dq_eq.1 (allF_sound (h x) y)
  simp only [dq_sumV, dq_mul, dq_cj] at e
  rw [e]
  split_ifs
  · exact dq_lit _
  · exact dq_z

end TabCertK5
