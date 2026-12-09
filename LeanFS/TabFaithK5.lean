import LeanFS.TabCertK5

/-!
# Two or three irreps that separate the elements (tables over `ℤ[√2, √5, √(10 + 2√5), i]`)

(written by `tools/gen_lean_field.py` from `LeanFS/TabFaith.lean`; do not edit)

`TabCertK5.faith_of_check` shows that one irrep of a table separates the elements, so that the multiplication
table is that of a group of matrices. Some groups have no faithful irrep: `C₂ᵥ` and `D₂` (the Klein group),
several products `G × Cᵢ` and all the double groups `G* × Cᵢ` with inversion (in `O* × Cᵢ` the elements `(g, E)` and
`(-g, I)` have the same matrix in every spinor irrep of parity `u`). For them two irreps together separate the
elements (`faith2_of_check`): an injective map into a product of two matrix groups; for `D₂ₕ = C₂ × C₂ × C₂`
three (`faith3_of_check`).
-/

namespace TabCertK5

/-- Row `g` of the check that the irreps `r₁`, `r₂` together separate the elements. -/
def faith2Row {N n m : ℕ} (r₁ : Fin N → MV n n) (r₂ : Fin N → MV m m) (g : Fin N) : Bool :=
  allF N fun h => !(eqW (r₁ g) (r₁ h) && eqW (r₂ g) (r₂ h)) || decide (g = h)

def faith2Check {N n m : ℕ} (r₁ : Fin N → MV n n) (r₂ : Fin N → MV m m) : Bool :=
  allF N (faith2Row r₁ r₂)

/-- **Two irreps separate the elements.** -/
theorem faith2_of_check {N n m : ℕ} {r₁ : Fin N → MV n n} {r₂ : Fin N → MV m m}
    (h : faith2Check r₁ r₂ = true) (g g' : Fin N) (e₁ : Mof (r₁ g) = Mof (r₁ g'))
    (e₂ : Mof (r₂ g) = Mof (r₂ g')) : g = g' := by
  have h' := allF_sound (allF_sound h g) g'
  rw [eqW_of_eq e₁, eqW_of_eq e₂] at h'
  simpa using h'

/-- Row `g` of the check that the irreps `r₁`, `r₂`, `r₃` together separate the elements. -/
def faith3Row {N n m k : ℕ} (r₁ : Fin N → MV n n) (r₂ : Fin N → MV m m) (r₃ : Fin N → MV k k) (g : Fin N) :
    Bool :=
  allF N fun h => !(eqW (r₁ g) (r₁ h) && eqW (r₂ g) (r₂ h) && eqW (r₃ g) (r₃ h)) || decide (g = h)

def faith3Check {N n m k : ℕ} (r₁ : Fin N → MV n n) (r₂ : Fin N → MV m m) (r₃ : Fin N → MV k k) : Bool :=
  allF N (faith3Row r₁ r₂ r₃)

/-- **Three irreps separate the elements** (for `D₂ₕ = C₂ × C₂ × C₂`). -/
theorem faith3_of_check {N n m k : ℕ} {r₁ : Fin N → MV n n} {r₂ : Fin N → MV m m} {r₃ : Fin N → MV k k}
    (h : faith3Check r₁ r₂ r₃ = true) (g g' : Fin N) (e₁ : Mof (r₁ g) = Mof (r₁ g'))
    (e₂ : Mof (r₂ g) = Mof (r₂ g')) (e₃ : Mof (r₃ g) = Mof (r₃ g')) : g = g' := by
  have h' := allF_sound (allF_sound h g) g'
  rw [eqW_of_eq e₁, eqW_of_eq e₂, eqW_of_eq e₃] at h'
  simpa using h'

end TabCertK5
