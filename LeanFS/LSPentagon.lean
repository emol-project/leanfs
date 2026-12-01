import LeanFS.LSCoupling

/-!
# The pentagon for four `LS` terms
-/

open Corep

namespace LS

/-- All couplings for four terms. -/
noncomputable def data (a b c d : ℕ × ℕ) : Data terms (terms a) (terms b) (terms c) (terms d)
    (LabLS a b) (LabLS b c) (LabLS c d) (fun x => LabLS a x) (fun x => LabLS b x)
    (fun x => LabLS x c) (fun x => LabLS x d) (fun x z => LabLS x z) where
  A₁₂ := coupLS a b
  A₂₃ := coupLS b c
  A₃₄ := coupLS c d
  B₁ x := coupLS a x
  B₂ x := coupLS b x
  B₃ x := coupLS x c
  B₄ x := coupLS x d
  B₅ x z := coupLS x z

/-- **The pentagon for four terms**: `M(T₃,T₄) M(T₂,T₃) M(T₁,T₂) = M(T₅,T₄) M(T₁,T₅)` in every target. -/
theorem pentagonLS (a b c d u : ℕ × ℕ) : type_of% (pentagon distinct (data a b c d) u) :=
  pentagon distinct (data a b c d) u

end LS
