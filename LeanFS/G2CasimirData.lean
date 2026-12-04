import LeanFS.G2Schur

/-!
# The data of `G2Casimir` (stage 245, step C4c-10)

The basis `bX` of `g₂`, the partner `pc`, the weights `wc` (168 times the inverse of the trace form), the structure
constants `fZ` (`2 [X_a, X_b] = ∑ fZ_abd X_d`), from `checks/check_casimir.py --lean`, and the integer facts by
`decide +kernel`: the invariance `inv_eq`, `br_eq`, and the Casimir times 168 on `V₇` (336), on the basis of `g₂`
(672, one theorem per element) and at the tops of the 27s (784) and the 77 (1344, one theorem per first index).
Kept apart from `G2Casimir` so that the proofs build without checking the numbers again (about 7 minutes).
-/

namespace G2Phi

open Submodule Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

/-! ### The data (`checks/check_casimir.py --lean`) -/

/-- The basis of `g₂` in the order of `bZ` through `finSumFinEquiv`. -/
def bX : Fin 14 → Matrix (Fin 7) (Fin 7) ℤ :=
  ![Lp, Lm, Lz, Yv 0, Yv 1, Yv 2, Yv 3, Yv 4, Yv 5, Yv 6, Yv 7, Yv 8, Yv 9, Yv 10]

lemma bX_eq (i : Fin 14) : bX i = bZ (finSumFinEquiv.symm i) := by
  fin_cases i <;> rfl

def pc : Fin 14 → Fin 14 := ![1, 0, 2, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3]

def wc : Fin 14 → ℤ := ![3, 3, 6, (-2), 2, (-2), 2, (-2), 2, (-2), 2, (-2), 2, (-2)]

def fZ : Fin 14 → Fin 14 → Fin 14 → ℤ := ![![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![(-2), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 36, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 48, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 56, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 60, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 60, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 56, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 48, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0]],
  ![![0, 0, (-4), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
  ![![2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, (-2), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, (-2), 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-4), 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-6), 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-8), 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-10)]],
  ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, (-2), 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, (-10), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, (-6), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, (-18), 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, (-28), 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, (-28), 0, 0, 0, 0, 0, 0, 0], ![3, 0, 0, 0, 0, 0, 0, (-18), 0, 0, 0, 0, 0, 0], ![0, 0, (-30), 0, 0, 0, 0, 0, (-6), 0, 0, 0, 0, 0]],
  ![![0, 0, 0, (-20), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, (-2), 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, (-8), 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![(-3), 0, 0, 0, 0, 0, 0, (-10), 0, 0, 0, 0, 0, 0], ![0, 0, 24, 0, 0, 0, 0, 0, (-12), 0, 0, 0, 0, 0], ![0, (-30), 0, 0, 0, 0, 0, 0, 0, (-6), 0, 0, 0, 0]],
  ![![0, 0, 0, 0, (-36), 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, (-2), 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, (-6), 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, (-6), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, (-6), 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0], ![3, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0], ![0, 0, (-18), 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0], ![0, 54, 0, 0, 0, 0, 0, 0, 0, (-6), 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-6), 0, 0, 0]],
  ![![0, 0, 0, 0, 0, (-48), 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, (-2), 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, (-4), 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, (-8), 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, (-8), 0, 0, 0, 0, 0, 0, 0], ![(-3), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 12, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0], ![0, (-72), 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-6), 0, 0]],
  ![![0, 0, 0, 0, 0, 0, (-56), 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, (-2), 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, (-2), 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, (-6), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![3, 0, 0, 0, 0, 0, 0, (-8), 0, 0, 0, 0, 0, 0], ![0, 0, (-6), 0, 0, 0, 0, 0, (-8), 0, 0, 0, 0, 0], ![0, 84, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-6), 0]],
  ![![0, 0, 0, 0, 0, 0, 0, (-60), 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, (-2), 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, (-12), 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, (-2), 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0], ![(-3), 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, (-90), 0, 0, 0, 0, 0, 0, 0, (-8), 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-8), 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-6)]],
  ![![0, 0, 0, 0, 0, 0, 0, 0, (-60), 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-2), 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0], ![0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, (-10), 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, (-10), 0, 0, 0, 0, 0, 0, 0], ![3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 6, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0], ![0, 90, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-10), 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-10), 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
  ![![0, 0, 0, 0, 0, 0, 0, 0, 0, (-56), 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-2), 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0], ![0, 0, 0, 0, 0, 28, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![(-3), 0, 0, 0, 0, 0, 0, (-10), 0, 0, 0, 0, 0, 0], ![0, 0, (-12), 0, 0, 0, 0, 0, (-8), 0, 0, 0, 0, 0], ![0, (-84), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-28)], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
  ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-48), 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-2), 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0], ![0, 0, 0, 0, 0, 0, 28, 0, 0, 0, 0, 0, 0, 0], ![3, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0], ![0, 0, 18, 0, 0, 0, 0, 0, (-2), 0, 0, 0, 0, 0], ![0, 72, 0, 0, 0, 0, 0, 0, 0, (-8), 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-8), 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-2), 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 28], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
  ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-36), 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-2)], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0], ![(-3), 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0], ![0, 0, (-24), 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0], ![0, (-54), 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-6), 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-12), 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-18)], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
  ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-20), 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10], ![0, 0, 30, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0], ![0, 30, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]]

/-- The tops of the 27 of `⋀³V₇` and of the 77 (the top of `Sym²₀V₇` is `SZ 0`). -/
def t27 (i j k : Fin 7) : ℤ := e3 0 1 2 i j k
def t77 (i j k : Fin 7) : ℤ := if i = 0 ∧ j = 0 ∧ k = 0 then 1 else 0

theorem pc_pc : ∀ b, pc (pc b) = b := by decide
theorem inv_eq : ∀ a x y, wc (pc y) * fZ a (pc y) x + wc x * fZ a (pc x) y = 0 := by decide +kernel
set_option maxHeartbeats 0 in
theorem br_eq : ∀ a b i j, 2 * ∑ k, (bX a i k * bX b k j - bX b i k * bX a k j) = ∑ d, fZ a b d * bX d i j := by
  decide +kernel
theorem cas7Z : ∀ i j, ∑ b, wc b * ∑ k, bX b i k * bX (pc b) k j = if i = j then 336 else 0 := by decide +kernel
set_option maxHeartbeats 0 in
theorem cas27sZ : ∀ i j, ∑ b, wc b * actSZ (bX b) (actSZ (bX (pc b)) (SZ 0)) i j = 784 * SZ 0 i j := by
  decide +kernel
theorem VZ0 : ∀ s : Fin 35, VZ 0 s = if s = 1 then 1 else 0 := by decide +kernel
set_option maxHeartbeats 0 in
theorem symZ0 : ∀ i j k : Fin 7, symZ 0 i j k = t77 i j k := by decide +kernel

set_option maxHeartbeats 0 in
theorem cas14Z_0 : ∀ i j, ∑ b, wc b * adZ (bX b) (adZ (bX (pc b)) (bX 0)) i j = 672 * bX 0 i j := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem cas14Z_1 : ∀ i j, ∑ b, wc b * adZ (bX b) (adZ (bX (pc b)) (bX 1)) i j = 672 * bX 1 i j := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem cas14Z_2 : ∀ i j, ∑ b, wc b * adZ (bX b) (adZ (bX (pc b)) (bX 2)) i j = 672 * bX 2 i j := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem cas14Z_3 : ∀ i j, ∑ b, wc b * adZ (bX b) (adZ (bX (pc b)) (bX 3)) i j = 672 * bX 3 i j := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem cas14Z_4 : ∀ i j, ∑ b, wc b * adZ (bX b) (adZ (bX (pc b)) (bX 4)) i j = 672 * bX 4 i j := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem cas14Z_5 : ∀ i j, ∑ b, wc b * adZ (bX b) (adZ (bX (pc b)) (bX 5)) i j = 672 * bX 5 i j := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem cas14Z_6 : ∀ i j, ∑ b, wc b * adZ (bX b) (adZ (bX (pc b)) (bX 6)) i j = 672 * bX 6 i j := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem cas14Z_7 : ∀ i j, ∑ b, wc b * adZ (bX b) (adZ (bX (pc b)) (bX 7)) i j = 672 * bX 7 i j := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem cas14Z_8 : ∀ i j, ∑ b, wc b * adZ (bX b) (adZ (bX (pc b)) (bX 8)) i j = 672 * bX 8 i j := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem cas14Z_9 : ∀ i j, ∑ b, wc b * adZ (bX b) (adZ (bX (pc b)) (bX 9)) i j = 672 * bX 9 i j := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem cas14Z_10 : ∀ i j, ∑ b, wc b * adZ (bX b) (adZ (bX (pc b)) (bX 10)) i j = 672 * bX 10 i j := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem cas14Z_11 : ∀ i j, ∑ b, wc b * adZ (bX b) (adZ (bX (pc b)) (bX 11)) i j = 672 * bX 11 i j := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem cas14Z_12 : ∀ i j, ∑ b, wc b * adZ (bX b) (adZ (bX (pc b)) (bX 12)) i j = 672 * bX 12 i j := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem cas14Z_13 : ∀ i j, ∑ b, wc b * adZ (bX b) (adZ (bX (pc b)) (bX 13)) i j = 672 * bX 13 i j := by
  decide +kernel

theorem cas14Z : ∀ a i j, ∑ b, wc b * adZ (bX b) (adZ (bX (pc b)) (bX a)) i j = 672 * bX a i j := by
  intro a
  fin_cases a
  exacts [cas14Z_0, cas14Z_1, cas14Z_2, cas14Z_3, cas14Z_4, cas14Z_5, cas14Z_6, cas14Z_7, cas14Z_8, cas14Z_9, cas14Z_10, cas14Z_11, cas14Z_12, cas14Z_13]

set_option maxHeartbeats 0 in
theorem cas27Z_0 : ∀ j k, ∑ b, wc b * actZ (bX b) (actZ (bX (pc b)) t27) 0 j k = 784 * t27 0 j k := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem cas27Z_1 : ∀ j k, ∑ b, wc b * actZ (bX b) (actZ (bX (pc b)) t27) 1 j k = 784 * t27 1 j k := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem cas27Z_2 : ∀ j k, ∑ b, wc b * actZ (bX b) (actZ (bX (pc b)) t27) 2 j k = 784 * t27 2 j k := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem cas27Z_3 : ∀ j k, ∑ b, wc b * actZ (bX b) (actZ (bX (pc b)) t27) 3 j k = 784 * t27 3 j k := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem cas27Z_4 : ∀ j k, ∑ b, wc b * actZ (bX b) (actZ (bX (pc b)) t27) 4 j k = 784 * t27 4 j k := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem cas27Z_5 : ∀ j k, ∑ b, wc b * actZ (bX b) (actZ (bX (pc b)) t27) 5 j k = 784 * t27 5 j k := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem cas27Z_6 : ∀ j k, ∑ b, wc b * actZ (bX b) (actZ (bX (pc b)) t27) 6 j k = 784 * t27 6 j k := by
  decide +kernel

theorem cas27Z : ∀ i j k, ∑ b, wc b * actZ (bX b) (actZ (bX (pc b)) t27) i j k = 784 * t27 i j k := by
  intro i
  fin_cases i
  exacts [cas27Z_0, cas27Z_1, cas27Z_2, cas27Z_3, cas27Z_4, cas27Z_5, cas27Z_6]

set_option maxHeartbeats 0 in
theorem cas77Z_0 : ∀ j k, ∑ b, wc b * actZ (bX b) (actZ (bX (pc b)) t77) 0 j k = 1344 * t77 0 j k := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem cas77Z_1 : ∀ j k, ∑ b, wc b * actZ (bX b) (actZ (bX (pc b)) t77) 1 j k = 1344 * t77 1 j k := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem cas77Z_2 : ∀ j k, ∑ b, wc b * actZ (bX b) (actZ (bX (pc b)) t77) 2 j k = 1344 * t77 2 j k := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem cas77Z_3 : ∀ j k, ∑ b, wc b * actZ (bX b) (actZ (bX (pc b)) t77) 3 j k = 1344 * t77 3 j k := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem cas77Z_4 : ∀ j k, ∑ b, wc b * actZ (bX b) (actZ (bX (pc b)) t77) 4 j k = 1344 * t77 4 j k := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem cas77Z_5 : ∀ j k, ∑ b, wc b * actZ (bX b) (actZ (bX (pc b)) t77) 5 j k = 1344 * t77 5 j k := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem cas77Z_6 : ∀ j k, ∑ b, wc b * actZ (bX b) (actZ (bX (pc b)) t77) 6 j k = 1344 * t77 6 j k := by
  decide +kernel

theorem cas77Z : ∀ i j k, ∑ b, wc b * actZ (bX b) (actZ (bX (pc b)) t77) i j k = 1344 * t77 i j k := by
  intro i
  fin_cases i
  exacts [cas77Z_0, cas77Z_1, cas77Z_2, cas77Z_3, cas77Z_4, cas77Z_5, cas77Z_6]

end

end G2Phi
