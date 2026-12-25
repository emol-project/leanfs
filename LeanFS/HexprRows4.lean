import LeanFS.HexprTable

/-!
# Rows 041 to 051 of hexpr's chain table, checked by the kernel (stage H5)

Written by `tools/gen_hexpr_rows.py` from `checks/hexpr_rank2e_table.h` (a copy of hexpr's
`c/src/csf/rank2e_table.h`). `Row.mk m k1 k2 K i j k l chains`: `m + 1` orbitals, the ranks doubled, the places of
`i, j, k, l` (the orbitals from `0`, the lowest), and for each chain `((sgn, num, den), operators, ranks)`, with
the coefficient `sgn * sqrt (num/den)`. See `HexprRows`.
-/

namespace Hexpr

set_option maxRecDepth 100000

/-- case2, type (1 1)1, the places of i, j, k, l: 0 3 2 1. -/
def row041 : Row := ⟨3, 2, 2, 2, 0, 3, 2, 1,
  [((1, 1, 2), [.C, .A, .C, .A], [0, 1, 2]),
   ((1, 1, 6), [.C, .A, .C, .A], [2, 1, 2]),
   (((-1), 1, 3), [.C, .A, .C, .A], [2, 3, 2])]⟩
theorem row041_ok : row041.check = true := by decide +kernel

/-- case2, type (1 1)1, the places of i, j, k, l: 2 1 0 3. -/
def row042 : Row := ⟨3, 2, 2, 2, 2, 1, 0, 3,
  [(((-1), 1, 2), [.C, .A, .C, .A], [0, 1, 2]),
   (((-1), 1, 6), [.C, .A, .C, .A], [2, 1, 2]),
   ((1, 1, 3), [.C, .A, .C, .A], [2, 3, 2])]⟩
theorem row042_ok : row042.check = true := by decide +kernel

/-- case2, type (1 1)1, the places of i, j, k, l: 2 3 0 1. -/
def row043 : Row := ⟨3, 2, 2, 2, 2, 3, 0, 1,
  [((1, 2, 3), [.C, .A, .C, .A], [2, 1, 2]),
   ((1, 1, 3), [.C, .A, .C, .A], [2, 3, 2])]⟩
theorem row043_ok : row043.check = true := by decide +kernel

/-- case2, type (1 1)2, the places of i, j, k, l: 0 1 2 3. -/
def row044 : Row := ⟨3, 2, 2, 4, 0, 1, 2, 3,
  [((1, 1, 1), [.C, .A, .C, .A], [2, 3, 4])]⟩
theorem row044_ok : row044.check = true := by decide +kernel

/-- case2, type (1 1)2, the places of i, j, k, l: 0 3 2 1. -/
def row045 : Row := ⟨3, 2, 2, 4, 0, 3, 2, 1,
  [(((-1), 1, 1), [.C, .A, .C, .A], [2, 3, 4])]⟩
theorem row045_ok : row045.check = true := by decide +kernel

/-- case2, type (1 1)2, the places of i, j, k, l: 2 1 0 3. -/
def row046 : Row := ⟨3, 2, 2, 4, 2, 1, 0, 3,
  [(((-1), 1, 1), [.C, .A, .C, .A], [2, 3, 4])]⟩
theorem row046_ok : row046.check = true := by decide +kernel

/-- case2, type (1 1)2, the places of i, j, k, l: 2 3 0 1. -/
def row047 : Row := ⟨3, 2, 2, 4, 2, 3, 0, 1,
  [((1, 1, 1), [.C, .A, .C, .A], [2, 3, 4])]⟩
theorem row047_ok : row047.check = true := by decide +kernel

/-- case3, type (0 0)0, the places of i, j, k, l: 0 2 1 3. -/
def row048 : Row := ⟨3, 0, 0, 0, 0, 2, 1, 3,
  [(((-1), 1, 4), [.C, .C, .A, .A], [0, 1, 0]),
   (((-1), 3, 4), [.C, .C, .A, .A], [2, 1, 0])]⟩
theorem row048_ok : row048.check = true := by decide +kernel

/-- case3, type (0 0)0, the places of i, j, k, l: 0 3 1 2. -/
def row049 : Row := ⟨3, 0, 0, 0, 0, 3, 1, 2,
  [(((-1), 1, 4), [.C, .C, .A, .A], [0, 1, 0]),
   ((1, 3, 4), [.C, .C, .A, .A], [2, 1, 0])]⟩
theorem row049_ok : row049.check = true := by decide +kernel

/-- case3, type (0 0)0, the places of i, j, k, l: 1 2 0 3. -/
def row050 : Row := ⟨3, 0, 0, 0, 1, 2, 0, 3,
  [(((-1), 1, 4), [.C, .C, .A, .A], [0, 1, 0]),
   ((1, 3, 4), [.C, .C, .A, .A], [2, 1, 0])]⟩
theorem row050_ok : row050.check = true := by decide +kernel

/-- case3, type (0 0)0, the places of i, j, k, l: 1 3 0 2. -/
def row051 : Row := ⟨3, 0, 0, 0, 1, 3, 0, 2,
  [(((-1), 1, 4), [.C, .C, .A, .A], [0, 1, 0]),
   (((-1), 3, 4), [.C, .C, .A, .A], [2, 1, 0])]⟩
theorem row051_ok : row051.check = true := by decide +kernel

end Hexpr
