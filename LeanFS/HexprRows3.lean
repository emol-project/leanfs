import LeanFS.HexprTable

/-!
# Rows 026 to 040 of hexpr's chain table, checked by the kernel (stage H5)

Written by `tools/gen_hexpr_rows.py` from `checks/hexpr_rank2e_table.h` (a copy of hexpr's
`c/src/csf/rank2e_table.h`). `Row.mk m k1 k2 K i j k l chains`: `m + 1` orbitals, the ranks doubled, the places of
`i, j, k, l` (the orbitals from `0`, the lowest), and for each chain `((sgn, num, den), operators, ranks)`, with
the coefficient `sgn * sqrt (num/den)`. See `HexprRows`.
-/

namespace Hexpr

set_option maxRecDepth 100000

/-- case2, type (0 0)0, the places of i, j, k, l: 2 1 0 3. -/
def row026 : Row := ⟨3, 0, 0, 0, 2, 1, 0, 3,
  [(((-1), 1, 4), [.C, .A, .C, .A], [0, 1, 0]),
   ((1, 3, 4), [.C, .A, .C, .A], [2, 1, 0])]⟩
theorem row026_ok : row026.check = true := by decide +kernel

/-- case2, type (0 0)0, the places of i, j, k, l: 2 3 0 1. -/
def row027 : Row := ⟨3, 0, 0, 0, 2, 3, 0, 1,
  [((1, 1, 1), [.C, .A, .C, .A], [0, 1, 0])]⟩
theorem row027_ok : row027.check = true := by decide +kernel

/-- case2, type (1 0)1, the places of i, j, k, l: 0 1 2 3. -/
def row028 : Row := ⟨3, 2, 0, 2, 0, 1, 2, 3,
  [((1, 1, 3), [.C, .A, .C, .A], [2, 1, 2]),
   (((-1), 2, 3), [.C, .A, .C, .A], [2, 3, 2])]⟩
theorem row028_ok : row028.check = true := by decide +kernel

/-- case2, type (1 0)1, the places of i, j, k, l: 0 3 2 1. -/
def row029 : Row := ⟨3, 2, 0, 2, 0, 3, 2, 1,
  [((1, 1, 4), [.C, .A, .C, .A], [0, 1, 2]),
   (((-1), 3, 4), [.C, .A, .C, .A], [2, 1, 2])]⟩
theorem row029_ok : row029.check = true := by decide +kernel

/-- case2, type (1 0)1, the places of i, j, k, l: 2 1 0 3. -/
def row030 : Row := ⟨3, 2, 0, 2, 2, 1, 0, 3,
  [((1, 1, 4), [.C, .A, .C, .A], [0, 1, 2]),
   ((1, 1, 12), [.C, .A, .C, .A], [2, 1, 2]),
   ((1, 2, 3), [.C, .A, .C, .A], [2, 3, 2])]⟩
theorem row030_ok : row030.check = true := by decide +kernel

/-- case2, type (1 0)1, the places of i, j, k, l: 2 3 0 1. -/
def row031 : Row := ⟨3, 2, 0, 2, 2, 3, 0, 1,
  [(((-1), 1, 1), [.C, .A, .C, .A], [0, 1, 2])]⟩
theorem row031_ok : row031.check = true := by decide +kernel

/-- case2, type (0 1)1, the places of i, j, k, l: 0 1 2 3. -/
def row032 : Row := ⟨3, 0, 2, 2, 0, 1, 2, 3,
  [(((-1), 1, 1), [.C, .A, .C, .A], [0, 1, 2])]⟩
theorem row032_ok : row032.check = true := by decide +kernel

/-- case2, type (0 1)1, the places of i, j, k, l: 0 3 2 1. -/
def row033 : Row := ⟨3, 0, 2, 2, 0, 3, 2, 1,
  [((1, 1, 4), [.C, .A, .C, .A], [0, 1, 2]),
   ((1, 1, 12), [.C, .A, .C, .A], [2, 1, 2]),
   ((1, 2, 3), [.C, .A, .C, .A], [2, 3, 2])]⟩
theorem row033_ok : row033.check = true := by decide +kernel

/-- case2, type (0 1)1, the places of i, j, k, l: 2 1 0 3. -/
def row034 : Row := ⟨3, 0, 2, 2, 2, 1, 0, 3,
  [((1, 1, 4), [.C, .A, .C, .A], [0, 1, 2]),
   (((-1), 3, 4), [.C, .A, .C, .A], [2, 1, 2])]⟩
theorem row034_ok : row034.check = true := by decide +kernel

/-- case2, type (0 1)1, the places of i, j, k, l: 2 3 0 1. -/
def row035 : Row := ⟨3, 0, 2, 2, 2, 3, 0, 1,
  [((1, 1, 3), [.C, .A, .C, .A], [2, 1, 2]),
   (((-1), 2, 3), [.C, .A, .C, .A], [2, 3, 2])]⟩
theorem row035_ok : row035.check = true := by decide +kernel

/-- case2, type (1 1)0, the places of i, j, k, l: 0 1 2 3. -/
def row036 : Row := ⟨3, 2, 2, 0, 0, 1, 2, 3,
  [((1, 1, 1), [.C, .A, .C, .A], [2, 1, 0])]⟩
theorem row036_ok : row036.check = true := by decide +kernel

/-- case2, type (1 1)0, the places of i, j, k, l: 0 3 2 1. -/
def row037 : Row := ⟨3, 2, 2, 0, 0, 3, 2, 1,
  [((1, 3, 4), [.C, .A, .C, .A], [0, 1, 0]),
   ((1, 1, 4), [.C, .A, .C, .A], [2, 1, 0])]⟩
theorem row037_ok : row037.check = true := by decide +kernel

/-- case2, type (1 1)0, the places of i, j, k, l: 2 1 0 3. -/
def row038 : Row := ⟨3, 2, 2, 0, 2, 1, 0, 3,
  [((1, 3, 4), [.C, .A, .C, .A], [0, 1, 0]),
   ((1, 1, 4), [.C, .A, .C, .A], [2, 1, 0])]⟩
theorem row038_ok : row038.check = true := by decide +kernel

/-- case2, type (1 1)0, the places of i, j, k, l: 2 3 0 1. -/
def row039 : Row := ⟨3, 2, 2, 0, 2, 3, 0, 1,
  [((1, 1, 1), [.C, .A, .C, .A], [2, 1, 0])]⟩
theorem row039_ok : row039.check = true := by decide +kernel

/-- case2, type (1 1)1, the places of i, j, k, l: 0 1 2 3. -/
def row040 : Row := ⟨3, 2, 2, 2, 0, 1, 2, 3,
  [(((-1), 2, 3), [.C, .A, .C, .A], [2, 1, 2]),
   (((-1), 1, 3), [.C, .A, .C, .A], [2, 3, 2])]⟩
theorem row040_ok : row040.check = true := by decide +kernel

end Hexpr
