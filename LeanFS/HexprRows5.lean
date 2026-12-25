import LeanFS.HexprTable

/-!
# Rows 052 to 065 of hexpr's chain table, checked by the kernel (stage H5)

Written by `tools/gen_hexpr_rows.py` from `checks/hexpr_rank2e_table.h` (a copy of hexpr's
`c/src/csf/rank2e_table.h`). `Row.mk m k1 k2 K i j k l chains`: `m + 1` orbitals, the ranks doubled, the places of
`i, j, k, l` (the orbitals from `0`, the lowest), and for each chain `((sgn, num, den), operators, ranks)`, with
the coefficient `sgn * sqrt (num/den)`. See `HexprRows`.
-/

namespace Hexpr

set_option maxRecDepth 100000

/-- case3, type (1 0)1, the places of i, j, k, l: 0 2 1 3. -/
def row052 : Row := ⟨3, 2, 0, 2, 0, 2, 1, 3,
  [(((-1), 1, 4), [.C, .C, .A, .A], [0, 1, 2]),
   ((1, 1, 12), [.C, .C, .A, .A], [2, 1, 2]),
   ((1, 2, 3), [.C, .C, .A, .A], [2, 3, 2])]⟩
theorem row052_ok : row052.check = true := by decide +kernel

/-- case3, type (1 0)1, the places of i, j, k, l: 0 3 1 2. -/
def row053 : Row := ⟨3, 2, 0, 2, 0, 3, 1, 2,
  [((1, 1, 4), [.C, .C, .A, .A], [0, 1, 2]),
   (((-1), 3, 4), [.C, .C, .A, .A], [2, 1, 2])]⟩
theorem row053_ok : row053.check = true := by decide +kernel

/-- case3, type (1 0)1, the places of i, j, k, l: 1 2 0 3. -/
def row054 : Row := ⟨3, 2, 0, 2, 1, 2, 0, 3,
  [(((-1), 1, 4), [.C, .C, .A, .A], [0, 1, 2]),
   (((-1), 1, 12), [.C, .C, .A, .A], [2, 1, 2]),
   (((-1), 2, 3), [.C, .C, .A, .A], [2, 3, 2])]⟩
theorem row054_ok : row054.check = true := by decide +kernel

/-- case3, type (1 0)1, the places of i, j, k, l: 1 3 0 2. -/
def row055 : Row := ⟨3, 2, 0, 2, 1, 3, 0, 2,
  [((1, 1, 4), [.C, .C, .A, .A], [0, 1, 2]),
   ((1, 3, 4), [.C, .C, .A, .A], [2, 1, 2])]⟩
theorem row055_ok : row055.check = true := by decide +kernel

/-- case3, type (0 1)1, the places of i, j, k, l: 0 2 1 3. -/
def row056 : Row := ⟨3, 0, 2, 2, 0, 2, 1, 3,
  [((1, 1, 4), [.C, .C, .A, .A], [0, 1, 2]),
   ((1, 3, 4), [.C, .C, .A, .A], [2, 1, 2])]⟩
theorem row056_ok : row056.check = true := by decide +kernel

/-- case3, type (0 1)1, the places of i, j, k, l: 0 3 1 2. -/
def row057 : Row := ⟨3, 0, 2, 2, 0, 3, 1, 2,
  [(((-1), 1, 4), [.C, .C, .A, .A], [0, 1, 2]),
   (((-1), 1, 12), [.C, .C, .A, .A], [2, 1, 2]),
   (((-1), 2, 3), [.C, .C, .A, .A], [2, 3, 2])]⟩
theorem row057_ok : row057.check = true := by decide +kernel

/-- case3, type (0 1)1, the places of i, j, k, l: 1 2 0 3. -/
def row058 : Row := ⟨3, 0, 2, 2, 1, 2, 0, 3,
  [((1, 1, 4), [.C, .C, .A, .A], [0, 1, 2]),
   (((-1), 3, 4), [.C, .C, .A, .A], [2, 1, 2])]⟩
theorem row058_ok : row058.check = true := by decide +kernel

/-- case3, type (0 1)1, the places of i, j, k, l: 1 3 0 2. -/
def row059 : Row := ⟨3, 0, 2, 2, 1, 3, 0, 2,
  [(((-1), 1, 4), [.C, .C, .A, .A], [0, 1, 2]),
   ((1, 1, 12), [.C, .C, .A, .A], [2, 1, 2]),
   ((1, 2, 3), [.C, .C, .A, .A], [2, 3, 2])]⟩
theorem row059_ok : row059.check = true := by decide +kernel

/-- case3, type (1 1)0, the places of i, j, k, l: 0 2 1 3. -/
def row060 : Row := ⟨3, 2, 2, 0, 0, 2, 1, 3,
  [(((-1), 3, 4), [.C, .C, .A, .A], [0, 1, 0]),
   ((1, 1, 4), [.C, .C, .A, .A], [2, 1, 0])]⟩
theorem row060_ok : row060.check = true := by decide +kernel

/-- case3, type (1 1)0, the places of i, j, k, l: 0 3 1 2. -/
def row061 : Row := ⟨3, 2, 2, 0, 0, 3, 1, 2,
  [(((-1), 3, 4), [.C, .C, .A, .A], [0, 1, 0]),
   (((-1), 1, 4), [.C, .C, .A, .A], [2, 1, 0])]⟩
theorem row061_ok : row061.check = true := by decide +kernel

/-- case3, type (1 1)0, the places of i, j, k, l: 1 2 0 3. -/
def row062 : Row := ⟨3, 2, 2, 0, 1, 2, 0, 3,
  [(((-1), 3, 4), [.C, .C, .A, .A], [0, 1, 0]),
   (((-1), 1, 4), [.C, .C, .A, .A], [2, 1, 0])]⟩
theorem row062_ok : row062.check = true := by decide +kernel

/-- case3, type (1 1)0, the places of i, j, k, l: 1 3 0 2. -/
def row063 : Row := ⟨3, 2, 2, 0, 1, 3, 0, 2,
  [(((-1), 3, 4), [.C, .C, .A, .A], [0, 1, 0]),
   ((1, 1, 4), [.C, .C, .A, .A], [2, 1, 0])]⟩
theorem row063_ok : row063.check = true := by decide +kernel

/-- case3, type (1 1)1, the places of i, j, k, l: 0 2 1 3. -/
def row064 : Row := ⟨3, 2, 2, 2, 0, 2, 1, 3,
  [((1, 1, 2), [.C, .C, .A, .A], [0, 1, 2]),
   (((-1), 1, 6), [.C, .C, .A, .A], [2, 1, 2]),
   ((1, 1, 3), [.C, .C, .A, .A], [2, 3, 2])]⟩
theorem row064_ok : row064.check = true := by decide +kernel

/-- case3, type (1 1)1, the places of i, j, k, l: 0 3 1 2. -/
def row065 : Row := ⟨3, 2, 2, 2, 0, 3, 1, 2,
  [(((-1), 1, 2), [.C, .C, .A, .A], [0, 1, 2]),
   (((-1), 1, 6), [.C, .C, .A, .A], [2, 1, 2]),
   ((1, 1, 3), [.C, .C, .A, .A], [2, 3, 2])]⟩
theorem row065_ok : row065.check = true := by decide +kernel

end Hexpr
