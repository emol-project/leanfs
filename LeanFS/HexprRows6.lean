import LeanFS.HexprTable

/-!
# Rows 066 to 082 of hexpr's chain table, checked by the kernel (stage H5)

Written by `tools/gen_hexpr_rows.py` from `checks/hexpr_rank2e_table.h` (a copy of hexpr's
`c/src/csf/rank2e_table.h`). `Row.mk m k1 k2 K i j k l chains`: `m + 1` orbitals, the ranks doubled, the places of
`i, j, k, l` (the orbitals from `0`, the lowest), and for each chain `((sgn, num, den), operators, ranks)`, with
the coefficient `sgn * sqrt (num/den)`. See `HexprRows`.
-/

namespace Hexpr

set_option maxRecDepth 100000

/-- case3, type (1 1)1, the places of i, j, k, l: 1 2 0 3. -/
def row066 : Row := ⟨3, 2, 2, 2, 1, 2, 0, 3,
  [((1, 1, 2), [.C, .C, .A, .A], [0, 1, 2]),
   ((1, 1, 6), [.C, .C, .A, .A], [2, 1, 2]),
   (((-1), 1, 3), [.C, .C, .A, .A], [2, 3, 2])]⟩
theorem row066_ok : row066.check = true := by decide +kernel

/-- case3, type (1 1)1, the places of i, j, k, l: 1 3 0 2. -/
def row067 : Row := ⟨3, 2, 2, 2, 1, 3, 0, 2,
  [(((-1), 1, 2), [.C, .C, .A, .A], [0, 1, 2]),
   ((1, 1, 6), [.C, .C, .A, .A], [2, 1, 2]),
   (((-1), 1, 3), [.C, .C, .A, .A], [2, 3, 2])]⟩
theorem row067_ok : row067.check = true := by decide +kernel

/-- case3, type (1 1)2, the places of i, j, k, l: 0 2 1 3. -/
def row068 : Row := ⟨3, 2, 2, 4, 0, 2, 1, 3,
  [(((-1), 1, 1), [.C, .C, .A, .A], [2, 3, 4])]⟩
theorem row068_ok : row068.check = true := by decide +kernel

/-- case3, type (1 1)2, the places of i, j, k, l: 0 3 1 2. -/
def row069 : Row := ⟨3, 2, 2, 4, 0, 3, 1, 2,
  [((1, 1, 1), [.C, .C, .A, .A], [2, 3, 4])]⟩
theorem row069_ok : row069.check = true := by decide +kernel

/-- case3, type (1 1)2, the places of i, j, k, l: 1 2 0 3. -/
def row070 : Row := ⟨3, 2, 2, 4, 1, 2, 0, 3,
  [((1, 1, 1), [.C, .C, .A, .A], [2, 3, 4])]⟩
theorem row070_ok : row070.check = true := by decide +kernel

/-- case3, type (1 1)2, the places of i, j, k, l: 1 3 0 2. -/
def row071 : Row := ⟨3, 2, 2, 4, 1, 3, 0, 2,
  [(((-1), 1, 1), [.C, .C, .A, .A], [2, 3, 4])]⟩
theorem row071_ok : row071.check = true := by decide +kernel

/-- case4, type (0 0)0, the places of i, j, k, l: 1 0 1 2. -/
def row072 : Row := ⟨2, 0, 0, 0, 1, 0, 1, 2,
  [((1, 1, 4), [.A, .CCS, .A], [1, 0])]⟩
theorem row072_ok : row072.check = true := by decide +kernel

/-- case4, type (0 0)0, the places of i, j, k, l: 1 2 1 0. -/
def row073 : Row := ⟨2, 0, 0, 0, 1, 2, 1, 0,
  [((1, 1, 4), [.A, .CCS, .A], [1, 0])]⟩
theorem row073_ok : row073.check = true := by decide +kernel

/-- case4, type (1 0)1, the places of i, j, k, l: 1 0 1 2. -/
def row074 : Row := ⟨2, 2, 0, 2, 1, 0, 1, 2,
  [((1, 1, 4), [.A, .CCS, .A], [1, 2])]⟩
theorem row074_ok : row074.check = true := by decide +kernel

/-- case4, type (1 0)1, the places of i, j, k, l: 1 2 1 0. -/
def row075 : Row := ⟨2, 2, 0, 2, 1, 2, 1, 0,
  [(((-1), 1, 4), [.A, .CCS, .A], [1, 2])]⟩
theorem row075_ok : row075.check = true := by decide +kernel

/-- case4, type (0 1)1, the places of i, j, k, l: 1 0 1 2. -/
def row076 : Row := ⟨2, 0, 2, 2, 1, 0, 1, 2,
  [(((-1), 1, 4), [.A, .CCS, .A], [1, 2])]⟩
theorem row076_ok : row076.check = true := by decide +kernel

/-- case4, type (0 1)1, the places of i, j, k, l: 1 2 1 0. -/
def row077 : Row := ⟨2, 0, 2, 2, 1, 2, 1, 0,
  [((1, 1, 4), [.A, .CCS, .A], [1, 2])]⟩
theorem row077_ok : row077.check = true := by decide +kernel

/-- case4, type (1 1)0, the places of i, j, k, l: 1 0 1 2. -/
def row078 : Row := ⟨2, 2, 2, 0, 1, 0, 1, 2,
  [((1, 3, 4), [.A, .CCS, .A], [1, 0])]⟩
theorem row078_ok : row078.check = true := by decide +kernel

/-- case4, type (1 1)0, the places of i, j, k, l: 1 2 1 0. -/
def row079 : Row := ⟨2, 2, 2, 0, 1, 2, 1, 0,
  [((1, 3, 4), [.A, .CCS, .A], [1, 0])]⟩
theorem row079_ok : row079.check = true := by decide +kernel

/-- case4, type (1 1)1, the places of i, j, k, l: 1 0 1 2. -/
def row080 : Row := ⟨2, 2, 2, 2, 1, 0, 1, 2,
  [(((-1), 1, 2), [.A, .CCS, .A], [1, 2])]⟩
theorem row080_ok : row080.check = true := by decide +kernel

/-- case4, type (1 1)1, the places of i, j, k, l: 1 2 1 0. -/
def row081 : Row := ⟨2, 2, 2, 2, 1, 2, 1, 0,
  [((1, 1, 2), [.A, .CCS, .A], [1, 2])]⟩
theorem row081_ok : row081.check = true := by decide +kernel

/-- case5, type (0 0)0, the places of i, j, k, l: 0 1 1 2. -/
def row082 : Row := ⟨2, 0, 0, 0, 0, 1, 1, 2,
  [(((-1), 1, 4), [.C, .CAS, .A], [1, 0]),
   ((1, 3, 4), [.C, .CAT, .A], [1, 0])]⟩
theorem row082_ok : row082.check = true := by decide +kernel

end Hexpr
