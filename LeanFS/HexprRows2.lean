import LeanFS.HexprTable

/-!
# Rows 017 to 025 of hexpr's chain table, checked by the kernel (stage H5)

Written by `tools/gen_hexpr_rows.py` from `checks/hexpr_rank2e_table.h` (a copy of hexpr's
`c/src/csf/rank2e_table.h`). `Row.mk m k1 k2 K i j k l chains`: `m + 1` orbitals, the ranks doubled, the places of
`i, j, k, l` (the orbitals from `0`, the lowest), and for each chain `((sgn, num, den), operators, ranks)`, with
the coefficient `sgn * sqrt (num/den)`. See `HexprRows`.
-/

namespace Hexpr

set_option maxRecDepth 100000

/-- case1, type (1 1)1, the places of i, j, k, l: 1 3 2 0. -/
def row017 : Row := ⟨3, 2, 2, 2, 1, 3, 2, 0,
  [((1, 1, 2), [.A, .C, .C, .A], [0, 1, 2]),
   (((-1), 1, 6), [.A, .C, .C, .A], [2, 1, 2]),
   ((1, 1, 3), [.A, .C, .C, .A], [2, 3, 2])]⟩
theorem row017_ok : row017.check = true := by decide +kernel

/-- case1, type (1 1)1, the places of i, j, k, l: 2 0 1 3. -/
def row018 : Row := ⟨3, 2, 2, 2, 2, 0, 1, 3,
  [(((-1), 1, 2), [.A, .C, .C, .A], [0, 1, 2]),
   ((1, 1, 6), [.A, .C, .C, .A], [2, 1, 2]),
   (((-1), 1, 3), [.A, .C, .C, .A], [2, 3, 2])]⟩
theorem row018_ok : row018.check = true := by decide +kernel

/-- case1, type (1 1)1, the places of i, j, k, l: 2 3 1 0. -/
def row019 : Row := ⟨3, 2, 2, 2, 2, 3, 1, 0,
  [(((-1), 2, 3), [.A, .C, .C, .A], [2, 1, 2]),
   (((-1), 1, 3), [.A, .C, .C, .A], [2, 3, 2])]⟩
theorem row019_ok : row019.check = true := by decide +kernel

/-- case1, type (1 1)2, the places of i, j, k, l: 1 0 2 3. -/
def row020 : Row := ⟨3, 2, 2, 4, 1, 0, 2, 3,
  [(((-1), 1, 1), [.A, .C, .C, .A], [2, 3, 4])]⟩
theorem row020_ok : row020.check = true := by decide +kernel

/-- case1, type (1 1)2, the places of i, j, k, l: 1 3 2 0. -/
def row021 : Row := ⟨3, 2, 2, 4, 1, 3, 2, 0,
  [((1, 1, 1), [.A, .C, .C, .A], [2, 3, 4])]⟩
theorem row021_ok : row021.check = true := by decide +kernel

/-- case1, type (1 1)2, the places of i, j, k, l: 2 0 1 3. -/
def row022 : Row := ⟨3, 2, 2, 4, 2, 0, 1, 3,
  [((1, 1, 1), [.A, .C, .C, .A], [2, 3, 4])]⟩
theorem row022_ok : row022.check = true := by decide +kernel

/-- case1, type (1 1)2, the places of i, j, k, l: 2 3 1 0. -/
def row023 : Row := ⟨3, 2, 2, 4, 2, 3, 1, 0,
  [(((-1), 1, 1), [.A, .C, .C, .A], [2, 3, 4])]⟩
theorem row023_ok : row023.check = true := by decide +kernel

/-- case2, type (0 0)0, the places of i, j, k, l: 0 1 2 3. -/
def row024 : Row := ⟨3, 0, 0, 0, 0, 1, 2, 3,
  [((1, 1, 1), [.C, .A, .C, .A], [0, 1, 0])]⟩
theorem row024_ok : row024.check = true := by decide +kernel

/-- case2, type (0 0)0, the places of i, j, k, l: 0 3 2 1. -/
def row025 : Row := ⟨3, 0, 0, 0, 0, 3, 2, 1,
  [(((-1), 1, 4), [.C, .A, .C, .A], [0, 1, 0]),
   ((1, 3, 4), [.C, .A, .C, .A], [2, 1, 0])]⟩
theorem row025_ok : row025.check = true := by decide +kernel

end Hexpr
