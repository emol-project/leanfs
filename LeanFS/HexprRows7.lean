import LeanFS.HexprTable

/-!
# Rows 083 to 136 of hexpr's chain table, checked by the kernel (stage H5)

Written by `tools/gen_hexpr_rows.py` from `checks/hexpr_rank2e_table.h` (a copy of hexpr's
`c/src/csf/rank2e_table.h`). `Row.mk m k1 k2 K i j k l chains`: `m + 1` orbitals, the ranks doubled, the places of
`i, j, k, l` (the orbitals from `0`, the lowest), and for each chain `((sgn, num, den), operators, ranks)`, with
the coefficient `sgn * sqrt (num/den)`. See `HexprRows`.
-/

namespace Hexpr

set_option maxRecDepth 100000

/-- case5, type (0 0)0, the places of i, j, k, l: 0 2 1 1. -/
def row083 : Row := ⟨2, 0, 0, 0, 0, 2, 1, 1,
  [((1, 1, 1), [.C, .CAS, .A], [1, 0])]⟩
theorem row083_ok : row083.check = true := by decide +kernel

/-- case5, type (0 0)0, the places of i, j, k, l: 1 1 0 2. -/
def row084 : Row := ⟨2, 0, 0, 0, 1, 1, 0, 2,
  [((1, 1, 1), [.C, .CAS, .A], [1, 0])]⟩
theorem row084_ok : row084.check = true := by decide +kernel

/-- case5, type (0 0)0, the places of i, j, k, l: 1 2 0 1. -/
def row085 : Row := ⟨2, 0, 0, 0, 1, 2, 0, 1,
  [(((-1), 1, 4), [.C, .CAS, .A], [1, 0]),
   ((1, 3, 4), [.C, .CAT, .A], [1, 0])]⟩
theorem row085_ok : row085.check = true := by decide +kernel

/-- case5, type (1 0)1, the places of i, j, k, l: 0 1 1 2. -/
def row086 : Row := ⟨2, 2, 0, 2, 0, 1, 1, 2,
  [((1, 1, 4), [.C, .CAS, .A], [1, 2]),
   ((1, 1, 12), [.C, .CAT, .A], [1, 2]),
   (((-1), 2, 3), [.C, .CAT, .A], [3, 2])]⟩
theorem row086_ok : row086.check = true := by decide +kernel

/-- case5, type (1 0)1, the places of i, j, k, l: 0 2 1 1. -/
def row087 : Row := ⟨2, 2, 0, 2, 0, 2, 1, 1,
  [(((-1), 1, 1), [.C, .CAS, .A], [1, 2])]⟩
theorem row087_ok : row087.check = true := by decide +kernel

/-- case5, type (1 0)1, the places of i, j, k, l: 1 1 0 2. -/
def row088 : Row := ⟨2, 2, 0, 2, 1, 1, 0, 2,
  [((1, 1, 3), [.C, .CAT, .A], [1, 2]),
   ((1, 2, 3), [.C, .CAT, .A], [3, 2])]⟩
theorem row088_ok : row088.check = true := by decide +kernel

/-- case5, type (1 0)1, the places of i, j, k, l: 1 2 0 1. -/
def row089 : Row := ⟨2, 2, 0, 2, 1, 2, 0, 1,
  [((1, 1, 4), [.C, .CAS, .A], [1, 2]),
   (((-1), 3, 4), [.C, .CAT, .A], [1, 2])]⟩
theorem row089_ok : row089.check = true := by decide +kernel

/-- case5, type (0 1)1, the places of i, j, k, l: 0 1 1 2. -/
def row090 : Row := ⟨2, 0, 2, 2, 0, 1, 1, 2,
  [((1, 1, 4), [.C, .CAS, .A], [1, 2]),
   (((-1), 3, 4), [.C, .CAT, .A], [1, 2])]⟩
theorem row090_ok : row090.check = true := by decide +kernel

/-- case5, type (0 1)1, the places of i, j, k, l: 0 2 1 1. -/
def row091 : Row := ⟨2, 0, 2, 2, 0, 2, 1, 1,
  [((1, 1, 3), [.C, .CAT, .A], [1, 2]),
   ((1, 2, 3), [.C, .CAT, .A], [3, 2])]⟩
theorem row091_ok : row091.check = true := by decide +kernel

/-- case5, type (0 1)1, the places of i, j, k, l: 1 1 0 2. -/
def row092 : Row := ⟨2, 0, 2, 2, 1, 1, 0, 2,
  [(((-1), 1, 1), [.C, .CAS, .A], [1, 2])]⟩
theorem row092_ok : row092.check = true := by decide +kernel

/-- case5, type (0 1)1, the places of i, j, k, l: 1 2 0 1. -/
def row093 : Row := ⟨2, 0, 2, 2, 1, 2, 0, 1,
  [((1, 1, 4), [.C, .CAS, .A], [1, 2]),
   ((1, 1, 12), [.C, .CAT, .A], [1, 2]),
   (((-1), 2, 3), [.C, .CAT, .A], [3, 2])]⟩
theorem row093_ok : row093.check = true := by decide +kernel

/-- case5, type (1 1)0, the places of i, j, k, l: 0 1 1 2. -/
def row094 : Row := ⟨2, 2, 2, 0, 0, 1, 1, 2,
  [((1, 3, 4), [.C, .CAS, .A], [1, 0]),
   ((1, 1, 4), [.C, .CAT, .A], [1, 0])]⟩
theorem row094_ok : row094.check = true := by decide +kernel

/-- case5, type (1 1)0, the places of i, j, k, l: 0 2 1 1. -/
def row095 : Row := ⟨2, 2, 2, 0, 0, 2, 1, 1,
  [((1, 1, 1), [.C, .CAT, .A], [1, 0])]⟩
theorem row095_ok : row095.check = true := by decide +kernel

/-- case5, type (1 1)0, the places of i, j, k, l: 1 1 0 2. -/
def row096 : Row := ⟨2, 2, 2, 0, 1, 1, 0, 2,
  [((1, 1, 1), [.C, .CAT, .A], [1, 0])]⟩
theorem row096_ok : row096.check = true := by decide +kernel

/-- case5, type (1 1)0, the places of i, j, k, l: 1 2 0 1. -/
def row097 : Row := ⟨2, 2, 2, 0, 1, 2, 0, 1,
  [((1, 3, 4), [.C, .CAS, .A], [1, 0]),
   ((1, 1, 4), [.C, .CAT, .A], [1, 0])]⟩
theorem row097_ok : row097.check = true := by decide +kernel

/-- case5, type (1 1)1, the places of i, j, k, l: 0 1 1 2. -/
def row098 : Row := ⟨2, 2, 2, 2, 0, 1, 1, 2,
  [(((-1), 1, 2), [.C, .CAS, .A], [1, 2]),
   (((-1), 1, 6), [.C, .CAT, .A], [1, 2]),
   (((-1), 1, 3), [.C, .CAT, .A], [3, 2])]⟩
theorem row098_ok : row098.check = true := by decide +kernel

/-- case5, type (1 1)1, the places of i, j, k, l: 0 2 1 1. -/
def row099 : Row := ⟨2, 2, 2, 2, 0, 2, 1, 1,
  [((1, 2, 3), [.C, .CAT, .A], [1, 2]),
   (((-1), 1, 3), [.C, .CAT, .A], [3, 2])]⟩
theorem row099_ok : row099.check = true := by decide +kernel

/-- case5, type (1 1)1, the places of i, j, k, l: 1 1 0 2. -/
def row100 : Row := ⟨2, 2, 2, 2, 1, 1, 0, 2,
  [(((-1), 2, 3), [.C, .CAT, .A], [1, 2]),
   ((1, 1, 3), [.C, .CAT, .A], [3, 2])]⟩
theorem row100_ok : row100.check = true := by decide +kernel

/-- case5, type (1 1)1, the places of i, j, k, l: 1 2 0 1. -/
def row101 : Row := ⟨2, 2, 2, 2, 1, 2, 0, 1,
  [((1, 1, 2), [.C, .CAS, .A], [1, 2]),
   ((1, 1, 6), [.C, .CAT, .A], [1, 2]),
   ((1, 1, 3), [.C, .CAT, .A], [3, 2])]⟩
theorem row101_ok : row101.check = true := by decide +kernel

/-- case5, type (1 1)2, the places of i, j, k, l: 0 1 1 2. -/
def row102 : Row := ⟨2, 2, 2, 4, 0, 1, 1, 2,
  [((1, 1, 1), [.C, .CAT, .A], [3, 4])]⟩
theorem row102_ok : row102.check = true := by decide +kernel

/-- case5, type (1 1)2, the places of i, j, k, l: 0 2 1 1. -/
def row103 : Row := ⟨2, 2, 2, 4, 0, 2, 1, 1,
  [(((-1), 1, 1), [.C, .CAT, .A], [3, 4])]⟩
theorem row103_ok : row103.check = true := by decide +kernel

/-- case5, type (1 1)2, the places of i, j, k, l: 1 1 0 2. -/
def row104 : Row := ⟨2, 2, 2, 4, 1, 1, 0, 2,
  [(((-1), 1, 1), [.C, .CAT, .A], [3, 4])]⟩
theorem row104_ok : row104.check = true := by decide +kernel

/-- case5, type (1 1)2, the places of i, j, k, l: 1 2 0 1. -/
def row105 : Row := ⟨2, 2, 2, 4, 1, 2, 0, 1,
  [((1, 1, 1), [.C, .CAT, .A], [3, 4])]⟩
theorem row105_ok : row105.check = true := by decide +kernel

/-- case6, type (0 0)0, the places of i, j, k, l: 0 1 0 2. -/
def row106 : Row := ⟨2, 0, 0, 0, 0, 1, 0, 2,
  [((1, 1, 4), [.CCS, .A, .A], [1, 0])]⟩
theorem row106_ok : row106.check = true := by decide +kernel

/-- case6, type (0 0)0, the places of i, j, k, l: 0 2 0 1. -/
def row107 : Row := ⟨2, 0, 0, 0, 0, 2, 0, 1,
  [((1, 1, 4), [.CCS, .A, .A], [1, 0])]⟩
theorem row107_ok : row107.check = true := by decide +kernel

/-- case6, type (1 0)1, the places of i, j, k, l: 0 1 0 2. -/
def row108 : Row := ⟨2, 2, 0, 2, 0, 1, 0, 2,
  [((1, 1, 4), [.CCS, .A, .A], [1, 2])]⟩
theorem row108_ok : row108.check = true := by decide +kernel

/-- case6, type (1 0)1, the places of i, j, k, l: 0 2 0 1. -/
def row109 : Row := ⟨2, 2, 0, 2, 0, 2, 0, 1,
  [(((-1), 1, 4), [.CCS, .A, .A], [1, 2])]⟩
theorem row109_ok : row109.check = true := by decide +kernel

/-- case6, type (0 1)1, the places of i, j, k, l: 0 1 0 2. -/
def row110 : Row := ⟨2, 0, 2, 2, 0, 1, 0, 2,
  [(((-1), 1, 4), [.CCS, .A, .A], [1, 2])]⟩
theorem row110_ok : row110.check = true := by decide +kernel

/-- case6, type (0 1)1, the places of i, j, k, l: 0 2 0 1. -/
def row111 : Row := ⟨2, 0, 2, 2, 0, 2, 0, 1,
  [((1, 1, 4), [.CCS, .A, .A], [1, 2])]⟩
theorem row111_ok : row111.check = true := by decide +kernel

/-- case6, type (1 1)0, the places of i, j, k, l: 0 1 0 2. -/
def row112 : Row := ⟨2, 2, 2, 0, 0, 1, 0, 2,
  [((1, 3, 4), [.CCS, .A, .A], [1, 0])]⟩
theorem row112_ok : row112.check = true := by decide +kernel

/-- case6, type (1 1)0, the places of i, j, k, l: 0 2 0 1. -/
def row113 : Row := ⟨2, 2, 2, 0, 0, 2, 0, 1,
  [((1, 3, 4), [.CCS, .A, .A], [1, 0])]⟩
theorem row113_ok : row113.check = true := by decide +kernel

/-- case6, type (1 1)1, the places of i, j, k, l: 0 1 0 2. -/
def row114 : Row := ⟨2, 2, 2, 2, 0, 1, 0, 2,
  [(((-1), 1, 2), [.CCS, .A, .A], [1, 2])]⟩
theorem row114_ok : row114.check = true := by decide +kernel

/-- case6, type (1 1)1, the places of i, j, k, l: 0 2 0 1. -/
def row115 : Row := ⟨2, 2, 2, 2, 0, 2, 0, 1,
  [((1, 1, 2), [.CCS, .A, .A], [1, 2])]⟩
theorem row115_ok : row115.check = true := by decide +kernel

/-- case7, type (0 0)0, the places of i, j, k, l: 0 0 1 2. -/
def row116 : Row := ⟨2, 0, 0, 0, 0, 0, 1, 2,
  [((1, 1, 1), [.CAS, .C, .A], [1, 0])]⟩
theorem row116_ok : row116.check = true := by decide +kernel

/-- case7, type (0 0)0, the places of i, j, k, l: 0 2 1 0. -/
def row117 : Row := ⟨2, 0, 0, 0, 0, 2, 1, 0,
  [(((-1), 1, 4), [.CAS, .C, .A], [1, 0]),
   (((-1), 3, 4), [.CAT, .C, .A], [1, 0])]⟩
theorem row117_ok : row117.check = true := by decide +kernel

/-- case7, type (0 0)0, the places of i, j, k, l: 1 0 0 2. -/
def row118 : Row := ⟨2, 0, 0, 0, 1, 0, 0, 2,
  [(((-1), 1, 4), [.CAS, .C, .A], [1, 0]),
   (((-1), 3, 4), [.CAT, .C, .A], [1, 0])]⟩
theorem row118_ok : row118.check = true := by decide +kernel

/-- case7, type (0 0)0, the places of i, j, k, l: 1 2 0 0. -/
def row119 : Row := ⟨2, 0, 0, 0, 1, 2, 0, 0,
  [((1, 1, 1), [.CAS, .C, .A], [1, 0])]⟩
theorem row119_ok : row119.check = true := by decide +kernel

/-- case7, type (1 0)1, the places of i, j, k, l: 0 0 1 2. -/
def row120 : Row := ⟨2, 2, 0, 2, 0, 0, 1, 2,
  [(((-1), 1, 3), [.CAT, .C, .A], [1, 2]),
   ((1, 2, 3), [.CAT, .C, .A], [3, 2])]⟩
theorem row120_ok : row120.check = true := by decide +kernel

/-- case7, type (1 0)1, the places of i, j, k, l: 0 2 1 0. -/
def row121 : Row := ⟨2, 2, 0, 2, 0, 2, 1, 0,
  [((1, 1, 4), [.CAS, .C, .A], [1, 2]),
   ((1, 3, 4), [.CAT, .C, .A], [1, 2])]⟩
theorem row121_ok : row121.check = true := by decide +kernel

/-- case7, type (1 0)1, the places of i, j, k, l: 1 0 0 2. -/
def row122 : Row := ⟨2, 2, 0, 2, 1, 0, 0, 2,
  [((1, 1, 4), [.CAS, .C, .A], [1, 2]),
   (((-1), 1, 12), [.CAT, .C, .A], [1, 2]),
   (((-1), 2, 3), [.CAT, .C, .A], [3, 2])]⟩
theorem row122_ok : row122.check = true := by decide +kernel

/-- case7, type (1 0)1, the places of i, j, k, l: 1 2 0 0. -/
def row123 : Row := ⟨2, 2, 0, 2, 1, 2, 0, 0,
  [(((-1), 1, 1), [.CAS, .C, .A], [1, 2])]⟩
theorem row123_ok : row123.check = true := by decide +kernel

/-- case7, type (0 1)1, the places of i, j, k, l: 0 0 1 2. -/
def row124 : Row := ⟨2, 0, 2, 2, 0, 0, 1, 2,
  [(((-1), 1, 1), [.CAS, .C, .A], [1, 2])]⟩
theorem row124_ok : row124.check = true := by decide +kernel

/-- case7, type (0 1)1, the places of i, j, k, l: 0 2 1 0. -/
def row125 : Row := ⟨2, 0, 2, 2, 0, 2, 1, 0,
  [((1, 1, 4), [.CAS, .C, .A], [1, 2]),
   (((-1), 1, 12), [.CAT, .C, .A], [1, 2]),
   (((-1), 2, 3), [.CAT, .C, .A], [3, 2])]⟩
theorem row125_ok : row125.check = true := by decide +kernel

/-- case7, type (0 1)1, the places of i, j, k, l: 1 0 0 2. -/
def row126 : Row := ⟨2, 0, 2, 2, 1, 0, 0, 2,
  [((1, 1, 4), [.CAS, .C, .A], [1, 2]),
   ((1, 3, 4), [.CAT, .C, .A], [1, 2])]⟩
theorem row126_ok : row126.check = true := by decide +kernel

/-- case7, type (0 1)1, the places of i, j, k, l: 1 2 0 0. -/
def row127 : Row := ⟨2, 0, 2, 2, 1, 2, 0, 0,
  [(((-1), 1, 3), [.CAT, .C, .A], [1, 2]),
   ((1, 2, 3), [.CAT, .C, .A], [3, 2])]⟩
theorem row127_ok : row127.check = true := by decide +kernel

/-- case7, type (1 1)0, the places of i, j, k, l: 0 0 1 2. -/
def row128 : Row := ⟨2, 2, 2, 0, 0, 0, 1, 2,
  [(((-1), 1, 1), [.CAT, .C, .A], [1, 0])]⟩
theorem row128_ok : row128.check = true := by decide +kernel

/-- case7, type (1 1)0, the places of i, j, k, l: 0 2 1 0. -/
def row129 : Row := ⟨2, 2, 2, 0, 0, 2, 1, 0,
  [((1, 3, 4), [.CAS, .C, .A], [1, 0]),
   (((-1), 1, 4), [.CAT, .C, .A], [1, 0])]⟩
theorem row129_ok : row129.check = true := by decide +kernel

/-- case7, type (1 1)0, the places of i, j, k, l: 1 0 0 2. -/
def row130 : Row := ⟨2, 2, 2, 0, 1, 0, 0, 2,
  [((1, 3, 4), [.CAS, .C, .A], [1, 0]),
   (((-1), 1, 4), [.CAT, .C, .A], [1, 0])]⟩
theorem row130_ok : row130.check = true := by decide +kernel

/-- case7, type (1 1)0, the places of i, j, k, l: 1 2 0 0. -/
def row131 : Row := ⟨2, 2, 2, 0, 1, 2, 0, 0,
  [(((-1), 1, 1), [.CAT, .C, .A], [1, 0])]⟩
theorem row131_ok : row131.check = true := by decide +kernel

/-- case7, type (1 1)1, the places of i, j, k, l: 0 0 1 2. -/
def row132 : Row := ⟨2, 2, 2, 2, 0, 0, 1, 2,
  [((1, 2, 3), [.CAT, .C, .A], [1, 2]),
   ((1, 1, 3), [.CAT, .C, .A], [3, 2])]⟩
theorem row132_ok : row132.check = true := by decide +kernel

/-- case7, type (1 1)1, the places of i, j, k, l: 0 2 1 0. -/
def row133 : Row := ⟨2, 2, 2, 2, 0, 2, 1, 0,
  [((1, 1, 2), [.CAS, .C, .A], [1, 2]),
   (((-1), 1, 6), [.CAT, .C, .A], [1, 2]),
   ((1, 1, 3), [.CAT, .C, .A], [3, 2])]⟩
theorem row133_ok : row133.check = true := by decide +kernel

/-- case7, type (1 1)1, the places of i, j, k, l: 1 0 0 2. -/
def row134 : Row := ⟨2, 2, 2, 2, 1, 0, 0, 2,
  [(((-1), 1, 2), [.CAS, .C, .A], [1, 2]),
   ((1, 1, 6), [.CAT, .C, .A], [1, 2]),
   (((-1), 1, 3), [.CAT, .C, .A], [3, 2])]⟩
theorem row134_ok : row134.check = true := by decide +kernel

/-- case7, type (1 1)1, the places of i, j, k, l: 1 2 0 0. -/
def row135 : Row := ⟨2, 2, 2, 2, 1, 2, 0, 0,
  [(((-1), 2, 3), [.CAT, .C, .A], [1, 2]),
   (((-1), 1, 3), [.CAT, .C, .A], [3, 2])]⟩
theorem row135_ok : row135.check = true := by decide +kernel

/-- case7, type (1 1)2, the places of i, j, k, l: 0 0 1 2. -/
def row136 : Row := ⟨2, 2, 2, 4, 0, 0, 1, 2,
  [(((-1), 1, 1), [.CAT, .C, .A], [3, 4])]⟩
theorem row136_ok : row136.check = true := by decide +kernel

end Hexpr
