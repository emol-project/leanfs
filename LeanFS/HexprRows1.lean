import LeanFS.HexprTable

/-!
# Rows 000 to 016 of hexpr's chain table, checked by the kernel (stage H5)

Written by `tools/gen_hexpr_rows.py` from `checks/hexpr_rank2e_table.h` (a copy of hexpr's
`c/src/csf/rank2e_table.h`). `Row.mk m k1 k2 K i j k l chains`: `m + 1` orbitals, the ranks doubled, the places of
`i, j, k, l` (the orbitals from `0`, the lowest), and for each chain `((sgn, num, den), operators, ranks)`, with
the coefficient `sgn * sqrt (num/den)`. See `HexprRows`.
-/

namespace Hexpr

set_option maxRecDepth 100000

/-- case1, type (0 0)0, the places of i, j, k, l: 1 0 2 3. -/
def row000 : Row := ⟨3, 0, 0, 0, 1, 0, 2, 3,
  [((1, 1, 1), [.A, .C, .C, .A], [0, 1, 0])]⟩
theorem row000_ok : row000.check = true := by decide +kernel

/-- case1, type (0 0)0, the places of i, j, k, l: 1 3 2 0. -/
def row001 : Row := ⟨3, 0, 0, 0, 1, 3, 2, 0,
  [(((-1), 1, 4), [.A, .C, .C, .A], [0, 1, 0]),
   (((-1), 3, 4), [.A, .C, .C, .A], [2, 1, 0])]⟩
theorem row001_ok : row001.check = true := by decide +kernel

/-- case1, type (0 0)0, the places of i, j, k, l: 2 0 1 3. -/
def row002 : Row := ⟨3, 0, 0, 0, 2, 0, 1, 3,
  [(((-1), 1, 4), [.A, .C, .C, .A], [0, 1, 0]),
   (((-1), 3, 4), [.A, .C, .C, .A], [2, 1, 0])]⟩
theorem row002_ok : row002.check = true := by decide +kernel

/-- case1, type (0 0)0, the places of i, j, k, l: 2 3 1 0. -/
def row003 : Row := ⟨3, 0, 0, 0, 2, 3, 1, 0,
  [((1, 1, 1), [.A, .C, .C, .A], [0, 1, 0])]⟩
theorem row003_ok : row003.check = true := by decide +kernel

/-- case1, type (1 0)1, the places of i, j, k, l: 1 0 2 3. -/
def row004 : Row := ⟨3, 2, 0, 2, 1, 0, 2, 3,
  [(((-1), 1, 3), [.A, .C, .C, .A], [2, 1, 2]),
   ((1, 2, 3), [.A, .C, .C, .A], [2, 3, 2])]⟩
theorem row004_ok : row004.check = true := by decide +kernel

/-- case1, type (1 0)1, the places of i, j, k, l: 1 3 2 0. -/
def row005 : Row := ⟨3, 2, 0, 2, 1, 3, 2, 0,
  [((1, 1, 4), [.A, .C, .C, .A], [0, 1, 2]),
   ((1, 3, 4), [.A, .C, .C, .A], [2, 1, 2])]⟩
theorem row005_ok : row005.check = true := by decide +kernel

/-- case1, type (1 0)1, the places of i, j, k, l: 2 0 1 3. -/
def row006 : Row := ⟨3, 2, 0, 2, 2, 0, 1, 3,
  [((1, 1, 4), [.A, .C, .C, .A], [0, 1, 2]),
   (((-1), 1, 12), [.A, .C, .C, .A], [2, 1, 2]),
   (((-1), 2, 3), [.A, .C, .C, .A], [2, 3, 2])]⟩
theorem row006_ok : row006.check = true := by decide +kernel

/-- case1, type (1 0)1, the places of i, j, k, l: 2 3 1 0. -/
def row007 : Row := ⟨3, 2, 0, 2, 2, 3, 1, 0,
  [(((-1), 1, 1), [.A, .C, .C, .A], [0, 1, 2])]⟩
theorem row007_ok : row007.check = true := by decide +kernel

/-- case1, type (0 1)1, the places of i, j, k, l: 1 0 2 3. -/
def row008 : Row := ⟨3, 0, 2, 2, 1, 0, 2, 3,
  [(((-1), 1, 1), [.A, .C, .C, .A], [0, 1, 2])]⟩
theorem row008_ok : row008.check = true := by decide +kernel

/-- case1, type (0 1)1, the places of i, j, k, l: 1 3 2 0. -/
def row009 : Row := ⟨3, 0, 2, 2, 1, 3, 2, 0,
  [((1, 1, 4), [.A, .C, .C, .A], [0, 1, 2]),
   (((-1), 1, 12), [.A, .C, .C, .A], [2, 1, 2]),
   (((-1), 2, 3), [.A, .C, .C, .A], [2, 3, 2])]⟩
theorem row009_ok : row009.check = true := by decide +kernel

/-- case1, type (0 1)1, the places of i, j, k, l: 2 0 1 3. -/
def row010 : Row := ⟨3, 0, 2, 2, 2, 0, 1, 3,
  [((1, 1, 4), [.A, .C, .C, .A], [0, 1, 2]),
   ((1, 3, 4), [.A, .C, .C, .A], [2, 1, 2])]⟩
theorem row010_ok : row010.check = true := by decide +kernel

/-- case1, type (0 1)1, the places of i, j, k, l: 2 3 1 0. -/
def row011 : Row := ⟨3, 0, 2, 2, 2, 3, 1, 0,
  [(((-1), 1, 3), [.A, .C, .C, .A], [2, 1, 2]),
   ((1, 2, 3), [.A, .C, .C, .A], [2, 3, 2])]⟩
theorem row011_ok : row011.check = true := by decide +kernel

/-- case1, type (1 1)0, the places of i, j, k, l: 1 0 2 3. -/
def row012 : Row := ⟨3, 2, 2, 0, 1, 0, 2, 3,
  [(((-1), 1, 1), [.A, .C, .C, .A], [2, 1, 0])]⟩
theorem row012_ok : row012.check = true := by decide +kernel

/-- case1, type (1 1)0, the places of i, j, k, l: 1 3 2 0. -/
def row013 : Row := ⟨3, 2, 2, 0, 1, 3, 2, 0,
  [((1, 3, 4), [.A, .C, .C, .A], [0, 1, 0]),
   (((-1), 1, 4), [.A, .C, .C, .A], [2, 1, 0])]⟩
theorem row013_ok : row013.check = true := by decide +kernel

/-- case1, type (1 1)0, the places of i, j, k, l: 2 0 1 3. -/
def row014 : Row := ⟨3, 2, 2, 0, 2, 0, 1, 3,
  [((1, 3, 4), [.A, .C, .C, .A], [0, 1, 0]),
   (((-1), 1, 4), [.A, .C, .C, .A], [2, 1, 0])]⟩
theorem row014_ok : row014.check = true := by decide +kernel

/-- case1, type (1 1)0, the places of i, j, k, l: 2 3 1 0. -/
def row015 : Row := ⟨3, 2, 2, 0, 2, 3, 1, 0,
  [(((-1), 1, 1), [.A, .C, .C, .A], [2, 1, 0])]⟩
theorem row015_ok : row015.check = true := by decide +kernel

/-- case1, type (1 1)1, the places of i, j, k, l: 1 0 2 3. -/
def row016 : Row := ⟨3, 2, 2, 2, 1, 0, 2, 3,
  [((1, 2, 3), [.A, .C, .C, .A], [2, 1, 2]),
   ((1, 1, 3), [.A, .C, .C, .A], [2, 3, 2])]⟩
theorem row016_ok : row016.check = true := by decide +kernel

end Hexpr
