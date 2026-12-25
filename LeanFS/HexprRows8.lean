import LeanFS.HexprTable

/-!
# Rows 137 to 221 of hexpr's chain table, checked by the kernel (stage H5)

Written by `tools/gen_hexpr_rows.py` from `checks/hexpr_rank2e_table.h` (a copy of hexpr's
`c/src/csf/rank2e_table.h`). `Row.mk m k1 k2 K i j k l chains`: `m + 1` orbitals, the ranks doubled, the places of
`i, j, k, l` (the orbitals from `0`, the lowest), and for each chain `((sgn, num, den), operators, ranks)`, with
the coefficient `sgn * sqrt (num/den)`. See `HexprRows`.
-/

namespace Hexpr

set_option maxRecDepth 100000

/-- case7, type (1 1)2, the places of i, j, k, l: 0 2 1 0. -/
def row137 : Row := ⟨2, 2, 2, 4, 0, 2, 1, 0,
  [((1, 1, 1), [.CAT, .C, .A], [3, 4])]⟩
theorem row137_ok : row137.check = true := by decide +kernel

/-- case7, type (1 1)2, the places of i, j, k, l: 1 0 0 2. -/
def row138 : Row := ⟨2, 2, 2, 4, 1, 0, 0, 2,
  [((1, 1, 1), [.CAT, .C, .A], [3, 4])]⟩
theorem row138_ok : row138.check = true := by decide +kernel

/-- case7, type (1 1)2, the places of i, j, k, l: 1 2 0 0. -/
def row139 : Row := ⟨2, 2, 2, 4, 1, 2, 0, 0,
  [(((-1), 1, 1), [.CAT, .C, .A], [3, 4])]⟩
theorem row139_ok : row139.check = true := by decide +kernel

/-- case8, type (0 0)0, the places of i, j, k, l: 0 2 1 2. -/
def row140 : Row := ⟨2, 0, 0, 0, 0, 2, 1, 2,
  [(((-1), 1, 4), [.C, .C, .AAS], [0, 0])]⟩
theorem row140_ok : row140.check = true := by decide +kernel

/-- case8, type (0 0)0, the places of i, j, k, l: 1 2 0 2. -/
def row141 : Row := ⟨2, 0, 0, 0, 1, 2, 0, 2,
  [(((-1), 1, 4), [.C, .C, .AAS], [0, 0])]⟩
theorem row141_ok : row141.check = true := by decide +kernel

/-- case8, type (1 0)1, the places of i, j, k, l: 0 2 1 2. -/
def row142 : Row := ⟨2, 2, 0, 2, 0, 2, 1, 2,
  [((1, 1, 4), [.C, .C, .AAS], [2, 2])]⟩
theorem row142_ok : row142.check = true := by decide +kernel

/-- case8, type (1 0)1, the places of i, j, k, l: 1 2 0 2. -/
def row143 : Row := ⟨2, 2, 0, 2, 1, 2, 0, 2,
  [(((-1), 1, 4), [.C, .C, .AAS], [2, 2])]⟩
theorem row143_ok : row143.check = true := by decide +kernel

/-- case8, type (0 1)1, the places of i, j, k, l: 0 2 1 2. -/
def row144 : Row := ⟨2, 0, 2, 2, 0, 2, 1, 2,
  [(((-1), 1, 4), [.C, .C, .AAS], [2, 2])]⟩
theorem row144_ok : row144.check = true := by decide +kernel

/-- case8, type (0 1)1, the places of i, j, k, l: 1 2 0 2. -/
def row145 : Row := ⟨2, 0, 2, 2, 1, 2, 0, 2,
  [((1, 1, 4), [.C, .C, .AAS], [2, 2])]⟩
theorem row145_ok : row145.check = true := by decide +kernel

/-- case8, type (1 1)0, the places of i, j, k, l: 0 2 1 2. -/
def row146 : Row := ⟨2, 2, 2, 0, 0, 2, 1, 2,
  [(((-1), 3, 4), [.C, .C, .AAS], [0, 0])]⟩
theorem row146_ok : row146.check = true := by decide +kernel

/-- case8, type (1 1)0, the places of i, j, k, l: 1 2 0 2. -/
def row147 : Row := ⟨2, 2, 2, 0, 1, 2, 0, 2,
  [(((-1), 3, 4), [.C, .C, .AAS], [0, 0])]⟩
theorem row147_ok : row147.check = true := by decide +kernel

/-- case8, type (1 1)1, the places of i, j, k, l: 0 2 1 2. -/
def row148 : Row := ⟨2, 2, 2, 2, 0, 2, 1, 2,
  [((1, 1, 2), [.C, .C, .AAS], [2, 2])]⟩
theorem row148_ok : row148.check = true := by decide +kernel

/-- case8, type (1 1)1, the places of i, j, k, l: 1 2 0 2. -/
def row149 : Row := ⟨2, 2, 2, 2, 1, 2, 0, 2,
  [(((-1), 1, 2), [.C, .C, .AAS], [2, 2])]⟩
theorem row149_ok : row149.check = true := by decide +kernel

/-- case10, type (0 0)0, the places of i, j, k, l: 0 1 2 2. -/
def row150 : Row := ⟨2, 0, 0, 0, 0, 1, 2, 2,
  [((1, 1, 1), [.C, .A, .CAS], [0, 0])]⟩
theorem row150_ok : row150.check = true := by decide +kernel

/-- case10, type (0 0)0, the places of i, j, k, l: 0 2 2 1. -/
def row151 : Row := ⟨2, 0, 0, 0, 0, 2, 2, 1,
  [(((-1), 1, 4), [.C, .A, .CAS], [0, 0]),
   (((-1), 3, 4), [.C, .A, .CAT], [2, 0])]⟩
theorem row151_ok : row151.check = true := by decide +kernel

/-- case10, type (0 0)0, the places of i, j, k, l: 2 1 0 2. -/
def row152 : Row := ⟨2, 0, 0, 0, 2, 1, 0, 2,
  [(((-1), 1, 4), [.C, .A, .CAS], [0, 0]),
   (((-1), 3, 4), [.C, .A, .CAT], [2, 0])]⟩
theorem row152_ok : row152.check = true := by decide +kernel

/-- case10, type (0 0)0, the places of i, j, k, l: 2 2 0 1. -/
def row153 : Row := ⟨2, 0, 0, 0, 2, 2, 0, 1,
  [((1, 1, 1), [.C, .A, .CAS], [0, 0])]⟩
theorem row153_ok : row153.check = true := by decide +kernel

/-- case10, type (1 0)1, the places of i, j, k, l: 0 1 2 2. -/
def row154 : Row := ⟨2, 2, 0, 2, 0, 1, 2, 2,
  [(((-1), 1, 1), [.C, .A, .CAS], [2, 2])]⟩
theorem row154_ok : row154.check = true := by decide +kernel

/-- case10, type (1 0)1, the places of i, j, k, l: 0 2 2 1. -/
def row155 : Row := ⟨2, 2, 0, 2, 0, 2, 2, 1,
  [((1, 1, 4), [.C, .A, .CAS], [2, 2]),
   (((-1), 1, 4), [.C, .A, .CAT], [0, 2]),
   ((1, 1, 2), [.C, .A, .CAT], [2, 2])]⟩
theorem row155_ok : row155.check = true := by decide +kernel

/-- case10, type (1 0)1, the places of i, j, k, l: 2 1 0 2. -/
def row156 : Row := ⟨2, 2, 0, 2, 2, 1, 0, 2,
  [((1, 1, 4), [.C, .A, .CAS], [2, 2]),
   (((-1), 1, 4), [.C, .A, .CAT], [0, 2]),
   (((-1), 1, 2), [.C, .A, .CAT], [2, 2])]⟩
theorem row156_ok : row156.check = true := by decide +kernel

/-- case10, type (1 0)1, the places of i, j, k, l: 2 2 0 1. -/
def row157 : Row := ⟨2, 2, 0, 2, 2, 2, 0, 1,
  [((1, 1, 1), [.C, .A, .CAT], [0, 2])]⟩
theorem row157_ok : row157.check = true := by decide +kernel

/-- case10, type (0 1)1, the places of i, j, k, l: 0 1 2 2. -/
def row158 : Row := ⟨2, 0, 2, 2, 0, 1, 2, 2,
  [((1, 1, 1), [.C, .A, .CAT], [0, 2])]⟩
theorem row158_ok : row158.check = true := by decide +kernel

/-- case10, type (0 1)1, the places of i, j, k, l: 0 2 2 1. -/
def row159 : Row := ⟨2, 0, 2, 2, 0, 2, 2, 1,
  [((1, 1, 4), [.C, .A, .CAS], [2, 2]),
   (((-1), 1, 4), [.C, .A, .CAT], [0, 2]),
   (((-1), 1, 2), [.C, .A, .CAT], [2, 2])]⟩
theorem row159_ok : row159.check = true := by decide +kernel

/-- case10, type (0 1)1, the places of i, j, k, l: 2 1 0 2. -/
def row160 : Row := ⟨2, 0, 2, 2, 2, 1, 0, 2,
  [((1, 1, 4), [.C, .A, .CAS], [2, 2]),
   (((-1), 1, 4), [.C, .A, .CAT], [0, 2]),
   ((1, 1, 2), [.C, .A, .CAT], [2, 2])]⟩
theorem row160_ok : row160.check = true := by decide +kernel

/-- case10, type (0 1)1, the places of i, j, k, l: 2 2 0 1. -/
def row161 : Row := ⟨2, 0, 2, 2, 2, 2, 0, 1,
  [(((-1), 1, 1), [.C, .A, .CAS], [2, 2])]⟩
theorem row161_ok : row161.check = true := by decide +kernel

/-- case10, type (1 1)0, the places of i, j, k, l: 0 1 2 2. -/
def row162 : Row := ⟨2, 2, 2, 0, 0, 1, 2, 2,
  [(((-1), 1, 1), [.C, .A, .CAT], [2, 0])]⟩
theorem row162_ok : row162.check = true := by decide +kernel

/-- case10, type (1 1)0, the places of i, j, k, l: 0 2 2 1. -/
def row163 : Row := ⟨2, 2, 2, 0, 0, 2, 2, 1,
  [((1, 3, 4), [.C, .A, .CAS], [0, 0]),
   (((-1), 1, 4), [.C, .A, .CAT], [2, 0])]⟩
theorem row163_ok : row163.check = true := by decide +kernel

/-- case10, type (1 1)0, the places of i, j, k, l: 2 1 0 2. -/
def row164 : Row := ⟨2, 2, 2, 0, 2, 1, 0, 2,
  [((1, 3, 4), [.C, .A, .CAS], [0, 0]),
   (((-1), 1, 4), [.C, .A, .CAT], [2, 0])]⟩
theorem row164_ok : row164.check = true := by decide +kernel

/-- case10, type (1 1)0, the places of i, j, k, l: 2 2 0 1. -/
def row165 : Row := ⟨2, 2, 2, 0, 2, 2, 0, 1,
  [(((-1), 1, 1), [.C, .A, .CAT], [2, 0])]⟩
theorem row165_ok : row165.check = true := by decide +kernel

/-- case10, type (1 1)1, the places of i, j, k, l: 0 1 2 2. -/
def row166 : Row := ⟨2, 2, 2, 2, 0, 1, 2, 2,
  [((1, 1, 1), [.C, .A, .CAT], [2, 2])]⟩
theorem row166_ok : row166.check = true := by decide +kernel

/-- case10, type (1 1)1, the places of i, j, k, l: 0 2 2 1. -/
def row167 : Row := ⟨2, 2, 2, 2, 0, 2, 2, 1,
  [(((-1), 1, 2), [.C, .A, .CAS], [2, 2]),
   (((-1), 1, 2), [.C, .A, .CAT], [0, 2])]⟩
theorem row167_ok : row167.check = true := by decide +kernel

/-- case10, type (1 1)1, the places of i, j, k, l: 2 1 0 2. -/
def row168 : Row := ⟨2, 2, 2, 2, 2, 1, 0, 2,
  [((1, 1, 2), [.C, .A, .CAS], [2, 2]),
   ((1, 1, 2), [.C, .A, .CAT], [0, 2])]⟩
theorem row168_ok : row168.check = true := by decide +kernel

/-- case10, type (1 1)1, the places of i, j, k, l: 2 2 0 1. -/
def row169 : Row := ⟨2, 2, 2, 2, 2, 2, 0, 1,
  [(((-1), 1, 1), [.C, .A, .CAT], [2, 2])]⟩
theorem row169_ok : row169.check = true := by decide +kernel

/-- case10, type (1 1)2, the places of i, j, k, l: 0 1 2 2. -/
def row170 : Row := ⟨2, 2, 2, 4, 0, 1, 2, 2,
  [(((-1), 1, 1), [.C, .A, .CAT], [2, 4])]⟩
theorem row170_ok : row170.check = true := by decide +kernel

/-- case10, type (1 1)2, the places of i, j, k, l: 0 2 2 1. -/
def row171 : Row := ⟨2, 2, 2, 4, 0, 2, 2, 1,
  [((1, 1, 1), [.C, .A, .CAT], [2, 4])]⟩
theorem row171_ok : row171.check = true := by decide +kernel

/-- case10, type (1 1)2, the places of i, j, k, l: 2 1 0 2. -/
def row172 : Row := ⟨2, 2, 2, 4, 2, 1, 0, 2,
  [((1, 1, 1), [.C, .A, .CAT], [2, 4])]⟩
theorem row172_ok : row172.check = true := by decide +kernel

/-- case10, type (1 1)2, the places of i, j, k, l: 2 2 0 1. -/
def row173 : Row := ⟨2, 2, 2, 4, 2, 2, 0, 1,
  [(((-1), 1, 1), [.C, .A, .CAT], [2, 4])]⟩
theorem row173_ok : row173.check = true := by decide +kernel

/-- case11a, type (0 0)0, the places of i, j, k, l: 0 1 1 1. -/
def row174 : Row := ⟨1, 0, 0, 0, 0, 1, 1, 1,
  [((1, 1, 1), [.C, .CAA], [0])]⟩
theorem row174_ok : row174.check = true := by decide +kernel

/-- case11a, type (0 0)0, the places of i, j, k, l: 1 1 0 1. -/
def row175 : Row := ⟨1, 0, 0, 0, 1, 1, 0, 1,
  [((1, 1, 1), [.C, .CAA], [0])]⟩
theorem row175_ok : row175.check = true := by decide +kernel

/-- case11a, type (1 0)1, the places of i, j, k, l: 0 1 1 1. -/
def row176 : Row := ⟨1, 2, 0, 2, 0, 1, 1, 1,
  [(((-1), 1, 1), [.C, .CAA], [2])]⟩
theorem row176_ok : row176.check = true := by decide +kernel

/-- case11a, type (1 0)1, the places of i, j, k, l: 1 1 0 1. -/
def row177 : Row := ⟨1, 2, 0, 2, 1, 1, 0, 1,
  [((1, 1, 1), [.C, .CAA], [2])]⟩
theorem row177_ok : row177.check = true := by decide +kernel

/-- case11a, type (0 1)1, the places of i, j, k, l: 0 1 1 1. -/
def row178 : Row := ⟨1, 0, 2, 2, 0, 1, 1, 1,
  [((1, 1, 1), [.C, .CAA], [2])]⟩
theorem row178_ok : row178.check = true := by decide +kernel

/-- case11a, type (0 1)1, the places of i, j, k, l: 1 1 0 1. -/
def row179 : Row := ⟨1, 0, 2, 2, 1, 1, 0, 1,
  [(((-1), 1, 1), [.C, .CAA], [2])]⟩
theorem row179_ok : row179.check = true := by decide +kernel

/-- case11a, type (1 1)0, the places of i, j, k, l: 0 1 1 1. -/
def row180 : Row := ⟨1, 2, 2, 0, 0, 1, 1, 1,
  [((1, 3, 1), [.C, .CAA], [0])]⟩
theorem row180_ok : row180.check = true := by decide +kernel

/-- case11a, type (1 1)0, the places of i, j, k, l: 1 1 0 1. -/
def row181 : Row := ⟨1, 2, 2, 0, 1, 1, 0, 1,
  [((1, 3, 1), [.C, .CAA], [0])]⟩
theorem row181_ok : row181.check = true := by decide +kernel

/-- case11a, type (1 1)1, the places of i, j, k, l: 0 1 1 1. -/
def row182 : Row := ⟨1, 2, 2, 2, 0, 1, 1, 1,
  [(((-1), 2, 1), [.C, .CAA], [2])]⟩
theorem row182_ok : row182.check = true := by decide +kernel

/-- case11a, type (1 1)1, the places of i, j, k, l: 1 1 0 1. -/
def row183 : Row := ⟨1, 2, 2, 2, 1, 1, 0, 1,
  [((1, 2, 1), [.C, .CAA], [2])]⟩
theorem row183_ok : row183.check = true := by decide +kernel

/-- case11b, type (0 0)0, the places of i, j, k, l: 0 0 0 1. -/
def row184 : Row := ⟨1, 0, 0, 0, 0, 0, 0, 1,
  [((1, 1, 1), [.CCA, .A], [0])]⟩
theorem row184_ok : row184.check = true := by decide +kernel

/-- case11b, type (0 0)0, the places of i, j, k, l: 0 1 0 0. -/
def row185 : Row := ⟨1, 0, 0, 0, 0, 1, 0, 0,
  [((1, 1, 1), [.CCA, .A], [0])]⟩
theorem row185_ok : row185.check = true := by decide +kernel

/-- case11b, type (1 0)1, the places of i, j, k, l: 0 0 0 1. -/
def row186 : Row := ⟨1, 2, 0, 2, 0, 0, 0, 1,
  [((1, 1, 1), [.CCA, .A], [2])]⟩
theorem row186_ok : row186.check = true := by decide +kernel

/-- case11b, type (1 0)1, the places of i, j, k, l: 0 1 0 0. -/
def row187 : Row := ⟨1, 2, 0, 2, 0, 1, 0, 0,
  [(((-1), 1, 1), [.CCA, .A], [2])]⟩
theorem row187_ok : row187.check = true := by decide +kernel

/-- case11b, type (0 1)1, the places of i, j, k, l: 0 0 0 1. -/
def row188 : Row := ⟨1, 0, 2, 2, 0, 0, 0, 1,
  [(((-1), 1, 1), [.CCA, .A], [2])]⟩
theorem row188_ok : row188.check = true := by decide +kernel

/-- case11b, type (0 1)1, the places of i, j, k, l: 0 1 0 0. -/
def row189 : Row := ⟨1, 0, 2, 2, 0, 1, 0, 0,
  [((1, 1, 1), [.CCA, .A], [2])]⟩
theorem row189_ok : row189.check = true := by decide +kernel

/-- case11b, type (1 1)0, the places of i, j, k, l: 0 0 0 1. -/
def row190 : Row := ⟨1, 2, 2, 0, 0, 0, 0, 1,
  [((1, 3, 1), [.CCA, .A], [0])]⟩
theorem row190_ok : row190.check = true := by decide +kernel

/-- case11b, type (1 1)0, the places of i, j, k, l: 0 1 0 0. -/
def row191 : Row := ⟨1, 2, 2, 0, 0, 1, 0, 0,
  [((1, 3, 1), [.CCA, .A], [0])]⟩
theorem row191_ok : row191.check = true := by decide +kernel

/-- case11b, type (1 1)1, the places of i, j, k, l: 0 0 0 1. -/
def row192 : Row := ⟨1, 2, 2, 2, 0, 0, 0, 1,
  [(((-1), 2, 1), [.CCA, .A], [2])]⟩
theorem row192_ok : row192.check = true := by decide +kernel

/-- case11b, type (1 1)1, the places of i, j, k, l: 0 1 0 0. -/
def row193 : Row := ⟨1, 2, 2, 2, 0, 1, 0, 0,
  [((1, 2, 1), [.CCA, .A], [2])]⟩
theorem row193_ok : row193.check = true := by decide +kernel

/-- case12, type (0 0)0, the places of i, j, k, l: 0 1 0 1. -/
def row194 : Row := ⟨1, 0, 0, 0, 0, 1, 0, 1,
  [((1, 1, 4), [.CCS, .AAS], [0])]⟩
theorem row194_ok : row194.check = true := by decide +kernel

/-- case12, type (1 1)0, the places of i, j, k, l: 0 1 0 1. -/
def row195 : Row := ⟨1, 2, 2, 0, 0, 1, 0, 1,
  [((1, 3, 4), [.CCS, .AAS], [0])]⟩
theorem row195_ok : row195.check = true := by decide +kernel

/-- case13, type (0 0)0, the places of i, j, k, l: 0 0 1 1. -/
def row196 : Row := ⟨1, 0, 0, 0, 0, 0, 1, 1,
  [((1, 1, 1), [.CAS, .CAS], [0])]⟩
theorem row196_ok : row196.check = true := by decide +kernel

/-- case13, type (0 0)0, the places of i, j, k, l: 0 1 1 0. -/
def row197 : Row := ⟨1, 0, 0, 0, 0, 1, 1, 0,
  [(((-1), 1, 4), [.CAS, .CAS], [0]),
   ((1, 3, 4), [.CAT, .CAT], [0])]⟩
theorem row197_ok : row197.check = true := by decide +kernel

/-- case13, type (0 0)0, the places of i, j, k, l: 1 0 0 1. -/
def row198 : Row := ⟨1, 0, 0, 0, 1, 0, 0, 1,
  [(((-1), 1, 4), [.CAS, .CAS], [0]),
   ((1, 3, 4), [.CAT, .CAT], [0])]⟩
theorem row198_ok : row198.check = true := by decide +kernel

/-- case13, type (0 0)0, the places of i, j, k, l: 1 1 0 0. -/
def row199 : Row := ⟨1, 0, 0, 0, 1, 1, 0, 0,
  [((1, 1, 1), [.CAS, .CAS], [0])]⟩
theorem row199_ok : row199.check = true := by decide +kernel

/-- case13, type (1 0)1, the places of i, j, k, l: 0 0 1 1. -/
def row200 : Row := ⟨1, 2, 0, 2, 0, 0, 1, 1,
  [((1, 1, 1), [.CAT, .CAS], [2])]⟩
theorem row200_ok : row200.check = true := by decide +kernel

/-- case13, type (1 0)1, the places of i, j, k, l: 0 1 1 0. -/
def row201 : Row := ⟨1, 2, 0, 2, 0, 1, 1, 0,
  [(((-1), 1, 4), [.CAS, .CAT], [2]),
   (((-1), 1, 4), [.CAT, .CAS], [2]),
   (((-1), 1, 2), [.CAT, .CAT], [2])]⟩
theorem row201_ok : row201.check = true := by decide +kernel

/-- case13, type (1 0)1, the places of i, j, k, l: 1 0 0 1. -/
def row202 : Row := ⟨1, 2, 0, 2, 1, 0, 0, 1,
  [(((-1), 1, 4), [.CAS, .CAT], [2]),
   (((-1), 1, 4), [.CAT, .CAS], [2]),
   ((1, 1, 2), [.CAT, .CAT], [2])]⟩
theorem row202_ok : row202.check = true := by decide +kernel

/-- case13, type (1 0)1, the places of i, j, k, l: 1 1 0 0. -/
def row203 : Row := ⟨1, 2, 0, 2, 1, 1, 0, 0,
  [((1, 1, 1), [.CAS, .CAT], [2])]⟩
theorem row203_ok : row203.check = true := by decide +kernel

/-- case13, type (0 1)1, the places of i, j, k, l: 0 0 1 1. -/
def row204 : Row := ⟨1, 0, 2, 2, 0, 0, 1, 1,
  [((1, 1, 1), [.CAS, .CAT], [2])]⟩
theorem row204_ok : row204.check = true := by decide +kernel

/-- case13, type (0 1)1, the places of i, j, k, l: 0 1 1 0. -/
def row205 : Row := ⟨1, 0, 2, 2, 0, 1, 1, 0,
  [(((-1), 1, 4), [.CAS, .CAT], [2]),
   (((-1), 1, 4), [.CAT, .CAS], [2]),
   ((1, 1, 2), [.CAT, .CAT], [2])]⟩
theorem row205_ok : row205.check = true := by decide +kernel

/-- case13, type (0 1)1, the places of i, j, k, l: 1 0 0 1. -/
def row206 : Row := ⟨1, 0, 2, 2, 1, 0, 0, 1,
  [(((-1), 1, 4), [.CAS, .CAT], [2]),
   (((-1), 1, 4), [.CAT, .CAS], [2]),
   (((-1), 1, 2), [.CAT, .CAT], [2])]⟩
theorem row206_ok : row206.check = true := by decide +kernel

/-- case13, type (0 1)1, the places of i, j, k, l: 1 1 0 0. -/
def row207 : Row := ⟨1, 0, 2, 2, 1, 1, 0, 0,
  [((1, 1, 1), [.CAT, .CAS], [2])]⟩
theorem row207_ok : row207.check = true := by decide +kernel

/-- case13, type (1 1)0, the places of i, j, k, l: 0 0 1 1. -/
def row208 : Row := ⟨1, 2, 2, 0, 0, 0, 1, 1,
  [((1, 1, 1), [.CAT, .CAT], [0])]⟩
theorem row208_ok : row208.check = true := by decide +kernel

/-- case13, type (1 1)0, the places of i, j, k, l: 0 1 1 0. -/
def row209 : Row := ⟨1, 2, 2, 0, 0, 1, 1, 0,
  [((1, 3, 4), [.CAS, .CAS], [0]),
   ((1, 1, 4), [.CAT, .CAT], [0])]⟩
theorem row209_ok : row209.check = true := by decide +kernel

/-- case13, type (1 1)0, the places of i, j, k, l: 1 0 0 1. -/
def row210 : Row := ⟨1, 2, 2, 0, 1, 0, 0, 1,
  [((1, 3, 4), [.CAS, .CAS], [0]),
   ((1, 1, 4), [.CAT, .CAT], [0])]⟩
theorem row210_ok : row210.check = true := by decide +kernel

/-- case13, type (1 1)0, the places of i, j, k, l: 1 1 0 0. -/
def row211 : Row := ⟨1, 2, 2, 0, 1, 1, 0, 0,
  [((1, 1, 1), [.CAT, .CAT], [0])]⟩
theorem row211_ok : row211.check = true := by decide +kernel

/-- case13, type (1 1)1, the places of i, j, k, l: 0 0 1 1. -/
def row212 : Row := ⟨1, 2, 2, 2, 0, 0, 1, 1,
  [(((-1), 1, 1), [.CAT, .CAT], [2])]⟩
theorem row212_ok : row212.check = true := by decide +kernel

/-- case13, type (1 1)1, the places of i, j, k, l: 0 1 1 0. -/
def row213 : Row := ⟨1, 2, 2, 2, 0, 1, 1, 0,
  [(((-1), 1, 2), [.CAS, .CAT], [2]),
   ((1, 1, 2), [.CAT, .CAS], [2])]⟩
theorem row213_ok : row213.check = true := by decide +kernel

/-- case13, type (1 1)1, the places of i, j, k, l: 1 0 0 1. -/
def row214 : Row := ⟨1, 2, 2, 2, 1, 0, 0, 1,
  [((1, 1, 2), [.CAS, .CAT], [2]),
   (((-1), 1, 2), [.CAT, .CAS], [2])]⟩
theorem row214_ok : row214.check = true := by decide +kernel

/-- case13, type (1 1)1, the places of i, j, k, l: 1 1 0 0. -/
def row215 : Row := ⟨1, 2, 2, 2, 1, 1, 0, 0,
  [((1, 1, 1), [.CAT, .CAT], [2])]⟩
theorem row215_ok : row215.check = true := by decide +kernel

/-- case13, type (1 1)2, the places of i, j, k, l: 0 0 1 1. -/
def row216 : Row := ⟨1, 2, 2, 4, 0, 0, 1, 1,
  [((1, 1, 1), [.CAT, .CAT], [4])]⟩
theorem row216_ok : row216.check = true := by decide +kernel

/-- case13, type (1 1)2, the places of i, j, k, l: 0 1 1 0. -/
def row217 : Row := ⟨1, 2, 2, 4, 0, 1, 1, 0,
  [(((-1), 1, 1), [.CAT, .CAT], [4])]⟩
theorem row217_ok : row217.check = true := by decide +kernel

/-- case13, type (1 1)2, the places of i, j, k, l: 1 0 0 1. -/
def row218 : Row := ⟨1, 2, 2, 4, 1, 0, 0, 1,
  [(((-1), 1, 1), [.CAT, .CAT], [4])]⟩
theorem row218_ok : row218.check = true := by decide +kernel

/-- case13, type (1 1)2, the places of i, j, k, l: 1 1 0 0. -/
def row219 : Row := ⟨1, 2, 2, 4, 1, 1, 0, 0,
  [((1, 1, 1), [.CAT, .CAT], [4])]⟩
theorem row219_ok : row219.check = true := by decide +kernel

/-- case14, type (0 0)0, the places of i, j, k, l: 0 0 0 0. -/
def row220 : Row := ⟨0, 0, 0, 0, 0, 0, 0, 0,
  [((1, 1, 1), [.CCAA], [])]⟩
theorem row220_ok : row220.check = true := by decide +kernel

/-- case14, type (1 1)0, the places of i, j, k, l: 0 0 0 0. -/
def row221 : Row := ⟨0, 2, 2, 0, 0, 0, 0, 0,
  [((1, 3, 1), [.CCAA], [])]⟩
theorem row221_ok : row221.check = true := by decide +kernel

end Hexpr
