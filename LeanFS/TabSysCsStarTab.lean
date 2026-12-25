import LeanFS.TabSysCxQ
import LeanFS.TabCsStarData
import LeanFS.TabSysCiStar

/-!
# The table `Cs_double.json` as a `TabSys.MCQTab`: the data (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`. The names of the certificate `TabCsStarData` put together as an `MCQTab`,
with the pairing of the conjugate irreps, the time-reversal matrices (times the scale), the norms of the copies
and the witnesses that they are not zero. The checks are in `TabSysCsStarBurn<k>` (Burnside, row by row) and
`TabSysCsStar`.
(It imports `TabSysCiStar` only so that the heavy modules are built one after another.)
-/

namespace TabSys.CsStar

open TabCertQ TabCertQ.CsStar

/-- The dimensions of A', A", A1/2(2), A1/2(1). -/
def d : Fin 4 → ℕ := ![1, 1, 1, 1]

/-- The irreps, times `1`. -/
def r : ∀ x : Fin 4, Fin 4 → MV (d x) (d x)
  | ⟨0, _⟩ => r0
  | ⟨1, _⟩ => r1
  | ⟨2, _⟩ => r2
  | ⟨3, _⟩ => r3
  | ⟨_ + 4, h⟩ => absurd h (by omega)

/-- The conjugate irreps. -/
def sg : Fin 4 → Fin 4 := ![0, 1, 3, 2]

/-- Time reversal from A' to A', times `1`. -/
def b0 : MV 1 1 := ![![ts [(0, 1)]]]

/-- Time reversal from A" to A", times `1`. -/
def b1 : MV 1 1 := ![![ts [(0, 1)]]]

/-- Time reversal from A1/2(1) to A1/2(2), times `1`. -/
def b2 : MV 1 1 := ![![ts [(0, 1)]]]

/-- Time reversal from A1/2(2) to A1/2(1), times `1`. -/
def b3 : MV 1 1 := ![![ts [(0, 1)]]]

/-- The time-reversal matrices, times `1`. -/
def b : ∀ x : Fin 4, MV (d x) (d (sg x))
  | ⟨0, _⟩ => b0
  | ⟨1, _⟩ => b1
  | ⟨2, _⟩ => b2
  | ⟨3, _⟩ => b3
  | ⟨_ + 4, h⟩ => absurd h (by omega)

/-- The number of copies of `z` in `x ⊗ y`. -/
def mT : List ((ℕ × ℕ × ℕ) × ℕ) :=
  [((0, 0, 0), 1), ((0, 1, 1), 1), ((0, 2, 2), 1), ((0, 3, 3), 1), ((1, 0, 1), 1), ((1, 1, 0), 1), ((1, 2, 3), 1), ((1, 3, 2), 1), ((2, 0, 2), 1), ((2, 1, 3), 1), ((2, 2, 1), 1), ((2, 3, 0), 1), ((3, 0, 3), 1), ((3, 1, 2), 1), ((3, 2, 0), 1), ((3, 3, 1), 1)]

def m (x y z : Fin 4) : ℕ := (mT.lookup (x.val, y.val, z.val)).getD 0

/-- The copies, times `1`; zero off the channels. -/
def c : ∀ x y z : Fin 4, ℕ → MV (d x * d y) (d z)
  | 0, 0, 0, 0 => c0_0_0
  | 0, 1, 1, 0 => c0_1_1
  | 0, 2, 2, 0 => c0_2_2
  | 0, 3, 3, 0 => c0_3_3
  | 1, 0, 1, 0 => c1_0_1
  | 1, 1, 0, 0 => c1_1_0
  | 1, 2, 3, 0 => c1_2_3
  | 1, 3, 2, 0 => c1_3_2
  | 2, 0, 2, 0 => c2_0_2
  | 2, 1, 3, 0 => c2_1_3
  | 2, 2, 1, 0 => c2_2_1
  | 2, 3, 0, 0 => c2_3_0
  | 3, 0, 3, 0 => c3_0_3
  | 3, 1, 2, 0 => c3_1_2
  | 3, 2, 0, 0 => c3_2_0
  | 3, 3, 1, 0 => c3_3_1
  | _, _, _, _ => fun _ _ => V.z

/-- The norms of the copies, times `1`: `c_k^H c_k = nu k`. -/
def nu : Fin 4 → Fin 4 → Fin 4 → ℕ → V
  | 0, 0, 0, 0 => ts [(0, 1)]
  | 0, 1, 1, 0 => ts [(0, 1)]
  | 0, 2, 2, 0 => ts [(0, 1)]
  | 0, 3, 3, 0 => ts [(0, 1)]
  | 1, 0, 1, 0 => ts [(0, 1)]
  | 1, 1, 0, 0 => ts [(0, 1)]
  | 1, 2, 3, 0 => ts [(0, 1)]
  | 1, 3, 2, 0 => ts [(0, 1)]
  | 2, 0, 2, 0 => ts [(0, 1)]
  | 2, 1, 3, 0 => ts [(0, 1)]
  | 2, 2, 1, 0 => ts [(0, 1)]
  | 2, 3, 0, 0 => ts [(0, 1)]
  | 3, 0, 3, 0 => ts [(0, 1)]
  | 3, 1, 2, 0 => ts [(0, 1)]
  | 3, 2, 0, 0 => ts [(0, 1)]
  | 3, 3, 1, 0 => ts [(0, 1)]
  | _, _, _, _ => V.z

/-- Witnesses: `nu k * nw k = nN k`, the product of the conjugates of `nu k`. -/
def nw : Fin 4 → Fin 4 → Fin 4 → ℕ → V
  | 0, 0, 0, 0 => ts [(0, 1)]
  | 0, 1, 1, 0 => ts [(0, 1)]
  | 0, 2, 2, 0 => ts [(0, 1)]
  | 0, 3, 3, 0 => ts [(0, 1)]
  | 1, 0, 1, 0 => ts [(0, 1)]
  | 1, 1, 0, 0 => ts [(0, 1)]
  | 1, 2, 3, 0 => ts [(0, 1)]
  | 1, 3, 2, 0 => ts [(0, 1)]
  | 2, 0, 2, 0 => ts [(0, 1)]
  | 2, 1, 3, 0 => ts [(0, 1)]
  | 2, 2, 1, 0 => ts [(0, 1)]
  | 2, 3, 0, 0 => ts [(0, 1)]
  | 3, 0, 3, 0 => ts [(0, 1)]
  | 3, 1, 2, 0 => ts [(0, 1)]
  | 3, 2, 0, 0 => ts [(0, 1)]
  | 3, 3, 1, 0 => ts [(0, 1)]
  | _, _, _, _ => V.z

/-- The integers `nu k * nw k`. -/
def nN : Fin 4 → Fin 4 → Fin 4 → ℕ → ℤ
  | 0, 0, 0, 0 => (1)
  | 0, 1, 1, 0 => (1)
  | 0, 2, 2, 0 => (1)
  | 0, 3, 3, 0 => (1)
  | 1, 0, 1, 0 => (1)
  | 1, 1, 0, 0 => (1)
  | 1, 2, 3, 0 => (1)
  | 1, 3, 2, 0 => (1)
  | 2, 0, 2, 0 => (1)
  | 2, 1, 3, 0 => (1)
  | 2, 2, 1, 0 => (1)
  | 2, 3, 0, 0 => (1)
  | 3, 0, 3, 0 => (1)
  | 3, 1, 2, 0 => (1)
  | 3, 2, 0, 0 => (1)
  | 3, 3, 1, 0 => (1)
  | _, _, _, _ => 0

/-- The inverses. -/
def inv (g : Fin 4) : Fin 4 := (List.finRange 4).find? (fun h => mul h g = gE) |>.getD gE

/-- **The table `Cs_double` with time reversal.** -/
def table : MCQTab where
  N := 4
  mul := mul
  e := gE
  inv := inv
  n := 4
  d := d
  s := 1
  r := r
  m := m
  c := c
  nu := nu
  nw := nw
  nN := nN
  σ := sg
  b := b

end TabSys.CsStar
