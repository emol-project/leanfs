import LeanFS.TabSysCxQ
import LeanFS.TabC3Data
import LeanFS.TabSysOhStar

/-!
# The table `C3.json` as a `TabSys.MCQTab`: the data (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`. The names of the certificate `TabC3Data` put together as an `MCQTab`,
with the pairing of the conjugate irreps, the time-reversal matrices (times the scale), the norms of the copies
and the witnesses that they are not zero. The checks are in `TabSysC3Burn<k>` (Burnside, row by row) and
`TabSysC3`.
(It imports `TabSysOhStar` only so that the heavy modules are built one after another.)
-/

namespace TabSys.C3

open TabCertQ TabCertQ.C3

/-- The dimensions of A, E(2), E(1). -/
def d : Fin 3 → ℕ := ![1, 1, 1]

/-- The irreps, times `2`. -/
def r : ∀ x : Fin 3, Fin 3 → MV (d x) (d x)
  | ⟨0, _⟩ => r0
  | ⟨1, _⟩ => r1
  | ⟨2, _⟩ => r2
  | ⟨_ + 3, h⟩ => absurd h (by omega)

/-- The conjugate irreps. -/
def sg : Fin 3 → Fin 3 := ![0, 2, 1]

/-- Time reversal from A to A, times `2`. -/
def b0 : MV 1 1 := ![![ts [(0, 2)]]]

/-- Time reversal from E(1) to E(2), times `2`. -/
def b1 : MV 1 1 := ![![ts [(0, 2)]]]

/-- Time reversal from E(2) to E(1), times `2`. -/
def b2 : MV 1 1 := ![![ts [(0, 2)]]]

/-- The time-reversal matrices, times `2`. -/
def b : ∀ x : Fin 3, MV (d x) (d (sg x))
  | ⟨0, _⟩ => b0
  | ⟨1, _⟩ => b1
  | ⟨2, _⟩ => b2
  | ⟨_ + 3, h⟩ => absurd h (by omega)

/-- The number of copies of `z` in `x ⊗ y`. -/
def mT : List ((ℕ × ℕ × ℕ) × ℕ) :=
  [((0, 0, 0), 1), ((0, 1, 1), 1), ((0, 2, 2), 1), ((1, 0, 1), 1), ((1, 1, 2), 1), ((1, 2, 0), 1), ((2, 0, 2), 1), ((2, 1, 0), 1), ((2, 2, 1), 1)]

def m (x y z : Fin 3) : ℕ := (mT.lookup (x.val, y.val, z.val)).getD 0

/-- The copies, times `2`; zero off the channels. -/
def c : ∀ x y z : Fin 3, ℕ → MV (d x * d y) (d z)
  | 0, 0, 0, 0 => c0_0_0
  | 0, 1, 1, 0 => c0_1_1
  | 0, 2, 2, 0 => c0_2_2
  | 1, 0, 1, 0 => c1_0_1
  | 1, 1, 2, 0 => c1_1_2
  | 1, 2, 0, 0 => c1_2_0
  | 2, 0, 2, 0 => c2_0_2
  | 2, 1, 0, 0 => c2_1_0
  | 2, 2, 1, 0 => c2_2_1
  | _, _, _, _ => fun _ _ => V.z

/-- The norms of the copies, times `4`: `c_k^H c_k = nu k`. -/
def nu : Fin 3 → Fin 3 → Fin 3 → ℕ → V
  | 0, 0, 0, 0 => ts [(0, 4)]
  | 0, 1, 1, 0 => ts [(0, 4)]
  | 0, 2, 2, 0 => ts [(0, 4)]
  | 1, 0, 1, 0 => ts [(0, 4)]
  | 1, 1, 2, 0 => ts [(0, 4)]
  | 1, 2, 0, 0 => ts [(0, 4)]
  | 2, 0, 2, 0 => ts [(0, 4)]
  | 2, 1, 0, 0 => ts [(0, 4)]
  | 2, 2, 1, 0 => ts [(0, 4)]
  | _, _, _, _ => V.z

/-- Witnesses: `nu k * nw k = nN k`, the product of the conjugates of `nu k`. -/
def nw : Fin 3 → Fin 3 → Fin 3 → ℕ → V
  | 0, 0, 0, 0 => ts [(0, 1)]
  | 0, 1, 1, 0 => ts [(0, 1)]
  | 0, 2, 2, 0 => ts [(0, 1)]
  | 1, 0, 1, 0 => ts [(0, 1)]
  | 1, 1, 2, 0 => ts [(0, 1)]
  | 1, 2, 0, 0 => ts [(0, 1)]
  | 2, 0, 2, 0 => ts [(0, 1)]
  | 2, 1, 0, 0 => ts [(0, 1)]
  | 2, 2, 1, 0 => ts [(0, 1)]
  | _, _, _, _ => V.z

/-- The integers `nu k * nw k`. -/
def nN : Fin 3 → Fin 3 → Fin 3 → ℕ → ℤ
  | 0, 0, 0, 0 => (4)
  | 0, 1, 1, 0 => (4)
  | 0, 2, 2, 0 => (4)
  | 1, 0, 1, 0 => (4)
  | 1, 1, 2, 0 => (4)
  | 1, 2, 0, 0 => (4)
  | 2, 0, 2, 0 => (4)
  | 2, 1, 0, 0 => (4)
  | 2, 2, 1, 0 => (4)
  | _, _, _, _ => 0

/-- The inverses. -/
def inv (g : Fin 3) : Fin 3 := (List.finRange 3).find? (fun h => mul h g = gE) |>.getD gE

/-- **The table `C3` with time reversal.** -/
def table : MCQTab where
  N := 3
  mul := mul
  e := gE
  inv := inv
  n := 3
  d := d
  s := 2
  r := r
  m := m
  c := c
  nu := nu
  nw := nw
  nN := nN
  σ := sg
  b := b

end TabSys.C3
