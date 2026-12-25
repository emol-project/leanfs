import LeanFS.TabSysCxQ
import LeanFS.TabC1StarData
import LeanFS.TabSysTh

/-!
# The table `C1_double.json` as a `TabSys.MCQTab`: the data (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`. The names of the certificate `TabC1StarData` put together as an `MCQTab`,
with the pairing of the conjugate irreps, the time-reversal matrices (times the scale), the norms of the copies
and the witnesses that they are not zero. The checks are in `TabSysC1StarBurn<k>` (Burnside, row by row) and
`TabSysC1Star`.
(It imports `TabSysTh` only so that the heavy modules are built one after another.)
-/

namespace TabSys.C1Star

open TabCertQ TabCertQ.C1Star

/-- The dimensions of A, A1/2. -/
def d : Fin 2 → ℕ := ![1, 1]

/-- The irreps, times `1`. -/
def r : ∀ x : Fin 2, Fin 2 → MV (d x) (d x)
  | ⟨0, _⟩ => r0
  | ⟨1, _⟩ => r1
  | ⟨_ + 2, h⟩ => absurd h (by omega)

/-- The conjugate irreps. -/
def sg : Fin 2 → Fin 2 := ![0, 1]

/-- Time reversal from A to A, times `1`. -/
def b0 : MV 1 1 := ![![ts [(0, 1)]]]

/-- Time reversal from A1/2 to A1/2, times `1`. -/
def b1 : MV 1 1 := ![![ts [(0, 1)]]]

/-- The time-reversal matrices, times `1`. -/
def b : ∀ x : Fin 2, MV (d x) (d (sg x))
  | ⟨0, _⟩ => b0
  | ⟨1, _⟩ => b1
  | ⟨_ + 2, h⟩ => absurd h (by omega)

/-- The number of copies of `z` in `x ⊗ y`. -/
def mT : List ((ℕ × ℕ × ℕ) × ℕ) :=
  [((0, 0, 0), 1), ((0, 1, 1), 1), ((1, 0, 1), 1), ((1, 1, 0), 1)]

def m (x y z : Fin 2) : ℕ := (mT.lookup (x.val, y.val, z.val)).getD 0

/-- The copies, times `1`; zero off the channels. -/
def c : ∀ x y z : Fin 2, ℕ → MV (d x * d y) (d z)
  | 0, 0, 0, 0 => c0_0_0
  | 0, 1, 1, 0 => c0_1_1
  | 1, 0, 1, 0 => c1_0_1
  | 1, 1, 0, 0 => c1_1_0
  | _, _, _, _ => fun _ _ => V.z

/-- The norms of the copies, times `1`: `c_k^H c_k = nu k`. -/
def nu : Fin 2 → Fin 2 → Fin 2 → ℕ → V
  | 0, 0, 0, 0 => ts [(0, 1)]
  | 0, 1, 1, 0 => ts [(0, 1)]
  | 1, 0, 1, 0 => ts [(0, 1)]
  | 1, 1, 0, 0 => ts [(0, 1)]
  | _, _, _, _ => V.z

/-- Witnesses: `nu k * nw k = nN k`, the product of the conjugates of `nu k`. -/
def nw : Fin 2 → Fin 2 → Fin 2 → ℕ → V
  | 0, 0, 0, 0 => ts [(0, 1)]
  | 0, 1, 1, 0 => ts [(0, 1)]
  | 1, 0, 1, 0 => ts [(0, 1)]
  | 1, 1, 0, 0 => ts [(0, 1)]
  | _, _, _, _ => V.z

/-- The integers `nu k * nw k`. -/
def nN : Fin 2 → Fin 2 → Fin 2 → ℕ → ℤ
  | 0, 0, 0, 0 => (1)
  | 0, 1, 1, 0 => (1)
  | 1, 0, 1, 0 => (1)
  | 1, 1, 0, 0 => (1)
  | _, _, _, _ => 0

/-- The inverses. -/
def inv (g : Fin 2) : Fin 2 := (List.finRange 2).find? (fun h => mul h g = gE) |>.getD gE

/-- **The table `C1_double` with time reversal.** -/
def table : MCQTab where
  N := 2
  mul := mul
  e := gE
  inv := inv
  n := 2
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

end TabSys.C1Star
