import LeanFS.TabSysTimeQ
import LeanFS.TabC2vStarData
import LeanFS.TabSysIh

/-!
# The table `C2v_double.json` as a `TabSys.MTQTab`: the data (hexpr R30, step 2)

Written by `tools/gen_lean_tabsys.py`. The names of the certificate `TabC2vStarData` put together as an `MTQTab`,
with the time-reversal matrices of the table (times the scale), the norms of the copies and the witnesses that
they are not zero. The checks are in `TabSysC2vStarBurn<k>` (Burnside, row by row) and `TabSysC2vStar`.
(It imports `TabSysIh` only so that the heavy modules are built one after another.)
-/

namespace TabSys.C2vStar

open TabCertQ TabCertQ.C2vStar

/-- The dimensions of A1, B1, B2, A2, E1/2. -/
def d : Fin 5 → ℕ := ![1, 1, 1, 1, 2]

/-- The irreps, times `2`. -/
def r : ∀ x : Fin 5, Fin 8 → MV (d x) (d x)
  | ⟨0, _⟩ => r0
  | ⟨1, _⟩ => r1
  | ⟨2, _⟩ => r2
  | ⟨3, _⟩ => r3
  | ⟨4, _⟩ => r4
  | ⟨_ + 5, h⟩ => absurd h (by omega)

/-- Time reversal on A1, times `2`. -/
def a0 : MV 1 1 := ![![ts [(0, 2)]]]

/-- Time reversal on B1, times `2`. -/
def a1 : MV 1 1 := ![![ts [(0, 2)]]]

/-- Time reversal on B2, times `2`. -/
def a2 : MV 1 1 := ![![ts [(0, 2)]]]

/-- Time reversal on A2, times `2`. -/
def a3 : MV 1 1 := ![![ts [(0, 2)]]]

/-- Time reversal on E1/2, times `2`. -/
def a4 : MV 2 2 := ![![V.z, ts [(0, -2)]], ![ts [(0, 2)], V.z]]

/-- The time-reversal matrices, times `2`. -/
def a : ∀ x : Fin 5, MV (d x) (d x)
  | ⟨0, _⟩ => a0
  | ⟨1, _⟩ => a1
  | ⟨2, _⟩ => a2
  | ⟨3, _⟩ => a3
  | ⟨4, _⟩ => a4
  | ⟨_ + 5, h⟩ => absurd h (by omega)

/-- The number of copies of `z` in `x ⊗ y`. -/
def mT : List ((ℕ × ℕ × ℕ) × ℕ) :=
  [((0, 0, 0), 1), ((0, 1, 1), 1), ((0, 2, 2), 1), ((0, 3, 3), 1), ((0, 4, 4), 1), ((1, 0, 1), 1), ((1, 1, 0), 1), ((1, 2, 3), 1), ((1, 3, 2), 1), ((1, 4, 4), 1), ((2, 0, 2), 1), ((2, 1, 3), 1), ((2, 2, 0), 1), ((2, 3, 1), 1), ((2, 4, 4), 1), ((3, 0, 3), 1), ((3, 1, 2), 1), ((3, 2, 1), 1), ((3, 3, 0), 1), ((3, 4, 4), 1), ((4, 0, 4), 1), ((4, 1, 4), 1), ((4, 2, 4), 1), ((4, 3, 4), 1), ((4, 4, 0), 1), ((4, 4, 1), 1), ((4, 4, 2), 1), ((4, 4, 3), 1)]

def m (x y z : Fin 5) : ℕ := (mT.lookup (x.val, y.val, z.val)).getD 0

/-- The copies, times `2`; zero off the channels. -/
def c : ∀ x y z : Fin 5, ℕ → MV (d x * d y) (d z)
  | 0, 0, 0, 0 => c0_0_0
  | 0, 1, 1, 0 => c0_1_1
  | 0, 2, 2, 0 => c0_2_2
  | 0, 3, 3, 0 => c0_3_3
  | 0, 4, 4, 0 => c0_4_4
  | 1, 0, 1, 0 => c1_0_1
  | 1, 1, 0, 0 => c1_1_0
  | 1, 2, 3, 0 => c1_2_3
  | 1, 3, 2, 0 => c1_3_2
  | 1, 4, 4, 0 => c1_4_4
  | 2, 0, 2, 0 => c2_0_2
  | 2, 1, 3, 0 => c2_1_3
  | 2, 2, 0, 0 => c2_2_0
  | 2, 3, 1, 0 => c2_3_1
  | 2, 4, 4, 0 => c2_4_4
  | 3, 0, 3, 0 => c3_0_3
  | 3, 1, 2, 0 => c3_1_2
  | 3, 2, 1, 0 => c3_2_1
  | 3, 3, 0, 0 => c3_3_0
  | 3, 4, 4, 0 => c3_4_4
  | 4, 0, 4, 0 => c4_0_4
  | 4, 1, 4, 0 => c4_1_4
  | 4, 2, 4, 0 => c4_2_4
  | 4, 3, 4, 0 => c4_3_4
  | 4, 4, 0, 0 => c4_4_0
  | 4, 4, 1, 0 => c4_4_1
  | 4, 4, 2, 0 => c4_4_2
  | 4, 4, 3, 0 => c4_4_3
  | _, _, _, _ => fun _ _ => V.z

/-- The norms of the copies, times `4`: `c_k^H c_k = nu k`. -/
def nu : Fin 5 → Fin 5 → Fin 5 → ℕ → V
  | 0, 0, 0, 0 => ts [(0, 4)]
  | 0, 1, 1, 0 => ts [(0, 4)]
  | 0, 2, 2, 0 => ts [(0, 4)]
  | 0, 3, 3, 0 => ts [(0, 4)]
  | 0, 4, 4, 0 => ts [(0, 4)]
  | 1, 0, 1, 0 => ts [(0, 4)]
  | 1, 1, 0, 0 => ts [(0, 4)]
  | 1, 2, 3, 0 => ts [(0, 4)]
  | 1, 3, 2, 0 => ts [(0, 4)]
  | 1, 4, 4, 0 => ts [(0, 4)]
  | 2, 0, 2, 0 => ts [(0, 4)]
  | 2, 1, 3, 0 => ts [(0, 4)]
  | 2, 2, 0, 0 => ts [(0, 4)]
  | 2, 3, 1, 0 => ts [(0, 4)]
  | 2, 4, 4, 0 => ts [(0, 4)]
  | 3, 0, 3, 0 => ts [(0, 4)]
  | 3, 1, 2, 0 => ts [(0, 4)]
  | 3, 2, 1, 0 => ts [(0, 4)]
  | 3, 3, 0, 0 => ts [(0, 4)]
  | 3, 4, 4, 0 => ts [(0, 4)]
  | 4, 0, 4, 0 => ts [(0, 4)]
  | 4, 1, 4, 0 => ts [(0, 4)]
  | 4, 2, 4, 0 => ts [(0, 4)]
  | 4, 3, 4, 0 => ts [(0, 4)]
  | 4, 4, 0, 0 => ts [(0, 4)]
  | 4, 4, 1, 0 => ts [(0, 4)]
  | 4, 4, 2, 0 => ts [(0, 4)]
  | 4, 4, 3, 0 => ts [(0, 4)]
  | _, _, _, _ => V.z

/-- Witnesses: `nu k * nw k = nN k`, the product of the conjugates of `nu k`. -/
def nw : Fin 5 → Fin 5 → Fin 5 → ℕ → V
  | 0, 0, 0, 0 => ts [(0, 1)]
  | 0, 1, 1, 0 => ts [(0, 1)]
  | 0, 2, 2, 0 => ts [(0, 1)]
  | 0, 3, 3, 0 => ts [(0, 1)]
  | 0, 4, 4, 0 => ts [(0, 1)]
  | 1, 0, 1, 0 => ts [(0, 1)]
  | 1, 1, 0, 0 => ts [(0, 1)]
  | 1, 2, 3, 0 => ts [(0, 1)]
  | 1, 3, 2, 0 => ts [(0, 1)]
  | 1, 4, 4, 0 => ts [(0, 1)]
  | 2, 0, 2, 0 => ts [(0, 1)]
  | 2, 1, 3, 0 => ts [(0, 1)]
  | 2, 2, 0, 0 => ts [(0, 1)]
  | 2, 3, 1, 0 => ts [(0, 1)]
  | 2, 4, 4, 0 => ts [(0, 1)]
  | 3, 0, 3, 0 => ts [(0, 1)]
  | 3, 1, 2, 0 => ts [(0, 1)]
  | 3, 2, 1, 0 => ts [(0, 1)]
  | 3, 3, 0, 0 => ts [(0, 1)]
  | 3, 4, 4, 0 => ts [(0, 1)]
  | 4, 0, 4, 0 => ts [(0, 1)]
  | 4, 1, 4, 0 => ts [(0, 1)]
  | 4, 2, 4, 0 => ts [(0, 1)]
  | 4, 3, 4, 0 => ts [(0, 1)]
  | 4, 4, 0, 0 => ts [(0, 1)]
  | 4, 4, 1, 0 => ts [(0, 1)]
  | 4, 4, 2, 0 => ts [(0, 1)]
  | 4, 4, 3, 0 => ts [(0, 1)]
  | _, _, _, _ => V.z

/-- The integers `nu k * nw k`. -/
def nN : Fin 5 → Fin 5 → Fin 5 → ℕ → ℤ
  | 0, 0, 0, 0 => (4)
  | 0, 1, 1, 0 => (4)
  | 0, 2, 2, 0 => (4)
  | 0, 3, 3, 0 => (4)
  | 0, 4, 4, 0 => (4)
  | 1, 0, 1, 0 => (4)
  | 1, 1, 0, 0 => (4)
  | 1, 2, 3, 0 => (4)
  | 1, 3, 2, 0 => (4)
  | 1, 4, 4, 0 => (4)
  | 2, 0, 2, 0 => (4)
  | 2, 1, 3, 0 => (4)
  | 2, 2, 0, 0 => (4)
  | 2, 3, 1, 0 => (4)
  | 2, 4, 4, 0 => (4)
  | 3, 0, 3, 0 => (4)
  | 3, 1, 2, 0 => (4)
  | 3, 2, 1, 0 => (4)
  | 3, 3, 0, 0 => (4)
  | 3, 4, 4, 0 => (4)
  | 4, 0, 4, 0 => (4)
  | 4, 1, 4, 0 => (4)
  | 4, 2, 4, 0 => (4)
  | 4, 3, 4, 0 => (4)
  | 4, 4, 0, 0 => (4)
  | 4, 4, 1, 0 => (4)
  | 4, 4, 2, 0 => (4)
  | 4, 4, 3, 0 => (4)
  | _, _, _, _ => 0

/-- The inverses. -/
def inv (g : Fin 8) : Fin 8 := (List.finRange 8).find? (fun h => mul h g = gE) |>.getD gE

/-- **The table `C2v*` with time reversal.** -/
def table : MTQTab where
  N := 8
  mul := mul
  e := gE
  inv := inv
  n := 5
  d := d
  s := 2
  r := r
  m := m
  c := c
  nu := nu
  nw := nw
  nN := nN
  a := a

end TabSys.C2vStar
