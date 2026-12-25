import LeanFS.HexprRows
import LeanFS.HexprEdmonds

/-!
# The reduced elements of the two-electron spin tensors of hexpr's table (stage H7)

For each of the 222 rows of the table (`hexpr_rows`): between two CSFs, the reduced element of
`O^{(k₁k₂)K}(ijkl) = a†_i a†_k ã_l ã_j` (`tgtBlk`, `U4_fock`) is the combination of the reduced elements `redQ` of the
chains of the row (`hexpr_rows_red`), and `(-1)^{S+K-S'} √(2S'+1)` times it with the ket coupled first
(`hexpr_rows_edmonds`: the reduced element of Edmonds, see `HexprEdmonds`).
-/

open TensorProduct exteriorPower Corep

namespace Hexpr

open Su2Corep Su2Coupling RacahGeneral

theorem hexpr_rows_red (rw : Row) (h : rw ∈ hexprRows) {l l' y x : ℕ} (r' : Sys.RS (L := Lab) ROrb rw.m l' y)
    (r : Sys.RS (L := Lab) ROrb rw.m l x) (top : Lab rw.K x y) (w : V y) :
    (sysU.DS (physD DOrbN) rw.m l').a y r' (tgtBlk rw.m rw.k1 rw.k2 rw.K rw.i rw.j rw.k rw.l l l'
      (((sysU.DS (physD DOrbN) rw.m l).b x r).lTensor (V rw.K) ((sysU.coup rw.K x).b y top w)))
      = ((rw.redR l l' y r' x r : ℝ) : ℂ) • w :=
  Row.red rw (hexpr_rows rw h).1 (hexpr_rows rw h).2 r' r top w

theorem hexpr_rows_edmonds (rw : Row) (h : rw ∈ hexprRows) {l l' y x : ℕ} (r' : Sys.RS (L := Lab) ROrb rw.m l' y)
    (r : Sys.RS (L := Lab) ROrb rw.m l x) (top : Lab x rw.K y) (w : V y) :
    ((√((y + 1 : ℕ) : ℝ) : ℝ) : ℂ) • (sysU.DS (physD DOrbN) rw.m l').a y r'
      (tgtBlk rw.m rw.k1 rw.k2 rw.K rw.i rw.j rw.k rw.l l l'
        (((sysU.DS (physD DOrbN) rw.m l).b x r).lTensor (V rw.K)
          (TensorProduct.comm ℂ (V x) (V rw.K) ((sysU.coup x rw.K).b y top w))))
      = ((rw.edmR l l' y r' x r : ℝ) : ℂ) • w :=
  Row.edmonds rw (hexpr_rows rw h).1 (hexpr_rows rw h).2 r' r top w

end Hexpr
