import LeanFS.TabSys
import LeanFS.ProdNine
import LeanFS.ProdOStar
import LeanFS.PullSys
import LeanFS.HoleTop

/-!
# A group table times spin (hexpr R19 (c), the bridge)

The shells of the contract carry the spatial group `G` and the spin `SU(2)` separately, `G × SU(2)` with one time
reversal. `Sys.outer` makes the product of two systems of couplings one; here it is applied to the `Sys` of a group
table (`TabSys.Table.sys`) and the one of SU(2) (`sysSU2`, seen on `SU2 × ℤ/4` with `antiT`).

* `Table.irrLin` : the irreps of the table are irreducible already on the linear elements (Burnside);
  `Table.Tsq` : `T² = 1` on them.
* `sysS` : the `Sys` of SU(2) on `antiT`, channels `spinS n` (`n = 2S`).
* **`Table.sysSpin`** : the `Sys` of `G × SU(2)`, channels `(x, n)` on `ℂ^(d x) ⊗ V n`, couplings the products of the
  couplings of the table and of SU(2): the theorems on shells, CSFs and chains hold for the tables with spin.
-/

open Corep Su2Corep TensorProduct

namespace TabSys

/-- **The `Sys` of SU(2) on `SU2 × ℤ/4` with `antiT`.** -/
noncomputable def sysS : Sys spinS Lab :=
  Sys.pull (MonoidHom.id Gr) (fun _ => rfl) (fun g => ⟨g, rfl⟩) sysSU2

namespace Table

variable (T : Table)

/-- **Irreducible on the linear elements**: Burnside. -/
theorem irrLin (x : Fin T.n) : IrrLin (T.τ x) :=
  ⟨(T.irr x).1, fun p hp => T.stable_bot_top x p fun g w hw => by rw [← T.τ_lin x g w]; exact hp g w hw⟩

/-- `T² = 1`. -/
theorem Tsq (x : Fin T.n) (v : Fin (T.d x) → ℂ) : (T.τ x).op trT ((T.τ x).op trT v) = (1 : ℂ) • v := by
  change (T.τ x).op (1, Multiplicative.ofAdd 1) ((T.τ x).op (1, Multiplicative.ofAdd 1) v) = _
  rw [T.τ_T, T.τ_T, star_star, one_smul]

/-- **The table with spin is a system of couplings.** -/
noncomputable def sysSpin : Sys (fun p : Fin T.n × ℕ => (T.τ p.1).outer (spinS p.2))
    (fun x y => PL (T.L x.1 y.1) (Lab x.2 y.2)) :=
  T.sys.outer sysS T.irrLin irrLin_spinS 1 one_ne_zero T.Tsq (fun n => (-1 : ℂ) ^ n)
    (fun n => pow_ne_zero _ (by norm_num)) Tsq_spinS

end Table

end TabSys
