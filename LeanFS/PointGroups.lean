import LeanFS.DicCoup
import LeanFS.ParNine
import LeanFS.DicOddCoup
import LeanFS.TStarCoup
import LeanFS.CParNine

/-!
# The non-abelian point groups: cores, isomorphisms and `× C_i` (stage 174, K5)

The inversion is central and does not act on the spin, so the double group `G*` of a point group `G` maps to the
double group of the rotations `(U, π) ↦ U`. Without the inversion this is an isomorphism (`PullSys`: the 6-Γ and the
9-Γ carry over); with it `G* = G₊* × C_i` (`ParNine`). `check_point_groups.py` generates all of them in SU(2) with a
parity and identifies the core (order, classes, traces). Cores with channels of `D = ℂ` are complex systems
(`CMSys`, without time reversal, `CNine`; with `C_i`, `CParNine`):

| core | groups | in LeanFS |
|---|---|---|
| `D_n*`, `n` even | `D_n`, `C_nv`, `D_{n/2,d}` (`n/2` even), `D_{n/2,h}` (`n/2` odd); `× C_i`: `D_nh` | `msysD(h)` |
| `D_n*`, `n` odd | `D_n`, `C_nv`; `× C_i`: `D_nd` | `DicO.csysO`, `DicO.csysOd` (complex, without time reversal) |
| `T*` | `T`; `× C_i`: `T_h` | `TStar.csysT`, `TStar.csysTh` (complex, without time reversal) |
| `O*` | `O`, `T_d`; `× C_i`: `O_h` | `OStar` (channels, couplings in part, tables) |
| `I*` | `I`; `× C_i`: `I_h` | `IStar` (channels, couplings in part, tables) |
| `D_∞*` | `C_∞v`; `× C_i`: `D_∞h` | `LinMol.sysLin`, `LinMol.sysLinP` |

The 19 non-abelian crystallographic point groups: `D₂`, `C₂ᵥ`, `D₂ₕ`, `D₂d`, `D₃ₕ`, `D₄`, `C₄ᵥ`, `D₄ₕ`, `D₆`, `C₆ᵥ`,
`D₆ₕ` (cores `D₂*`, `D₄*`, `D₆*`), `D₃`, `C₃ᵥ`, `D₃d` (`D₃*`), `T`, `T_h` (`T*`), `O`, `T_d`, `O_h` (`O*`).

* **`Dic.msysDh p`** : **`D_nh*`, `n = 2p + 2`** (`D_{2h}`, `D_{4h}`, `D_{6h}`, …), the system of `D_n*` with parity;
  its 6-Γ and 9-Γ are those of `D_n*` (`MSys.par_isRecL`, `MSys.par_nine`).
-/

namespace LinMol.Dic

/-- **`D_nh*`, `n = 2p + 2`**: `D_n* × C_i` with the couplings of `D_n*` and parities. -/
noncomputable abbrev msysDh (p : ℕ) := (msysD p).par

/-- The 9-Γ of `D_nh*` are those of `D_n*`. -/
theorem nine_Dh (p : ℕ) (e₁ e₂ e₃ e₄ u : ChD p × ZMod 2) {x z x' z' : ChD p × ZMod 2}
    (r : Sys.LP (LD p) e₁ e₂ x) (s : Sys.LP (LD p) e₃ e₄ z) (t : Sys.LP (LD p) x z u)
    (r' : Sys.LP (LD p) e₁ e₃ x') (s' : Sys.LP (LD p) e₂ e₄ z') (t' : Sys.LP (LD p) x' z' u) :
    (Corep.nine (msysDh p).distinct ((msysDh p).data9 e₁ e₂ e₃ e₄) u ⟨x', r', z', s', t'⟩ ⟨x, r, z, s, t⟩).1 =
      (Corep.nine (msysD p).distinct ((msysD p).data9 e₁.1 e₂.1 e₃.1 e₄.1) u.1 ⟨x'.1, r'.1, z'.1, s'.1, t'.1⟩
        ⟨x.1, r.1, z.1, s.1, t.1⟩).1 :=
  (msysD p).par_nine e₁ e₂ e₃ e₄ u r s t r' s' t'

end LinMol.Dic
