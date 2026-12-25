# Conventions: a dictionary between the books and the tables

Two books that use different phases are both right. To use numbers of one in the convention of the other one needs the
**gauge**: the change of the basis of every irrep, and for every coupling a phase, or a unitary matrix on the multiplicity.
LeanFS proves that the algebra does not depend on this choice (`Covariance`, `RacahGauge`); the tables fix one choice; this page and
[`tables/lf/conventions_O.json`](../tables/lf/conventions_O.json) say how it is related to the ones of the books. A misprint is
something else: no gauge removes it. Back to the [README](../README.md).

What is said here is checked in Python (`checks/check_conventions.py`, `check_atom.py`, `check_ostar.py`, `check_butler_*.py`,
`check_ps_cfp.py`), not in Lean (the transcribed tables of the books are not distributed); the couplings of `O`, `O*` themselves are certified by the kernel.

## 1. Names

| LeanFS | Koster et al. | Griffith, Piepho–Schatz | Butler |
|---|---|---|---|
| `A1` `A2` `E` `T1` `T2` | Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ | A₁ A₂ E T₁ T₂ | 0 0̃ 2 1 1̃ |
| `E1/2` `E5/2` `G3/2` | Γ₆ Γ₇ Γ₈ | E′ E″ U′ | 1/2 1/2̃ 3/2 |

## 2. Bases of the single-valued irreps of `O`

| | LeanFS | Koster | Griffith (tetragonal) | Piepho–Schatz (real-`O`) = Butler (`O ⊃ D₄ ⊃ D₂ ⊃ C₂`) |
|---|---|---|---|---|
| `E` | `3z²−r²`, `√3(x²−y²)` | the same | the same (θ, ε) | `−(3z²−r²)`, `√3(x²−y²)` |
| `T1` | `z, x, y` | `x, y, z` | `x, y, z` | `−x, iy, z` |
| `T2` | `xz, yz, xy` | `yz, xz, xy` | `yz, xz, xy` (ξ, η, ζ) | `−iyz, xz, ixy` |
| spinors | `\|½ ½⟩, \|½ −½⟩`; `\|3/2 m⟩`; from `j = 5/2` | `m` ascending; Γ₇ = `xyz` · Γ₆ | not transcribed | not transcribed |

The matrix `W` of every irrep (book component = `Σᵢ W[i][a] eᵢ`) is in the JSON file; only its overall phase is free.

## 3. Couplings

With `B_s` the couplings of `O_double.json` and `B′_r` those of the book, both in the basis of LeanFS,

`B′_r = Σ_s B_s g[s][r]`, `g` unitary: a phase if the multiplicity is one.

The coefficients `q` of an operator or a state in the couplings (`Σ_s B_s q_s = Σ_r B′_r q′_r`) go over by `q′ = gᴴ q`, a 6-Γ block by the
four `g` of its couplings; `check_conventions.py` does this for the block of four Γ₈, where the absolute values of
the numbers differ by up to 0.55 before the change, and the numbers agree to 2e-13 after it.

| Book | Couplings | `g` |
|---|---|---|
| Koster et al., Table 83 (all 27 products) | 61 | `±1`; 2 × 2 for Γ₄ Γ₈ → Γ₈, Γ₅ Γ₈ → Γ₈, Γ₈ Γ₈ → Γ₄, Γ₅. Among the single-valued ones `−1` for `E E → E`, `E T2 → T2`, `T2 T2 → E`, `T2 T2 → T1`, else `+1` |
| Griffith, Table C2.1, `⟨aα bβ\|cγ⟩ = √(dim c) V` | 15 | `±1` |
| Piepho–Schatz, Table C.12.1 (3jm; the second basis through the coupling to `A1`) | 43 | `±1`, and `±i` for the couplings of three irreps `T1` or `T2` |

**Multiplicity.** `O_double.json` is in real form under time reversal, with its copies in the order they come out of the projection. The
separation of Koster (which is that of the Lean channels and of Griffith, `check_ostar.py`) is a rotation of it:

| Product | `cos²` of the angle |
|---|---|
| `T1 ⊗ G3/2 → G3/2`, `G3/2 ⊗ G3/2 → T1` | 9/10 |
| `T2 ⊗ G3/2 → G3/2` | 16/25 |
| `G3/2 ⊗ G3/2 → T2` | 0 (the two copies exchanged) |

Damhus–Harnung–Schäffer and Butler: [GUIDE_PHYSICS.md](GUIDE_PHYSICS.md), Section 3 (`tan θ = 2`).

## 4. Atomic shells

| Source | Relation |
|---|---|
| Condon–Shortley, Edmonds | the Clebsch–Gordan coefficients and 3j of all tables |
| Nielson–Koster (1963), cfp of `fⁿ` | `(fⁿ⁻¹ x₀\|}fⁿ x) = R / √(n (2S+1)(2L+1))` with `R` of `cfp_f.json`; the signs of the states and the split `τ` are those of the book |
| Nielson–Koster, `Uᵏ`, `V¹ᵏ` | the book has the new electron last, LeanFS first: their `⟨x‖Uᵏ‖y⟩` is `(−1)^(Lx−Ly)` times that of `atomops_f.json`, their `V¹ᵏ` `(−1)^(Lx−Ly+Sx−Sy)` times |
| Racah, `dⁿ`, seniority | labels `[v, 2S, 2L]`; the signs of `cfp_d.json` are its own |

## 5. Misprints, and places that a gauge does not explain

An entry is listed only if the printed tensor does not commute with the group (or is not orthonormal) and the corrected one does.
Only the copies (scans) we used were read; whether a later printing has the correction is not known to us.

| Book | Place | Printed | Should be |
|---|---|---|---|
| Koster et al. (1963), Table 83 | p. 90, Γ₂ × Γ₄, third row | label `ψ⁵_yz` (twice) | `ψ⁵_xy` |
| | p. 91, Γ₃ × Γ₆ | `ψ⁸_(−3/2) = u₂v_(1/2)`, `ψ⁸_(3/2) = −u₂v_(−1/2)` | both with the other sign (relative to the rows ±1/2) |
| | p. 91, Γ₃ × Γ₇ | `ψ⁸_(−3/2) = −u₁v_(1/2)`, `ψ⁸_(3/2) = u₁v_(−1/2)` | both with the other sign (relative to the rows ±1/2) |
| | p. 91, Γ₃ × Γ₈, `ψ⁶_(1/2)` | `−1√2` | `−1/√2` |
| | p. 91, Γ₃ × Γ₈, fourth row | label `ψ⁷_(−3/2)` | `ψ⁷_(1/2)` |
| | p. 95, Γ₅ × Γ₈, `φ⁸_(−1/2)`, column `u_xz v_(−3/2)` | `√5/√20` | `√5/√12` |
| Butler (1981) | p. 441 | a 6-Γ of `O*` | see `check_butler_ostar.py` |
| Piepho–Schatz (1983), Table C.12.1 | p. 573, `T₂ T₂ E`, `ζ ζ θ` | `1/√3` in our scan | `−1/√3`; the scan is faint, the sign may be lost there |

The two sign errors of p. 91: the four functions printed do span a Γ₈, but their matrices are not those of `\|3/2 m⟩`, the basis the
book uses for Γ₈ in every other product (equivalently, the sign of `u₂` is reversed there). Used with the rest of the table they
give wrong interference between the rows ±3/2 and ±1/2.

**Nielson and Koster: no misprint found.** All their tables of `fⁿ` were compared: the cfp from `n = 3`, `Uᵏ`, `V¹¹` and the Coulomb energies, 42,522
rows, read once from our scan by a program that does not know the expected value of the row it reads. The rows are the same in number and order, and
the values agree. In the few hundred rows that the program read differently the image was looked at: either the page has the expected characters, or a
character is missing (about 290 in all, mostly a `1`); we take these for losses of the scan, but did not see another copy. The program and
the comparison are not part of this version; `check_atom.py` has single values.
