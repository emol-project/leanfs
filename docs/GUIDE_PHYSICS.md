# LeanFS for atomic and molecular physicists and quantum chemists

This guide is written in the language of spectroscopy and electronic-structure codes. **You do not need Lean** to
use what is described in the first two sections: the tables are JSON files, and the reader is one Python file
(standard library only). Back to the [README](../README.md); the formal side is in
[GUIDE_FORMAL.md](GUIDE_FORMAL.md).

## 1. What you can use right away: the tables of `tables/lf/`

One JSON format (`leanfs-table/1`) for all groups and shells, so that a program reads the coupling coefficients of
any group the same way. Full description: [`tables/README.md`](../tables/README.md).

| Kind | Files | Contents |
|---|---|---|
| Point groups and linear groups (spatial orbitals, LS coupling), 52 tables | `<G>.json`: all 32 crystallographic point groups (`C1` … `D6h`, `T` … `Oh`); five-, seven- and eight-fold and other molecular groups `C5v D5 D5h D5d` (ferrocene), `C7v D7 D7h D7d` (tropylium), `C8v D8 D8h` (uranocene), `D4d D6d C5 C5h S8`; icosahedral `I Ih`; linear `Cinfv Dinfh` | unitary irreps (bases from the real spherical harmonics), coupling coefficients, 6-Γ (recoupling) blocks, subduction of the real harmonics `l ≤ 4` (atomic `s p d f g` orbitals → symmetry orbitals) |
| Double groups (spin-orbitals), 52 tables | `<G>_double.json` for every group of the line above, the abelian ones included | single- and double-valued irreps, couplings in real form commuting with time reversal where the irreps have one (so the 6-Γ are real), subduction of the spinors `\|j m⟩`, `j ≤ 7/2` |
| Branchings | `branch_<G>_<H>.json`, `branch_<G>_<H>_double.json` | a group restricted to a subgroup (`O ⊃ D4`, `Oh ⊃ D4h`, SU(2) ⊃ `O*`, …): adapted bases and isoscalar factors |
| Molecular shells with spin | `shell_<G>_<irrep>.json`, e.g. `π`, `δ`, `φ` of `C∞v`; `e`, `t₂` of `T_d`, `O`; `t₁`, `t₂`, `g`, `h` of `I` | cfp (reduced elements of `a⁺`) of `γⁿ`, `n = 0 … 2 dim γ`, states labelled by seniority, spin, irrep |
| Spinor shells | `spinorshell_<G>_<irrep>.json`, e.g. `E1/2`, `G3/2`, `E5/2` of `O*`; `E1/2`, `E3/2` of the linear and axial groups | cfp of `γⁿ` for a spinor irrep of a double group, real form under time reversal |
| All operators inside a shell (up to four `a⁺`, `ã`), operator on the left | `shellops_<G>_<irrep>.json`, `chain_patterns.json` | reduced elements for every real irrep of 11 groups, also of dimension one; with [SHELL_ENGINE.md](SHELL_ENGINE.md) the matrix elements of a Hamiltonian between CSFs built from shells |
| Atomic shells | `cfp_d`, `cfp_f`, `cfp_j3_2`, `cfp_j5_2`, `cfp_j7_2`, `atomops_<shell>` | cfp of `dⁿ`, `fⁿ` (with `W`, `U`, `τ`), `jⁿ`; reduced elements of `Uᵏ`, `V¹ᵏ`, pairs, and the coefficients of `Fᵏ`, exact |
| The books against the tables | `conventions_O.json` | bases and phases of Koster, Griffith, Piepho–Schatz for `O`; misprints ([CONVENTIONS.md](CONVENTIONS.md)) |
| Test numbers for such a program | `csfme_<G>_<irreps>.json` | for small examples, the coefficient of every integral in the matrix element between every pair of CSFs |
| One-electron operators in a shell | `optensor_<G>_<irrep>.json` | reduced elements of the unit double tensors `W^(κ k)`: `k = 0` crystal or ligand field, `k = 1` spin–orbit |

Every value is stored as a float and, where it is one, as an exact signed square (`"value_ssq": "-3/2"` means
`−√(3/2)`). `null` means that the square is not a fraction: in the shells `G`, `H` of `I` it is often `(a + b√5)/c`, and
only the float is given.

**Correction.** In the releases v1.5.0 to v1.12.0, 130 strings `value_ssq` are wrong: 16 in `shell_I_G.json`, 58 in
`shell_I_H.json`, 56 in `optensor_I_G.json`. They were fractions guessed from the floats, for squares that contain `√5`.
They are `null` now. The floats `value` were and are right. A program that used these strings must read the tables again.

### A worked example

The script [`checks/check_example.py`](../checks/check_example.py) does the following; it is part of the checks, so
it is known to run. In short:

```python
import json, sys
sys.path.insert(0, "tools")
import lftab                                   # the reader, standard library only

o = lftab.load("tables/lf/O_double.json")      # the double group O*
B = o["_cg"][("T1", "E1/2", "G3/2")][0]        # p orbitals with spin: T1 x E1/2 -> G3/2, a 6 x 4 isometry
six = [s for s in o["six"] if s["abcd"] == ["G3/2"] * 4][0]   # 6-Gamma block of four G3/2 (11 x 11, real, orthogonal)

sh = json.load(open("tables/lf/shell_O_T2.json", encoding="utf-8"))   # the t2 shell (xz, yz, xy) with spin
for c in sh["cfp"]:
    if c["n"] == 3:
        print(c["child"], "<-", c["parent"], c["value"], c["value_ssq"])
```

The states of `t₂³` come out as `[v, 2S, Γ, τ]` = `[1, 1, T2]`, `[3, 1, T1]`, `[3, 1, E]`, `[3, 3, A2]`, that is
`²T₂`, `²T₁`, `²E`, `⁴A₂`, and `check_example.py` prints, for example,

```
cfp  [3, 3, 'A2', 0]  <- [2, 2, 'T1', 0]   R = +1.732051  (signed square 3)
cfp  [3, 1, 'E', 0]   <- [2, 0, 'T2', 0]   R = +1.224745  (signed square 3/2)
cfp  [3, 1, 'E', 0]   <- [2, 2, 'T1', 0]   R = -1.224745  (signed square -3/2)
```

with `Σ R² = n` over the parents of every state. The reduced element of the spin–orbit tensor `W^(T1 1)` in `t₂¹`
is `−√(3/2)`. The precise meaning of `R` (which Clebsch–Gordan coefficient of the spin and which coupling of the
group multiply it) is in each file's `"convention"` and in `tables/README.md`.

`python tools/lftab.py info tables/lf/O.json` prints a summary of a table; `python tools/lftab.py verify
tables/lf/*.json` re-checks all of them.

## 2. Why you can rely on the numbers

Three independent layers, in increasing strength:

1. **Every table is verified by `tools/lftab.py verify`** (`checks/check_lftab.py`, `check_shells.py`,
   `check_spinor_shells.py`, `check_optensor.py`): irreps are unitary homomorphisms with the right characters and
   Frobenius–Schur indicators, couplings are isometric intertwiners in the number the characters require, the
   stored 6-Γ equal the recomputed ones and are unitary, cfp are normalized, and tables written by different code
   agree in gauge-invariant quantities. The `d`-like shell `h` of `I` agrees with the atomic `dⁿ` cfp in gauge-invariant sums.
2. **All 104 group tables are certified by the Lean kernel, in the following sense. The tables of all 32 crystallographic point groups and of their 32 double groups** (64 tables) are checked number by number: the double groups `D₄*`, `T*`, `O*`, `T_d*`, `C₂ᵥ*`, `D₂*`, `C₃ᵥ*`, `D₃*`, `C₄ᵥ*`, `D₂d*`, `D₃ₕ*`, `C₆ᵥ*`, `D₆*`, `C₁*`, `C₂*`, `C_s*`, `C₃*`, `C₄*`, `C₆*`, `S₄*`, `C₃ₕ*`; the single groups
   `C₁`, `C₂`, `C_s`, `C₂ᵥ`, `D₂`, `C₃ᵥ`, `D₃`, `C₄ᵥ`, `D₄`, `D₂d`, `D₃ₕ`, `C₆ᵥ`, `D₆`, `T`, `T_d`, `O`, `C₃`, `C₄`, `C₆`, `S₄`, `C₃ₕ`; and the products with inversion
   `Cᵢ`, `C₂ₕ`, `D₂ₕ`, `D₃d`, `D₄ₕ`, `D₆ₕ`, `S₆`, `C₄ₕ`, `C₆ₕ`, `T_h`, `O_h` and `Cᵢ*`, `C₂ₕ*`, `D₂ₕ*`, `D₃d*`, `D₄ₕ*`, `D₆ₕ*`, `S₆*`, `C₄ₕ*`, `C₆ₕ*`, `T_h*`, `O_h*`; and, beyond the crystallographic ones, the molecular groups `C₅ᵥ`, `D₅`, `D₅ₕ`, `D₅d`, `D₄d` and their double groups (10 more tables). For these, every irrep,
   every coupling and every 6-Γ block of the JSON file is checked exactly (numbers in `ℤ[√2, √3, √5, i]`; for the
   five-fold groups in `ℤ[√2, √5, √(10 + 2√5), i]`, since `sin 72° = √(10 + 2√5)/4`, and for `D₄d*` in `ℤ[√2, √(2 + √2), i]`), and the
   6-Γ satisfy the pentagon (Biedenharn–Elliott) identity. (For a product `G × Cᵢ` the file stores the irreps; its
   couplings and 6-Γ are those of `G`, with the parities multiplied: the kernel checks its irreps and that the
   couplings of `G` couple them, and its 6-Γ and pentagon are those of `G`.) The icosahedral groups `I`, `I_h`, `I*`, `I_h*` are certified
   with their couplings in unnormalized form (their norms `√ν`, such as `√(4/3)`, `√(43/32)`, `√(2 + 2√5/3)`, leave every field used here): the kernel checks the couplings `c0` (intertwining), their partners `c0/ν` (orthogonal), the recouplings of the unnormalized trees and the pentagon; that the table is `c0/√ν`, `F0/√(λμ)` is checked in Python (`tools/exact_double.py`). For the linear groups `C∞v`, `D∞h` and their double groups the JSON
   files list the matrices of a finite group that stands for them (`C₂₅ᵥ`), but the certificates are about the
   linear groups themselves: the irreps and couplings for every angle of rotation, the 6-Γ blocks of the file
   (`Λ ≤ 4`, `Ω ≤ 7/2`), and the pentagon for all labels whose blocks are in the file. The groups `D₈`, `C₈ᵥ`, `D₈ₕ`
   (uranocene), `D₆d`, `C₅`, `C₅ₕ`, `S₈`, `C₇ᵥ`, `D₇`, `D₇ₕ` (the tropylium ion), `D₇d` and their double groups (22 tables) are certified in the basis of the weights
   (the projections on the axis): the kernel checks the couplings, the 6-Γ and the pentagon exactly, for irreps defined
   for every `n`; that the matrices of the file are these irreps is compared in Python (1e-9). For the cfp of 40 of the 43
   shells the kernel checks that the matrices of `a⁺` made from the cfp, the couplings and the spin satisfy the
   anticommutation relations; then they are the matrix elements between orthonormal states of the Fock space
   (`CfpCar`, `TabShell.<shell>.main`). The cfp of the atomic `(3/2)ⁿ`, `(5/2)ⁿ`, `(7/2)ⁿ` are certified in the same way, and the branchings
   of 52 pairs of groups. That the states of the molecular shells have the irrep and seniority of their labels is
   checked in Python, as are the shells `g`, `h` of `I` and `I5/2` of `I*` and the operator tables (layer 1).
3. **The formulas the tables are used in are proved for every phase convention** (Section 4): that cfp give the
   matrix elements of one- and two-body operators, the particle–hole relation, seniority, the 6j/9j recouplings.

What this does *not* say: that a table agrees entry by entry with a particular book. Phase and multiplicity
conventions differ between books; Section 3 says how.

## 3. The tables against the literature

Conventions differ, so the comparisons are made either in the same convention or through gauge-invariant
quantities (for example the norm of each 6-Γ block, which does not change under any unitary change of the
couplings; this invariance is itself proved, `RacahGauge.sixj_block_invariant`). Details and numbers in
[CHECKS.md](CHECKS.md).

| Source | What is compared | Result |
|---|---|---|
| Condon–Shortley; Racah's formula | SU(2) couplings, 3j, 6j | the same, phases fixed |
| Edmonds | 3j (3.7.3), 9j (6.4.3), reduced elements, spin–orbit (7.1.8) | the same |
| Koster, Dimmock, Wheeler, Statz (1963), Table 83 | `O*` multiplicity separation of `Γ₄ ⊗ Γ₈`, `Γ₅ ⊗ Γ₈` | the same as LeanFS's (Griffith's is the same) |
| Damhus, Harnung, Schäffer (DHS) V | `O*` multiplicity separation | the same for `U T₁ U`; for `U T₂ U` DHS use the symmetric/antisymmetric lines, rotated from ours by `tan θ = 2` (the angle is an SU(2) 6j) |
| Butler (1981) | 6-Γ of `O*`, `I*`, `D_n*` (`n ≤ 6`), `T*` | 0 mismatches in the gauge invariants (1,509 symbols); one misprint found (p. 441); Butler's `U T₁ U` separation is rotated from ours by `tan θ = 2` |
| Piepho, Schatz (1983) | cfp of `(u′)³` and the 3jm of `U′ U′ T₂` | 0 mismatches |
| Koster Table 83; Griffith Table C2.1; Piepho–Schatz Table C.12.1 | every coupling of `O`, entry by entry after the change of basis | one phase (or unitary matrix) for each coupling, listed in [CONVENTIONS.md](CONVENTIONS.md), with the misprints |
| Nielson, Koster (1963) | all tables of `fⁿ`: cfp, `Uᵏ`, `V¹¹`, Coulomb energies | the same values, signs and `τ` (fixed from the book), after the change of order in [CONVENTIONS.md](CONVENTIONS.md); no misprint found |
| Racah | the `f` shell: `SO(7) ⊃ G₂` labels `W`, `U`, the operators `e₁, e₂, e₃` | the same (numerically; `W` of `f²`, `f³` also in Lean) |
| Sasaki's recursion (CSFs orbital by orbital) | reduced elements of operators on CSFs, up to 4 orbitals | the same |

A practical consequence of the `tan θ = 2` rows: with the LeanFS (= Koster = Griffith) separation, the spin–orbit
block of the two `U` states within `⁴T₁` and `⁴T₂` is diagonal; with the DHS separation of `⁴T₂` and Butler's of
`⁴T₁` it is not (as DHS state).

## 4. Conventions that matter when you use the numbers

- **Cfp order**: the new electron stands first and is coupled first, `(j, J₀) → J`. Tables with the parent first
  differ by `(−1)^(j+J₀−J)`; with the new electron last by a further `(−1)^k`.
- **Coulomb**: in the Lean theorems a two-body operator is a sum over *ordered* pairs, so the radial numbers `Rₐ`
  there are **half** the Slater integrals.
- **Time reversal**: `T|j m⟩ = (−1)^(j−m)|j −m⟩`. In the double-group tables the couplings among irreps with a time
  reversal are in real form, so all their 6-Γ are real.
- **Bases**: irreps of the single groups from real spherical harmonics in the order `m = 0, 1, −1, 2, −2, …`
  (`p`: `z, x, y`); for example in `O`, `T1 = (z, x, y)`, `E = (z², x² − y²)`, `T2 = (xz, yz, xy)`. Spinor irreps
  from `|j m⟩`; the first spinor irrep `E1/2` is `|½ ½⟩, |½ −½⟩` itself.
- **Linear molecules**: the basis of `E_m` is `|j j⟩, |j −j⟩` (`j = m/2`), as DHS's choice (i).
- **Spin-adapted vs double group**: the couplings `Γ ⊗ E1/2 → Γ′` of a double-group table convert the spin-adapted
  convention (spatial irrep × spin ½, the `shell_*` files) into the double-group one (spin-orbitals); the two give
  the same matrices up to this change.

More conventions, as they enter the Lean statements: [MODULE_MAP.md](MODULE_MAP.md#conventions-to-keep-in-mind-when-reading-the-statements).

## 5. What is proved, in the language of physics

The Lean library proves the algebra of configuration state functions **for every phase convention at once**: a
convention is any complete choice of coupling coefficients, two conventions differ by a gauge (a unitary change on
each multiplicity space), and the matrix elements built from the coefficients of a convention are those of the
reference operator (Slater determinants, second quantization) transformed by that gauge. Time reversal is included
throughout (Kramers degeneracy, real, complex and quaternionic irreps). The table translates; the Lean names lead
to the statements ([MODULE_MAP.md](MODULE_MAP.md) has the full list).

| In physics | In LeanFS (module: theorem) |
|---|---|
| a phase convention (Condon–Shortley, Butler, …); changing it | a choice of couplings `Corep.Decomp`; any two differ by a gauge: `Corep: any_convention`, `Covariance: rmat_covariant` |
| real, complex, quaternionic irreps; time reversal; Kramers pairs | corepresentations with antilinear elements, endomorphism algebra `D ∈ {ℝ, ℂ, ℍ}`: `Corep`, `Frobenius`, `Kramers` |
| one- and two-body operators from cfp | `Electrons: oneBody_any, twoBody_any` (any convention) |
| normalization of cfp; particle–hole relation of cfp | `Gram: cfp_normalized`; `Shell: cfp_hole`; `jⁿ`, `lⁿ`, `d⁴/d⁶`: `HoleJ: jn_normalized`, `Vacuum: ln_normalized`, `HoleNorm: d4_d6_normalized` |
| seniority, quasi-spin, orthonormal seniority-adapted states | `Seniority`, `QuasiSpin*`, `ShellON: exists_senConv_on`; the quasi-spin group as Howe duality: `HoweLef: howeEquiv`, `HoweComm: qs_commutant` |
| Racah coefficients, 6j, Racah's single sum | `SixJClosed: xL_sixj`, `Whipple: xL_racah` |
| Coulomb interaction in `jⁿ` and between two shells, physically normalized CSFs | `CoulombShell: coulomb_shell_sixj`, `PhysNorm: coulomb_two_shell_physical` |
| spin–orbit, Edmonds (7.1.8) | `SpinOrbit: spin_orbit` |
| 9j; building CSFs orbital by orbital (Sasaki) | `NineSU2: nine_sixj`, `NineStd: ninej_eq_std`, `OrbStep: orb_step`, `HexprTower: tower_phys` |
| point and double groups: 6-Γ and 9-Γ with multiplicity, groups with inversion | `MSysOI: msysO, msysI` (they exist and obey the general theorems), `ParNine` (`G × Cᵢ` has the 6-Γ of `G`), the certified tables `TabCertQ.<G>.pentagon` |
| the `f` shell: Racah's `SO(7) ⊃ G₂ ⊃ SO(3)` | `G2Phi` (`G₂` = stabilizer of a 3-form), `W` of `f²`, `f³` irreducible: e.g. `So210: W210_irr` |

## 6. What is not (yet) there

- `⟨l‖Cᵏ‖l′⟩` is an input, not derived (its closed form is standard).
- The 6-Γ of the linear tables (`C∞v`, `D∞h`) stop at `Λ = 4`, `Ω = 7/2` (`LinSix` gives them in closed form for all `Λ`, in the conventions of `LinSys`). The icosahedral tables (`I`, `I_h`, `I*`, `I_h*`) are certified with unnormalized couplings; their normalization is checked in Python.
- The number of Coulomb parameters in `G′ⁿ`, `I′ⁿ` of `I*` is checked numerically only (for `Uⁿ` of `O*` the count 3
  is proved).
- States not fixed by seniority (`j ≥ 9/2`, the `f` shell beyond `f³`): Lean treats them as multiplicity labels of
  any convention; Racah's `W` of `f⁴` and beyond and his `τ` are not built in Lean.
- The theorems on cfp, CSFs and Coulomb in a shell (from `Shell` on) are for couplings without multiplicity; with
  multiplicity (as in `O*`, `I*`) the general results and the examples cover normalization, orthonormal conventions
  and two-body operators in one shell.

The complete list, with Lean names: [GUIDE_FORMAL.md](GUIDE_FORMAL.md#5-not-yet-done).
