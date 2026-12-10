# LeanFS for formal mathematicians and Lean users

What is formalized, how it is organized, where to start reading, and what the trust base is. Back to the
[README](../README.md); the same material in the language of physics is [GUIDE_PHYSICS.md](GUIDE_PHYSICS.md), every
module with its results is in [MODULE_MAP.md](MODULE_MAP.md).

## 1. The object

The algebra of configuration state functions (CSFs) of atomic and molecular physics, **independent of the phase
convention**. A convention is a complete set of couplings, i.e. a decomposition of tensor products into irreducibles
(`Corep.Decomp`); any two conventions differ by a gauge, an automorphism of each multiplicity space; and every
formula assembled from the coefficients of a convention (cfp, recoupling numbers, matrix elements) equals the
reference operator, defined on exterior powers and by second quantization, transformed by that gauge. Groups may
contain **antilinear elements** (time reversal), so the representations are corepresentations and the commutant of
an irreducible one is a real division algebra `D ∈ {ℝ, ℂ, ℍ}` (`Frobenius.finrank_eq`: `dim_ℝ D ∈ {1, 2, 4}`). The
library is Lean 4 on Mathlib, about 65,000 lines in 252 modules, no `sorry`.

## 2. Organization in layers

1. **Corepresentations and conventions.** `Corep` (`Cor`, Schur's lemma, `Decomp`, `any_convention`),
   `Covariance` (`rmat_covariant`), `Frobenius`, `CorepSixJ` (6j over `D`), `Pentagon`, `SixJReal` (the real form of
   the `D`-valued 6j, `real_sixj`), `SchurCor` (for linear actions a convention is a Mathlib-side
   `SchurGauge.Decomp`; existence by Maschke, `exists_decomp_of_finite`).
2. **Category language.** `CatCor` (the category `CorCat` of finite-dimensional corepresentations, `ℝ`-linear,
   simple objects = irreducibles, `End X` a division ring of real dimension 1, 2, 4), `CatMon` (symmetric monoidal),
   `CatSemi` (conventions as isomorphisms with a direct sum), `CatSixJ` (**the 6-Γ is the associator**,
   `sixj_eq_assoc`, `sixj_tree`; pentagon), `PentMat` (the pentagon for tables of matrices, `PentMat.pentagon`),
   `CatOuter`, `CatHowe*`.
3. **Many electrons.** `Electrons` (`⋀ⁿ` with time reversal; one- and two-body operators by cfp in any convention,
   `oneBody_any`, `twoBody_any`), `Gram`, `Shell` (`Sys`: multiplicity-free couplings with `D = ℝ`; the
   particle–hole relation `cfp_hole`), holes, several shells, two-body and Coulomb operators.
4. **Seniority and Howe duality.** Quasi-spin as an `sl₂` triple and as a group `SU(2)_Q`; hard Lefschetz
   (`HoweLef: hard_lefschetz`, `howeEquiv`); the commutant (`HoweComm: qs_commutant`); the symplectic side:
   Darboux bases, `P_m` irreducible and pairwise non-isomorphic under `Sp` and under the compact form `USp`
   (`HoweUSp: irr_primS_usp`); the first fundamental theorem in the category (`CatHoweFFT: first_fundamental`).
5. **Concrete groups.** SU(2) (Racah's formula, the single sum through Pfaff–Saalschütz and Whipple, `xL_sixj`,
   `xL_racah`; Edmonds' 3j, 9j), linear molecules, all non-abelian point groups and double groups (`OStar*`,
   `IStar*`, `DicCh`, `TStar`, … ; with multiplicity `MSys`, `MSysOI: msysO, msysI`; groups with inversion
   `ParNine`), the `f` shell (`G₂ = Stab(φ) ⊂ SO(7)`, `G2Phi`; irreducibility of Racah's `W` of `f²`, `f³` by
   highest weight, `So210: W210_irr`).
6. **Recursions for software.** 9-Γ (`NineGamma`, `NineSU2: nine_sixj`, `NineStd: ninej_eq_std`), tensor operators,
   Sasaki's orbital-by-orbital recursion (`OrbStep: orb_step`, `HexprTower: tower_phys`).
7. **Certificates of the tables** (the library `LeanFSTables`, not built by default). `TabCert`, `TabCertQ`:
   Boolean checks decided by the kernel (`decide +kernel`) and soundness lemmas carrying them to Mathlib matrices;
   numbers in `ℤ[√2, √3, √5, i]` after a scale (`TabCertK5`, `TabCertK8`: the same over `ℤ[√2, √5, √(10 + 2√5), i]` and
   `ℤ[√2, √(2 + √2), i]`, a level `√r` with `r` in the level below, `V.Model.succV`; written by `tools/gen_lean_field.py`
   from `TabCertQ`, `TabFaith`, `TabChiRow`, `TabSixRow`, `TabPent`); irreps and couplings checked on generators and carried to the group
   by induction on words (`rep_of_gens`, `int_of_gens`); 6-Γ blocks as unitary recouplings (`SixZ`, unique by
   `SixZ.unique`), large blocks row by row (`TabSixRow: sixZ_of_rows`); the pentagon of each table
   (`TabCertQ.<G>.pentagon`, through `TabPent` or the first-column form `TabCol`). 74 tables: the
   non-crystallographic `C₅ᵥ`, `D₅`, `D₅ₕ`, `D₅d`, `D₄d` and their double groups (`TabCertK5.<G>`, `TabCertQ.D4d`, `TabCertK8.D4dStar`), and
   all 32 crystallographic point groups and their double groups: the double groups `D₄*`, `T*`, `O*`, `T_d*`, `C₂ᵥ*`, `D₂*`, `C₃ᵥ*`, `D₃*`, `C₄ᵥ*`, `D₂d*`, `D₃ₕ*`, `C₆ᵥ*`, `D₆*`, `C₁*`, `C₂*`, `C_s*`, `C₃*`, `C₄*`, `C₆*`, `S₄*`, `C₃ₕ*`; the single groups `C₁`, `C₂`, `C_s`, `C₂ᵥ`, `D₂`, `C₃ᵥ`, `D₃`, `C₄ᵥ`, `D₄`, `D₂d`, `D₃ₕ`, `C₆ᵥ`, `D₆`, `T`, `T_d`, `O`, `C₃`, `C₄`, `C₆`, `S₄`, `C₃ₕ`; the products with inversion
   `Cᵢ`, `C₂ₕ`, `D₂ₕ`, `D₃d`, `D₄ₕ`, `D₆ₕ`, `S₆`, `C₄ₕ`, `C₆ₕ`, `T_h`, `O_h` and `Cᵢ*`, `C₂ₕ*`, `D₂ₕ*`, `D₃d*`, `D₄ₕ*`, `D₆ₕ*`, `S₆*`, `C₄ₕ*`, `C₆ₕ*`, `T_h*`, `O_h*`, whose couplings are defined as those of `G`
   (`tools/gen_lean_tabq.py --parity-of`), so that their 6-Γ and pentagon are those of `G`. Groups without a faithful
   irrep are separated by two or three irreps (`TabFaith`); many irreps, by characters row by row (`TabChiRow`).

## 3. Where to start reading

A short path through the statements that carry the weight; the docstrings of these modules explain the
definitions they rest on.

| Module | Statement | Why read it |
|---|---|---|
| `Corep` | `Corep.any_convention` | conventions exist and differ by gauges over `D` |
| `Covariance` | `Corep.rmat_covariant` | matrices in another convention are the gauge transform |
| `Electrons` | `Corep.oneBody_any`, `Corep.twoBody_any` | operators from cfp in any convention equal the reference operator |
| `Shell` | `Sys.cfp_hole` | the particle–hole relation of cfp, in any convention |
| `CatSixJ` | `sixj_eq_assoc`, `sixj_tree` | the 6-Γ is the associator of the monoidal category |
| `SixJBlock` | `RacahGauge.sixj_block_invariant` | what of a 6-Γ table is convention independent (used for the literature comparisons) |
| `HoweLef`, `HoweComm` | `hard_lefschetz`, `howeEquiv`, `qs_commutant` | seniority as Howe duality |
| `SixJClosed` | `RacahGeneral.xL_sixj` | the recoupling numbers of SU(2) are Wigner's 6j, signs included |
| `PhysNorm` | `RacahGeneral.coulomb_two_shell_physical` | the Coulomb interaction between physically normalized two-shell CSFs |
| `TabCertQ`, `PentMat` | `TabCertQ.OStar.isSix`, `TabCertQ.OStar.pentagon` | a published-format table certified by the kernel |

Two conventions of the statements are worth knowing before reading them: `twoBody n g` sums over **ordered** pairs,
and `Sys` (everything from `Shell` on) is multiplicity free with `D = ℝ`; the general results with `D ≠ ℝ` or
multiplicity are in `FormD`, `HoleD`, `GramMult`, `TwoBodyM` and the examples. All of them:
[MODULE_MAP.md](MODULE_MAP.md#conventions-to-keep-in-mind-when-reading-the-statements).

## 4. Trust base

- **Lean.** No `sorry`, no `native_decide`, no `axiom` declarations. `checks/Axioms.lean` prints the axioms of the
  main theorems: `propext`, `Classical.choice`, `Quot.sound` or a subset. `checks/AxiomsTables.lean` does the same for
  `LeanFSTables` (standard axioms only).
- **Python.** 79 scripts in `checks/` (standard library only) compare the theorems with independent
  computations (Slater determinants, second quantization, exact rationals) and with published tables; 66 of them
  also run a control, a value changed on purpose that must fail. List and results: [CHECKS.md](CHECKS.md).
- **What rests on reading.** That the Lean definitions say what the documentation says; see "Use of AI" in the
  README. The modules of Section 3 are the place to check this.

Build: `lake build`, `lake env lean checks/Axioms.lean`, `sh checks/run_all.sh`; the certificates:
`lake build LeanFSTables` (about thirteen hours as the sum over the modules, up to 9 GB for one module). See the README.

## 5. Not yet done

- `⟨l‖Cᵏ‖l'⟩` (spherical harmonics) is an input, not derived: its closed form `(-1)ˡ √((2l+1)(2l'+1)) (l k l'; 0 0 0)` is standard, and the molecular double groups have no spherical harmonics; with it, `spin_orbit` gives `⟨j‖Cᵏ‖j'⟩`.
- The tables of `tables/lf/` for the 32 crystallographic point groups and their double groups and for
  `C₅ᵥ`, `D₅`, `D₅ₕ`, `D₅d`, `D₄d` and theirs (irreps, couplings, every 6-Γ block; 74 tables) are checked by the Lean kernel in `LeanFSTables`; `I`, `I_h`, `I*` and `I_h*` as well, with
  unnormalized couplings (`TabCertQ.I.pentagon`, `TabCertQ.IStar.pentagon` through `TabCol` with partners `c0/ν`; the
  normalizations `√ν` in Python), the dense numbers of `I*` by residues modulo one large prime with a bound on the
  sizes (`TabMod.exists_hom`, `TabModW`). The tables of `C∞v`, `C∞v*` are certified for the infinite group
  `LinMol.axial` (`TabLin`: irreps from weights, `TabLin.intertwines`, `TabCertQ.Cinfv.inequiv`), `D∞h`, `D∞h*` as
  products with the inversion (`TabLin.Cpl.par`; no modules of their own); their 6-Γ stop at `Λ = 4`, `Ω = 7/2`, and
  their pentagon is restricted to the labels and trees whose blocks are listed (`TabPent.PentIn`, from
  `PentMat.pentagonAt`). For all the other kernel-certified tables the pentagon is proved for all labels
  (`TabCertQ.OStar.pentagon` and the others, from `PentMat.pentagon`). The groups `D₈`, `C₈ᵥ`, `D₆d`, `D₇`, `C₇ᵥ`, `D₇ₕ` and their double
  groups are certified in the weight basis, for the group `QuaternionGroup n` of Mathlib (the dihedral double group of
  order `4 n`, any `n`): an irrep is its weights modulo `2 n`, the matrix of one perpendicular rotation `x` and the weight
  basis (`TabDih.irrOK`; `TabDih.rep_mul`, `rep_unitary`, `rep_schur_eq`, `rep_schur_ne`), a coupling is right if the
  weights add up modulo `2 n` and it commutes with `x` (`TabDih.cpl_of`); so `cos (π/n)` never enters (for `n = 7`, `14` it is no expression in square roots), and the numbers
  stay in `ℤ[√2, i]`. `D₈ₕ`, `D₇d` and their double groups are products with the inversion (`TabDih.Cpl.par`; no modules of their own). The
  cyclic `C₅`, `C₅ₕ`, `S₈` and their double groups: `TabCyc.cert`, from `AbelPG`. That the matrices of the JSON files are
  these irreps is compared in Python (1e-9). The cfp of 40 of the 43 shells (`shell_*`, `spinorshell_*`) are certified through the anticommutation relations: `CfpCar.orthonormal`, `CfpCar.matrix_element` (matrices that satisfy them are the matrix elements of the creation operators between orthonormal states, in any Fock space; `CfpCar.fock` is the concrete one), checked by the kernel in `TabSh*` and concluded in `TabShell.<shell>.main`. Not in Lean: that these states transform as their labels `(S, Γ)` (the general theorem is `CfpCar.covariant`; its hypothesis is checked in Python for some elements of the groups) and their seniority. The shells `G`, `H` of `I` and `I5/2` of `I*` (norms outside the field) and the operator tables are checked in Python only. The 6-Γ of `O*` and `I*` in `tables/*_mult.json` exist only as
  numerical tables in one gauge (`tables/*_mult.json`); they agree with Butler's tables in the gauge-invariant block norms (`check_butler_ostar.py`, `check_butler_istar.py`; that these are invariant is proved: for unitary changes of all the couplings each block of the 6j keeps its norm and the spectrum of `B Bᴴ`, `RacahGauge.sixj_block_invariant` in `SixJBlock`), not entry by entry (the phases and multiplicity separations differ),
  and their values are not computed in Lean (`O*`, `I*` are systems of couplings, `OStar.msysO`, `IStar.msysI`, so the 6-Γ exist and obey the general theorems, but with labels chosen by existence); the 6-Γ of `D_n*` (`n ≤ 6`) and `T*` agree with Butler's in the same invariants (`check_butler_dt.py`); the 9-Γ are compared with no published table (Butler gives none).
- The number of parameters of the Coulomb interaction in `G′ⁿ`, `I′ⁿ` (2, 5) is checked numerically only (`check_coulomb_mult.py`); for `Uⁿ` of `O*` the count 3 is proved (`OStar.coulomb_three`, `OStar.gO_indep`), but `⋀² G′ = A + H` and `⋀² I′ = A + G + 2H` are not built in Lean.
- States not fixed by seniority (`j ≥ 9/2`, `f` shells): Lean takes them as labels of any convention (multiplicity),
  which may be chosen to diagonalize an interaction (`exists_diagH`); `(9/2)⁴` is checked numerically (`check_j92.py`). For `f` shells Racah's
  `SO(7) ⊃ G₂` labels are checked numerically in `check_fshell.py`, and the representations `W = (000), (100), (110), (111), (200), (210)` are built in Lean (all the `W` of `f²` and `f³`): they are irreducible under `so(7)`, told apart by its Casimir, with their branchings to `G₂` (`(110) → (10) + (11)`, `(111) → (00) + (10) + (20)`, `(200) → (00) + (20)`; `(210) → (11) + (20) + (21)` numerically); the new `W` of `f⁴` and beyond (`(211)`, …, `(222)`) and the repeated `U` (Racah's `τ`) are not (in detail: the general chain conventions are in `ChainConv`,
  the concrete `so(3) ⊂ g₂ = Stab(φ) ⊊ so(7)` in `G2Phi`, `g₂ = l = 1 ⊕ l = 5` in `G2Dec`, `so(7) = l = 1 ⊕ l = 3 ⊕ l = 5` in `SoDec`, the uniqueness of `φ` and `B` in `PhiUnique`, `BUnique`, the simplicity of `g₂` and `so(7)` in `G2Simple`, `⋀²V₇ = V₇ ⊕ g₂` in `G2Wedge2`, `⋀³V₇ = 1 ⊕ 7 ⊕ 27` in `G2Wedge3`, irreducible in `G2Irr27`, `Sym²V₇ = 1 ⊕ 27` in `G2Sym2`, the two 27s isomorphic in `G2Iso27`, `Sym³V₇ = 7 ⊕ 77` in `G2Sym3`, Schur's lemma for the 27s and the 77 in `G2Schur`, the Casimirs of `g₂` and `so(7)` in `G2Casimir`, `SoCasimir`, `⋀³V₇` irreducible under `so(7)` in `SoIrr35`, `(210)` in `So210` (by highest weight, `HwIrr`); Racah's `e₁, e₂, e₃` and how they mix `(v, W, U)` are numerical, `check_racah_e.py`; the representations of `G₂` themselves are not built).
