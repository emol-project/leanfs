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
library is Lean 4 on Mathlib, about 72,000 lines in 278 modules, no `sorry`.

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
   `ParNine`), the `f` shell (`G₂ = Stab(φ) ⊂ SO(7)`, `G2Phi`, with the chain
   `so(3) ⊂ g₂ ⊂ so(7)`, `G2Dec`, `SoDec`, `G2Simple`; Racah's `W = (000), (100), (110), (111), (200), (210)`, all those of `f²`, `f³`,
   irreducible, `SoIrr35`, `So210: W210_irr`, and told apart by the Casimir, `SoCasimir`; their branchings to `G₂` except that of
   `(210)`, `G2Wedge2`, `G2Wedge3`, `G2Sym2`).
6. **Recursions for software.** 9-Γ (`NineGamma`, `NineSU2: nine_sixj`, `NineStd: ninej_eq_std`), tensor operators,
   Sasaki's orbital-by-orbital recursion (`OrbStep: orb_step`, `HexprTower: tower_phys`).
7. **Certificates of the tables** (the library `LeanFSTables`, not built by default). Boolean checks decided by the
   kernel (`decide +kernel`) and soundness lemmas carrying them to Mathlib matrices. All 104 group tables of
   `tables/lf/` (52 groups and their double groups): irreps, couplings, every 6-Γ block of the file, the pentagon.
   - **The method** (`TabCert`, `TabCertQ`). Numbers in `ℤ[√2, √3, √5, i]` after a scale; irreps and couplings checked on
     generators and carried to the group by induction on words (`rep_of_gens`, `int_of_gens`); irreps told apart by characters
     row by row (`TabChiRow`), groups without a faithful irrep by two or three irreps (`TabFaith`); 6-Γ blocks as unitary
     recouplings (`SixZ`, unique by `SixZ.unique`), large ones row by row (`TabSixRow: sixZ_of_rows`); the pentagon
     `TabCertQ.<G>.pentagon` from `PentMat.pentagon`, through `TabPent` or the first-column form `TabCol`.
   - **The 32 crystallographic point groups and their double groups** (64 tables). For a product with the inversion
     (`D₄ₕ`, `O_h`, … and their double groups) the couplings are defined as those of `G` (`tools/gen_lean_tabq.py --parity-of`), so that
     the 6-Γ and the pentagon are those of `G`.
   - **`C₅ᵥ`, `D₅`, `D₅ₕ`, `D₅d`, `D₄d`** and their double groups (10 tables): the same checks over `ℤ[√2, √5, √(10 + 2√5), i]`
     (`TabCertK5`) and, for `D₄d*`, `ℤ[√2, √(2 + √2), i]` (`TabCertK8`); these files are written by `tools/gen_lean_field.py` from the
     ones for `ℤ[√2, √3, √5, i]` (a level `√r` with `r` in the level below, `V.Model.succV`).
   - **The icosahedral `I`, `I_h`, `I*`, `I_h*`** (4 tables). The norms `√ν` of the couplings leave the field, so the certificates are
     about the unnormalized couplings `c0` with partners `c0/ν` (`TabCertQ.I.pentagon`, `TabCertQ.IStar.pentagon`, through `TabCol`). The
     numbers of `I*` are dense; each identity is checked by its residue modulo one large integer `M` in which `2, 3, 5, −1`
     are squares, with a bound on the sizes (`TabMod.exists_hom`, `TabModW`; that `M` is prime is not used).
   - **The linear groups `C∞v`, `D∞h`** and their double groups (4 tables), certified as the infinite groups they are
     (`LinMol.axial`; `TabLin`: irreps from weights, `TabLin.intertwines`, `TabCertQ.Cinfv.inequiv`); `D∞h` is the product with the inversion
     (`TabLin.Cpl.par`, no modules of its own). The pentagon is for the labels and trees whose blocks are in the file
     (`TabPent.PentIn`, from `PentMat.pentagonAt`).
   - **`C₈ᵥ`, `D₈`, `D₈ₕ`, `D₆d`, `C₇ᵥ`, `D₇`, `D₇ₕ`, `D₇d`, `C₅`, `C₅ₕ`, `S₈`** and their double groups (22 tables), in the weight basis.
     Dihedral (`TabDih`, for the `QuaternionGroup n` of Mathlib, the dihedral double group of order `4 n`, any `n`): an irrep is its
     weights modulo `2 n` and the matrix of one perpendicular rotation `x` (`irrOK`, `rep_mul`, `rep_unitary`, `rep_schur_eq`, `rep_schur_ne`);
     a coupling is right if the weights add up modulo `2 n` and it commutes with `x` (`cpl_of`). No `cos (π/n)` enters (for
     `n = 7`, `14` it is no expression in square roots); the numbers stay in `ℤ[√2, i]`. `D₈ₕ`, `D₇d` by `TabDih.Cpl.par`. Cyclic:
     `TabCyc.cert`, from `AbelPG`.
   - **The cfp of 40 of the 43 molecular and spinor shells** (`shell_*`, `spinorshell_*`) through the anticommutation relations:
     matrices that satisfy them are the matrix elements of the creation operators between orthonormal states, in any Fock space
     (`CfpCar.orthonormal`, `CfpCar.matrix_element`; `CfpCar.fock` is the concrete one); the kernel checks the relations (`TabShell`,
     `TabShell.<shell>.main`).
   - **The cfp of the atomic shells `(3/2)ⁿ`, `(5/2)ⁿ`, `(7/2)ⁿ`** in the same way on integers, with the action of `J₋` and `J_z`, so that the
     labels `J`, `M` are proved too (`TabShellJ.JShell.main`, `TabShellJ.J72.main`).
   - **The branchings `G ⊃ H`** of 52 pairs of these groups (`TabBranch`, `TabBr<G>_<H>`): the embedding, the adapted bases, the
     isoscalar factors, and Racah's factorization along a chain (`TabCertQ.chain_fac`).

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
  main theorems: `propext`, `Classical.choice`, `Quot.sound` or a subset. `checks/AxiomsHexpr.lean` does the same for `LeanFSHexpr`, `checks/AxiomsOps.lean` for `LeanFSOps`, `checks/AxiomsTables.lean` for
  `LeanFSTables` (standard axioms only).
- **Python.** 104 scripts in `checks/` (standard library only) compare the theorems with independent
  computations (Slater determinants, second quantization, exact rationals) and with published tables; 81 of them
  also run a control, a value changed on purpose that must fail. List and results: [CHECKS.md](CHECKS.md).
- **What rests on reading.** That the Lean definitions say what the documentation says; see "Use of AI" in the
  README. The modules of Section 3 are the place to check this.

Build: `lake build`, `lake env lean checks/Axioms.lean`, `sh checks/run_all.sh`; the certificates:
`lake build LeanFSTables` (about thirteen hours as the sum over the modules, up to 9 GB for one module). See the README.

## 5. Not yet done

What is proved is in Sections 2 and 3. This section lists what is **not** proved in Lean.

**The tables: checked in Python only** (see [CHECKS.md](CHECKS.md))

- *Normalization of the icosahedral couplings.* That the files of `I`, `I_h`, `I*`, `I_h*` hold `c0/√ν` and `F0/√(λμ)` for the
  certified `c0`, `F0` (`tools/exact_double.py`).
- *Matrices of the JSON files in the weight basis.* That the matrices listed for the linear, the dihedral (`TabDih`) and the cyclic
  (`TabCyc`) groups are the irreps of the theorems (numerically, 1e-9).
- *Linear groups.* The file has no 6-Γ beyond `Λ = 4`, `Ω = 7/2`, so there is no certificate there either; `C∞v` and `D∞h` for every
  `Λ` in closed form are in `tools/lflinear.py`.
- *Labels of the molecular and spinor shells.* That the states built by `CfpCar` transform as their labels `(S, Γ)` (the theorem is
  `CfpCar.covariant`; its hypothesis is checked for some elements of the groups), and their seniority. For the atomic `jⁿ` the
  seniority.
- *Shells without a certificate.* `G`, `H` of `I` and `I5/2` of `I*` (norms outside the field); the atomic `dⁿ` (the file `cfp_d.json`; the
  creation operators of `shellops_d` are certified) and `fⁿ` (`cfp_f.json`, exact arithmetic; 16,384 states).
- *Operator tables.* `optensor_*`, `atomops_*`, `csfme_*`; `shellops_*` of the other molecular shells and the space numbers of `chain_patterns`.
  Certified in `LeanFSOps` are `shellops_*` of the 12 molecular shells of dimension two, of `p`, `d` and of `jⁿ`, `j ≤ 9/2`, and the spin numbers of `chain_patterns`.
- *Branchings* with icosahedral or linear groups, from SU(2), and between double groups with turned axes.
- *The older tables* `tables/ostar_mult.json`, `istar_mult.json`: 6-Γ with multiplicity in one gauge. They agree with Butler in the
  gauge-invariant block norms (that these are invariant is proved, `RacahGauge.sixj_block_invariant`), not entry by entry. For the
  abstract systems `OStar.msysO`, `IStar.msysI` the 6-Γ exist and obey the general theorems, but their values are not computed.
- *Comparisons with the books* ([CONVENTIONS.md](CONVENTIONS.md)); the 9-Γ are compared with no published table (Butler gives none).

**The theory**

- `⟨l‖Cᵏ‖l'⟩` (spherical harmonics) is an input, not derived: its closed form `(-1)ˡ √((2l+1)(2l'+1)) (l k l'; 0 0 0)` is standard; with
  it, `spin_orbit` gives `⟨j‖Cᵏ‖j'⟩`.
- The number of parameters of the Coulomb interaction in `G′ⁿ`, `I′ⁿ` (2, 5) is checked numerically (`check_coulomb_mult.py`; for `Uⁿ` of
  `O*` the count 3 is proved, `OStar.coulomb_three`); `⋀² G′ = A + H` and `⋀² I′ = A + G + 2H` are not built.
- States not fixed by seniority (`j ≥ 9/2`, `f` shells) are labels of any convention in Lean (`exists_diagH`); `(9/2)⁴` is checked
  numerically (`check_j92.py`).
- The `f` shell: the representations `W` of `f⁴` and beyond (`(211)`, …, `(222)`), the branching of `(210)` to `G₂`, the repeated `U`
  (Racah's `τ`), the operators `e₁, e₂, e₃` (`check_racah_e.py`) and the representations of `G₂` by themselves are not built. What is
  built, all `W` of `f²` and `f³`, is in [MODULE_MAP.md](MODULE_MAP.md).
