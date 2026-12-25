# Tools

Python scripts (standard library only) used to write parts of the Lean library and the tables in `tables/`.
They are not needed to build the library or to run the checks in `checks/`; they document how the generated
files were made and let them be regenerated. Run them from the repository root with Python 3.

## Generated Lean files

Three files in `LeanFS/` are generated. To change them, edit the template or the generator and regenerate;
do not edit the Lean file by hand.

| Lean file | Generator | Template |
|---|---|---|
| `LeanFS/IStarSub.lean` | `gen_sub.py` (uses `i2_gen.py`, `cyc5.py`), then `harvest.py`, `unused.py` | `sub_head.lean` |
| `LeanFS/IStarBranch.lean` | `i3_gen.py`, then `i3_build.py` | `i3_tmpl.lean` |
| `LeanFS/IStarMult.lean` | `i4b_gen.py` | `i4b_tmpl.lean` |

```
python tools/i3_gen.py                              # writes i3_out.txt in the current directory
python tools/i3_build.py LeanFS/IStarBranch.lean
python tools/i4b_gen.py tools/i4b_tmpl.lean LeanFS/IStarMult.lean
```

Also generated, for hexpr's chain table (data only; the Lean kernel checks them):

```
lake env lean tools/hexpr_cgtab_print.lean > gen.out               # the values of Hexpr.opM, Hexpr.cgK
python tools/gen_hexpr_cgtab.py gen.out LeanFS/HexprCgTab.lean      # the same as match cases (proved equal in HexprChainRep)
python tools/gen_hexpr_rows.py checks/hexpr_rank2e_table.h LeanFS 8 # LeanFS/HexprRows.lean, HexprRows1.lean, ... (LeanFSHexpr)
```

`IStarSub.lean` takes three steps, because its `simp` calls are written as `simp?` and filled in by Lean:

```
python tools/gen_sub.py LeanFS/IStarSub.lean
lake env lean --json LeanFS/IStarSub.lean > sub1.log
python tools/harvest.py LeanFS/IStarSub.lean sub1.log   # each `simp? [...]` -> the suggested `simp only [...]`
lake env lean --json LeanFS/IStarSub.lean > sub2.log
python tools/unused.py LeanFS/IStarSub.lean sub2.log    # drop the simp arguments Lean reports as unused
```

`IStarBranch.lean` and `IStarMult.lean` are reproduced byte for byte by the commands above. For `IStarSub.lean`
the output of `gen_sub.py` agrees with the file outside the `simp` calls; the last two steps depend on Lean's
suggestions.

## Scripts

| Script | What |
|---|---|
| `cyc5.py` | arithmetic in `ℚ(ε)`, `ε` a primitive 5th root of unity: exact quotients by `Φ₅` (coefficients for `linear_combination q * eps_sum`) and Bézout inverses (to show an element is nonzero). `python tools/cyc5.py q <coefficients>` or `b <coefficients>` |
| `i2_gen.py` | the matrices of Klein's `T` on the channels `T₂`, `G` (spin 3) and `E₂′` (spin 7/2) of `I*`, with the certificates of `IStarSub.lean` |
| `gen_sub.py`, `sub_head.lean` | assemble `IStarSub.lean` |
| `harvest.py`, `unused.py` | post-process a Lean file from the `--json` messages of `lake env lean` (see above) |
| `i3_gen.py`, `i3_build.py`, `i3_tmpl.lean` | the invariance of Klein's `f12` under `T` (the `ab12_j` lemmas and the certificate) and `IStarBranch.lean` |
| `i4b_gen.py`, `i4b_tmpl.lean` | the maps, values and functionals of the six couplings with multiplicity in `IStarMult.lean` |
| `gen_cfp_d.py` | the table `tables/cfp_d.json`: reduced elements `⟨dⁿ v S L‖a⁺‖dⁿ⁻¹ v₀ S₀ L₀⟩`, `n ≤ 7`, from Slater determinants and seniority states (convention in its docstring); checked by `checks/check_cfp_d.py`. `python tools/gen_cfp_d.py` |
| `atom.py` | the atomic shells from a table of cfp, in exact arithmetic (signed squares): `Uᵏ`, `V¹ᵏ`, the pairs, the Coulomb energy, 6j, 3j; a library |
| `gen_cfp_f.py` | the table `tables/lf/cfp_f.json`: cfp of `fⁿ`, `n ≤ 7`, with `W`, `U`, `τ`, from highest-weight vectors with rational components. The signs of the states (`SIGN`) and the split of the pairs `τ = 1, 2` (`TAU`) are free; they were fixed once so that the cfp have the signs and the `τ` of Nielson and Koster's tables: the signs by walking through the printed cfp from state to state, each `TAU` as the rational number that reproduces the printed values of one pair. The scan has lost some strokes, so every choice rests on several values; the sign of `⁸S` (`n = 7`) could not be read and is `+`. All numbers are computed, none is copied. `python tools/gen_cfp_f.py` |
| `gen_cfp_j.py` | the tables `tables/lf/cfp_j3_2.json`, `cfp_j5_2.json`, `cfp_j7_2.json`: cfp of `jⁿ` with seniority. `python tools/gen_cfp_j.py` |
| `gen_atomops.py` | the tables `tables/lf/atomops_<shell>.json`: one- and two-body reduced elements in `dⁿ`, `fⁿ`, `jⁿ` by `atom.py` (about three minutes). `python tools/gen_atomops.py` |
| `gen_lean_cfpj.py` | the kernel certificates of the cfp of `jⁿ`: writes `LeanFS/TabShJ32.lean`, `TabShJ52.lean`, `TabShJ72.lean` (definitions in `LeanFS/TabShellJ.lean`). `python tools/gen_lean_cfpj.py [--check]` |
| `gen_conventions.py` | the table `tables/lf/conventions_O.json`: bases and gauges of Koster et al., Griffith, Piepho–Schatz for `O`, `T_d` against `O_double.json`, from a transcription of their tables, which is not distributed (the tables are the books'; `BOOK_TABLES` gives its directory); the list of misprints (`ERRATA`). `python tools/gen_conventions.py` |
| `gen_mult_cg.py` | the tables `tables/ostar_mult.json`, `tables/istar_mult.json`: couplings with multiplicity of `O*`, `I*` (real orthonormal, commuting with time reversal, in unitary bases of the Lean channels) and their 6-Γ; checked by `checks/check_nine_mult.py`. `python tools/gen_mult_cg.py` |
| `lftab.py` | the table format `leanfs-table/1`: reader (`load`), writer, verifier (`python tools/lftab.py verify tables/lf/*.json`), the 6-Γ and 9-Γ from couplings (`six_block`, `nine_block`), parity products (`expand_parity`), real harmonics (`harmonic_rep`); see `tables/README.md` |
| `gen_groups.py` | the tables `tables/lf/<group>.json` of the point groups and linear groups (single groups, real-harmonic bases, couplings, 6-Γ, subductions); conventions in its docstring. `python tools/gen_groups.py [group ...]` |
| `gen_branch.py` | the tables `tables/lf/branch_<G>_<H>.json`: a group restricted to a subgroup (adapted bases and isoscalar factors), and `SU(2)` restricted to a double group; conventions in its docstring. `python tools/gen_branch.py [G:H ...]` |
| `gen_lean_branch.py` | the kernel certificates of 52 of these tables: writes `LeanFS/TabBr*.lean` (definitions in `LeanFS/TabBranch.lean`). `python tools/gen_lean_branch.py` |
| `gen_shells.py` | the tables `tables/lf/shell_<group>_<irrep>.json`: cfp of the molecular shells (a real irrep of a point group times spin 1/2) with seniority (pair operator) and spin, in the convention of the group table; conventions in its docstring. `python tools/gen_shells.py [group:irrep ...]` |
| `gen_optensor.py` | the tables `tables/lf/optensor_<group>_<irrep>.json`: reduced elements of the unit double tensors `W^(κ k)` (spatial `κ ∈ γ ⊗ γ`, spin `k = 0, 1`) inside the shells of `gen_shells.py`. `python tools/gen_optensor.py [group:irrep ...]` |
| `lfshell.py` | shells as units, on determinants and in the convention of the tables (`docs/SHELL_ENGINE.md`): the Fock space of several shells, the shell states, coupled CSFs (new shell on the left), tensor operators and their coupled products, reduced elements by Wigner–Eckart with the operator on the left; from a table: single entries of the 6-Γ and 9-Γ, exchange signs, overlaps of coupling trees. Used by the checks `check_shell_*.py` |
| `lflinear.py` | `C∞v` and `D∞h` for every `Λ`: the couplings in closed form in the real basis of `Cinfv.json`, as a table object for `lfshell.py` (6-Γ, 9-Γ without a bound on `Λ`) |
| `lforbital.py` | linear molecules: the shells of the tables from the orbitals of an integral program, with the reflection and the matrix of `∂/∂φ` (`L_z`); the reduced integrals and the residual of the symmetry (`docs/SHELL_ENGINE.md` section 15); a reference, not made for speed |
| `lfintertwine.py` | every group: shells of orbitals as intertwiners (`docs/SHELL_ENGINE.md` section 16): symmetry orbitals from the generators, reduced integrals under a change of the orbitals, the nearest shells, the derivative of the energy; a reference, not made for speed |
| `lforbit.py` | every group: integrals from representatives of the orbits of quartets of blocks (`docs/SHELL_ENGINE.md` section 17): the weights, the skeleton, `J` and `K` by the mean over the group, the counts by Burnside's lemma; a reference, not made for speed |
| `lffois.py` | every group: the first-order interacting space of reference CSFs (`docs/SHELL_ENGINE.md` section 18): the coefficient vectors of the targets, the CSFs that interact, the dimension and an orthonormal basis for every occupation, a test on labels |
| `lfrank.py` | every group: operators with a rank (`docs/SHELL_ENGINE.md` section 19): the constant of one-electron operators of rank `(κ, k)`, the rotations in the basis of the tables, the spin–orbit operator, the chains with a root `(κ, k)`; as a script it prints the rotations of every group |
| `gen_shellops.py` | the tables `tables/lf/shellops_<group>_<irrep>.json`: reduced elements of all coupled products of up to four creation and annihilation operators inside a shell (`I, C, A, CA, CC, AA, CCA, CAA, CCAA`), for every real irrep of `C1, C∞v, C2v, D2, C3v, C4v, D2d, C6v, D3h, Td, O`, also of dimension one (about one minute) |
| `gen_chain_patterns.py` | the table `tables/lf/chain_patterns.json`: the 75 + 3 cases of coinciding and ordered shells for the two- and one-electron parts of the Hamiltonian, with the order, the fermion sign, the tree of the chain and the spin recoupling numbers |
| `gen_csfme.py` | the test numbers `tables/lf/csfme_<group>_<irreps>.json`: for small examples, the CSFs and the coefficient of every reduced integral in the matrix element of the Hamiltonian between every pair of them (`docs/SHELL_ENGINE.md` section 13); computed with the formulas of sections 4 to 6, compared with determinants by `checks/check_csfme.py` |
| `gen_contract.py` | `tables/shell_contract.json`: the version of `docs/SHELL_ENGINE.md` and the tables that belong to it, with their SHA-256; refuses to write a changed list under an old version |
| `gen_double.py` | the tables `tables/lf/<group>_double.json`: the double point groups (single-valued irreps of `gen_groups.py`, spinor irreps from `|j m⟩`, couplings in real form, 6-Γ, subductions of `|j m⟩`); conventions in its docstring. `python tools/gen_double.py [group ...]` |
| `gen_spinor_shells.py` | the tables `tables/lf/spinorshell_<group>_<irrep>.json`: cfp of the spinor shells (a spinor irrep with indicator −1 of a double group) with seniority, states in real form under time reversal. `python tools/gen_spinor_shells.py [group:irrep ...]` |
| `gen_lean_tab.py` | the Lean kernel certificate of a group table whose numbers lie in `Q(√2, i)`: checks it in exact arithmetic (pentagon included) and writes `LeanFS/Tab<Name>Data.lean` and `LeanFS/Tab<Name>.lean` (definitions in `LeanFS/TabCert.lean`). `python tools/gen_lean_tab.py tables/lf/D4_double.json D4Star` |
| `gen_lean_tabq.py` | the same for a table whose numbers lie in `Q(√2, √3, √5, i)` (the cubic and icosahedral double groups): writes `LeanFS/Tab<Name>Data.lean`, `Tab<Name>Rep.lean` (irreps and couplings, checked on generators) and `Tab<Name>Six*.lean` (the 6-Γ, split by kernel work and chained so that lake builds them one at a time); definitions in `LeanFS/TabCertQ.lean`. `python tools/gen_lean_tabq.py tables/lf/O_double.json OStar`; with `--data-only` only the data module (for `D₄*`, whose pentagon modules need its couplings in this form: `TabD4StarQData`) |
| `gen_lean_pent.py` | the pentagon of a table certified by `gen_lean_tabq.py`: writes `LeanFS/Tab<Name>Pent*.lean` (the table on raw indices, `TabPent.Tab`, and the kernel checks that the blocks recouple the conjugate trees). `python tools/gen_lean_pent.py tables/lf/T_double.json TStar --after=Module` |
| `gen_lean_col.py` | the same at the first columns (`LeanFS/TabCol.lean`), used for `O*` and `T_d*`: writes `LeanFS/Tab<Name>Col*.lean` (generators, words with a right inverse, and the blocks checked on the first columns only). With `--exact` it reads a table through `exact_double.py` (`I`, `I_h`, `I*`, `I_h*`, whose coupling norms leave the field), and with `--mod` the checks are made on residues modulo one large number (`LeanFS/TabModW.lean`; `I*`, `I_h*`). `python tools/gen_lean_col.py tables/lf/O_double.json OStar --after=Module` |
| `gen_lean_lin.py` | the same for the linear groups: writes `LeanFS/TabCinfv*.lean` and `LeanFS/TabCinfvStar*.lean` (weights and couplings checked by `LeanFS/TabLin.lean` for the infinite groups, the 6-Γ blocks and the pentagon within their range) |
| `gen_lean_dih.py` | the same in the weight basis, for the dihedral groups and double groups of any order (`D_n`, `C_nv`, `D_nh` with `n` odd, `D_nd` with `n` even): no `cos (π/n)` in the checks (`LeanFS/TabDih.lean`); writes `Tab<Name>Data`, `Rep`, `Six*`, `Pent*`. `python tools/gen_lean_dih.py tables/lf/D8_double.json D8Star --after=Module` |
| `gen_lean_cyc.py` | the same for the cyclic groups and double groups of any order (`LeanFS/TabCyc.lean`): one module `Tab<Name>`. `python tools/gen_lean_cyc.py tables/lf/C5h_double.json C5hStar --after=Module` |
| `gen_lean_shell.py` | the kernel certificate of a table of cfp (`shell_*.json`, `spinorshell_*.json`): forms the matrices of the creation operators from the cfp, the couplings and the spin, checks their anticommutation relations exactly and writes `LeanFS/TabSh<Group><Irrep>.lean` (definitions in `LeanFS/TabShell.lean`, the theorem in `LeanFS/CfpCar.lean`). `python tools/gen_lean_shell.py tables/lf/shell_O_T2.json --after=Module` |
| `gen_lean_ops.py` | the kernel certificate of a table of operators of a shell (`shellops_*.json`, hexpr R19 (b)): builds every operator from the creation matrices of the certified cfp table (`TabSh*`), with the couplings and the Clebsch–Gordan coefficients, exactly, checks the Wigner–Eckart form with the numbers of the table and writes `LeanFS/TabOps<Group><Irrep>.lean` (definitions in `LeanFS/TabOps.lean`; `lake build LeanFSOps`). Without arguments all 12 shells of dimension two, chained, and `LeanFSOps.lean`; `python tools/gen_lean_ops.py Cinfv Pi` one shell |
| `exact_double.py` | rebuilds a double-group table exactly when its numbers leave `Q(√2, √3, √5, i)` (I*: coupling norms such as `3/7`): every coupling as `c0 / √ν` with `c0` in that field, every 6-Γ block as `F0 / √(λ μ)`, compared with the table to 1e-9 (`checks/check_exact_istar.py`) |
| `lftab_migrate.py` | `tables/lf/ostar_lean.json`, `istar_lean.json`, `cfp_d.json` from the older tables (recomputed by `gen_mult_cg.py` and compared) |
| `ostar_probe.py` | the binary octahedral group `O*` in SU(2): order, classes, characters, branching of spins, Frobenius–Schur indicators, the shell `⋀ᵏ Γ₈` |
| `istar_probe.py` | the same for the binary icosahedral group `I*` (written before the `IStar*` files, to plan them) |
| `i4_probe.py` | the products `G′ ⊗ x`, `I′ ⊗ x` of `I*` from the characters (multiplicities) |
| `i4b_probe.py` | explicit maps onto the channels for `x = T₂, G, E₂′` by transvectants, with rank checks |
| `i5_probe.py` | values of the invariant forms on the bases of the channels of `I*` (to show they are nonzero) |

The scripts print Unicode (`ℂ`, `→`); on a Windows console set `PYTHONIOENCODING=utf-8`.
