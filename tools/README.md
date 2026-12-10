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
| `gen_mult_cg.py` | the tables `tables/ostar_mult.json`, `tables/istar_mult.json`: couplings with multiplicity of `O*`, `I*` (real orthonormal, commuting with time reversal, in unitary bases of the Lean channels) and their 6-Γ; checked by `checks/check_nine_mult.py`. `python tools/gen_mult_cg.py` |
| `lftab.py` | the table format `leanfs-table/1`: reader (`load`), writer, verifier (`python tools/lftab.py verify tables/lf/*.json`), the 6-Γ and 9-Γ from couplings (`six_block`, `nine_block`), parity products (`expand_parity`), real harmonics (`harmonic_rep`); see `tables/README.md` |
| `gen_groups.py` | the tables `tables/lf/<group>.json` of the point groups and linear groups (single groups, real-harmonic bases, couplings, 6-Γ, subductions); conventions in its docstring. `python tools/gen_groups.py [group ...]` |
| `gen_shells.py` | the tables `tables/lf/shell_<group>_<irrep>.json`: cfp of the molecular shells (a real irrep of a point group times spin 1/2) with seniority (pair operator) and spin, in the convention of the group table; conventions in its docstring. `python tools/gen_shells.py [group:irrep ...]` |
| `gen_optensor.py` | the tables `tables/lf/optensor_<group>_<irrep>.json`: reduced elements of the unit double tensors `W^(κ k)` (spatial `κ ∈ γ ⊗ γ`, spin `k = 0, 1`) inside the shells of `gen_shells.py`. `python tools/gen_optensor.py [group:irrep ...]` |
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
| `exact_double.py` | rebuilds a double-group table exactly when its numbers leave `Q(√2, √3, √5, i)` (I*: coupling norms such as `3/7`): every coupling as `c0 / √ν` with `c0` in that field, every 6-Γ block as `F0 / √(λ μ)`, compared with the table to 1e-9 (`checks/check_exact_istar.py`) |
| `lftab_migrate.py` | `tables/lf/ostar_lean.json`, `istar_lean.json`, `cfp_d.json` from the older tables (recomputed by `gen_mult_cg.py` and compared) |
| `ostar_probe.py` | the binary octahedral group `O*` in SU(2): order, classes, characters, branching of spins, Frobenius–Schur indicators, the shell `⋀ᵏ Γ₈` |
| `istar_probe.py` | the same for the binary icosahedral group `I*` (written before the `IStar*` files, to plan them) |
| `i4_probe.py` | the products `G′ ⊗ x`, `I′ ⊗ x` of `I*` from the characters (multiplicities) |
| `i4b_probe.py` | explicit maps onto the channels for `x = T₂, G, E₂′` by transvectants, with rank checks |
| `i5_probe.py` | values of the invariant forms on the bases of the channels of `I*` (to show they are nonzero) |

The scripts print Unicode (`ℂ`, `→`); on a Windows console set `PYTHONIOENCODING=utf-8`.
