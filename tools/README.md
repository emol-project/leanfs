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
| `ostar_probe.py` | the binary octahedral group `O*` in SU(2): order, classes, characters, branching of spins, Frobenius–Schur indicators, the shell `⋀ᵏ Γ₈` |
| `istar_probe.py` | the same for the binary icosahedral group `I*` (written before the `IStar*` files, to plan them) |
| `i4_probe.py` | the products `G′ ⊗ x`, `I′ ⊗ x` of `I*` from the characters (multiplicities) |
| `i4b_probe.py` | explicit maps onto the channels for `x = T₂, G, E₂′` by transvectants, with rank checks |
| `i5_probe.py` | values of the invariant forms on the bases of the channels of `I*` (to show they are nonzero) |

The scripts print Unicode (`ℂ`, `→`); on a Windows console set `PYTHONIOENCODING=utf-8`.
