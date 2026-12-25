# LeanFS: convention-independent Racah–Wigner algebra with time reversal for atomic and molecular CSFs, in Lean 4

*LeanFS* — **Lean for Fermion Symmetry**, on the Fock space of the electrons (hence also *F*ock *S*pace).

Phase conventions are the most common source of errors in the algebra of configuration state functions (CSFs):
signs of coefficients of fractional parentage (cfp), particle–hole conjugation, the order of couplings, the
multiplicity separations of the point and double groups. LeanFS proves this algebra **for every convention at once**
in Lean 4, with time reversal throughout, and ships **verified tables** of coupling coefficients, 6-Γ and cfp for
the point groups, the double groups and the linear groups in one JSON format that any program can read.

**Version 1.14.0** (2027-01-01). Lean 4 with Mathlib
(`lean-toolchain`, `lakefile.toml`). License: Apache-2.0 (`LICENSE`); the tables: MIT (`tables/LICENSE`).
About 72,000 lines in 279 files (278 modules and `LeanFS.lean`), no `sorry`; the main theorems depend only on the standard axioms
(`propext`, `Classical.choice`, `Quot.sound`), see `checks/Axioms.lean`. The kernel certificates of the tables of
`tables/lf/` (`LeanFSTables`, `LeanFSOps`) and of the table of chains of hexpr (`LeanFSHexpr`), not built by default, see Build, are another
1,610,000 lines in 1,769 modules, mostly generated.

## Where to start

| You want to | Start with | What is there |
|---|---|---|
| **use the tables**: couplings, 6-Γ, cfp, operators inside a shell (no Lean needed) | [GUIDE_PHYSICS.md](docs/GUIDE_PHYSICS.md), [tables/README.md](tables/README.md) | The tables of `tables/lf/` for the point groups, the double groups (spin-orbitals, real form under time reversal) and the linear groups; molecular shells (`π`, `e`, `t₂`, …), spinor shells (`E1/2`, `G3/2`, …) and the atomic shells `dⁿ`, `fⁿ`, `jⁿ`; unit double tensors for crystal field and spin–orbit; branchings to subgroups. One reader in Python, standard library only. |
| **look up Racah algebra**: a formula, a phase, a book | [GUIDE_PHYSICS.md, sections 3 to 5](docs/GUIDE_PHYSICS.md#3-the-tables-against-the-literature), [CONVENTIONS.md](docs/CONVENTIONS.md) | How the tables compare with Koster, Griffith, Damhus–Harnung–Schäffer, Butler, Piepho–Schatz, Edmonds, Racah, Nielson–Koster: what agrees, through which invariant, and where the books differ from each other (for example the `tan θ = 2` rotation between multiplicity separations of `O*`, misprints in Butler and Koster). What is proved: cfp, holes, seniority, recoupling. |
| **write a CI program**: matrix elements between CSFs | [SHELL_ENGINE.md, reading order for CI](docs/SHELL_ENGINE.md#reading-order) | The factor of one step, the Hamiltonian in reduced integrals, chains, zero rules, closed shells, the first-order interacting space, operators with a rank; test numbers. In use in the program hexpr, whose reduction for one-orbital operators is proved here. |
| **write an SCF, MCSCF or integral program**: orbitals as shells | [SHELL_ENGINE.md, reading order for orbitals and integrals](docs/SHELL_ENGINE.md#reading-order) | From the orbitals of a program to the shells of the tables, reduced integrals under a change of the orbitals, the derivative of the energy, integrals and the matrices `J`, `K` from representatives of orbits; linear molecules and atoms. |
| **read the formal proofs** | [GUIDE_FORMAL.md](docs/GUIDE_FORMAL.md), [MODULE_MAP.md](docs/MODULE_MAP.md) | The convention-independent Racah–Wigner algebra of corepresentations (antilinear elements, commutants `D ∈ {ℝ, ℂ, ℍ}`): conventions as gauges, the 6-Γ as the associator, cfp and particle–hole relations, Howe duality for seniority, SU(2), point and double groups, Racah's `G₂ ⊂ SO(7)`. About 72,000 lines, no `sorry`, standard axioms only. Kernel certificates of all 104 group tables (irreps, couplings, 6-Γ, the pentagon), of the cfp of 40 of the 43 molecular and spinor shells and of the atomic `(3/2)ⁿ`, `(5/2)ⁿ`, `(7/2)ⁿ`, of 52 branchings. |

The Lean modules are sorted in the same way in [MODULE_MAP.md](docs/MODULE_MAP.md): foundations, Racah algebra of shells, matrix elements between
CSFs, orbitals and integrals, certificates of the tables. Besides the proofs, 130 numerical checks compare with independent computations and published tables
([CHECKS.md](docs/CHECKS.md)).

## Quick start

Read a table (Python 3, nothing to install):

```python
import sys; sys.path.insert(0, "tools")
import lftab
o = lftab.load("tables/lf/O_double.json")          # the double group O*
B = o["_cg"][("T1", "E1/2", "G3/2")][0]            # coupling T1 x E1/2 -> G3/2 (6 x 4 isometry)
```

A worked example (cfp of `t₂³`, spin–orbit in `t₂ⁿ`) is in [docs/GUIDE_PHYSICS.md](docs/GUIDE_PHYSICS.md) and runs
as `python3 checks/check_example.py`. Build the Lean library: see [Build](#build).

## What you can rely on

- **Every table** is verified by `tools/lftab.py verify` (unitary irreps, isometric intertwiners, unitary 6-Γ,
  normalized cfp, agreement between tables written by different code).
- **The tables of all 32 crystallographic point groups and of their 32 double groups** (64 tables), and of the
  non-crystallographic molecular groups `C₅ᵥ`, `D₅`, `D₅ₕ`, `D₅d`, `D₄d` and their double groups (10 tables), are in addition
  **certified by the Lean kernel**, number by number, with the pentagon; so are the icosahedral groups `I`,
  `I_h` and their double groups `I*`, `I_h*`, with the couplings in unnormalized form (their norms `√ν` leave every
  field used here; the normalization is checked in Python). The linear groups `C∞v`, `D∞h` and their double groups
  are certified as the infinite groups they are (all rotations about the axis), with the pentagon for the labels of
  their 6-Γ (`Λ ≤ 4`, `Ω ≤ 7/2`).
- **The groups `D₈`, `C₈ᵥ`, `D₈ₕ`, `D₆d`, `C₅`, `C₅ₕ`, `S₈`, `D₇`, `C₇ᵥ`, `D₇ₕ`, `D₇d`** and their double groups (22 tables) are certified in the
  weight basis (`TabDih`, `TabCyc`): the theorems hold for the dihedral double groups and the cyclic groups of every
  order, and no cosine enters the checks.
- **The cfp of 40 of the 43 shells** are certified by the kernel too: with the couplings they give matrix elements of
  `a⁺` that satisfy the anticommutation relations, hence are those between orthonormal states of the Fock space
  (`CfpCar`, `TabShell.<shell>.main`). For the shells `g`, `h` of `I` and `I5/2` of `I*`
  the checks are in Python only.
- **Operators inside a shell** (`shellops_*`): certified by the kernel for the 12 molecular shells of dimension two, the atomic `p` and `d` shells
  and the shells `jⁿ` with `j ≤ 9/2` (for `9/2` the products of at most two operators) (`LeanFSOps`); the other tables of operators are checked in Python.
- **The cfp of the atomic shells `(3/2)ⁿ`, `(5/2)ⁿ`, `(7/2)ⁿ`** (`TabShellJ.J72.main`, with `J` and `M`) and **the branchings of 52 pairs
  `G ⊃ H`** (`TabBranch`) are certified by the kernel as well; the cfp of `fⁿ` and the other branchings are checked in exact arithmetic or
  numerically in Python.
- **The formulas** the tables enter (cfp → matrix elements of one- and two-body operators, particle–hole,
  seniority, 6j/9j recoupling) are **proved in Lean for every convention**.
- The tables are in one convention; books use others. Comparisons with the literature are made through
  gauge-invariant quantities ([GUIDE_PHYSICS.md](docs/GUIDE_PHYSICS.md#3-the-tables-against-the-literature)).

## Documentation

| File | Contents |
|---|---|
| [docs/GUIDE_PHYSICS.md](docs/GUIDE_PHYSICS.md) | the tables, a worked example, the literature comparisons, the conventions, what is proved in the language of physics |
| [docs/GUIDE_FORMAL.md](docs/GUIDE_FORMAL.md) | the formalization: layers, where to start reading, trust base, what is not yet done |
| [docs/MODULE_MAP.md](docs/MODULE_MAP.md) | every Lean module with its main results, in five parts by purpose; the conventions of the statements |
| [docs/CONVENTIONS.md](docs/CONVENTIONS.md) | a dictionary: bases, phases and multiplicity separations of Koster, Griffith, Piepho–Schatz, Nielson–Koster against the tables; misprints found |
| [docs/SHELL_ENGINE.md](docs/SHELL_ENGINE.md) | matrix elements between CSFs built from shells, for implementers: conventions, the step factor, the Hamiltonian in reduced integrals, chains, zero rules, closed shells, linear molecules, orbitals and integrals, atoms; a reading order; its version and test numbers |
| [docs/CHECKS.md](docs/CHECKS.md) | every numerical check: what it compares, and the result |
| [tables/README.md](tables/README.md) | the table format `leanfs-table/1`, the groups and shells, their conventions |
| [tools/README.md](tools/README.md) | the generators and other scripts |

## Repository layout

| Directory | Contents |
|---|---|
| `LeanFS/` | the Lean library (`LeanFS.lean` imports all modules except the kernel certificates of the tables `Tab*`, which `LeanFSTables.lean` imports: a library of its own, not built by default; the same for the rows of hexpr's chain table `HexprRows*` and `LeanFSHexpr.lean`, and for the tables of operators of a shell `TabOps*`, the spin numbers of the chains `TabChain*` and `LeanFSOps.lean`) |
| `checks/` | `Axioms.lean` (`#print axioms` of the main theorems), `AxiomsTables.lean` (the same for `LeanFSTables`), `AxiomsHexpr.lean` (for `LeanFSHexpr`), `AxiomsOps.lean` (for `LeanFSOps`), `ImportAll.lean` (all four libraries together), numerical checks in Python, `run_all.sh` |
| `tables/` | `lf/`: the tables for software (see `tables/README.md`); `cfp_d.json`, `ostar_mult.json`, `istar_mult.json`: the tables of earlier versions, kept unchanged |
| `tools/` | `lftab.py` (reader and verifier of the tables), the generators of the tables and of generated Lean files (edit the generator, not the Lean file); see `tools/README.md` |
| `docs/` | the guides and the detailed lists above |

## Build

```
lake exe cache get        # the compiled Mathlib (else building Mathlib takes hours)
lake build
lake env lean checks/Axioms.lean
sh checks/run_all.sh      # build, axioms and all numerical checks (Python 3, standard library only)
```

The kernel certificates of the tables (`LeanFSTables`: the 32 crystallographic point groups and their 32 double groups, and `C₅ᵥ`, `D₅`, `D₅ₕ`, `D₅d`, `D₄d` and their double groups over `ℤ[√2, √5, √(10 + 2√5), i]` and, for `D₄d*`, `ℤ[√2, √(2 + √2), i]`, `I`, `I_h`, `I*`, `I_h*`, and `C∞v`, `D∞h` and their double groups, and `C₈ᵥ`, `D₈`, `D₈ₕ`, `D₆d`, `C₅`, `C₅ₕ`, `S₈`, `C₇ᵥ`, `D₇`, `D₇ₕ`, `D₇d` and their double groups; the double groups
`D₄*`, `T*`, `O*`, `T_d*`, `C₂ᵥ*`, `D₂*`, `C₃ᵥ*`, `D₃*`, `C₄ᵥ*`, `D₂d*`, `D₃ₕ*`, `C₆ᵥ*`, `D₆*`, `C₁*`, `C₂*`, `C_s*`, `C₃*`, `C₄*`, `C₆*`, `S₄*`, `C₃ₕ*`, the single groups `C₁`, `C₂`, `C_s`, `C₂ᵥ`, `D₂`, `C₃ᵥ`, `D₃`, `C₄ᵥ`, `D₄`, `D₂d`, `D₃ₕ`, `C₆ᵥ`, `D₆`, `T`, `T_d`, `O`, `C₃`, `C₄`, `C₆`, `S₄`, `C₃ₕ`, and the products with
inversion `Cᵢ`, `C₂ₕ`, `D₂ₕ`, `D₃d`, `D₄ₕ`, `D₆ₕ`, `S₆`, `C₄ₕ`, `C₆ₕ`, `T_h`, `O_h` and `Cᵢ*`, `C₂ₕ*`, `D₂ₕ*`, `D₃d*`, `D₄ₕ*`, `D₆ₕ*`, `S₆*`, `C₄ₕ*`, `C₆ₕ*`, `T_h*`, `O_h*`) are not built by `lake build`; they take
about thirteen hours (the sum over the modules, built one at a time) and up to 9 GB for one module (the modules are chained in two lines, so that at most two are built at a time; the pentagon modules and those of the single groups and the products with inversion continue the second line):

```
lake build LeanFSTables
lake env lean checks/AxiomsTables.lean
```

The certificates of the operators inside a shell and of the table of chains of hexpr are built in the same way:

```
lake build LeanFSOps LeanFSHexpr
lake env lean checks/AxiomsOps.lean
lake env lean checks/AxiomsHexpr.lean
lake env lean checks/ImportAll.lean      # needs all four libraries
```

The Lean version is fixed by `lean-toolchain` (install with `elan`), Mathlib by `lake-manifest.json`.

## Use of AI

The Lean proofs, the Python checks and generators, and this documentation were written with an AI assistant
(Claude, Anthropic), under the direction of the authors, who chose the aims, the formulation and the conventions.
What the reader need not take on trust: Lean checks every proof (no `sorry`, only the standard axioms, see
`checks/Axioms.lean`), and the numerical checks compare the theorems with independent computations and published
tables. What does rest on reading: that the Lean definitions and statements say what this README, the guides in `docs/` and
the docstrings claim.

## License and citation

Apache License 2.0, see `LICENSE` (the same license as Mathlib), for the Lean files, the scripts and the documents.
The tables, that is everything in `tables/` and what the generators `tools/gen_*.py` write there, are under the MIT License,
see [`tables/LICENSE`](tables/LICENSE), also when they are converted to another format or built into another program.
To cite this library, see `CITATION.cff`. Repository: https://github.com/emol-project/leanfs.

> H. Honda and T. Noro, LeanFS: convention-independent Racah–Wigner algebra with time reversal for atomic and
> molecular CSFs, in Lean 4, software, Zenodo.
> doi:[10.5281/zenodo.24706827](https://doi.org/10.5281/zenodo.24706827)

This DOI covers all releases and resolves to the latest. To cite the exact release you used, take its version DOI
from the Zenodo record; v1.0.0 is [10.5281/zenodo.24706828](https://doi.org/10.5281/zenodo.24706828),
v1.0.1 is [10.5281/zenodo.24707116](https://doi.org/10.5281/zenodo.24707116),
v1.1.0 is [10.5281/zenodo.24751479](https://doi.org/10.5281/zenodo.24751479),
v1.2.0 is [10.5281/zenodo.24771230](https://doi.org/10.5281/zenodo.24771230),
v1.3.0 is [10.5281/zenodo.24813451](https://doi.org/10.5281/zenodo.24813451),
v1.3.1 is [10.5281/zenodo.24819016](https://doi.org/10.5281/zenodo.24819016),
v1.4.0 is [10.5281/zenodo.24856494](https://doi.org/10.5281/zenodo.24856494),
v1.5.0 is [10.5281/zenodo.24915006](https://doi.org/10.5281/zenodo.24915006),
v1.6.0 is [10.5281/zenodo.24991935](https://doi.org/10.5281/zenodo.24991935),
v1.6.1 is [10.5281/zenodo.24995158](https://doi.org/10.5281/zenodo.24995158),
v1.7.0 is [10.5281/zenodo.25010499](https://doi.org/10.5281/zenodo.25010499),
v1.8.0 is [10.5281/zenodo.25014257](https://doi.org/10.5281/zenodo.25014257),
v1.9.0 is [10.5281/zenodo.25051324](https://doi.org/10.5281/zenodo.25051324),
v1.10.0 is [10.5281/zenodo.25051361](https://doi.org/10.5281/zenodo.25051361),
v1.12.0 is [10.5281/zenodo.25051384](https://doi.org/10.5281/zenodo.25051384),
v1.12.1 is [10.5281/zenodo.25308137](https://doi.org/10.5281/zenodo.25308137)
(v1.11.0 has no DOI of its own; its tables and certificates are all in v1.12.0).

**The paper.** The manuscript submitted to the Journal of Automated Reasoning describes version 1.4.0 (tag `v1.4.0`: 246 modules, 64 Python
checks), and cites its version DOI [10.5281/zenodo.24856494](https://doi.org/10.5281/zenodo.24856494), a frozen snapshot;
later versions only add to the modules of that version (one lemma, `Corep.decompOfA_a` in `OStarU`, was added to an existing module; in 1.14.0 the definition `RacahGeneral.labOf` of `NineStd` is renamed `labOfIsTri`). Versions 1.5.0 to 1.12.0 publish the
tables of `tables/lf/` and their kernel certificates (`LeanFSTables`), released in stages by family of groups (point and
double groups, then the five-, seven- and eight-fold, icosahedral and linear groups) and the cfp of the shells. Version 1.14.0 adds matrix
elements between CSFs built from shells, for molecules and atoms ([docs/SHELL_ENGINE.md](docs/SHELL_ENGINE.md)); version 1.13.0 was not published.

## Authors

Hiroaki Honda (Independent Researcher, Kashiwa, Chiba, Japan;
ORCID [0009-0004-7674-5540](https://orcid.org/0009-0004-7674-5540)) and
Takeshi Noro (Independent Researcher, Sapporo, Hokkaido, Japan;
ORCID [0009-0005-5486-0350](https://orcid.org/0009-0005-5486-0350)).
