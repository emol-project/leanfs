# Matrix elements between CSFs built from shells

What a program needs in order to compute the matrix elements of a spin-free Hamiltonian between configuration state
functions (CSFs) whose units are **shells**: a degenerate set of real spatial orbitals that spans one real irrep `γ` of
the point group, with spin 1/2. Spatial symmetry and spin are carried separately (spatial group `G` × spin `SU(2)`).
Everything is stated in the one convention of the tables `tables/lf/`; nothing here has to be re-derived by the reader.

**Version 1.42** (2026-12-18) of the contract `shell-contract`: this document and the tables listed in
[`tables/shell_contract.json`](../tables/shell_contract.json). See "Versions" below.

Back to the [README](../README.md). Which sections to read: [Reading order](#reading-order). The Lean modules are listed in [MODULE_MAP.md](MODULE_MAP.md), the checks in
[CHECKS.md](CHECKS.md), the tables in [tables/README.md](../tables/README.md).

**Range.** Groups whose irreps are all real and whose products have no multiplicity: `C1`, `C∞v`, `D∞h`, `C_nv`,
`D_n`, `D_nh`, `D_nd`, `O`, `O_h`, `T_d` and their subgroups of the same kind. Section 12 says what changes otherwise.
The atomic shells `jⁿ` of jj coupling (one irrep of SU(2), no spin factor) are in section 22, the shells `lⁿ` of LS coupling for any `l` in section 23.

**How far each statement is proved.** Three levels, marked in the text:

- **[Lean]** a theorem of LeanFS, in every convention; the name is given. It is a theorem about any system of couplings
  with the properties listed in section 14, not about the numbers of the tables.
- **[table]** a number of a table of `tables/lf/`. The group tables and the cfp of 40 shells have kernel certificates
  (`LeanFSTables`); so do the tables `shellops_*` of the 12 shells of dimension two (`LeanFSOps`, section 2) and the
  spin recoupling numbers of `chain_patterns` (`LeanFSOps`, section 6). The other new tables of this document
  (`shellops_*` of the other shells, `csfme_*`) are checked numerically only.
- **[check]** the formula in the convention of the tables, compared with a direct computation on determinants
  (second quantization, no recoupling formula) by a script of `checks/`. The scripts are
  `check_shell_step.py`, `check_shellops.py`, `check_shell_ham.py`, `check_shell_rules.py`, `check_linear_closed.py`,
  `check_csfme.py`, `check_orbital_frame.py`, `check_orbital_molecule.py`,
  `check_intertwiner.py`, `check_orbit_reps.py`, `check_fois.py`, `check_rank_ops.py`, `check_rank2_ops.py`.

The theorems of LeanFS say that the structure holds in every convention. That the particular numbers of the tables
satisfy the formulas below with exactly these signs is what the checks establish. **Section 14 has one line for every
section: what is a theorem, what is a table, what is a check.**

| Tool | Contents |
|---|---|
| `tools/lfshell.py` | shells, CSFs, tensor operators and reduced elements on determinants; 6-Γ, 9-Γ, exchange signs and overlaps of coupling trees from a table |
| `tools/lflinear.py` | `C∞v`, `D∞h` for every `Λ` in closed form |
| `tools/lforbital.py` | linear molecules: from the orbitals of an integral program to the shells of the tables, `h(a, d)` and `X^κ` (section 15) |
| `tools/lfintertwine.py` | every group: shells from the generators, `h(a, d)`, `X^κ` under a change of the orbitals, the nearest shells, the derivative of the energy (section 16) |
| `tools/lforbit.py` | every group: the orbits of quartets of blocks, the skeleton of the integrals, the symmetrized `J`, `K`, the counts (section 17) |
| `tools/lfrank.py` | every group: one-electron operators of a rank, the rotations and the tensors of rank 2 in the basis of the tables, the spin–orbit operator, the reduced integrals and constants of the two-electron spin–orbit and spin–spin operators, chains with a rank (section 19) |
| `tools/lffois.py` | every group: the CSFs that interact with references, the dimension and a basis of the first-order interacting space, a test on labels (section 18) |
| `tools/lfnuclei.py` | every group: the operators of a set of equivalent nuclei as tensors of the group (`orbit_tensors`, the copies of the contract), section 21 |
| `tools/gen_shellops.py` → `tables/lf/shellops_<group>_<irrep>.json` | all operators inside a shell |
| `tools/gen_chain_patterns.py` → `tables/lf/chain_patterns.json` | the cases of coinciding shells for the Hamiltonian |
| `tools/gen_lean_ops.py`, `tools/gen_lean_chain.py` → `LeanFS/TabOps*.lean`, `LeanFS/TabChainSpin.lean` | the kernel certificates of `shellops_*` (12 shells) and of the spin numbers of `chain_patterns` |
| `tools/gen_lean_tabsys.py` → `LeanFS/TabSys<G>.lean` | the group tables with real irreps as a `Sys`, alone and with spin (23 groups), `I`, `Ih` with multiplicity, and 13 double groups with time reversal (`TabSys<G>Star`) as an `MSys`; 28 groups with complex pairs as a `CMSys` with its conjugate by time reversal (section 14, item 1) |
| `tools/gen_csfme.py` → `tables/lf/csfme_<group>_<irreps>.json` | test numbers: the coefficients of the integrals for every pair of CSFs of small examples (section 13) |
| `tools/gen_contract.py` → `tables/shell_contract.json` | the version of this document and the tables that belong to it |

**Versions.** A program records the version it was made for, `1.5` for example.

| Version | Date | Change |
|---|---|---|
| 1.0 | 2026-12-11 | the first version: sections 1 to 12, `shellops_*.json`, `chain_patterns.json` |
| 1.1 | 2026-12-11 | added: the test numbers `csfme_*.json` (section 13), this version number, the field `"contract"` in the tables, the table of what is proved and what is checked (section 14), some names of theorems corrected; no number and no convention changed |
| 1.2 | 2026-12-11 | added: the orbitals of an integral program for linear molecules (section 15); four statements: `h(a, d) = h(d, a)` (section 5), the chains of one case as an orthonormal basis (section 6), the spin factors of the special cases with a 6j symbol (section 4, item 5), parities of operators and integrals (section 2) and `D∞h` (section 11); no number and no convention changed |
| 1.3 | 2026-12-11 | added: shells of orbitals as intertwiners, for every group of the contract (section 16): symmetry orbitals from the generators, the multiplicity space, the reduced integrals, the nearest shells, the energy as a function of the orbitals; no number and no convention changed |
| 1.4 | 2026-12-12 | added: integrals from representatives of the orbits of the group, the skeleton for `X^κ` and for `J`, `K`; the shells of a basis set on the axis of a linear molecule, `g` and `u` from two atoms (section 17); no number and no convention changed |
| 1.5 | 2026-12-12 | added: for `G × C_i` with the labels of `G`, `X^κ` of odd total parity is set to zero, not taken from the skeleton of `G × C_i` (section 17, item 2); no number and no convention changed |
| 1.6 | 2026-12-12 | added: the first-order interacting space of references, its dimension and basis, a test on labels, the factor of one external electron (section 18); no number and no convention changed |
| 1.7 | 2026-12-12 | added: operators with a rank: matrix elements and chains with a root (κ, k), one-electron operators of rank (κ, k), the rotations in the basis of the tables for every group, the spin–orbit operator (section 19); no number and no convention changed |
| 1.8 | 2026-12-12 | added: kernel certificates of the tables `shellops_*` of the 12 shells of dimension two (section 2, section 14); one component or one atom of the first label in `X^κ` (section 17, item 7); no number and no convention changed |
| 1.9 | 2026-12-13 | added: the two-electron spin–orbit and spin–spin operators in the shell form: the tensors of rank 2 in the basis of the tables, the spin coefficients, the reduced integrals, the constant `c₂`, which reduced integrals are independent, the skeleton for integrals that move as a tensor (section 19, item 5); no number and no convention changed |
| 1.10 | 2026-12-13 | added: a kernel certificate of the spin recoupling numbers of `chain_patterns.json` (section 6, section 14); the shells of dimension three stay without a certificate, with the measured cost (section 2); no number and no convention changed |
| 1.11 | 2026-12-14 | added: the product over a sequence of different shells as a theorem (`shell_tower_red`, section 4, section 14); no number and no convention changed |
| 1.12 | 2026-12-14 | added: a certified group table as a `Sys`, in general (`TabSys.Table.sys`, `TabSysQ`) and for `C3v` (`TabSys.C3v.sys`), section 14, item 1; no number and no convention changed |
| 1.13 | 2026-12-15 | added: a certified group table times spin as a `Sys` (`TabSys.Table.sysSpin`), for `C3v` (`TabSys.C3v.sysSpin`), section 14, item 1; no number and no convention changed |
| 1.14 | 2026-12-15 | added: 21 certified group tables with real irreps as a `Sys`, alone and with spin (`TabSys.<G>.sys`, `TabSys.<G>.sysSpin`, `tools/gen_lean_tabsys.py`), section 14, item 1; no number and no convention changed |
| 1.15 | 2026-12-15 | added: `Oh` and `D6h` as a `Sys` (23 groups; the intertwining of the couplings now from the certificates), section 14, item 1; no number and no convention changed |
| 1.16 | 2026-12-15 | added: the certified tables with multiplicity `I`, `Ih` as an `MSys` (`TabSys.MTable.msys`, `TabSys.I.msys`, `TabSys.Ih.msys`; the certificate's copies are the couplings of the table times a scale, `check_lean_tabsys.py` part 4), section 14, item 1; no number and no convention changed |
| 1.17 | 2026-12-15 | added: 13 double groups with time reversal as an `MSys` with `D = ℝ` (`TabSys.TMTable.msys`, `TabSys.<G>Star.msys` for `C2v*`, `D2*`, `C4v*`, `D2d*`, `C6v*`, `D3h*`, `D6*`, `D2h*`, `D4h*`, `D6h*`, `O*`, `Td*`, `Oh*`: every irrep has a time-reversal matrix `T` in the table; the couplings in real form are the matrices of the table, `check_lean_tabsys.py` part 5), and 28 groups with complex pairs as a `CMSys` without time reversal with its conjugate by time reversal (`TabSys.CMTable.cmsys`, `TabSys.CTTable.cmsysT`, `TabSys.<G>.cmsys`, `TabSys.<G>.cmsysT`, part 6), section 14, item 1; no number and no convention changed |
| 1.18 | 2026-12-16 | added: the fields `"axial"` (the pseudoscalar irrep `P` and the rotations `(R_x, R_y, R_z)` in the basis of the table) and `"tensor2"` (the symmetric traceless tensors of rank 2) in the 27 tables of single groups with real irreps (hexpr R31): the conventions of section 19, items 3 and 5 (b), as data (`check_rank_fields.py`); no number of the other fields and no convention changed |
| 1.19 | 2026-12-16 | added: section 20, time reversal on the CSFs of the shells (hexpr R33): the convention `Θ a⁺_(i m) Θ⁻¹ = (−1)^(½ − m) a⁺_(i, −m)`, `Θ |0⟩ = |0⟩`; `Θ |CSF; g, M⟩ = (−1)^(S − M) |CSF; g, −M⟩`; `Θ² = (−1)^N`; the operators that are even and odd; linear molecules (`Su2Corep.tr_mono`, proved; `check_time_reversal.py`); no number and no convention changed |
| 1.20 | 2026-12-16 | added: section 19, item 6, form 2 for operators with a rank (hexpr R30): the change of shells acts on the labels only, `λ′^κ(a, d) = Σ C C λ^κ(μ, ν)`, `x′^(κ₁κ₂)_κ(ab|cd) = Σ C C C C x`, with the skeleton, `W` and the rules of storage unchanged (`OrbShell.reduced_sum`, `one_body_rank_sum`, proved; `check_rank_transform.py`); no number and no convention changed |
| 1.21 | 2026-12-16 | added: section 21, hyperfine operators of equivalent nuclei (hexpr R34): the set of nuclei as a tensor of the group, the convention of the copies (`tools/lfnuclei.py`), the integrals from the representative nucleus, the representative from the unit irreps in a one-dimensional level (`check_nuclei.py`); no number and no convention changed |
| 1.22 | 2026-12-16 | added: section 4, the factor of one step and the chain with copy labels and complex numbers (hexpr R7, relativistic stage step 3: `CMSys.orb_step`, `CMSys.shell_tower_red`, real for an `MSys`: `MSys.stepVal_real`), the tables with multiplicity times spin (`TabSys.<G>.sysSpin` for `I`, `Ih` and 13 double groups, `MSys.outer`), `check_mshell_step.py`; sections 12, 14; no number and no convention changed |
| 1.23 | 2026-12-16 | added: section 2, holes and fractional parentage with multiplicity (relativistic stage step 3b): a one-dimensional channel occurs at most once in any product, a theorem (`MSys.uniq_of_finrank_one`); `MSysO.cfp_hole` with `κ` a real matrix over the copies, `MSysO.terms_equal`, `MSysO.pairMat_invertible`; the tables `I`, `Ih` and 13 double groups as `MSysO`, alone and with spin (`TabSys.<G>.msysO`, `TabSys.<G>.sysSpinO`); `check_mshell_hole.py`; sections 12, 14; no number and no convention changed |
| 1.24 | 2026-12-16 | added: section 22, the atomic shells `jⁿ` of jj coupling with quasi-spin (relativistic stage step 4a): the shell is `sysSU2` without a spin factor, `β_t` antisymmetric for `j` half-integer (`βj_anti`), orthonormal seniority conventions exist (`exists_senConv_j`), the reduced elements of `a†` depend on the number of electrons only through the quasi-spin factors (`jcre_same`, `jcre_down`); `check_jshell_qs.py`; sections 12, 14; no number and no convention changed |
| 1.25 | 2026-12-16 | added: section 22, item 5, the tables of operators of the `j` shells `shellops_j3_2`, `shellops_j5_2`, `shellops_j7_2` (relativistic stage step 4b): the coupled products of up to four `a†`, `ã`, operator on the left, between the states of `cfp_j*.json`, with a kernel certificate for `j = 3/2` (`TabOpsJ`, `TabOpsJ32`; numbers `∑ q √r`, `RadSum`), `j = 5/2`, `7/2` checked; `check_shellops_j.py`; new kind `shellops_j` in the list of the contract; sections 12, 14; no number and no convention changed |
| 1.26 | 2026-12-16 | section 22, item 5: **corrected**, the exact squares `value_ssq` of 1,421 of the 11,074 elements of `shellops_j7_2` (in 1.25 they were fractions guessed from decimals, with wrong large denominators; a program that read them from 1.25 must read them again); the decimals `value` and the tables of `3/2`, `5/2` had no such error; added: the exact squares are computed exactly, and `shellops_j5_2`, `shellops_j7_2` have kernel certificates (`TabOpsJ52`, `TabOpsJ72`; the product formula `TabOpsJ.Ctx.holds_rec` from `RacahGeneral.cg_recouple`); sections 12, 14; no convention changed |
| 1.27 | 2026-12-17 | added: section 22, the shell `(9/2)ⁿ`, table `shellops_j9_2` (`a†`, `ã` and their products of two; states of `cfp_j9_2`, labels `[v, 2J, α]`), certified (`RedKer.J92.main`); item 6, at most two electrons for every `j` in closed form (`JPair`, hexpr R35); item 7, one rule for the label `α` for every `j`, and the recursion that gives `jⁿ` for any `j` without states (`tools/jn.py`); `check_jn.py`. The tables, labels and numbers of `j ≤ 7/2` are unchanged |
| 1.28 | 2026-12-17 | added: section 23, the atomic shells `lⁿ` of LS coupling for any `l` without tables (hexpr R35): at most two electrons in closed form and the product formula (`LSPair`), the recursion for more electrons with one rule for the extra label (`tools/lsn.py`), `check_lsn.py`. No table, number or label changed |
| 1.29 | 2026-12-17 | added: section 24, atomic orbitals (hexpr R36): the real basis `t = i^(l mod 2) r` (the coupling is real, `ã` component by component, the condition `r` everywhere), `O(3) × SU(2)` as a `Sys`, the `p` shell: tables `cfp_p` (kind `cfp`) and `shellops_p` (new kind `shellops_ls`, values `R`), certified (`TabShell.SO3P.main`, `TabOps.SO3P.main`); no other table, number or label changed |
| 1.30 | 2026-12-17 | added: section 24, item 5, the integrals of an atom (hexpr R36, item 4): `h(a, d)` is the radial integral; `X^κ(ab; cd) = φ_ab φ_cd e^κ(l_a, l_b) e^κ(l_c, l_d) R^κ(ab; cd)` with `φ_ab = (−1)^((l_a mod 2)(l_b mod 2))`; the reduced elements of `C^k` and `c^k`; checked for `l ≤ 3`, not in Lean. No table, number or label changed. |
| 1.31 | 2026-12-17 | added: section 25, the `d` shell certified on its terms (hexpr R37): table `shellops_d` (kind `shellops_ls`, `a†`, `ã` and all their products of two, values `R`, the signs of `cfp_d`), certificate `LSKer.LSD.main` (LS creation operators from reduced relations, `LSRed.RedTab2.cfp`, checked by the kernel with 6j symbols only); `cfp_d` (`n ≤ 7`) agrees with it exactly (check); the label `v` is a name, checked by the quasi-spin; section 23, item 4: `[v, 2S, 2L]` fixes every term of `dⁿ`, `n = 0 … 10`. No other table, number or label changed. |
| 1.32 | 2026-12-17 | added (hexpr R38, items 1 and 2): section 18, item 7, the first-order interacting space of an atom: items 1 to 6 hold for `LS.sysO3` with the integrals of `r`; the Coulomb operator has only the `κ` with `l_a + l_b + κ` even, and the space of an atom takes only those (`check_fois_atom.py`); section 24, item 1, the table of the real harmonics `r`, `l ≤ 3`: order, polynomials and positive constants. No table, number or label changed. |
| 1.33 | 2026-12-17 | added: section 26, items 1 to 3, operators with a rank on atoms (hexpr R38, item 3, step 1): components in the order of `r` without `i`, `ε = η = (−1)^(l_a + l_d + κ)`, `ζ = (−1)^(κ₁ + κ₂ − κ)`; the one-electron reduced integrals of `ℓ`, `C^k`, the spin-dipolar kernel and the contact term; section 20 holds for the shells built in `r` (`check_atom_rank.py`). No table, number or label changed. |
| 1.34 | 2026-12-17 | added: section 26, item 4, the blocks of `J` for atoms (hexpr R38, item 3 (e)): `|(LS)JM⟩` from the components `t` with `U^t`; the spin-orbit and spin-spin operators as real blocks with a 6j, the hyperfine vectors `pso`, `fc`, `sd` with a 9j, `J′ ≠ J` included (`check_atom_j.py`). No table, number or label changed. |
| 1.35 | 2026-12-17 | added: section 26, item 5, the spin-spin integrals of an atom (hexpr R38, item 3 (c)): the radial form with `r<^k/r>^(k+3)` for `(k, k+2)`, `(k+2, k)`; the contact term `4π(n n − δ/3)δ³` by which the integrals of a program differ from it, in every `(κ₁, κ₂)`; `H_SS` is the same with both (`check_atom_ss.py`). No table, number or label changed. |
| 1.36 | 2026-12-17 | added: section 26, item 6, the two-electron spin-orbit integrals of an atom (hexpr R38, item 3 (c)): the radial form with `f_k`, `f_k′`, `R_b′` and one 6j, no contact term (`check_atom_so2.py`). R38 is answered in full. No table, number or label changed. |
| 1.37 | 2026-12-17 | added (hexpr R39): section 2, shells cut at `N` electrons: the six products made from the kept states by the product formula are those of the whole shell, and the CSFs and `H` are those of the CI space restricted by configuration (`SymCut`, `check_cut.py`); section 23, items 2 and 3: the labels `[v, 2S, 2L]` of at most two electrons for every `l`, their order and signs, and the six products for every `l` (`LSPair.acts_CC` …). No table, number or label changed. |
| 1.38 | 2026-12-17 | changed: section 8 is a theorem, with a weaker condition (the order of the open shells of the bra and, separately, of the ket; closed and empty shells anywhere) (`SymChain`, `SymOp`, `check_symbolic.py`). Added (hexpr R32, the external shells): section 27, symbolic orbitals: patterns of pairs and labels in positions, the labels on the shells of the pair, four symbolic shells of every irrep, the external patterns (21 in `C1`, Lean; 67, 65 checked) with the selection rule, the sign of the representative (`SymPattern`, `check_pattern.py`). No table, number or label changed. |
| 1.39 | 2026-12-17 | added (hexpr R40): section 2, shells cut at N electrons, item 4: every operator of sections 19 and 26 and the blocks of J on the cut shells are the submatrices of the whole ones, not second-order sums, closed shells stay in the chains (`SymCut.cut_lin`, `cut_basis`, `check_cut_rank.py`); section 26, item 7; section 24, item 1: the real harmonics r for l <= 6 and the rule for any l, the new table `real_harmonics`.json` (kind real_harmonics; `check_realbasis.py`); section 24, item 6: the overlaps of coupling trees in closed form, at most two 6j or one 9j (`tools/lstrees.py`, `check_tree_closed.py`). No number or label of an earlier table changed. |
| 1.40 | 2026-12-17 | added (hexpr R32, item 3): section 27, item 9, core holes (M96): the core shells closed in both CSFs dropped first, the positions are the shells of the pair with closed shells without order, four internal and four external shells of every irrep, 585 pairs of patterns of which 337 move at most two electrons (`SymCore`, `check_core.py`); section 9 for spin-orbitals as a theorem (`core_ham`) and `h_eff`, `E_core` by subtraction from the whole core; section 2, item 3: a shell cut on the hole side from `N + 2` holes (`val_cut_ge`, `trough_six`). No table, number or label changed. |
| 1.41 | 2026-12-18 | added (hexpr R41): section 26, item 1: the table `rank_O3.json` (kind `rank_O3`) with the fields `"axial"` and `"tensor2"` of `O(3)` in the form of the point-group tables (contract 1.18): the pseudoscalar `So`, the axial vector `P` `(z, x, y)`, the tensor `D` (`lfrank.CART2`), and the names of the irreps of the space part, the letter of `L` and `o` for odd parity (`check_rank_o3.py`). No number or label of an earlier table changed. |
| 1.42 | 2026-12-18 | added (hexpr R42): section 19.5, item (i), a closed core for `H_SO2` and `H_SS`: section 9 applies (`V` symmetrized in the two electrons), `H_SO2` gets a one-electron term of spin rank 1, `λ_core,u(p, q) = Σ_k [2 g(pq|kk) − 3 g(pk|kq) − 3 g(kq|pk)]`, and no energy, `H_SS` gets nothing (`SymCore.core_so2`, `so2_core_g`, `core_ss`); section 26, item 8, the same for atoms: the reduced form and the closed form (★) with one sum over `k`, no 6j (`check_core_rank.py`). No table, number or label changed. |

- The **major** number changes when a number, a label or a formula changes its meaning (a sign, a normalization, an
  order, a name) or a table or field is removed: the program has to be looked at again. The **minor** number changes
  when something is added or a wording is corrected: what was read before still means the same.
- **How to read it from the files.** `tables/shell_contract.json` has `"version"`, `"history"` and, for every table of
  the contract, the file name and its SHA-256. A program (or the script that converts the tables for it) compares the
  major number with its own, stores `"version"`, and can compare the SHA-256 to see that it has the files of that
  version. The tables `shellops_*`, `chain_patterns`, `csfme_*` also say `"contract": "shell-contract/1"`: the major
  number only, so they need not be rewritten when something else is added. The group tables have no such field; the
  list covers them.
- `"format": "leanfs-table/1"` is the number of the file format, not of the conventions.
- `checks/check_contract.py` compares the list, the files and the table above.

## Reading order

A guide to the sections only; it is not part of what the version number counts.

| For | Read | Then, as needed |
|---|---|---|
| a CI program: matrix elements between CSFs | 1 to 7 (conventions, shells, CSFs, one step, the Hamiltonian, chains, zero rules), 9, 10 | 8, 27 (symbolic orbitals), 11 (linear molecules), 18 (first-order interacting space), 19, 21 (operators with a rank, hyperfine), 20 (time reversal) |
| an SCF, MCSCF or integral program: orbitals and integrals | 1, 5 (the reduced integrals), 16 (shells of orbitals), 17 (integrals from representatives) | 15 (linear molecules), 9 (the closed-shell energy and field), 19, items 2 to 6 (one- and two-electron integrals with a rank), 21 |
| atoms | 1 to 6, 23, 24 (LS coupling, the integrals) | 22 (`jⁿ`), 25 (the `d` shell), 26 (operators with a rank) |
| testing a program | 13 (test numbers) | 14 (what is a theorem, a table, a check), 12 (what is not covered) |

## 1. Conventions

**Convention L: the operator on the left, the new shell on the left.** This is the form of the theorems of LeanFS
(`TensorOp`, `OrbStep`) and of hexpr (`Φ_k = (f_k Φ_(k-1))`).

- `B^(x y → z)` is the coupling of the group table: a `(dim x · dim y) × dim z` matrix, rows `i · dim y + j`
  (`lftab.load(..)["_cg"][(x, y, z)][0]`). All irreps are real, so `B` is real. `[x] = dim x`.
- `⟨j₁ m₁ j₂ m₂ | j m⟩` is the Condon–Shortley coefficient. `[S] = 2S + 1`.
- A **multiplet** is a family `|Γ g, S M⟩`, `g` the row of `Γ` in the basis of the table, `M = S, …, −S`.
- **Coupling of two multiplets**, `X` on the left of `Y`, with `X⁺` the polynomial of creation operators that makes `X`
  from the vacuum:

  `|(X Y) Γ g, S M⟩ = Σ B^(Γ_X Γ_Y → Γ)[(i, j), g] ⟨S_X m_X S_Y m_Y | S M⟩ X⁺_(i m_X) |Y j m_Y⟩`.

- **Coupled product of tensor operators**, `A` on the left (LeanFS `cprod`):

  `(A B)^(κ k)_(q μ) = Σ B^(κ_A κ_B → κ)[(q_a, q_b), q] ⟨k_A μ_A k_B μ_B | k μ⟩ A_(q_a μ_A) B_(q_b μ_B)`.

- **Reduced element** (Wigner–Eckart with the operator on the left, LeanFS `wigner_eckart_left`):

  `⟨Γ g, S M| T^(κ k)_(q μ) |Γ′ g′, S′ M′⟩ = B^(κ Γ′ → Γ)[(q, g′), g] ⟨k μ S′ M′ | S M⟩ ⟨Ψ‖T‖Φ⟩`.

  hexpr's own `⟨Ψ̃‖Θ‖Φ⟩` is `√[S_Ψ]` times this (LeanFS `stepU_tilde`).
- **Exchange sign** `s(x, y, z) = ±1`: `B^(y x → z)[(j, i), k] = s(x, y, z) B^(x y → z)[(i, j), k]`
  (`lfshell.swap_sign`; for `x = y` this is the `"sym"` of the table; for spins `(−1)^(j₁+j₂−j)`). LeanFS `IsSwap`.
- Conventions of the tables that the formulas use [check, part A of `check_shell_ham.py`]:
  `B^(A₁ x → x) = B^(x A₁ → x) = 1` and `B^(x x → A₁)[(i, j)] = δ_ij / √[x]`.
- **Fermion order.** The spin-orbitals are ordered with the highest shell first, inside a shell the `↑` orbitals before
  the `↓` ones, each ascending in the component `i`. A determinant is the product of the creation operators in this
  order on the vacuum.

The older tables `shell_*.json` (cfp) and `optensor_*.json` have the operator on the **right**
(`B^(Γ₀ γ → Γ)`, `⟨S₀ M₀ ½ σ | S M⟩`). The conversion is one exchange sign in space and one in spin (section 2).

## 2. A shell and the operators inside it

**States.** `tables/lf/shellops_<group>_<irrep>.json`, field `"states"`: for every `n = 0 … 2[γ]` the labels
`[v, 2S, Γ, τ]` (seniority, spin, irrep, copy), the same states as in `shell_*.json` (`tools/gen_shells.py`).
A state is written `α = (n, v, S, Γ, τ)`. The tables exist for every real irrep of
`C1, C∞v (Σ⁺, Σ⁻, Π, Δ, Φ), C2v, D2, C3v, C4v, D2d, C6v, D3h, Td, O`, also those of dimension one; for a group
`G × C_i` use the shell of `G` (the parity of a state is the parity of `γ` to the power `n`).
An operator made of `m` creation and annihilation operators of the shell has the parity of `γ` to the power `m`, in
`κ` and in the inner labels alike: `a⁺` and `ã` that of `γ`, `CA`, `CC`, `AA`, `CCAA` always `g`, `CCA` and `CAA` that
of `γ`. The numbers are those of the shell of `G` [check, `check_shell_ham.py` part D].

A shell of dimension one has the three states `(0,0,0,A₁)`, `(1,1,½,γ)`, `(2,0,0,A₁)`: hexpr's `e`, `u`/`d`, `f`.
The difference between `u` and `d` is not in the shell state; it is in the coupling (whether `S` goes up or down).

**Elementary operators.**

- `a⁺`: the tensor `(γ, ½)` with the components `a⁺_(i σ)`.
- `ã`: the tensor `(γ, ½)` with `ã_(i, +½) = a_(i ↓)`, `ã_(i, −½) = −a_(i ↑)`, that is `ã_(i m) = (−1)^(½ − m) a_(i, −m)`.
  No factor 2. The orbitals are real, so the component `i` does not change. `ã` is the adjoint of `a⁺` in the sense
  of section 10. (hexpr's `ã`, LeanFS `Hexpr.At` in `HexprOpsU`, is this one; the contraction `aTOp` of `HexprOps` is half of it.)

**The operators of the table** (`"ops"`: `"op"`, `"inner"`, `"kappa"`, `"2k"`; ranks doubled):

| `op` | Operator | Rank |
|---|---|---|
| `I` | the identity | `(A₁, 0)` |
| `C`, `A` | `a⁺`, `ã` | `(γ, ½)` |
| `CA`, `CC`, `AA` | `(a⁺ ã)^(κ k)`, `(a⁺ a⁺)^(κ k)`, `(ã ã)^(κ k)` | `κ ∈ γ ⊗ γ`, `k = 0, 1` |
| `CCA` | `((a⁺ a⁺)^(κ₁ k₁) ã)^(κ k)` | `k = ½, 3/2`; `"inner" = [[κ₁, 2k₁]]` |
| `CAA` | `(a⁺ (ã ã)^(κ₁ k₁))^(κ k)` | the same |
| `CCAA` | `((a⁺ a⁺)^(κ₁ k₁) (ã ã)^(κ₂ k₂))^(κ k)` | `"inner" = [[κ₁, 2k₁], [κ₂, 2k₂]]` |

`(a⁺ a⁺)^(κ k)` and `(ã ã)^(κ k)` vanish unless `κ` is symmetric and `k = 0`, or `κ` antisymmetric and `k = 1`
(`"sym"` of the group table); such operators are left out. `"elements"` gives the reduced elements
`⟨α‖h‖α′⟩` (`"value"`, and exactly as a signed square in `"value_ssq"`), `"o"` the index into `"ops"`,
`"bra"`, `"ket"` = `[n, v, 2S, Γ, τ]`. An element that is not listed is zero.

Checked [check, `check_shellops.py`]:

- every component obeys the Wigner–Eckart form (all `M`, all rows);
- against the older tables: `R_cfp = s(Γ₀, γ, Γ) (−1)^(S₀ + ½ − S) ⟨α‖a⁺‖α₀⟩` and
  `W = s(Γ′, κ, Γ) (−1)^(S′ + k − S) ⟨α‖(a⁺ã)^(κ k)‖α′⟩`;
- for every shell of dimension one, the values of LeanFS `HexprRed`, `HexprOpsU` [Lean]:
  `a⁺`: `1, √2`; `ã`: `√2, −1`; `(a⁺ã)⁰`: `−√½, −√2`; `(a⁺ã)¹`: `√(3/2)`; `(a⁺a⁺)⁰`: `√2`; `(ãã)⁰`: `−√2`;
  `((a⁺a⁺)⁰ ã)`: `2`; `(a⁺ (ãã)⁰)`: `−√2`; `((a⁺a⁺)⁰ (ãã)⁰)⁰`: `−2`
  (hexpr's operators are `xCCS = −(a⁺a⁺)⁰`, `xCCA = −½ ((a⁺a⁺)⁰ ã)`, `xCAA = −½ (a⁺ (ãã)⁰)`, `xCCAA = −½ (…)⁰`, and
  hexpr's one-orbital table is `√[S]` of the bra times the reduced element).

**Quasi-spin** [check, `check_shellops.py`; LeanFS `QuasiSpinOps`, `create_norm`, `annihilate_norm`].
`Q = ([γ] − v)/2`, `M_Q = (n − [γ])/2`. The quasi-spin does not enter the couplings between shells; a chain carries only
`S` and `Γ`. For fixed labels `(v S Γ τ | v′ S′ Γ′ τ′)` and different `n`:

- `⟨α‖a⁺‖α′⟩ = ⟨½ ½ Q′ M_Q′ | Q M_Q⟩ t` and `⟨α‖ã‖α′⟩ = ⟨½ −½ Q′ M_Q′ | Q M_Q⟩ t` with the same number `t`;
- if `(a⁺a⁺)^(κ k) ≠ 0`: `⟨CC⟩ = ⟨1 1 Q′ M_Q′ | Q M_Q⟩ u`, `⟨AA⟩ = ⟨1 −1 Q′ M_Q′ | Q M_Q⟩ u`,
  `⟨CA′⟩ = ⟨1 0 Q′ M_Q′ | Q M_Q⟩ u / √2`, where `CA′ = CA` except `CA′ = CA + √([γ]/2) = −(N − [γ])/√(2[γ])` for
  `(κ, k) = (A₁, 0)`;
- otherwise `(a⁺ã)^(κ k)` is a quasi-spin scalar: diagonal in `v` and the same for every `n`.

The program reads the table for every `n`; the relations are a test of the table and of the particle–hole symmetry.

**Holes and fractional parentage with multiplicity** (contract 1.23; relativistic stage step 3b) [Lean, `MShellHole`,
`MSysTriv`; check, `check_mshell_hole.py`]. For a system with multiplicity and `D = ℝ` (`MSys`) with a one-dimensional
channel `o` that `x ⊗ y` contains iff `y = x` (`MSysO`):

- `o` occurs **at most once** in any product. This is a theorem for every `MSys` (`MSys.uniq_of_finrank_one`: for two copies
  `p ≠ q` the two "snake" maps `X x → X x`, `X y → X y` built from them commute with the group, so they are real
  scalars, and their traces contradict the duality between them), not a property of the table;
- the invariant form `form_J` of a channel is unique up to a real number, nondegenerate, symmetric or antisymmetric
  (`form_unique`, `form_nondeg`, `form_symm`);
- the two ways to couple `v ∈ e`, `u ∈ J₀`, `w ∈ J` to `o` are related by a **real matrix over the copies**:
  `form_J(a^(e J₀ → J)_p(v ⊗ u) ⊗ w) = Σ_q κ(p, q) form_J₀(u ⊗ a^(e J → J₀)_q(v ⊗ w))` (`recouple`);
- with the cfp of the copy `p` of `e ⊗ J₀ → J`, `D.a_(J t) a⁺(v ⊗ D₀.b_(J₀ r) u) = Σ_p c_p(t, r) a_p(v ⊗ u)`, and the
  wedge products `P_J`, `P₀_J₀` of `k + 1` with `N − k − 1` and of `k` with `N − k` electrons,

  `Σ_p κ(p, q) (c_pᵀ P_J)(r, s) = (−1)^k (P₀_J₀ c′_q)(r, s)` for every copy `q` (`MSysO.cfp_hole`),

  in any conventions of the four spaces; for one copy it is `Sys.cfp_hole`. `J` occurs as often for `k` electrons as
  for `N − k` and every `P_J` is invertible (`terms_equal`, `pairMat_invertible`).

The tables `I`, `Ih` and the 13 double groups of section 14 item 1 are `MSysO`, alone and with spin (closed-shell channel
`(o, 0)`): `TabSys.<G>.msysO`, `TabSys.<G>.sysSpinO` (`MSysOTab`; the three finite facts `d o = 1`, `m x x o > 0`,
`m x y o > 0 → x = y` by `decide`). The check computes `c`, `c′`, `P`, `P₀`, `κ` from the maps in `I` (`h`, `g`) and
`O*` (`G3/2`): 35 identities, in 6 of them the first copy alone is wrong. The tables of operators of this document are
still only for groups without multiplicity.

**Certified tables** [Lean, `LeanFSOps`; `lake build LeanFSOps`]. For the 12 shells of dimension two (`π δ φ` of `C∞v`;
`e` of `C3v C4v D2d Td O`; `e₁ e₂` of `C6v`; `e′ e″` of `D3h`) the table `shellops_*` is proved, every element and every
zero: on **every** Fock space of the spin-orbitals of the shell, between the orthonormal states built from the certified
cfp (`TabSh*`), every component `(q, μ)` of every operator of the table has the matrix elements
`B^(κ Γ′ → Γ)[(q, γ′), γ] ⟨k μ S′ M′|S M⟩ R` with `R` the number of the table, zero where it lists none. The operators
are defined in Lean as in the table of operators above (`TabOps.Op`, `Ctx.opF`: `a⁺`, `ã`, the coupled product with the
couplings of the group table and the Clebsch–Gordan coefficients of Racah's formula); the theorem is `main` of
`TabOps<Group><Irrep>`, from the general `TabOps.Ctx.sound` and `TabOps.Ctx.we` (`LeanFS/TabOps.lean`). The kernel
checks the matrices of every product of a table as the sums of the products of the matrices of its factors, starting
from the creation matrices, and the Clebsch–Gordan coefficients against Racah's formula. About 70 seconds and 5 GB per
shell. Not certified: the shells of dimension three (`t₁ t₂` of `O`, `t₂` of `T_d`: 50 times as many elements; `t₁` of
`T_d` has no certified cfp). For `t₂` of `O` the same certificate took 3 hours and 30 GB, and six products of two pairs
ran out of time in the kernel; one of them alone took 33 minutes and 31 GB (2026-12-13). A certificate for these
shells would have to split the check of a product into ranges of rows; it has not been written, and the 33 shells of dimension one, whose values are those of `HexprRed`, `HexprOpsU`
[Lean] (above).

**Shells cut at `N` electrons** (contract 1.37, hexpr R39) [Lean, `SymCut`; check, `check_cut.py`]. A program may keep
only the states of a shell with `n ≤ N` (any `N`; for correlation shells `N = 2`) and build the products of the table above
from the elements of `a⁺` and `ã` between those states, by the product formula `⟨b|(X Y)^(κ k)|a⟩ = Σ_r U ⟨b|X|r⟩⟨r|Y|a⟩`
(section 23, item 3; section 22, item 5), the sum over the kept states `r` only.

1. *The elements are those of the whole shell.* Between states with `n_a, n_b ≤ N` every element of `CA`, `CC`, `AA`,
   `CCA = (CC)A`, `CAA = C(AA)` and `CCAA = (CC)(AA)`, every rank and every inner coupling, equals the element made on the
   whole shell. The state `r` of the sum has `n_a + Δn(Y)` electrons, and in these six products every state on the way has
   at most `max(n_a, n_b)` electrons (they are normal-ordered: the creation operators stand on the left). [Lean:
   `Cut.Tree.val_cut`: for a product tree with any weights `U` (any group, any coupling), if no state on the way from `a`
   has more than `N` electrons, the sums over the states with `n ≤ N` give the element of the whole shell, nested products
   included; `peak_six`: the six products never go above the larger of their two ends.] **This fails for products that
   are not normal-ordered**: `(ã a⁺)` passes through `n + 1` electrons (`peak_AC`). [check: `p`, `d` cut at 2 and 3, `f`:
   0 of 5,156 elements differ; `(ã a⁺)` differs in 586 of 709.]
2. *The CSFs and `H` are those of a CI space restricted by configuration.* The states of the cut shell are states of the
   whole shell, with the same labels and the same phases. A CSF (section 3) chooses one state of every shell, so the
   CSFs of the cut shell are exactly the CSFs of the whole shell whose shell has at most `N` electrons. A step of a matrix
   element (section 4) uses only the element of a shell between its bra state and its ket state, which item 1 gives. So
   the matrix of `H` (and of every operator of section 19) on the cut shell is the submatrix of the whole one on those
   CSFs. [Lean: `cut_word`: for a projector `P` with `P c = P c P` for the raising and `a P = P a P` for the lowering
   operators, a normal-ordered word between kept states is the word of the cut operators; `proj`, `proj_cre`,
   `proj_an`: the projector on the states whose occupations lie in a set closed downwards, so the same holds when
   several shells are cut, each at its own `N`, or the electrons of several shells together are bounded.]
3. *Not covered.* (a) Section 9 drops a shell only when it is closed in both CSFs; a cut shell is not closed (except `s`
   cut at 2). (b) Cutting the **holes** of a shell (at most `N` electrons missing) is not the same: `CA` then passes
   through `N + 1` holes, and the kept states are not closed downwards in the number of holes. *Cutting the holes*
   (contract 1.40, hexpr R32, M96): the elements of the six products between states with at most `N` holes are those
   of the whole shell when they are made from the states with **at most `N + 2` holes** (`N + 1` if `CCAA` is not made):
   on the way the six products go at most 0 (`CC`, `AA`), 1 (`CA`, `CCA`, `CAA`) or 2 (`CCAA`) electrons below the
   smaller of their two ends [Lean: `SymCore`: `Cut.Tree.val_cut_ge`, `trough_six`; check, `check_core.py` (c): `p`, `d`
   with `N = 1, 2`, 0 differ; from `N + 1` holes `CCAA` differs, from `N` holes `CA`, `CCA`, `CAA`, `CCAA`]. For the
   `s`, `p`, `d`, `f` shells the whole tables exist, so a program needs this only when it makes the products itself.
4. *Operators with a rank, and the blocks of `J`* (contract 1.39, hexpr R40). Item 2 holds for every operator of sections 19
   and 26: the one-electron operators of any rank (spin–orbit, `pso`, `fc`, `sd`), `H_SO2` and `H_SS`. Each component is a
   linear combination of normal-ordered words, with the integrals and the couplings as coefficients, so its matrix on the kept
   states is made from the cut operators [Lean: `cut_lin`], and inside a shell only the products of item 1 occur, with every
   rank and inner coupling. *The blocks of `J`* (section 26, item 4) on the CSFs of the cut shells are the submatrices of the
   whole ones, `J′ ≠ J` included: an element depends only on the labels `(L, S, J)` of its two terms and on the reduced element,
   and the states `|(L S) J M⟩` are made from the components of one CSF, so the change of basis commutes with the cut [Lean:
   `cut_basis`]. The eigenvalues of a block are the levels of the CI space restricted by configuration. *Not covered:* a
   product of two operators is not the product of their submatrices (`P O₁ O₂ P ≠ P O₁ P O₂ P`), so a sum over the states of
   the cut space, as in second-order properties, is that of the restricted CI, not that of the whole shells; and section 9
   (dropping closed shells) is for `H` only, so for the operators of sections 19 and 26 closed shells stay in the chains.
   [check, `check_cut_rank.py`: shells cut at two electrons, the reduced elements of tensor operators of every rank (one- and
   two-electron) from the cut tables and the chains against the determinants of the whole shells, `p d`, `s p f`, `p f`, `p g`,
   `s p p d`; the elements between the states of `J` (K = 0 and 1, `J′ ≠ J` included); the spectrum of a scalar on `p d` with
   three electrons from the blocks of `J` against the determinants with `n_p, n_d ≤ 2`. Controls: one sign of `a⁺`, the sign
   `(−1)^(L − S − L′ + S′)` in the form of `J`, and `P O O P ≠ P O P O P` for `O` moving an electron between `p` and `d`.]

## 3. CSFs

Shells `1 … N` in a fixed order. A CSF is a chain

`Φ = (α_N (α_(N−1) ( … (α_2 α_1)^(S₂ Γ₂) … ))^(S_(N−1) Γ_(N−1)))^(S Γ)`,

`Φ_1 = α_1`, `Φ_k = (α_k Φ_(k−1))^(S_k Γ_k)` with the coupling of section 1: the new shell on the left, in `B^(x y → z)`
the new shell is `x` and the shells below are `y`. So a CSF is the list of the shell states `α_k` and of the
intermediate couplings `(S_k, Γ_k)`; the components `(g, M)` are not part of it. (LeanFS `Sys.csf`, `DS`; `tower_phys`
for hexpr's CSFs.) `lfshell.couple` builds it on determinants; `check_shell_ham.csfs` lists the chains.

1. **Antisymmetry and norm.** The state is a polynomial of creation operators on the vacuum, so it is antisymmetric;
   there is no extra factor. The chains with a given number of electrons and `(S, Γ)` are **orthonormal** and their
   number is the multiplicity of `(S, Γ)` among the determinants, so they are a basis [check, `check_shell_ham.py` part C;
   Lean: `Sys.csf`, `csf_gram` for two parts of any kind, `tower_orthonormal` for any number of single orbitals with
   spin].
2. **Empty and closed shells.** An empty shell has the state `(0, 0, 0, A₁)`, a closed shell `(2[γ], 0, 0, A₁)`
   (the closed shell of real orbitals is always `A₁`, because it transforms by `det ρ(g)² = 1`; all 49 tables have it
   so. LeanFS `top_unique`: an invariant of the closed shell is unique up to a real factor). Both leave `(S_k, Γ_k)`
   unchanged, and the CSF is the closed shell's creation operators times the CSF of the other shells with the same
   couplings, **without a sign** [check, `check_shell_rules.py` part 2]. An empty shell can be dropped from the chain.
   For a closed shell see section 9.
3. **Components.** For a scalar operator (rank `(A₁, 0)`), `⟨Ψ g M| H |Φ g′ M′⟩ = δ_gg′ δ_MM′ ⟨Ψ‖H‖Φ⟩`: the matrix
   element does not depend on the component and equals the reduced element (section 1, `B^(A₁ x → x) = 1`).
4. **Two neighbouring shells in the other order** [check, `check_shell_rules.py` part 3]. With `F` the 6-Γ
   (`"six"` of the table, `lfshell.six_entry(tab, a, b, c, d, e, f)` = the entry `[e, f]` of the block `a b c → d`),

   `(a (b Φ)^X)^Y = (−1)^(n_a n_b) Σ_X′ u_space u_spin (b (a Φ)^X′)^Y`,
   `u = s(b, Φ, X) s(b, X′, Y) F(a, Φ, b; Y)[X′, X]`

   (`u_space` with the irreps, `u_spin` with the spins; `n_a`, `n_b` the numbers of electrons of the two shell states).

## 4. The factor of one step

Let `Θ_k = (h_k Θ_(k−1))^(θ_k)` be an operator built shell by shell: `h_k` an operator of the shell `k` (section 2),
`θ_k = (κ, k)` its coupling with the operator `Θ_(k−1)` of the shells below; `Θ_1 = h_1`. Between
`Ψ_k = (g_k Ψ_(k−1))` and `Φ_k = (f_k Φ_(k−1))`:

`⟨Ψ_k‖Θ_k‖Φ_k⟩ = (−1)^(p(Θ_(k−1)) · n(f_k)) · N_space · N_spin · ⟨g_k‖h_k‖f_k⟩ · ⟨Ψ_(k−1)‖Θ_(k−1)‖Φ_(k−1)⟩`

[Lean: `orb_step`, `orb_step_real`, `nine_op`; `nine_sys_outer`, `nine_outer` for space × spin; `red_step`, `tower_red`
for the induction; `shell_tower_red` for any sequence of different shells. Check: `check_shell_step.py`, 900 random steps in `C1`, `C∞v`, `C3v` (and `O`, `D∞h` with `--full`).]

**With multiplicity and complex irreps** (contract 1.22; hexpr R7, relativistic stage step 3). Every coupling carries
a copy label: `ta` for `h_k ⊗ f_k → g_k`, `tb` for `Θ_(k−1) ⊗ Φ_(k−1) → Ψ_(k−1)`, `s` for the operator
`h_k ⊗ Θ_(k−1) → θ_k`, `tk` for the ket `f_k ⊗ Φ_(k−1) → Φ_k`, `t′` for the bra `g_k ⊗ Ψ_(k−1) → Ψ_k`, and the
reduced elements carry the copy of their Wigner–Eckart coupling (`top` for `θ_k ⊗ Φ_k → Ψ_k`). Then

`⟨Ψ_k‖Θ_k‖Φ_k⟩_top = (−1)^(p(Θ_(k−1)) · n(f_k)) · Σ_ta Σ_tb N(ta, tb) · ⟨g_k‖h_k‖f_k⟩_ta · ⟨Ψ_(k−1)‖Θ_(k−1)‖Φ_(k−1)⟩_tb`,

`N(ta, tb)` the entry `[(θ_k s, Φ_k tk, top), (g_k ta, Ψ_(k−1) tb, t′)]` of the 9-Γ with these copies (`lftab`
"nine" with copy labels; `lfshell.nine_entry(..., r, s)`). Without multiplicity the sums have one term and this is the
formula above. For a group with complex irreps (each irrep of a pair a shell of its own, no time reversal inside the
group, `D = ℂ`) the same holds with complex numbers, and `N` is the **complex conjugate** of the entry of the table's 9-Γ
(`lftab.nine_block`, "nine": `tr(L† R)/dim`, `L` the coupling of the row; `N` has `L` as it is and `R̄`: `lfshell.nine_entry` gives it); for `D = ℝ` (real irreps, `I`, `Ih`, and the double groups whose
irreps all have a time-reversal matrix, in the real form of their couplings) every `N` is real, and so is the factor
when the reduced elements of the shells are. In a double group the spin is inside the irreps and there is one factor
`N`; with a spin factor (`G × SU(2)`) the spin part has no multiplicity. The special cases of item 5 are the general
formula with `1` for the untouched shells; with multiplicity use the general formula (the 6-Γ forms of item 5 are
stated without copies). [Lean: `CMSys.red_coup` (Wigner–Eckart as a sum over copies), `CMSys.orb_step`,
`CMSys.red_step`, `CMSys.shell_tower_red` for any `CMSys`; for an `MSys` through `MSys.toC`, real:
`MSys.conj_nineC`, `MSys.stepVal_real`, `MSys.hTowerVal_real`; one copy: `Sys.stepVal_toC`; the conjugate system by
time reversal has the complex conjugate 9-Γ: `CMSys.nineC_conjS`; the tables with spin as an `MSys`:
`TabSys.I.sysSpin`, `TabSys.Ih.sysSpin`, `TabSys.<G>Star.sysSpin` (`MSys.outer`). Check: `check_mshell_step.py`,
427 steps in `T`, `C3`, `I`, `O*`, `T*` against a direct computation; in 78 of them the first copies alone are wrong.]

1. **The sign.** `p(Θ_(k−1))` is the number of creation and annihilation operators in the operator of the shells
   **below** `k` (mod 2); `n(f_k)` is the number of electrons of the **ket's** state of the shell `k`.
2. **The 9-Γ.** `N` is the entry `[(θ_k, Φ_k), (g_k, Ψ_(k−1))]` of the 9-Γ that changes

   `((h_k Θ_(k−1))^θ_k (f_k Φ_(k−1))^Φ_k)^Ψ_k` into `((h_k f_k)^g_k (Θ_(k−1) Φ_(k−1))^Ψ_(k−1))^Ψ_k`.

   With `lftab.nine_block(dim, labels, cg, a, b, c, d, g)`: `a = h_k`, `b = Θ_(k−1)`, `c = f_k`, `d = Φ_(k−1)`,
   `g = Ψ_k`; the row is the `left` entry `(e, f) = (θ_k, Φ_k)`, the column the `right` entry `(h, k) = (g_k, Ψ_(k−1))`.
   A single entry: `lfshell.nine_entry(tab, a, b, c, d, g, e, f, h, k)`. There is **no** further square root of
   dimensions in space: `N_space` is the entry of the unitary matrix. For the spins the same entry with the
   Condon–Shortley couplings is

   `N_spin = √([θ_k][S_Φk][S_gk][S_Ψ(k−1)]) {9j}` with the rows `(k_h, k_Θ, θ_k)`, `(S_f, S_Φ(k−1), S_Φk)`,
   `(S_g, S_Ψ(k−1), S_Ψk)` [Lean `nineU_ninej`; check, `check_shell_rules.py` part 1].
3. **The reduced element of the shell** `⟨g_k‖h_k‖f_k⟩` is the number of `shellops_*.json`, as it stands.
4. **The order of the coupling**: the new shell is the left factor `x` of `B^(x y → z)`, for the states and for the
   operators.
5. **Special cases** [check, `check_shell_rules.py` part 1], for space and spin alike, `1` the trivial label:
   - `Θ_(k−1) = 1` (the shell `k` is the lowest one the operator touches; then `Ψ_(k−1) = Φ_(k−1)`):
     `N = F(h_k, f_k, Φ_(k−1); Ψ_k)[g_k, Φ_k]`, one 6-Γ.
   - `h_k = 1`, `θ_k = θ_(k−1)` (the operator passes the shell; then `g_k = f_k`):
     `N = s(f_k, Φ_(k−1), Φ_k) s(f_k, Ψ_(k−1), Ψ_k) F(Θ_(k−1), Φ_(k−1), f_k; Ψ_k)[Ψ_(k−1), Φ_k]`, one 6-Γ and two exchange
     signs. The sign `(−1)^(p n(f_k))` of item 1 stays.
   - **The spins with a 6j symbol.** With `F(a, b, c; d)[e, f] = (−1)^(a+b+c+d) √([e][f]) {a b e; c d f}` the first two
     cases are

     `Θ_(k−1) = 1`: `N_spin = (−1)^(k_h + S_f + S_Φ(k−1) + S_Ψk) √([S_gk][S_Φk]) {k_h S_f S_gk; S_Φ(k−1) S_Ψk S_Φk}`,

     `h_k = 1`: `N_spin = (−1)^(k_Θ + S_f + S_Φk + S_Ψ(k−1)) √([S_Ψ(k−1)][S_Φk]) {k_Θ S_Φ(k−1) S_Ψ(k−1); S_f S_Ψk S_Φk}`.

     The exponents are integers. The second line contains the two exchange signs already; the fermion sign of item 1
     is not in it. [Lean for the 6-Γ itself: `xL_sixj`, `recL_sixj`; check for both lines, 400 cases each]
   - both `1` (shells below the lowest touched one, and, for a scalar operator, shells above the highest touched
     one): `N = δ`, the factor is 1 and the shell state and the couplings of bra and ket must be equal.
6. `L_k` depends only on the shell `k` (its irrep and the two states), the couplings `Φ_(k−1), Φ_k, Ψ_(k−1), Ψ_k`,
   the ranks `h_k, θ_(k−1), θ_k` and the parity `p(Θ_(k−1))`, not on the other shells. It can be memoized on these.

The reduced element of the whole chain is the product of the factors, `⟨Ψ‖Θ_N‖Φ⟩ = ∏_k L_k`, with `L_1 = ⟨g_1‖h_1‖f_1⟩`.
The general formula of this section with `1` for the untouched shells gives all special cases
(`check_shell_ham.chain_reduced` does exactly that).

**Example** (`check_shell_step.py`, printed): `C∞v`, shells `σ` (1) and `π` (2),
`⟨σ π³ ³Π‖(a⁺_π ã_σ)^(Π 0)‖σ² π² ³Σ⁻⟩ = (+1)(1)(1/√3)(−√(3/2))(−1) = 1/√2`, and for the two-electron chain
`(((a⁺a⁺)^(Δ 0) ã)_π^(Π ½) ã_σ)^(Π 0)` the factors `(+1)(1)(1/√3)(−√3)(−1) = 1`; both equal the determinants.

## 5. The Hamiltonian and the reduced integrals

`H = Σ h_pq E_pq + ½ Σ (pq|rs) a⁺_pσ a⁺_rτ a_sτ a_qσ` over real orbitals. For shells `a, b, c, d` with the orbitals
`a_i` and so on [check, `check_shell_ham.py` part A, random integrals averaged over the group]:

- **One-electron.** `h(a_i, d_l) = h(a, d) δ_il` if `γ_a = γ_d`, zero otherwise. The orbitals are real and the operator is
  Hermitian, so `h(a, d) = h(d, a)`.
- **Two-electron.** One independent number for every `κ` in both `γ_a ⊗ γ_b` and `γ_c ⊗ γ_d`:

  `X^κ(ab; cd) = (1/[κ]) Σ_(ijkl, q) B^(γa γb → κ)[(i,j), q] B^(γc γd → κ)[(k,l), q] (a_i b_j | c_k d_l)`,
  `(a_i b_j | c_k d_l) = Σ_κ X^κ(ab; cd) Σ_q B^(γa γb → κ)[(i,j), q] B^(γc γd → κ)[(k,l), q]`.

  The integrals between different `κ` vanish. `X^κ(ab; cd) = X^κ(cd; ab)`, `X^κ(ba; cd) = s(γa, γb, κ) X^κ(ab; cd)`,
  so `X^κ(aa; cd) = 0` for an antisymmetric `κ`.
- **The operator.** With the products taken in the written order,

  `H = − Σ_(a d) √(2[γa]) h(a, d) (a⁺_a ã_d)^(A₁ 0) + Σ_(a b c d) Σ_κ √[κ] X^κ(ab; cd) Z^κ(a, c, d, b)`,

  `Z^κ(a, c, d, b)` = the product `a⁺_a a⁺_c ã_d ã_b` coupled as `((a⁺_a ã_b)^(κ 0) (a⁺_c ã_d)^(κ 0))^(A₁ 0)`:
  the coupling pairs the first with the fourth and the second with the third operator, the order of the operators is
  normal. The sums run over all ordered shells, coinciding or not. In this form there is **no** one-electron
  correction and no special case for coinciding shells. (The form with `(a⁺_a ã_b)^(κ 0) (a⁺_c ã_d)^(κ 0)` as a product
  in that order differs from it by the one-electron term `½ Σ k(a, d) √(2[γa]) (a⁺_a ã_d)^(A₁ 0)`,
  `k(a, d) = Σ_b Σ_κ s(γa, γb, κ) ([κ]/[γa]) X^κ(ab; bd)`; it needs products `ã a⁺` inside a shell and is not used.)

For `C1` there is one `κ` and `X(ab; cd) = (ab|cd)`.

## 6. Chains: the Hamiltonian as a sum of operators built shell by shell

[Lean: `uncoupled_expand`, `cprod_assoc`, `cprod_nine`, `cprod_swap` (recoupling of coupled products),
`orbProd_comp` (the fermion sign). Check: `check_shell_ham.py` parts B and C.]

Sort the four operators of `Z^κ(a, c, d, b)` by shell, the highest shell first, keeping the written order inside a
shell. Only operators of different shells pass each other, so this costs the sign `ε` of the permutation and nothing
else. Inside one shell the operators then stand in one of the orders `C`, `A`, `CA`, `CC`, `AA`, `CCA`, `CAA`,
`CCAA`, the operators of section 2 (this is why the normal order is used). Then

`Z^κ(a, c, d, b) = ε Σ_λ w_space(λ) w_spin(λ) (h_top (h_next ( … h_lowest)))_λ`,

the sum over the labels `λ` of the tree on the right (the inner labels of each shell's operator and the `θ_k` of the
chain), `w` the **overlap of the two coupling trees** of the four factors (the source tree `((0 3)^κ (1 2)^κ)^A₁` and the
chain), computed from the couplings: `lfshell.tree_overlap(table, chain_tree, source_tree, labels)`. In space the
table is the group, in spin `SU(2)`; the two overlaps are independent.

- **The chains of one case are an orthonormal basis.** For fixed `a, b, c, d, κ` the trees of the chain shape with all
  allowed labels `λ` and the root `(A₁, 0)` are an orthonormal basis of the invariants in the product of the four
  factors, and the source tree is a unit vector there. So `Σ_λ w_space(λ)² = 1` and `Σ_λ w_spin(λ)² = 1`, each sum
  over **all** labels, also those whose operator `CC` or `AA` vanishes (last item below) [check: parts B and D, every
  case, and the spin numbers of the file].
- **The cases**: `tables/lf/chain_patterns.json`. The 75 ways in which `a, b, c, d` can coincide and be ordered
  (and the 3 ways for the one-electron operator), each with the order, `ε`, the operators of each shell, the shape of
  the tree, and all **spin** overlaps as exact numbers (128 trees). They do not depend on the group
  [check: part B, the file itself against determinants in `C1`].
- **The spin numbers are certified** [Lean, `TabChainSpin.main`, `TabChain.case_sound`; `LeanFSOps`]. For every case
  (75 + 3), the trees of the file are all the trees of its shape with root spin `0` (`TabChain.rootLabs`; 153 trees,
  the 22 not in the file have overlap `0`), and the overlap `x` of each with the source tree `((0 3)⁰ (1 2)⁰)⁰`
  (`(0 1)⁰` for one electron) has `x |x|` equal to `value_ssq`. The trees are coupled with the Clebsch–Gordan
  coefficients of Racah's formula (`RacahGeneral.cg`, Condon–Shortley) on the `2ⁿ` states of the spins `½`
  (`TabChain.ST.ten`, `ov`); the kernel computes the overlaps in `ℤ[√2, √3, √5, i]` from a table of coefficients that it
  checks against Racah's formula. About 25 seconds and 5 GB. The space numbers depend on the group and are not in the
  file [check: `check_lean_chain`].
- The **space** overlap depends on the group and on the irreps; it is a product of couplings of the table contracted
  over the four factors (dimensions at most 3), and can be memoized on the labels. For `O(3)` (atoms) it has a closed
  form with at most two 6j or one 9j, without a sum over components (section 24, item 6). It can also be written with 6-Γ and
  exchange signs by moving through the trees, but the direct overlap is simpler and is what was checked
  [check: part B, all 75 cases in `C∞v` and `C3v`].
- A term whose chain contains an operator that vanishes (wrong exchange symmetry of `CC` or `AA`) is dropped.

**A matrix element**, all together [check: part C, 1661 pairs of CSFs in `C1`, `C∞v`, `C3v`, `O`, every one against
the determinants]: `⟨Ψ|H|Φ⟩` is the sum over the terms of `H` (section 5), over the chains of each term (this section),
of the coefficient times `∏_k L_k` (section 4), with the shells the chain does not touch carried as `h_k = 1`.

## 7. Zero rules

1. `H` moves at most two electrons: if `Σ_k |n_k(Ψ) − n_k(Φ)| > 4`, or some `|n_k(Ψ) − n_k(Φ)| > 2`, the element is zero.
2. A term `Z^κ(a, c, d, b)` changes the occupations by `+1` at `a` and `c`, `−1` at `b` and `d`. So the difference
   `Δn` selects the terms: `Δn = 0`: `{a, c} = {b, d}` as multisets; one electron moved from `q` to `p`:
   `{a, c} = {p, x}`, `{b, d} = {q, x}` for every shell `x`; two electrons moved: `{a, c}` and `{b, d}` are fixed.
3. From the chain (section 4, item 5), for a chain that touches the shells from `k_min` to `k_max`: below `k_min` the
   shell states and the couplings of bra and ket are equal; an untouched shell has `g_k = f_k`; at and above `k_max`
   the couplings are equal, above `k_max` the shell states too. Hence: let `D` be the shells whose states differ and
   `J` the levels `j` with `(S_j, Γ_j)` different. A chain must touch all of `D`, a shell `≤ min J` and a shell
   `> max J`, with at most four operators (a touched shell with `Δn = 0` takes two). If no such set of shells exists
   the element is zero. `check_shell_rules.certainly_zero` is this rule [check, part 4: never wrong on 10 051 pairs;
   it finds all zero pairs in the `C∞v` example and 99 % in `C1`; in `C3v` 58 %, the rest vanish by the triangle
   conditions of the individual factors].
4. Each factor vanishes unless its couplings exist (`Ψ_k ∈ θ_k ⊗ Φ_k`, `g_k ∈ h_k ⊗ f_k`, …) and the element of the shell
   table is listed (LeanFS `red_zero`).

The CSFs that interact with a reference (the first-order interacting space), and a sharper test on the labels: section 18.

## 8. Independence of the orbitals

Every quantity of sections 4 and 6 is a function of labels: the irreps of the shells, the shell states, the couplings,
the ranks, and the pattern in which the shells of the operator coincide and are ordered among the shells of the two
CSFs. The orbitals enter only through the integrals `h(a, d)`, `X^κ(ab; cd)`. This is a theorem (contract 1.38, hexpr
R32), with a weaker condition than the order of all shells:

> Call a shell of a CSF **open** if it is neither empty nor closed (a closed shell with holes is open). Let a renaming
> `π` of the shells be injective, keep the irreps, and keep the order of the open shells of the bra and, **separately**,
> the order of the open shells of the ket. Then every coefficient of the renamed pair, of every operator and every
> component, is the coefficient of the pair with the integral labels renamed (and brought to their representative with
> the sign of section 5).

- The open shells of the bra only and those of the ket only may change their order relative to each other.
- Closed and empty shells may go anywhere: a closed shell is an even product of creation operators and passes the
  others without a sign (section 3, item 2; section 9 for what it contributes when the operator touches it).
- The group, the coupling of the spins and the kind of operator do not enter: the proof uses the anticommutation
  relations only. So it holds for the operators with a rank of section 19 as well, component by component.

[Lean, `LeanFSOps`: `SymChain.coef_rename_sorted` (the CSFs as chains of steps, one per shell, sorted by shell, the
closed shells dropped by `drop_neutral` in any order, `prodN_perm`), `SymOp.coef_label_sorted` (the coefficient of every
integral label moves with the label), `SymFock.me_ren` (a matrix element under an injection of the orbitals). That the
CSFs of section 3 are such chains is read off the definitions. check, `check_symbolic.py`: `C1`, `C3v`, `O`, `C∞v`,
1,344 pairs with the order of all open shells kept and 448 with it kept for bra and ket separately only, 0 differ; the
order broken, or the sign of section 5 left out, differ (controls); operators with a rank, 413 + 137 elements.]

A shell that is occupied (and equal) in bra and ket but not touched is **not** neutral if it is open: it contributes the
factor of section 4, item 5 (a 6-Γ, two exchange signs and the fermion sign), so it is one of the open shells of both.
If the order of the shells changes, the CSFs change by section 3, item 4. Section 27 gives the patterns of pairs, the
number of symbolic shells and the lists of Liu and Yoshimine.

## 9. Closed shells

Let the shells `c ∈ K` be closed in both CSFs, and `Ψ°`, `Φ°` the CSFs with these shells dropped from the chains
(same couplings). Then [check, `check_shell_rules.py` part 5]

`⟨Ψ|H|Φ⟩ = δ_ΨΦ E_core + ⟨Ψ°|H_eff|Φ°⟩`,

`H_eff` the Hamiltonian of the other shells with the same `X^κ` and

`h_eff(a, b) = h(a, b) + Σ_(c∈K) [ 2 √([c]/[a]) X^A₁(ab; cc) − Σ_κ s(γa, γc, κ) ([κ]/[a]) X^κ(ac; cb) ]`,

`E_core = Σ_(c∈K) [ 2[c] h(c, c) + 2[c] X^A₁(cc; cc) − Σ_κ sym(κ) [κ] X^κ(cc; cc) ]`
`      + Σ_(c<c′∈K) [ 4 √([c][c′]) X^A₁(cc; c′c′) − 2 Σ_κ s(γc, γc′, κ) [κ] X^κ(cc′; c′c) ]`

(`[c] = [γ_c]`, `sym(κ) = s(γc, γc, κ)`). In `C1`: `2(ab|cc) − (ac|cb)`. The only condition is that the shell is
closed in both CSFs; there is no sign. Relative to the determinant `∏_i a⁺_(i↑) ∏_i a⁺_(i↓)` in the order of section 1
the closed shell state of the tables is `∏_i a⁺_(i↑) a⁺_(i↓)`, that is `(−1)^([γ]([γ]−1)/2)` times it.

*For spin-orbitals this is a theorem* (contract 1.40) [Lean, `SymCore`]: for a core `K` of spin-orbitals filled on two
states `x`, `y` without them, `⟨K x|K y⟩ = ⟨x|y⟩` (`kw_inner`), the contractions of `a⁺_a a_b` and `a⁺_a a⁺_c a_d a_b`
with the core (`core_one`, `core_two`), and for `H = Σ h(a, b) a⁺_a a_b + ½ Σ V(a, b, c, d) a⁺_a a⁺_c a_d a_b` with any
`h`, `V` (`V(a, b, c, d) = V(c, d, a, b)`): `⟨K x|H|K y⟩ = ⟨x|H_eff|y⟩ + E_core ⟨x|y⟩`, `h_eff(a, b) = h(a, b) +
Σ_(k∈K) (V(a, b, k, k) − V(a, k, k, b))`, `E_core = Σ_k h(k, k) + ½ Σ_(k, m∈K) (V(k, k, m, m) − V(k, m, m, k))` (`core_ham`;
`x` and `y` need not be the same CSF). The closed steps of a chain are such a core, with a phase that is the same in bra and
ket (`ev_core`, `posAlg_WT`). The form above with `[κ]/[γ]` (shells with an irrep) is checked, not proved.

*Without a sum over the core for every pair* (contract 1.40) [check, `check_core.py` (d)]. `K` depends on the pair. With
`h^I`, `E^I` the formulas above for **all** internal shells closed, and `P` the internal shells that occur in the pair,
`h_eff(a, b) = h^I(a, b) − Σ_(c∈P) [the term of c in h_eff]` and `E_core = E^I − E_P[h_eff]`, `E_P[h_eff]` the formula of
`E_core` over the shells `P` with `h_eff` in place of `h`.

## 10. Adjoints

The adjoint tensor of `T^(κ k)` is `T̃_(q μ) = (−1)^(k − μ) (T_(q, −μ))†`; `ã` is the adjoint of `a⁺`. Then
[check, `check_shell_rules.py` part 6; Lean `adj_red`, `lamAdj_mu`, `adj_red_su2`, `cprod_adj`, `cprod_adj_su2`]

`⟨Φ‖T̃‖Ψ⟩ = η(κ; Γ_Φ, Γ_Ψ) √([Γ_Ψ]/[Γ_Φ]) · (−1)^(2k) (−1)^(k + S_Ψ − S_Φ) √([S_Ψ]/[S_Φ]) · ⟨Ψ‖T‖Φ⟩`,

`η(κ; x, y) = ±1` defined by `B^(κ y → x)[(q, g), g′] = η √([x]/[y]) B^(κ x → y)[(q, g′), g]` (from the table:
`check_shell_rules.bend_sign`), and

`((A B)^(κ k))~ = s(κ_A, κ_B, κ) (−1)^(k_A + k_B − k) (B̃ Ã)^(κ k)`.

So the shell table needs only half of its entries (`C` ↔ `A`, `CC` ↔ `AA`, `CCA` ↔ `CAA`), and a chain and its adjoint
are related factor by factor. For the Hamiltonian itself `⟨Ψ|H|Φ⟩ = ⟨Φ|H|Ψ⟩`; all numbers are real.

## 11. Linear molecules

**Every `Λ` in closed form** (`tools/lflinear.py`; [check, `check_linear_closed.py`]). The basis of `Λ > 0` is
`(c, s) = (cos Λφ, sin Λφ)`; `Σ⁻` is odd under the reflections. With `r = 1/√2` and `a, b > 0`:

| Coupling | Vectors of the target |
|---|---|
| `Σ⁺ ⊗ y → y`, `x ⊗ Σ⁺ → x` | the identity |
| `Σ⁻ ⊗ Σ⁻ → Σ⁺` | `1` |
| `Σ⁻ ⊗ b → b`, `a ⊗ Σ⁻ → a` | `c = σ s`, `s = −σ c` |
| `a ⊗ b → a + b` | `c = r (cc − ss)`, `s = r (cs + sc)` |
| `a ⊗ b → a − b`, `a > b` | `c = r (cc + ss)`, `s = r (sc − cs)` |
| `a ⊗ b → b − a`, `a < b` | `c = r (cc + ss)`, `s = r (cs − sc)` |
| `a ⊗ a → Σ⁺`, `Σ⁻` | `r (cc + ss)`, `r (cs − sc)` |

These are **equal, entry by entry**, to all 136 couplings of `Cinfv.json`; they intertwine the continuous group and
are isometric and complete for every `Λ` (tested to `Λ = 40`). The 6-Γ and 9-Γ for any `Λ` follow by the finite
contractions `lfshell.six_entry`, `lfshell.nine_entry` with `lflinear.Linear()` as the table (dimensions at most 2):
all 352 6-Γ blocks of the table are reproduced, and beyond the table the 6-Γ is orthogonal, satisfies the pentagon, and
has only the values `0, ±½, ±1/√2, ±1`. `D∞h`: `lflinear.Linear(inversion=True)`, the same numbers with the parities
multiplied (LeanFS `ParNine`). Intermediate `Λ` are not bounded: `δ²` has `Γ` (`Λ = 4`), and with a `π` electron `Λ = 5`.

**The truncation of the table.** `Cinfv.json` represents `C∞v` by `C₂₅ᵥ`. `C₂₅ᵥ` first differs from `C∞v` at
`Λ + Λ′ = 13` (`E_a ⊗ E_b` contains `E_(25−a−b)` instead of `E_(a+b)`). The table lists `Λ ≤ 8`, so every coupling it
lists is a coupling of `C∞v`; it lacks those with `Λ(z) > 8`, and its 6-Γ stop at `Λ ≤ 4` because a block needs all
intermediate `Λ ≤ 8`.

**`D∞h`, and every group `G × C_i`.** The CSFs of `D∞h` are the CSFs of `C∞v` with a parity written to every label:
`p(γ)^n` for a shell state, the product of these from the shell 1 to `k` for `Γ_k`. The 6-Γ, the 9-Γ and the exchange
signs do not depend on the parities [Lean: `par_isRecL`, `par_nine`, `par_isSwap`], nor do the shell tables
(section 2), so **every coefficient is that of `C∞v`**. What the parity adds are zeros: `h(a, d) = 0` unless
`p_a = p_d`; `X^κ(ab; cd) = 0` unless `p_a p_b = p_c p_d`, and `κ` has this parity; matrix elements between a `g` and
a `u` CSF are zero. A program may therefore work with the labels of `C∞v`, keep the parity of each shell, and choose
the CSFs with the wanted product of parities. [check, `check_shell_ham.py` part D: `D∞h` with `σ_g π_u σ_u π_g`,
400 pairs of CSFs against determinants, and 545 pairs against `C∞v` with the same integrals]

**Real and complex orbitals** [check, `check_shell_rules.py` part 7]. Let `e_± = (c ± i s)/√2` (`∝ e^(±iΛφ)`) for every
`Λ > 0`, the same gauge at every level. Then

- the couplings become additive in `m = ±Λ` with the coefficient 1: `e_m ⊗ e_m′ → e_(m+m′)`; for `m + m′ = 0`:
  `Σ⁺ = (e₊e₋ + e₋e₊)/√2`, `Σ⁻ = i (e₊e₋ − e₋e₊)/√2`; and `Σ⁻ ⊗ e_± = ∓i e_±`. (LeanFS `LinSix` works in this basis.)
- The components `(|c⟩ ± i|s⟩)/√2` of a CSF with `Λ > 0` are eigenvectors of `L_z` with `±Λ`; `Σ⁺` and `Σ⁻` have
  `L_z = 0` and are even and odd under `σ_v`. `σ_v` and the time reversal both exchange `e₊` and `e₋`.
- The CSFs and the matrix elements of a scalar operator are the same; only the basis inside each multiplet changes.
- The integrals over complex orbitals (bilinear, no conjugation: `(e_m1 e_m2 | e_m3 e_m4)`) vanish unless
  `m1 + m2 + m3 + m4 = 0`, and for `m1 + m2 ≠ 0` they are `X^|m1+m2|(ab; cd)`: the reduced integral **is** the complex
  integral. For `m1 + m2 = 0`: `(e₊e₋|e₊e₋) = (X^Σ⁺ − X^Σ⁻)/2`, `(e₊e₋|e₋e₊) = (X^Σ⁺ + X^Σ⁻)/2`; with a pair of `σ`
  orbitals `X^Σ⁺` (both pairs) or `X^Σ⁺/√2` (one pair). With the conjugate on the first function of each pair,
  `[ā_m1 b_m2 | c̄_m3 d_m4] = (e_(−m1) e_m2 | e_(−m3) e_m4)`.

## 12. Not covered

- **Multiplicity** (`T`, `T_h`, `I`, `I_h`, the double groups). The factor of one step and the chain with copy labels
  are proved (section 4, contract 1.22). The tables of operators of a shell and of chains of this document were made
  only for groups without multiplicity (`gen_shellops.py` asserts it). Holes and CFP with multiplicity are proved
  (section 2, contract 1.23).
- **Atomic shells `jⁿ`** (jj coupling). The theorems are stated in section 22 (contract 1.24); the tables of
  operators of the `j` shells `j ≤ 9/2` are in the contract (section 22, item 5; certified; for `9/2` the products of at
  most two). Larger `j`: no table, but closed formulas up to two electrons and a recursion (section 22, items 6, 7).
- **Complex irreps** (cyclic groups, `T`, `T_h`, the double groups with pairs). Each irrep of a pair is a shell of its
  own (`CMSys`, complex numbers, section 4); the conjugate shell has the conjugate 9-Γ (`CMSys.nineC_conjS`). A pair of
  conjugate irreps taken as one real two-dimensional shell is irreducible over the reals but its commutant is `ℂ`, so
  it is not a system of the kind used here; with time reversal it is a Kramers pair of type (c), relativistic stage,
  step 7.
- **Two-electron operators with a rank** (two-electron spin–orbit, spin–spin) are covered: section 19, item 5, with their
  reduced integrals, and for atoms section 26, items 5 and 6.
- **Subduction** to subgroups with the gauge matrices for the groups that are not linear (`O_h ⊃ D4h ⊃ D2h`). The
  orbitals themselves do not need it (section 16).
- **Kernel certificates** of `shellops_*.json` of the shells of dimension three (section 2), and a Lean statement of
  sections 5 and 6 in the convention of the tables (section 14). The product over a sequence of different shells is
  proved (`shell_tower_red`); a `Sys` is built from a certified group table with real irreps, alone and with spin, for 23
  groups (`TabSys.<G>.sys`, `TabSys.<G>.sysSpin`), with multiplicity for `I`, `Ih` as an `MSys` (`TabSys.<G>.msys`),
  for 13 double groups whose irreps all have a time-reversal matrix as an `MSys` (`TabSys.<G>Star.msys`), and for 28
  groups with complex pairs as a `CMSys` without time reversal and its conjugate (`TabSys.<G>.cmsys`, `cmsysT`); the
  groups of the other certificates are not yet; the shell theorems with multiplicity are written for one step and
  chains (section 4) and for holes and CFP (section 2, `MSysO.cfp_hole`).

## 13. Test numbers

`tables/lf/csfme_<group>_<irreps>.json` (`tools/gen_csfme.py`): for small examples, all CSFs of some `(n, Γ, S)` and,
for every pair of them, the coefficient of every reduced integral in `⟨Ψ|H|Φ⟩`. A program can compare its result for
one pair of CSFs number by number, without running any script of LeanFS. All indices count from 0, the shell 0 is the
lowest.

| File | Shells (lowest first) | `(n, Γ, 2S)` | CSFs | Pairs | not zero | Coefficients |
|---|---|---|---|---|---|---|
| `csfme_Cinfv_Sigma+_Pi` | `σ π` | `(3, Π, 1) (4, Σ⁺, 0) (4, Σ⁻, 2) (4, Δ, 0)` | 6 | 10 | 10 | 35 |
| `csfme_Cinfv_Sigma+_Pi_Delta` | `σ π δ` | `(3, Π, 1) (4, Σ⁻, 2)` | 11 | 61 | 55 | 150 |
| `csfme_Cinfv_Sigma+_Pi_Sigma+_Pi` | `σ π σ π` | `(3, Π, 1) (4, Σ⁺, 0) (4, Σ⁻, 2) (4, Δ, 0)` | 65 | 1065 | 781 | 2337 |
| `csfme_C1_A_A_A` | three orbitals | `(3, A, 1) (3, A, 3) (2, A, 0) (4, A, 0) (4, A, 2)` | 24 | 146 | 146 | 459 |
| `csfme_C3v_E_A1_E` | `e a₁ e` | `(3, E, 1) (4, A₁, 0) (4, A₂, 2)` | 35 | 421 | 347 | 966 |
| `csfme_O_T2_E` | `t₂ e` | `(3, T₁, 1) (2, A₁, 0)` | 7 | 29 | 27 | 69 |

The fields are described in `"convention"` of each file. In short:

- **A CSF** is a list with one entry per shell, `[[n, v, 2S, Γ, τ], Γ_k, 2S_k]`: the shell state, with the labels of
  `"bra"` and `"ket"` in `shellops_*.json`, and the coupling of the shells `0 … k` (section 3).
- **A pair** `{"bra", "ket", "h", "X", "H"}`: `"h"` has the rows `[a, d, value, value_ssq]`, `"X"` the rows
  `[a, b, c, d, κ, value, value_ssq]`, and `⟨Ψ|H|Φ⟩ = Σ value · h(a, d) + Σ value · X^κ(ab; cd)`.
- **One label for each integral.** The reduced integrals are not independent (section 5): `h(a, d) = h(d, a)`,
  `X^κ(ab; cd) = X^κ(cd; ab)`, `X^κ(ba; cd) = s(γa, γb, κ) X^κ(ab; cd)`. The coefficients are those after every label is
  brought to `a ≥ d`, and `a ≥ b`, `c ≥ d`, `(a, b) ≥ (c, d)` in lexicographic order, **with the factor `s` for every
  exchange inside a pair**. Also two different shells of the same irrep have `s = −1` for an antisymmetric `κ`
  (`π π′ → Σ⁻`). The integrals with `a = b` or `c = d` and `s = −1` are zero and have no label. A program that uses
  other representatives has to convert before it compares.
- **Zeros.** A label not listed in a pair has the coefficient 0. A pair not listed is zero for all integrals.
  `"npairs"` is the number of all ordered pairs of the sector. `(i, j)` and `(j, i)` are both listed; their
  coefficients are equal.
- **Numerical values.** `"integrals"` gives one arbitrary decimal number for every integral (it is also the list of all
  labels of the example), and `"H"` of a pair is the matrix element with these numbers.
- All coefficients of these examples are single signed squares (`"value_ssq"`). A coefficient is a sum over chains, so
  this is an observation, not a rule for other cases.

[check, `check_csfme.py`] The files were computed with the formulas of sections 4 to 6. The check uses none of them: it
builds the CSFs from the labels of the file on determinants, sets one reduced integral to 1 and all others to 0, and
compares the matrix element of this Hamiltonian with the coefficient, for every integral and every pair, the 4,016
coefficients as well as the 60,871 zeros.

## 14. What is a theorem, what is a table, what is a check

**Proved** means: a theorem of LeanFS, checked by the Lean kernel. **Certified** means: the numbers of a table have a
theorem of their own in `LeanFSTables`. **Checked** means: a script compared numbers with a direct computation on
determinants (or, where said, with another table), for the cases it runs and to the accuracy of floating point. A
checked formula is not proved.

| Section | Proved in Lean, for any system of couplings (`Sys`, see below) | Tables | Checked only |
|---|---|---|---|
| 1 Conventions | the Wigner–Eckart form with the operator on the left (`wigner_eckart_left`); the coupled product (`cprod`); the exchange sign exists (`exists_swap`), for spins it is `(−1)^(j₁+j₂−j)` (`swap_value`); hexpr's normalization (`stepU_tilde`) | all 37 group tables of the contract **certified**: irreps, couplings, 6-Γ (the products with the inversion through the general theorem on parities); 23 of them also as a `Sys`, alone and with spin (`TabSys.<G>.sys`, `TabSys.<G>.sysSpin`, section 14, item 1) | `B^(A₁ x → x) = 1`, `B^(x x → A₁) = δ/√[x]` (`check_shell_ham` A); the order of the spin-orbitals is a definition |
| 2 Inside a shell | one orbital with spin: the values of `a⁺`, `ã` and their products (`red_C`, `red_xA` … `red_xCCAA`). Any shell: `a⁺` and `ã` between normalized quasi-spin states (`create_norm`, `annihilate_norm`), pairs as quasi-spin triplets and scalars (`PairGen.trip`, `scal_comm`, `decomp_one`). Any table of operators: the operators act on the states of a certified cfp table by the matrices the kernel computes (`TabOps.Ctx.sound`), and these have the Wigner–Eckart form with the numbers of the table when the check passes (`TabOps.Ctx.we`). **Holes and cfp with copy labels** for any `MSysO` (`MSysO.cfp_hole`, `MSysO.terms_equal`, `MSysO.pairMat_invertible`); one copy of the closed-shell channel in every product is a theorem (`MSys.uniq_of_finrank_one`) | `shellops_*`: 49 tables; **certified** for the 12 shells of dimension two (`π δ φ`; `e` of `C3v C4v D2d Td O`; `e₁ e₂` of `C6v`; `e′ e″` of `D3h`), every element and every zero (`TabOps*.main`, `LeanFSOps`). The cfp in the older tables `shell_*` are certified for 15 of the 49 shells (those 12, `t₂` of `Td`, `t₁ t₂` of `O`) | the other 37 tables: every element, the quasi-spin relations in the labels of the tables (`check_shellops`); the certificates are first computed in exact arithmetic (`check_lean_ops`); the hole relation with copies in `I`, `O*` (`check_mshell_hole`, 35 identities) |
| 3 CSFs | the coupled states of two parts are a complete set (`Sys.csf`) and orthogonal, for the invariant form, if the parts are (`csf_gram`); orthonormal for any number of single orbitals with spin (`tower_orthonormal`); a scalar operator has the same element for every component (`scal_rmat`) | – | orthonormal and complete for chains of different shells (`check_shell_ham` C, `check_csfme`); closed and empty shells drop out without a sign, two shells in the other order (`check_shell_rules` 2, 3) |
| 4 One step | the whole factor: fermion sign, 9-Γ, reduced elements, for **two arbitrary orbital spaces** (`orb_step`, `orb_step_real`, `red_step`); 9-Γ of space × spin = product (`nine_sys_outer`); spin 9-Γ = square root × 9j (`nineU_ninej`), spin 6-Γ = phase × square root × 6j (`xL_sixj`); the product over the steps for copies of **one** space (`tower_red`) and for **any sequence of different shells**, each with its own space, corepresentation and conventions (`shell_tower_red`); **with copy labels and complex numbers** for any `CMSys` (`CMSys.orb_step`, `CMSys.red_step`, `CMSys.shell_tower_red`), real for an `MSys` (`MSys.stepVal_real`, `MSys.hTowerVal_real`), one copy is `Sys.stepVal` (`Sys.stepVal_toC`) | – | the factor with copies against a direct computation in `T`, `C3`, `I`, `O*`, `T*` (`check_mshell_step`, 427 steps); the same factor with the numbers of the tables (`check_shell_step`, 900 steps); the product over a chain of different shells (`check_shell_ham` C); the special cases of item 5, also with the 6j (`check_shell_rules` 1) |
| 5 Hamiltonian | nothing in this form | – | the reduced integrals, their symmetries (among them `h(a, d) = h(d, a)`), `H` as a sum of tensor operators (`check_shell_ham` A) |
| 6 Chains | the steps one uses: products coupled in another order (`cprod_assoc` with the 6-Γ, `cprod_nine` with the 9-Γ, `cprod_swap`), the sum over the coupled products (`uncoupled_expand`), the sign when operators of two parts pass each other (`orbProd_comp`). **Not** the formula with `ε` and the tree overlaps | `chain_patterns`: the spin numbers **certified**, every tree of every case and the zeros (`TabChainSpin.main`, `LeanFSOps`); the space numbers are computed by the programs. (hexpr's own table of 222 rows, for single orbitals and in hexpr's convention, is proved as identities of operators, `hexpr_rows` in `LeanFSHexpr`; it is not this table) | the formula for all 75 + 3 cases, the sum of the squares (`check_shell_ham` B), the matrix elements (parts C, D, 2061 pairs) |
| 7 Zero rules | an element without a coupling is zero (`red_zero`) | – | items 1 and 2 are counting; item 3 (`check_shell_rules` 4, 10 051 pairs) |
| 8 Independence | a renaming that is injective and keeps the order of the open shells of the bra and, separately, of the ket keeps every coefficient, for every operator (`SymChain.coef_rename_sorted`, `SymOp.coef_label_sorted`); the closed shells drop out in any order (`drop_neutral`, `prodN_perm`); for CSFs written as chains (`SymChain.chain`) | – | `C1`, `C3v`, `O`, `C∞v` and operators with a rank (`check_symbolic`) |
| 9 Closed shells | for spin-orbitals: the core drops out, `h_eff` and `E_core` with any `h`, `V` (`SymCore.core_ham`, `core_one`, `core_two`, `kw_inner`); closed steps of a chain as a core (`ev_core`) | – | the form with `[κ]/[γ]`: `E_core`, `h_eff` (`check_shell_rules` 5); `h_eff`, `E_core` by subtraction from the whole core (`check_core` (d)) |
| 10 Adjoints | the reduced element of the adjoint is a number of the couplings times the element (`adj_red`), the adjoint of a product has the factors exchanged (`cprod_adj`); for spins the numbers (`lamAdj_mu`, `adj_red_su2`, `cprod_adj_su2`) | – | the sign `η` in space and the formula with both (`check_shell_rules` 6) |
| 11 Linear molecules | couplings and 6-Γ in closed form for every `Λ` in the **complex** basis (`sysLin`, `LinSix`: `recL_lin`); the parities of `D∞h` (`ParNine`) | `Cinfv` **certified** within its range (`Λ ≤ 8`, 6-Γ `Λ ≤ 4`) | the real basis for every `Λ`, equal to the table (`check_linear_closed`); complex orbitals and integrals (`check_shell_rules` 7); `D∞h` = `C∞v` with parities for CSFs and matrix elements (`check_shell_ham` D) |
| 12 Not covered | the recoupling with multiplicity and with complex irreps (`MSys.nine_sum`, `CMSys.nine_sum`); the factor of one step and chains with them are section 4, holes and cfp section 2 | – | – |
| 13 Test numbers | – | `csfme_*`: **not certified** | every coefficient and every zero (`check_csfme`) |
| 15 Orbitals | – | – | the rule, the tests, the average over the group (`check_orbital_frame`), OH and a basis with `d` (`check_orbital_molecule`); the arguments are given in the section |
| 16 Orbitals as intertwiners | the module `OrbShell`, for real orthogonal or skew generators of any kind (no `Sys` needed): Schur's lemma for integrals (`inv_form`, `inv_form_zero`, `inv_form_trace`), the sign as the only freedom (`shell_unique`), the multiplicity space (`expand`, `op_matrix`), the generators are enough (`inter_closure`, `inter_exp`), the reduced two-electron integral and its change (`two_electron`, `two_electron_sum`), the nearest combination (`nearest`), symmetric stationary points (`grad_fixed`, `stationary`), the condition for linear molecules and its real type (`linear_inter`, `linear_realType`) | – | the real type of the irreps of `T_d`, `O` from two elements, the method of solution, CH₄, OH, N₂ (`check_intertwiner`), the nearest **orthonormal** shells, the formula for the derivative |
| 17 Representatives of orbits | the weight function (`Weight`), the skeleton gives the sum of an invariant summand (`skel_sum_inv`) and of the mean in general (`skel_sum_avg`), the matrices after the mean (`skel_sum`); odd parity (`sum_eq_zero_of_odd`, `avg_eq_zero_of_odd`); module `OrbSum`. Item 7: the skeleton of a subgroup is `skel_sum_inv` for that group | – | CH₄, H₆, N₂, an atom on the axis, the counts; item 7: one component, one atom, the subgroup (`check_orbit_reps` 7) |
| 18 First-order interacting space | nothing; it is linear algebra on the coefficients of sections 4 to 6 | – | the coefficients of the targets, the dimension and the basis for every occupation against determinants, the test on labels never wrong, the factor of one external electron, the order of the shells (`check_fois`) |
| 19 Operators with a rank | the Wigner–Eckart form and the recoupling for any rank (sections 1, 4, 6, 10); nothing on the spin–orbit operator itself, except a closed core for `H_SO2` and `H_SS` (19.5 (i): `SymCore.core_so2`, `so2_core_g`, `core_ss`) | – | the constant `c` of one-electron operators in all 37 groups, the rotations in the basis of the tables, the chains with a rank, the spin–orbit operator of atoms and of random axial integrals against determinants (`check_rank_ops`); the tensors of rank 2, the spin coefficients `W`, the constant `c₂`, the two-electron spin–orbit and spin–spin operators against hexpr's definitions on determinants and CSFs, the relations between reduced integrals, the skeleton for integrals that move as a tensor (`check_rank2_ops`) |
| 22 Atomic `jⁿ` | the shell `jⁿ`, `j` half-integer, is a shell with quasi-spin (`βj_anti`, `βj_nondeg`, `βj_dual`); orthonormal seniority conventions exist (`exists_senConv_j`); the quasi-spin factors of `a†` (`jcre_same`, `jcre_down`); the chain and its 9j (`shell_tower_red` with `sysSU2`, `nineU_ninej`); holes (`jn_normalized`); at most two electrons for every `j` (`JPair`); reduced relations are enough (`RedTab.cfp`) | `cfp_j3_2`, `cfp_j5_2`, `cfp_j7_2`: **certified** (`TabShJ32`, `TabShJ52`, `TabShJ72`); `shellops_j3_2`, `shellops_j5_2`, `shellops_j7_2`: **certified**, every element and every zero (`TabOpsJ.J32.main`, `J52.main`, `J72.main`); `cfp_j9_2`, `shellops_j9_2`: **certified** (`RedKer.J92.ok`, `J92.main`); `atomops_j*`: not in the contract | the quasi-spin factors on determinants for `j = 3/2 … 9/2` and in the certified tables (`check_jshell_qs`); the operator tables on determinants and against `cfp_j*`, `atomops_j*` (`check_shellops_j`); `j = 9/2` on determinants, the closed formulas to `j = 15/2`, the recursion (`check_jn`) |
| 23 Atomic `lⁿ` | at most two electrons for every `l` (`LSPair.pr_orth`, `acts_one`, `acts_tl_two`, `tl_one_val`, `tl_two_val`); the product formula (`Acts2.comp`) | `cfp_d`, `cfp_f` as before; `l ≥ 4`: no table | the closed formulas to `l = 6`, the recursion on determinants to `g⁴`, `h³`, `i³` and against `cfp_d`, `cfp_f` (`check_lsn`) |
| 2, 24, 26 Cut shells, real harmonics, trees, the rank fields of O(3) (R39, R40, R41) | a shell cut at `N` electrons: the product formula over the kept states (`SymCut.Tree.val_cut`, `peak_six`), normal-ordered words and their linear combinations (`cut_word`, **`cut_lin`**), a change of basis commuting with the cut (**`cut_basis`**), projectors on occupations closed downwards (`proj_cre`, `proj_an`); the couplings `B^t` are real (`coup_real`), `ã` in `t` (`tld_fix`); the 6j and the 9j as recoupling coefficients (`recL_sixj`, `nineU_ninej`) | `real_harmonics.json`: checked, not certified | the six products cut against whole (`check_cut`); operators of every rank and the blocks of `J` on cut shells against determinants, and the spectrum (`check_cut_rank`); the harmonics `l ≤ 6` (`check_realbasis`); the closed form of the tree overlaps against the contraction (`check_tree_closed`) |
| 25 Atomic `dⁿ` | LS creation operators from relations in reduced form, sums over terms with two 6j symbols (`LSRed.RedTab2.cfp`, `anti_red2`, `car_red2`, `num_red2`); the kernel's checks on the terms are sound (`LSKer.Dat2.red`, `acts_cr`, `acts_tl`, `holds_cp`, `elem`) | `shellops_d`: **certified**, every element and every zero (`LSKer.LSD.main`); `cfp_d`: checked equal to it, not certified | the table on the 1024 determinants, `cfp_d` exactly, the labels, `v` by the quasi-spin (`check_lsd`) |
| 27 Symbolic orbitals | the coefficients depend on the pattern only (`SymPattern.same_pattern`, `same_pattern_label`, `pat_sound`); the labels lie on the shells of the pair (`word_zero`); four symbolic shells of every kind (`small_space`); the 21 symbolic matrices of `C1` and their completeness (`ly_21`, `ly_complete`, `ly_3`); core holes: the pattern on the shells of the pair with closed shells without order (`SymCore.same_pattern_closed`, `pattern_alg`), the 585 pairs of M96 (`ly_sym`, `ly_tr`), a core cut on the hole side (`val_cut_ge`, `trough_six`) | – | the matrix from one coefficient per pattern, the external patterns of `C3v`, `C∞v` and the selection rule (`check_pattern`); with core holes, the 337 patterns of M96 (`check_core`); the type counts of hexpr (once, 12-17) |

**What the theorems assume.** `Sys` (`LeanFS/Shell.lean`) is a family of irreducible representations with time reversal
that are pairwise inequivalent, have only real commuting maps, and whose products decompose completely and without
multiplicity, with one chosen coupling for each product. The choice is free: that is the meaning of "in every
convention". Two things are **not** done in Lean and are the gap between the first column and a program:

1. **The tables as a `Sys`.** `TabSys.Table.sys` proves, for any group, that the data of a table with the facts the
   kernel checks is a `Sys`: the group from the multiplication table, the irreps with time reversal as complex
   conjugation (so the matrices must be real), irreducible (Burnside) and inequivalent (characters), and the couplings
   `v ⊗ w ↦ Cᴴ (v ⊗ w)` of the table as the complete set (`Table.coup_a`). `TabSysQ` derives these facts from the
   data over `ℤ[√2, √3, √5, i]` and checks for the kernel; `TabSys.C3v.sys` is the `Sys` of `C3v` (2026-12-14). With
   spin: `TabSys.Table.sysSpin` is the `Sys` of `G × SU(2)` (`Sys.outer` with SU(2)), for `C3v`
   `TabSys.C3v.sysSpin` (2026-12-15). The same for 23 groups, written by `tools/gen_lean_tabsys.py`
   (`TabSys.<G>.sys`, `TabSys.<G>.sysSpin`, 2026-12-15): `C1`, `Ci`, `Cs`, `C2`, `C2h`, `C2v`, `D2`, `C3v`, `D3`, `C4v`, `D2d`, `D4`, `C6v`, `D2h`, `D3d`, `D3h`, `D6`, `D4d`, `D4h`, `O`, `Td`, `Oh`, `D6h`; the intertwining of the
   couplings is the certificates' own (`cg_<x>_<y>_<z>`), turned around at `g⁻¹` (`QIrr.cg_of`). **With
   multiplicity** (2026-12-15): `TabSys.MTable.msys` proves that a table whose `x ⊗ y` contains `z` `m` times, with
   orthogonal copies of nonzero norms, is an `MSys` (`NineMult`: the recoupling numbers and the 9-Γ with copy labels);
   `TabSysQ.MQTab` derives the facts from the certificates, where the copies are not normalized (the norm `ν` of a copy
   lies in the ring, its square root need not; the kernel checks `c_kᴴ c_l = δ_kl ν_k` and `ν_k · w_k` = a nonzero
   integer, `w_k` the product of the conjugates). `TabSys.I.msys`, `TabSys.Ih.msys` (Burnside split by rows into
   `TabSys<G>Burn<k>`); `check_lean_tabsys.py` part 4 checks that every copy is the coupling of `I.json` times a scale
   `λ` with `λ² = ν / s²`, so the `MSys` has the couplings of the table normalized by `√ν`. The factor of one step and
   chains for an `MSys` and a `CMSys`: section 4 (2026-12-16); with spin `TabSys.I.sysSpin`, `TabSys.Ih.sysSpin` and
   `TabSys.<G>Star.sysSpin` for the 13 double groups below (`MSys.outer`: the product of two systems with multiplicity,
   with `T² = ±1` channel by channel on the first family, `Corep.tsq_eq_of_lin`, `TabSys.TIrr.tsq_pm`; module
   `MSysSpinTab`). Holes and CFP: `TabSys.<G>.msysO`, `TabSys.<G>.sysSpinO` for `I`, `Ih` and the 13 double groups
   (module `MSysOTab`, section 2).
   **Double groups with time reversal** (2026-12-15, R30 step 2): `TabSys.TIrr` takes complex irreps with
   time-reversal matrices, `A ρ̄(g) = ρ(g) A`, `(A Ā)² = 1`; time reversal on a channel is `v ↦ A v̄` and the channel
   is a corepresentation of `G × Z₄` (`Corep.Cor.ofLinT`); irreducible by Burnside, `D = ℝ` (a scalar that commutes
   with `v ↦ A v̄` is real), distinct by the characters. `TabSys.TMTable.msys`: with couplings in real form,
   `Cᴴ (A_x ⊗ A_y) = A_z Cᵀ`, the table is an `MSys`. `TabSysTimeQ.MTQTab`: the facts from the certificates of the double
   groups and the matrices `T` of `tables/lf/<G>_double.json` (entries `0, ±1`). For the 13 double groups of
   `TabCertQ` in which every irrep has such a matrix: `TabSys.<G>Star.msys` for `C2v*`, `D2*`, `C4v*`, `D2d*`,
   `C6v*`, `D3h*`, `D6*`, `D2h*`, `D4h*`, `D6h*`, `O*`, `Td*`, `Oh*` (`check_lean_tabsys.py` part 5: the copies are
   the couplings of the tables, the matrices `T` are those of the tables, the couplings satisfy the real form). Not
   yet: the double groups with complex pairs or Kramers pairs of type (b), (c) (no matrix `T` on one irrep; R30 steps
   7). **Complex pairs** (2026-12-15, R30 step 2): `TabSys.CMTable.cmsys` makes a table with complex irreps a `CMSys`
   (`D = ℂ`, the group alone, no antilinear element; `Corep.hind_sigmaC`, the condition of `decompOfM` for `D = ℂ`);
   `TabSys.CTTable.cmsysT` is its conjugate by time reversal (`TimeConj`, `CMSys.conjS`) for a pairing `σ` of the
   irreps and unitary matrices `A_x` with `A_x ρ̄_{σ x} = ρ_x A_x`, so that its recoupling numbers and 9-Γ are the complex
   conjugates (`CMSys.conj_nine`). `TabSysCxQ.MCQTab`: the facts from the certificates; the matrices are the `T` of
   the table where there is one, `1` for a real irrep or a pair with conjugate matrices, and `[[0, 1], [1, 0]]` for
   the pairs `E3/2` of `T*`, `Th*`. For 28 groups: `C3`, `C4`, `S4`, `C6`, `S6`, `C3h`, `C4h`, `T`, `C6h`, `Th` and the double groups `C1*`, `Ci*`, `Cs*`, `C2*`, `C3*`, `S4*`, `C2h*`, `C4*`, `D3*`, `C3v*`, `C6*`, `S6*`, `C3h*`, `T*`, `D3d*`, `Th*`, `C4h*`, `C6h*` (`check_lean_tabsys.py` part 6). The Kramers
   pairs of type (c) as one channel with `D = ℂ` and the quasi-spin of types (b), (c) are R30 step 7. The checks of
   the copies, of time reversal, of the norms and of the dimensions run row by row in `TabSys<G>Row<k>`, the other
   checks one by one in `TabSys<G>Chk<k>`, the intertwining in `TabSys<G>Cg<k>` (one module for `Oh*` took more than
   30 GB; now at most 9 GB a module). Not yet: the groups of the other certificates
   (`TabCertK5`: `C5v`, `D5`, `D5d`, `D5h`; the dihedral ones in the weight basis: `C7v`, `C8v`, `D6d`, `D7`, `D7h`,
   `D8`, `D7d`, `D8h`) and the groups with complex irreps (they need another time reversal). For single orbitals with spin (`C1`) nothing is missing here: SU(2)
   alone is enough.
2. **The formulas in the convention of the tables**: the Hamiltonian of section 5 and the rearrangement of section 6.
   The chain of different shells is proved for any `Sys` (`shell_tower_red`, 2026-12-14); with item 1 it holds
   for the tables that are a `Sys`.

## 15. The orbitals of an integral program: linear molecules

The tables need real orbitals in a fixed form. An integral program gives orbitals with the labels of `C2v` or `D2h` (or
none), in some order, with arbitrary signs, and degenerate pairs may be rotated. This section says how to go from one to
the other. `tools/lforbital.py` is a reference program; the numbers are tested by [check] `check_orbital_frame.py`
(model integrals) and `check_orbital_molecule.py` (real molecules). Section 16 gives the same for every group, with the
theorems; this section is the case where `c` is found first and `s` from it.

**1. The condition.** A shell with `Λ > 0` is a pair of orthonormal real orbitals

`c = f(ρ, z) cos Λφ`, `s = f(ρ, z) sin Λφ`

with the **same** `f`, in this order, and with the same zero and the same sense of `φ` for **all** shells. A shell with
`Λ = 0` is one orbital that does not depend on `φ`; it is always `Σ⁺` (a single orbital is never `Σ⁻`). In terms of
operators: let `σ` be the reflection `φ → −φ` and `D = x ∂/∂y − y ∂/∂x = ∂/∂φ` (`i L_z/ℏ`, real and
antisymmetric). The condition is

`σ c = c`, `σ s = −s`, `D c = −Λ s`, `D s = Λ c`   (`σ c = c`, `D c = 0` for `Λ = 0`)

with one `σ` and one `D` for all shells. It is **sufficient**: the rotations `exp(αD)` and `σ` generate the group, so `(c, s)`
transforms by the matrices of the table [Lean: `linear_inter`, `inter_exp`], and section 5 (`h(a_i, d_l) = h(a, d) δ_il` and the form of `(pq|rs)`) follows for
every operator with the symmetry of the molecule. It leaves free only **one sign for each shell**, which does not matter:
`h(a, d)` and `X^κ(ab; cd)` are formed from the same orbitals, and the CSFs only change their signs.

**2. The rule.** Take from the program, besides `h` and `(pq|rs)`, the two matrices over its orbitals

`D_pq = ⟨p|D|q⟩`, `R_pq = ⟨p|σ|q⟩`

(`R` is diagonal, `±1`, if the orbitals have labels of `C2v` or `D2h`). The space of the orbitals must be closed (item 5).

1. *Even, with a definite `Λ`.* `(1 + R)/2` projects on the even orbitals, and `−D²` has there the eigenvalues `Λ²`. Take an
   orthonormal basis `c` of each eigenspace, as near to the orbitals of the program as possible: if the even orbital
   of the program has a definite `Λ`, it is `c` itself; of a rotated pair a combination is made.
2. *The partner.* If `Λ > 0`: **`s = −(1/Λ) Σ_q (D c)_q |q⟩`**. Do not take an odd orbital of the program for it.
3. *The integrals.* Transform to these orbitals and form `h(a, d)` and `X^κ(ab; cd)` with the formulas of section 5.

So the order of the two components (`cos` first), their relative sign, the common zero of `φ` of all shells, and a
rotation of a degenerate pair are all settled by `D` and `σ`. Two choices are free **if they are the same for all shells**:
the plane of `σ` (`yz` instead of `xz`) and the sign of `D` (another sign of `L_z`). Each is a symmetry operation applied to
all shells together.

**3. The labels of `C2v` and `D2h`, and atomic orbitals.** In the usual axes (the molecule along `z`, `B1` and `B3u` like `x`,
`σ = σ(xz)`):

| `Λ` | component | `C2v` | `D2h`, `g` | `D2h`, `u` |
|---|---|---|---|---|
| even | `c` (and `Σ⁺`) | `A1` | `Ag` | `B1u` |
| even, `> 0` | `s` | `A2` | `B1g` | `Au` |
| odd | `c` | `B1` | `B2g` | `B3u` |
| odd | `s` | `B2` | `B3g` | `B2u` |

These labels give the component and the parity of `Λ`, **not** `Λ` itself (`σ` and `δ`, `π` and `φ` share them), and not
the relative sign. For atomic orbitals with their centres on the axis the pairs are, with the signs as written,

| `Λ` | `c` | `s` |
|---|---|---|
| 1 | `x`; `xz` | `y`; `yz` |
| 2 | `x² − y²` | `2xy` |
| 3 | `x³ − 3xy²` | `3x²y − y³` |

(times any function of `ρ` and `z`; in general the real and the imaginary part of `(x + iy)^Λ`). If
`c = Σ_μ C_μ χ_μ^cos`, then `s = Σ_μ C_μ χ_μ^sin` with the **same** coefficients. So `π_u` is (`B3u`, `B2u`), `π_g`
(`B2g`, `B3g`), `δ_g` (`Ag`, `B1g`), `δ_u` (`B1u`, `Au`). A program may have another sign or normalization of its real
spherical harmonics; with `D` from the same program this does not matter, with the table above it does.

**4. The tests.** Let the orbitals after the rule be orthonormal, and `D′`, `R′` the two matrices over them.

- (a) `R′ = diag(1, −1)` for each pair, `1` for each `σ`; `D′` has in each pair `⟨c|D|s⟩ = Λ`, `⟨s|D|c⟩ = −Λ`, and no
  other elements.
- (b) The space is closed: `⟨p|−D²|p⟩ = Σ_q D_qp²` for every orbital, the left side from the **full** basis of the program.
- (c) The **residual**: rebuild every integral from `h(a, d)` and `X^κ(ab; cd)` with section 5; the largest difference must
  be as small as the accuracy of the integrals.

**(a) and (b) together are sufficient** (item 1), if `h` and `(pq|rs)` are integrals of the molecule over the same
orbitals. (c) must then hold too and finds errors in the integrals and in the transformation. **(c) alone is necessary
but not sufficient**: with a `π` and a `δ` shell and the wrong sign of one `s`, all integrals still have the right form, but
`X^Π(πδ; πδ)` and `X^Φ(πδ; πδ)` are exchanged and the states get wrong labels [check, part 4].

**5. Orbitals that are not equivalent.** For an open shell (`π¹`, `π³`) the field of the electrons is not symmetric. The
program may then give `π_x` and `π_y` with different `f`, **and** mix `σ` with `δ`, `π` with `φ` (the density of `π_x¹` has a part
`cos 2φ`). What counts is not the pair but the **space** of all orbitals that are used.

*(a) How far the space is from complete shells.* For each orbital

`ε_p = √(⟨p|−D²|p⟩ − Σ_q D_qp²)`, `ε′_p = √(1 − Σ_q R_qp²)`,

the lengths of the parts of `D|p⟩` and `σ|p⟩` outside the space. All are zero exactly if the space is closed under the group,
that is, if it consists of complete shells. (`ε` sees also a partner that is missing altogether. From `D` between
the chosen orbitals alone this cannot be seen: the `c` that is left looks like a `σ` orbital.)

*The space is closed.* Then no averaging is needed and nothing is lost: the rule only changes the basis of the same space,
and the full CI in it is the same. All orbitals of a basis set on the axis (complete sets `p_x, p_y`, ...) are such a space,
whatever SCF they come from. **So apply the rule to all orbitals first, and choose the active space and the frozen
core afterwards, as complete shells.** The shells found in this way are taken from the even orbitals; to treat `π_x` and
`π_y` alike, average a one-electron operator `F` (the Fock matrix or the density of the program) over the group,

`F̄(a, d) = (1/[γ_a]) Σ_i F(a_i, d_i)` if `γ_a = γ_d`, zero otherwise,

and take the eigenvectors of `F̄` in each irrep as the new shells. They are complete by construction.

*(b) The average of the integrals.* If the space is not closed only by the numerical error of the SCF, the integrals may be
averaged over the group. With the components paired as in item 1 the average is

`h̄ , ḡ` = the integrals rebuilt by section 5 from
`h(a, d) = (1/[γ_a]) Σ_i h(a_i, d_i)`, `X^κ(ab; cd) = (1/[κ]) Σ_(ijkl q) B[ab](ij, q) B[cd](kl, q) (a_i b_j|c_k d_l)`,

the formulas of section 5 without any change; a program that uses them **has** averaged [check, part 7: equal to the
explicit average over 24 rotations and the reflection]. With `Δh`, `Δg` the differences to the given integrals and
Frobenius norms,

`|E_i − Ē_i| ≤ N ‖Δh‖ + ½ N(N − 1) ‖Δg‖` for every level `i` (in order),

and `Ē_0 ≥ E_0`. The centre of a degenerate level moves only in the second order of `Δ`, because the average of `Δ` is
zero; the splitting that the average removes is of the first order. This compares with the full CI of the **given**
orbitals; it says nothing about how good they are. A program should report `max ε_p`, the residual and this bound, and stop
if the bound is not small against the accuracy that is wanted.

*(c) When not to average.*

- If the difference of the components is real (`π_x` and `π_y` of a symmetry-broken SCF in an active space that is not closed).
  `H̄` is then not the Hamiltonian of the molecule in any set of orbitals. Use the closed space above.
- Before the rule. With a wrong sign, a wrong order or a wrong pairing the average removes correct integrals without a
  message, and for `πδ` alone even the residual is zero.
- If the molecule is bent or in a field without the symmetry: there the group is a smaller one.

**`D∞h`.** The parity `g`/`u` of a shell is that of its `c`; `D` and `σ` do not change it. Nothing else is different (section 11).

**What has been tested.** (i) Model functions `f cos Λφ`, `f sin Λφ` with exact integrals over `φ` and random numbers for the
rest, so no coupling coefficient enters on that side: five sets of shells up to `φ`, two of them of `D∞h`, with random order
and signs and mixed odd orbitals. (ii) OH in STO-3G at 0.97 Å, all 9 electrons in all 6 orbitals, with the `π` pair rotated:
the traces of `H`, `H²`, `H³` over the 90 determinants equal those of the CSF matrices, and the lowest levels of six terms
those of the calculation in `C1`, e.g. `²Π`: `−78.7515328754` without the repulsion of the nuclei. `python
checks/check_orbital_molecule.py --print` gives `h(a, d)`, all `X^κ(ab; cd)` and the levels, for comparison. (iii) A basis with
`s`, `p`, `d` functions (`5σ + 3π + δ`), also with the orbitals of an open shell as in item 5. The integrals of (ii) and (iii) are
made by `checks/gaussint.py`; for OH they agree with those of PySCF. Not tested: the output of an SCF program as it is.

## 16. Shells of orbitals as intertwiners

Sections 1 to 14 start from shells of orbitals that transform by the matrices of the table. This section says what such a
shell is, how it is made from the functions of an integral program, what freedom is left, and what becomes of the
integrals and of the energy when the orbitals change. No sum over the group is used. [Lean] names are in
`LeanFS/OrbShell.lean`; they are stated for any family of operators, so for the generators alone. `tools/lfintertwine.py`
has the formulas as programs; [check] is `check_intertwiner.py`.

**1. Definition.** `V` is the space spanned by the functions `χ_p` of the program (atomic orbitals), `S` their overlap, `ρ(s)`
the matrix of `s` on them (column `q` = the image of `χ_q`). `X_γ` is the space of the irrep `γ` with the basis and the
matrices `τ(s)` of the table. A **shell** is a real matrix `F` (rows `p`, columns `i = 1 … [γ]`), the orbitals
`a_i = Σ_p F_pi χ_p`, with

`ρ(s) F = F τ(s)` for the generators `s` of the group, `Fᵀ S F = 1`.

In words: an isometric intertwiner `X_γ → V`. Symmetry orbitals and molecular orbitals are shells by the same definition;
the order and the signs of the components are those of the table, through `τ`. A generator is an element of the group,
or the derivative of a one-parameter group (`ρ(D)` antisymmetric for `S`, `τ(D)` antisymmetric). The condition for the
generators gives it for the whole group [Lean: `inter_closure`, `inter_exp`]. For `C∞v` the generators are `D = ∂/∂φ`
and one reflection, and the condition is the one of section 15, item 1 [Lean: `linear_inter`]; for `D∞h` add the inversion.
For a point group two or three elements are enough (two for `T_d` and `O`).

**2. The freedom.** All irreps used here have **real type**: a matrix that commutes with all `τ(s)` is a number. Then

- two shells in the same space (the same span) differ by **one sign** [Lean: `shell_unique`];
- shells `F_μ` of the same irrep may be combined by a real orthogonal matrix, `F′_a = Σ_μ C_μa F_μ`, the same for every
  component `i`. Nothing else is possible.

The sign `ε_a` multiplies a CSF by `Π_a ε_a^(n_a)` and an integral by the signs of its labels; energies do not change. A
combination of shells of one irrep inside the set of active shells changes the CSFs but not the space of all CSFs of
`(n, Γ, S)`. [Lean: real type for `Λ ≠ 0` from `D` and one reflection, `linear_realType`; check for all irreps of `T_d`
and `O` from two elements, and for `Λ ≤ 5`]

**3. The multiplicity space.** The solutions of `ρ(s) F = F τ(s)` form a real vector space `M_γ`, the multiplicity space, with
the scalar product

`(F, G) = (1/[γ]) tr Fᵀ S G`.

Its dimension is the number of times `γ` occurs in `V`, and `V = ⊕_γ M_γ ⊗ X_γ`. For an operator `T` with the symmetry of the molecule
(`h`, the overlap, a totally symmetric Fock operator) and shells `F_a`, `F_d`:

`⟨a_i|T|d_l⟩ = T(a, d) δ_il` if `γ_a = γ_d`, zero otherwise; `T(a, d) = (1/[γ]) tr F_aᵀ T F_d`.

So `T` **is** a matrix on each `M_γ`; `h(a, d)` of section 5 is this matrix for `T = h`. [Lean: `inv_form`, `inv_form_trace`,
`inv_form_zero`, `op_matrix`, `expand`. That the shells fill `V` is the complete reducibility, a standard theorem, not stated
in this module; a program tests it by `Σ_γ [γ] dim M_γ = dim V`.]

**4. Symmetry orbitals.** Solve the linear equations of item 1 for `F`: `[γ] · dim V` unknowns, `[γ] · dim V` equations
for each generator. An orthonormal basis of the solutions for the product `(F, G)` is a set of orthonormal shells, one
for each copy of `γ`. This is all; the partners come with the right signs, and no element of the group other than the
generators is needed.

- *The matrices `ρ(s)`.* For an element `s` with the 3 × 3 matrix `A` (`"operations"` in the group table, in the order of
  the matrices `τ`): the function `χ(r)` goes to `χ(Aᵀ r)`, its centre to `A` times the centre. So an atom goes to an
  equivalent atom, and the functions of one `l` are combined among themselves. `S⁻¹ ⟨χ_p|s χ_q⟩` gives the same.
- *Small systems of equations.* `ρ(s)` does not connect functions of different `l`, different radial functions, or atoms
  that are not equivalent. So solve for one set of equivalent atoms and one `l` at a time, and use the solution for all
  contracted functions of this kind. For one atom that is left in place this is the subduction of the tables.
- *Molecular orbitals as a start.* The same equations with the matrices of `s` between given orthonormal orbitals,
  `Cᵀ S ρ(s) C`, give the shells inside their space, whatever the program has done to them (degenerate sets turned by any matrix,
  any signs, any order). Item 6 says when the space contains them.
- *With an operator.* Where one vector of the basis is marked by commuting operators, find it first and make the others
  from it. Section 15 is this way for `C∞v`: `c` from `σ c = c`, `−D² c = Λ² c`, then `s = −D c/Λ`.

**5. The integrals.** Over any shells (symmetry orbitals or others), with the couplings `B` of the table,

`X^κ(ab; cd) = (1/[κ]) Σ_(ijkl q) B[ab](ij, q) B[cd](kl, q) (a_i b_j|c_k d_l)`,

`(a_i b_j|c_k d_l) = Σ_(pqrt) F_a,pi F_b,qj F_c,rk F_d,tl (χ_p χ_q|χ_r χ_t)`.

The product of two shells coupled to `κ` is again an intertwiner, so different `κ`, and different rows `q`, do not mix
[Lean: `inter_map`, `inter_leib`, `two_electron`]. If the shells change by `F′_a = Σ_μ C_μa F_μ`, then

`h′(a, d) = Σ C_μa C_νd h(μ, ν)`,

`X′^κ(ab; cd) = Σ C_μa C_νb C_ρc C_σd X^κ(μν; ρσ)`:

**the transformation from symmetry orbitals to molecular orbitals acts on the labels of the shells only**, with the same `κ`
and without components [Lean: `two_electron_sum` for one place]. So the components appear once, in the step from the
functions of the program to the symmetry orbitals. In this formula all ordered labels are needed; with the representatives
of section 13 remember `X^κ(ba; cd) = s X^κ(ab; cd)`.

**6. How far given orbitals are from shells.** Two questions, two numbers.

- *Is the space right?* For orthonormal orbitals with the coefficients `C` and `A(s) = Cᵀ S ρ(s) C`:
  `ε_p(s) = √(‖s|p⟩‖² − Σ_q A_qp(s)²)`, the length of the part of `s|p⟩` outside the space, for every generator.
  All zero if and only if the space consists of complete shells; then solve item 4 in it and nothing is lost. `ε` of
  section 15 is the case `s = D`.
- *Are the orbitals themselves right?* For orbitals `F⁰` labelled as a shell of `γ` (component `i` in column `i`), and `F_μ` an
  orthonormal basis of `M_γ`: `C_μ = (F_μ, F⁰)`, and
  `η² = (F⁰, F⁰) − Σ_μ C_μ²`, the mean over the components of the squared distance to `Σ_μ C_μ F_μ`. This is the nearest
  intertwiner [Lean: `nearest`]; `η = 0` if and only if `F⁰` satisfies the condition.

*Repair.* For sets `F⁰_a` of one irrep put the `C_μa` in a matrix `C`; the nearest **orthonormal** shells are
`Σ_μ F_μ [C (CᵀC)^(−1/2)]_μa` [check]. This needs the right labels, order and signs of the components; if they are not
known, use the space (item 4). When a real difference between the components must not be averaged away: section 15, item 5.

**7. The energy as a function of the orbitals.** For fixed CI coefficients of a state `(Γ, S)` the energy is

`E = Σ g(a, d) h(a, d) + Σ G^κ(ab; cd) X^κ(ab; cd)`,

the coefficients from sections 4 to 6 (the coefficients of a pair of CSFs, as in section 13, times `c_Ψ c_Φ`, summed). The variables are
the `C_μa`, so the shells stay shells **by construction**: no condition on the Fock operator and no averaging over the
components has to be added. With `E` written in labels,

`F(m, a) = Σ_μ C_μm ∂E/∂C_μa` = the sum over all terms of `E` and over all places where the label `a` stands, with `a` replaced
by `m` in this place (the coefficient is kept; `m` any shell of the same irrep, also an empty one).

For the rotation `a → cos θ a + sin θ b`, `b → cos θ b − sin θ a`: `dE/dθ = F(b, a) − F(a, b)` at `θ = 0`, and `E` is stationary
if and only if `F(b, a) = F(a, b)` for all pairs of the same irrep. There are no factors `[γ]` or `√2` to add; they are in
the coefficients. [check, part 7: against numerical derivatives for the 65 diagonal elements of one file of section 13]

*Is this a stationary point without the restriction?* Yes, for the **mean** over the components of the term (its energy for any
orbitals, shells or not; for shells all components have the same energy, the `E` above). The mean does not change when the
group acts on the orbitals, and the group acts on the parameters of the orbital rotations by orthogonal matrices. The
derivative of an invariant function at a symmetric point is zero in every direction that breaks the symmetry [Lean:
`grad_fixed`, `stationary`; check for `σ² π¹`, all 78 rotations of 13 orbitals]. It is
not so for the energy of **one** component: with `σ² π_x¹` the derivative for `σ → δ` is not zero (that for `π_y¹` is its
negative), and a program that minimizes it leaves the shells. A stationary point need not be a minimum, and a solution
without symmetry may have a lower energy for one component.

**What has been tested** [check]. CH₄ (`T_d`, STO-3G, 3 `a₁` + 2 `t₂`) from two elements of the group, OH and N₂ from `D`, `σ` (and
the inversion): number of shells, condition for all 24 elements of `T_d`, `h(a, d) δ_il`, the form of the two-electron
integrals, molecular orbitals through `h′` and `X′` against the integrals over the molecular orbitals; for CH₄ with two
electrons all 81 levels with `M_S = 0` against the CSF matrices; the same shells found again in the orbitals of a program
without symmetry. Not tested: `l ≥ 2` on atoms that are exchanged, groups with multiplicity or complex irreps (section 12; for a
complex irrep the freedom of item 2 is larger than a sign), and no self-consistent calculation has been made.

## 17. Integrals from representatives of orbits; basis sets on the axis

An integral program computes the integrals of quartets of **blocks**: one atom, one contracted radial function, one `l`.
An element `s` of the group moves block `P` to block `s(P)` and acts inside it by a matrix (section 16, item 4): `ρ(s)`
has entries only in the rows of `s(P)` and the columns of `P`. `W` is the group of the 8 permutations of the labels that
leave `(pq|rs)` unchanged; `G × W` acts on ordered quartets of blocks. This section says which numbers can be made from
one quartet in each orbit, and how. Neither the signs of the program's harmonics nor the orthogonality of `ρ(s)` enters.
`tools/lforbit.py` has the formulas as programs; [check] is `check_orbit_reps.py`; [Lean] names are in
`LeanFS/OrbSum.lean`.

**1. Representatives and weights.** Choose one quartet `Q₀` in every orbit of `G × W`, and let `W Q₀` be the distinct
quartets made from it by permuting the labels (8, 4, 2 or 1 of them). Its **weight** is

`w(Q₀) = |orbit of Q₀ under G × W| / |W Q₀|`.

The **skeleton** is the set of integrals on the quartets `W Q₀` of all representatives, each times `w(Q₀)`. The integrals
on `W Q₀` are those of `Q₀` with the labels permuted, so **only the integrals of the representatives are computed**. The
weight function `ω` (`w(Q₀)` on `W Q₀`, zero elsewhere) satisfies

`Σ_(s ∈ G) ω(s Q) = |G|` for every quartet `Q`   [Lean: `Weight`; check, every quartet]

(equivalently: the sum of `ω` over every orbit of `G` is its size). Reason: `G` and `W` commute, so the orbits of `G` in
one orbit of `G × W` all have the size `|G Q₀|`, and each meets `W Q₀` in `|W Q₀| |G Q₀| / |orbit|` quartets; times
`w(Q₀)` this is `|G Q₀|`. The same with pairs of blocks and `W = {1, (pq) → (qp)}` for one-electron integrals.

**2. Numbers: `X^κ(ab; cd)`, `h(a, d)`.** The formula of section 16, item 5 is a sum over quartets of blocks,
`X^κ(ab; cd) = Σ_Q φ(Q)`, `φ(Q) = Σ_(p, q, r, t in the blocks of Q) T_pqrt (χ_p χ_q|χ_r χ_t)`,
`T_pqrt = (1/[κ]) Σ_(ijkl, row) B[ab](ij, row) B[cd](kl, row) F_a,pi F_b,qj F_c,rk F_d,tl`.
`T` moves with the quartet by `ρ(s)` in each label (the shells are intertwiners, the coupled product is again one:
`inter_map`, `two_electron`), the integrals by the inverse transpose (they are invariant), so `φ(s Q) = φ(Q)`. Hence

`X^κ(ab; cd)` = **the same formula applied to the skeleton**   [Lean: `skel_sum_inv`; check]

with no further factor and no symmetrization; `h(a, d)` likewise from the skeleton of pairs. One skeleton serves all
`κ`, all ordered labels, and any shells (symmetry orbitals or molecular orbitals). Written out:

`X^κ(ab; cd) = Σ_(Q₀) w(Q₀) Σ_(Q ∈ W Q₀) Σ_(p, q, r, t in Q) T_pqrt (χ_p χ_q|χ_r χ_t)`.

`T` is **not** symmetric under `W` (`X^κ(ba; cd) = ± X^κ(ab; cd)`, section 13), so the inner sum runs over all of `W Q₀`
with `T` taken at each quartet; only the integrals are taken from `Q₀`.

*`G × C_i` with the labels of `G`* (section 11: the shells carry a parity `p`). The shells are intertwiners of `G`
only; the inversion acts on a shell by `p`, so `φ(i Q) = p_a p_b p_c p_d φ(Q)`. For an even product `φ` is invariant
under all of `G × C_i`, and its skeleton is right. For an odd product `X^κ(ab; cd) = 0` (section 11), but the skeleton
of `G × C_i` does **not** give zero: the weighted sum needs an invariant summand. So **set these to zero first**, and
take only the even ones from the skeleton of `G × C_i`; or use the skeleton of `G` alone (fewer savings), which gives
all [Lean: `sum_eq_zero_of_odd`; check, an octahedron of H: up to 0.21 instead of zero]. In general the skeleton gives
the sum of the mean of `φ` over the group [Lean: `skel_sum_avg`], and that mean is zero here [Lean:
`avg_eq_zero_of_odd`]. `h(a, d)` and the matrices of item 3 are not affected (`p_a ≠ p_d` is zero by the same rule;
the mean over all of `G × C_i` is taken). Groups whose labels already carry the parity (`D∞h` as in item 6 (c),
the tables `Oh`, `D6h`, …) have no such case.

**3. Matrices: `J`, `K` and the Fock matrix.** For a density that is invariant, `ρ(s) D ρ(s)ᵀ = D` (for example
`D = Σ M_ab F_a F_bᵀ` over shells of one irrep, `M` symmetric: closed shells, the average of a configuration),
`J_pq = Σ (χ_p χ_q|χ_r χ_t) D_rt`, `K_pq = Σ (χ_p χ_r|χ_q χ_t) D_rt`. The contribution of one quartet moves with it,
`J^(sQ) = ρ(s)^(−T) J^(Q) ρ(s)^(−1)`, so with `J̃`, `K̃` made from the skeleton

`J = (1/|G|) Σ_(s ∈ G) ρ(s)ᵀ J̃ ρ(s)`, the same for `K`   [Lean: `skel_sum`; check]

Here the symmetrization is **needed** (`J̃` is not `J`) and runs over all elements of the group, not only the
generators. Then `F(a, d)` of the shells by section 16, item 3. So the two cases differ only by this last step:
an invariant number needs none, a matrix needs the mean over the group. A density that is not invariant (one component
of an open shell) is outside this item; section 15, item 5.

**4. Reduced integrals of symmetry orbitals directly.** With `F` the symmetry orbitals of section 16, item 4, item 2
gives `X^κ(μν; λσ)` from the skeleton, and the molecular orbitals follow by section 16, item 5 (labels only). The
integrals over the functions need not be kept: each quartet of the skeleton is contracted into the `X^κ(μν; λσ)` of the
shells that have functions in its four blocks, then dropped. A symmetry orbital of item 4 ("small systems") lives on
one set of equivalent atoms and one `l`, so few shells meet a given quartet.

**5. Counts** [check, Burnside's lemma from the permutations of the blocks].

| basis | group | blocks | ordered quartets | orbits of `G` | of `W` | of `G × W` |
|---|---|---|---|---|---|---|
| CH₄ cc-pVTZ | `T_d` (24) | 34 | 1,336,336 | 139,840 (1/9.6) | 177,310 | 19,657 (1/68) |
| cube H₈ cc-pVTZ | `O_h` (48) | 48 | 5,308,416 | 155,520 (1/34) | 692,076 | 21,339 (1/249) |

**6. Linear molecules.** All atoms are on the axis, so `C∞v` moves no block, and `D∞h` only by the inversion: the
orbits give nothing beyond `W` and the inversion. The rotations act **inside** a block:

- *(a) A block is a set of shells.* With real solid harmonics, the real and the imaginary part of `(x + iy)^Λ` times the
  same positive function (the signs of the table in section 15, item 3), the functions of one `l` on an atom on the axis
  are the shells `Λ = 0 … l`: `Σ⁺` = `(l, 0)`, and for `Λ > 0` `c = (l, +Λ)`, `s = (l, −Λ)`, in this order, with the
  condition of section 15, item 1 [check, `l ≤ 3`]. A program with another sign of one of `(l, ±Λ)` must change it;
  section 15, item 4 (a) on one atom shows it. (A program that orders `p` as `x, y, z` has `c = x`, `s = y`.)
- *(b) So the route "section 15 for each block, then section 16, item 5" is in the contract.* The shells of the basis are
  `C∞v` shells, the symmetry orbitals are combinations of the same `Λ` (and parity), and the formulas of section 16, item
  5 are linear in each shell, so the matrix `C` need not be orthogonal. `X^κ` of four basis shells comes from the
  integrals of one quartet of blocks alone; the selection rule is that of section 5 inside the quartet.
- *(c) `D∞h`, two atoms `A` and `B = −A`.* The inversion takes a shell `f_A` of `l` on `A` to `(−1)^l f_B`, `f_B` the same
  functions on `B` [check]. The shells of parity `p` (`+1` for `g`) are

  `F_p = N_p (f_A + p (−1)^l f_B)`, `N_p = (2 (1 + p (−1)^l S_AB))^(−1/2)`, `S_AB = ⟨c_A|c_B⟩ = ⟨s_A|s_B⟩`,

  and their reduced integrals, with the couplings of `C∞v` (those of `D∞h` are the same; the parity of `κ` is `p_a p_b`),

  `X^κ(ab; cd) = N_a N_b N_c N_d (1 + p_a p_b p_c p_d) Σ_(x ∈ {A, B}⁴, x₁ = A) Π_(k: x_k = B) p_k (−1)^(l_k)
  X^κ(a_x₁ b_x₂; c_x₃ d_x₄)`   [check]

  over the shells of the atoms: zero for an odd total parity, else twice a sum of 8 terms. This is item 2 for the group
  `{1, i}`, whose orbits on the 16 choices of atoms have 2 elements each.

**7. One component or one atom of the first label** (R28). For shells `a, b, c, d` and one `κ` let

`A_ii′ = Σ_(jklq) B^(γa γb → κ)[(i, j), q] B^(γc γd → κ)[(k, l), q] (a_i′ b_j | c_k d_l)`.

The integrals are invariant and the couplings intertwine, so `A` is an intertwiner of the irrep `γa`; the irreps of the
tables are of real type, so `A = λ 1`, and `Σ_i A_ii = [κ] X^κ(ab; cd)`. Hence

`X^κ(ab; cd) = ([γa]/[κ]) A_ii` for **any one** component `i`, and `A_ii′ = 0` for `i ≠ i′`   [check]

(the irrep of `a` may also be of complex or quaternionic type: the intertwiners that are not multiples of `1` are then
antisymmetric, so the diagonal is still `λ`; this is not used by the contract). It saves the factor `[γa]` in the
first label. Three remarks:

- It needs `A` itself, that is, the sum over **all** quartets of blocks: with all integrals of the program (hexpr's
  form 1), transform only the component `i` of the first shell. The skeleton of item 2 does **not** give `A`: it gives a
  matrix with the right trace only, and a single diagonal entry of it is wrong (CH₄ below: off by up to 18.9). The summand of item 2 must be invariant; with one component fixed it is invariant only under the
  subgroup `H = {s : D^γa(s) e_i = e_i}`, and the skeleton of `H` does give `A_ii` [check; Lean `skel_sum_inv` for the
  group `H`]. The orbit of `e_i` spans the irrep, so `|G|/|H| ≥ [γa]`: this saves `|H| [γa] ≤ |G|`, never more than the
  skeleton of `G` (CH₄: `|H| [γa]` = 16 for `E`, 12 for `T₁`, `T₂`, against `|G|` = 24). So the two do not combine.
- **One atom of the first label.** Write a shell as the sum `a = Σ_P a^P` of its parts on the atoms `P`. For an element
  `s`, `ρ(s) a^P = Σ_i′ a^(sP)_i′ D^γa(s)_i′i` (item 1 of section 16, restricted to the blocks of `sP`), so the coupled sum
  with `a^(sP)` in the first place equals that with `a^P`, and

  `X^κ(ab; cd) = Σ_O |O| X^κ(a^(P_O) b; cd)`, `O` the sets of equivalent atoms, `P_O` one atom of `O`   [check].

  This is item 2 applied to the first label: after the atom of the first label is fixed, the group that fixes that atom
  acts on the other three, and continuing so for all four labels is the skeleton of `G` without `W`. **There is no
  further formula** of this kind: the skeleton already uses the whole group on the integrals. The factor of about
  `(number of equivalent atoms)⁴` of the route of item 4 comes from contracting each quartet into all components of all
  shells that touch it, not from the integrals; the route of item 4 reduces what is kept, the speed is that of form 1.


moves blocks with `l = 1` between atoms): 269 orbits of `G × W` among 14,641 quartets; `h(a, d)` and all 8,731
`X^κ(ab; cd)` of the symmetry orbitals from the skeleton equal those from all integrals; `J`, `K` of a random invariant
density likewise after the symmetrization, and not before. The counts above, with those of `G` equal to the numbers of
hexpr. One atom on the axis with `l ≤ 3`. N₂ in STO-3G: the shells `g`, `u` and all their `X^κ` from those of the atoms.
An octahedron of H in STO-3G with the labels of `O` and parities: the skeleton of `O` gives all 60 `X^κ`, that of `O_h`
the 48 even ones and not zero for the 12 odd ones. hexpr (12-12) checked the route against libcint, with `d` moved
between atoms (NH₃, CH₄, cube H₈ in cc-pVTZ).
Item 7 on the same CH₄: one component from all integrals for all 8,731 `X^κ` (21,582 components, 7e-14), the
off-diagonal `A_ii′` zero; from the skeleton of `G` (269 quartets) off by up to 18.9; from the skeleton of `H` (434 quartets
for `E`, 585 for `T₁`, 815 for `T₂`) 2e-13; the first atom fixed, 3e-14.
Not tested: the output of an integral program as it is, and `l ≥ 2` moved between atoms.

## 18. The first-order interacting space

Which CSFs a reference reaches through `H`: the CSFs to keep in a multireference CI, and the space of the
internally contracted functions. `tools/lffois.py` has it as a program; [check] is `check_fois.py`. Nothing of this
section is stated in Lean; it is linear algebra on the coefficients of sections 4 to 6, and the check compares it with
determinants.

**1. The operators of the integrals.** `H = Σ_I x_I O_I`, the sum over the representatives `I` of section 13
(`h(a, d)` with `a ≥ d`, `X^κ(ab; cd)` in the form given there), `x_I` the reduced integral, `O_I` the part of `H`
(section 5) that it multiplies, the images of `I` under the symmetries of section 5 included. Every `O_I` is a scalar
`(A₁, 0)`. The integrals are treated as **independent numbers**: what follows holds for all values; the integrals of a
particular molecule can make more elements zero, never fewer.

**2. Definitions.** References `Φ_1 … Φ_r`: CSFs of one sector `(n, Γ₀, S₀)`; `Q = 1 − Σ_i |Φ_i⟩⟨Φ_i|`; `P_ν` keeps
the part with the occupations `ν = (n_1 … n_N)` of the shells.

- A CSF `Ψ` that is not a reference **interacts** if its coefficient vector `c_(i, I)(Ψ) = ⟨Ψ|O_I|Φ_i⟩` is not zero:
  then `⟨Ψ|H|Φ_i⟩ ≠ 0` for some values of the integrals. A CSF that does not interact has `⟨Ψ|H|Φ_i⟩ = 0` for every
  molecule and every reference. `c` is what `tables/lf/csfme_*.json` list for their pairs.
- The **first-order interacting space** of a reference function `Ψ₀ = Σ_i w_i Φ_i` is
  `V(Ψ₀) = span { Q P_ν O_I Ψ₀ : all I, all ν }`: the internally contracted functions, one for each integral and each
  occupation. `Q H Ψ₀ ∈ V(Ψ₀)` for all values of the integrals. That of the reference space is
  `V(R) = span { Q P_ν O_I Φ_i }`. Then `V(Ψ₀) ⊆ V(R) ⊆` the span of the interacting CSFs.
- `V(Ψ₀) = ⊕_ν V_ν(Ψ₀)`, and `dim V_ν(Ψ₀)` is the **rank** of the matrix `M_ν[Ψ, I] = Σ_i w_i c_(i, I)(Ψ)`, its rows
  the CSFs of the occupations `ν` that are not references; for `V(R)` the columns are the pairs `(i, I)`. The columns
  `w_I = Σ_Ψ M_ν[Ψ, I] Ψ` span `V_ν(Ψ₀)`; Gram–Schmidt over them gives an orthonormal basis as combinations of CSFs
  (`Fois.basis`) [check: the rank and the basis against the vectors `Q P_ν O_I Ψ₀` on determinants].

The coefficients are those of sections 4 to 6 for the pairs (target, reference), so a program has them already; the
first-order interacting space adds no new number, only the selection and the rank.

**3. A test on the labels** (`Fois.may_interact(bra, ket)`; never wrong, not complete). It sharpens section 7, item 3
by the ranks along the chain. `⟨Ψ|H|Φ⟩` can be nonzero only if there are numbers `m_j` of elementary operators on the
shells (`Σ m_j = P ∈ {2, 4}`, `m_j ≥ |Δn_j|`, `m_j ≡ Δn_j mod 2`) such that

- every shell `j` has an operator of section 2 with `(m_j + Δn_j)/2` creation and `(m_j − Δn_j)/2` annihilation operators
  whose element between the two shell states is listed in `shellops_*.json` (`m_j = 0`: the states are equal);
- at every level `k`, with `p_k = Σ_(j ≤ k) m_j`, the couplings of bra and ket are joined by a rank `θ_k = (κ, k)`:
  `S_k(Ψ) ∈ k ⊗ S_k(Φ)`, `Γ_k(Ψ) ∈ κ ⊗ Γ_k(Φ)`, with `k ≤ min(p_k, P − p_k)/2`, `2k ≡ p_k mod 2`, and `κ` in the
  product of the `γ_j^(⊗ m_j)` over `j ≤ k` **and** in that over `j > k`.

(`Θ_k` is a product of `p_k` operators of spin ½, and the operator of the shells above `k` must couple with it to
`(A₁, 0)`.) On the pairs of the test numbers of section 13 it finds 262 of the 284 zero pairs of `σ π σ π` (section 7:
252) and 56 of the 74 of `e a₁ e` (section 7: 52), and calls no nonzero pair zero [check, all 1,366 nonzero pairs]. The
rest vanish by a zero of a single 6-Γ or 9-Γ entry or by the sum over the chains; for those the coefficients decide.

**4. External shells.** Call a shell **external** if it is empty in all references and lies above every shell they
occupy (a program puts the virtual shells on top). Section 8 already says that the coefficients depend on an external
shell only through its irrep and its position among the occupied ones. For **one external electron** more holds. Let
`Ψ = (α_e X)^(Γ₀ S₀)`, `α_e` one electron in the external shell `e`, `X` the chain of the shells below (the other
external shells are empty and drop out, section 3, item 2), with the coupling `(Γ_X, S_X)`. Every chain of `H` that
connects `Φ_i` with `Ψ` has `a⁺` on `e`, nothing above it, and an operator of the rank `(γ_e, ½)` below. Its step factor
at `e` (section 4: `f_e` empty, so no fermion sign; `θ_e = (A₁, 0)`; `⟨α_e‖a⁺‖0⟩ = 1`) is the same for all of them:

`L_e = N_space N_spin`, `|N_space| = √([Γ_X] / ([γ_e][Γ₀]))`, `N_spin = (−1)^(S₀ − S_X + ½) √([S_X] / (2[S₀]))`

[check: 346 couplings of `C3v`, `O`, `C∞v`, `D3h`, `D4h`; spins to 6]. It is never zero. So
`c_(i, I)(Ψ) = L_e r_(i, I)(X)` with `r` the element of the shells below, which does not see `e` beyond `γ_e`. Hence:

- `Ψ` interacts **if and only if** the multiplet `X` has a nonzero overlap with one of the vectors `a_(e j σ) O_I Φ_i`
  (`j` a component of `e`): a test on `n − 1` electrons in the shells below [check, every such target of the examples].
- Whether `(α_e X)` interacts, and `dim V_ν` for one electron in `e`, are the same for every external shell of the
  irrep `γ_e`: compute them once per irrep, not once per shell.

For **two external electrons** the chains through the two external shells carry different intermediate ranks and add,
so there is no single factor; section 8 still gives the same coefficients for all pairs of external shells with the
same irreps in the same order (and the same for one shell with two electrons).

**5. The order of the shells.** The CSFs depend on the order of the shells (section 3, item 4), and so does the set of
the interacting ones; `V` and its dimension do not. Example [check]: `C1`, five orbitals, the reference `i² j² k`
(doublet) and two external orbitals `e e′`, `n = 5`, `S = ½`: in the orders (from the lowest) `i j k e e′`,
`k i j e e′`, `i j e k e′`, `e e′ k i j`, 43, 45, 42 and 43 of the 74 CSFs interact; the dimension of `V` is 38 each time. With all five orbitals
singly occupied there are 5 CSFs, all 5 interact, and `V` has the dimension 2 there: where there are many open shells
the contracted basis is much smaller than the set of interacting CSFs.

**6. The examples** of `tools/lffois.py` (the internal shells lowest, the external ones on top; the sector of the
reference; `Ψ₀` with equal weights) [check, every coefficient against determinants]:

| Shells | Reference | CSFs | interact | kept by the test of item 3 | `dim V` |
|---|---|---|---|---|---|
| `C1`: 3 internal, 2 external | `i j k` doublet, both couplings | 38 | 36 | 36 | 36 |
| `C1`: 3 internal, 2 external | `i² j² k` doublet | 74 | 43 | 45 | 38 |
| `C1`: 2 internal, 2 external | `i² j²` | 19 | 14 | 14 | 14 |
| `C∞v`: `σ π`, external `σ π` | `σ² π²` ³Σ⁻ | 16 | 10 | 10 | 9 |
| `C3v`: `a₁ e`, external `e` | `a₁² e²` ³A₂ | 8 | 6 | 6 | 6 |

**7. Atoms** (`LS.sysO3`, section 24; hexpr R38, item 1). Items 1 to 6 are linear algebra on the coefficients of
sections 4 to 6, which hold for `LS.sysO3` (section 24, item 2), so they hold for atoms, with section 24, item 1 (d):
the operators `O_I` are those of section 5 **on the real orbitals `r`**, `κ = (L, (−1)^(l_a + l_b))`,
`s(γ_a, γ_b, κ) = (−1)^(l_a + l_b − L)`, the representatives of section 13 with these signs; in item 3 the products of
irreps are the triangle rule of `L` and the product of the parities; in item 4 `[γ_e] = 2l_e + 1`, `[Γ] = 2L + 1`.
One thing is particular to atoms:

- **The integrals of an atom are not independent for every `κ` the group allows.** The Coulomb operator has
  `X^κ(ab; cd) = 0` unless `l_a + l_b + κ` is even (section 24, item 5: `e^κ(l_a, l_b) = 0` otherwise), and then
  `l_c + l_d + κ` is even too. Item 1 still holds with all `κ` of the group (the integrals of a particular system make
  more elements zero, never fewer), but the space it gives can be larger than that of an atom, and a CSF reached only
  through a `κ` with `l_a + l_b + κ` odd does not interact in an atom. **For an atom take the representatives with
  `l_a + l_b + κ` even only** (`h(a, d)` with `l_a = l_d`). Among these the radial integrals `R^κ(ab; cd)` have exactly
  the symmetries of section 5 (`s = +1` for all of them) and no others, so they are independent numbers in the sense of
  item 1. Then `V_atom(Ψ₀) ⊆ V_group(Ψ₀)` and `Q H Ψ₀ ∈ V_atom(Ψ₀)`.
- **Example.** Shells `2p 3p 4p 3d`, a reference function of `2p 3p 4p ²P` (the term occurs 6 times): `dim V` is 35 with
  every `κ` of the group and 32 for the atom; the difference is in the three occupations with `3d²` (3 against 2
  each), reached by `X^2(d p; d p′)`. In the other examples of the check (`2p²` ³P, `2p 3p 4p` ²D, `2p² 3p` ²D,
  `3d²` ³F, `3d 4s` ³D with an external `4d`, `3d² 4d` ²F) the two dimensions agree.
- **The test of item 3** uses the couplings only and holds as stated; it may keep CSFs that interact only through a
  `κ` with `l_a + l_b + κ` odd. **`shellops_p.json` and `shellops_d.json` list products of at most two operators**;
  the test also needs the products of three and four inside a shell. Take them from the product formula (section 23,
  item 3): for them "not in the file" does not mean zero, and reading it so makes the test call nonzero elements zero.
  The test is not checked on atoms here: its check (item 3) is on point groups.

[check, `check_fois_atom.py`, on determinants of `|l m⟩ × spin`: every `O_I` of the shells `p d p′` is Hermitian and
commutes with `L_z`, `L₊`, `S_z`, `S₊`; the Coulomb operator with random radial integrals (section 24, item 5) is
`Σ X^κ O_I` without rest, with zero coefficients on the `κ` with `l_a + l_b + κ` odd; the eight examples above, with a
random reference function in the highest weight of the term: the rank of `Q P_ν O_I Ψ₀` per occupation for both sets
of representatives, `V_atom ⊆ V_group`, `Q H Ψ₀ ∈ V_atom` for random radial integrals; one electron in either of two
external `p` shells gives the same dimensions; `|N_space|` of item 4 for `l_e ≤ 3`, `L₀ ≤ 6` (88 couplings). Controls:
`O_I` with the integrals of `t` in place of `r` do not give the Coulomb operator; adding the representatives with
`l_a + l_b + κ` odd to `H` moves `Q H Ψ₀` out of `V_atom` in the example.]

## 19. Operators with a rank

Sections 2, 4, 6 and 10 hold for operators of any rank `(κ, k)`. This section writes out the one-electron operators of
a rank and the spin–orbit operator, and says what changes for the chains. `tools/lfrank.py` has it as a program;
[check] is `check_rank_ops.py`. The two-electron spin–orbit and spin–spin operators are item 5.

**1. Matrix elements.** For a tensor operator `T^(κ k)` the matrix element between components is the Wigner–Eckart
form of section 1,

`⟨Ψ g M| T_(q μ) |Φ g′ M′⟩ = B^(κ Γ_Φ → Γ_Ψ)[(q, g′), g] ⟨k μ S_Φ M′ | S_Ψ M⟩ ⟨Ψ‖T‖Φ⟩`,

and `⟨Ψ‖T‖Φ⟩` is the product of the step factors of section 4 along a chain, summed over the chains of section 6,
exactly as for `H`, with two changes:

- the source tree has the root `(κ, k)`; the chains are the trees of the chain shape with the root `(κ, k)` and all
  allowed inner labels, and their overlaps with the source tree are computed as in section 6 (`lfshell.tree_overlap`,
  in spin as in space). The cases of `chain_patterns.json` have the root `(A₁, 0)` and do not apply. The chains of one
  case are again an orthonormal basis (the sum of the squares of the overlaps is 1);
- the top level carries `θ_N = (κ, k)`, so the couplings of bra and ket above the highest touched shell are joined by
  the rank, not equal. Section 7, item 3, and the test of section 18, item 3, are for scalar operators.

[check: 2,752 reduced elements of `(a⁺_a ã_d)^(κ k)` and 2,240 of `((a⁺_a ã_b)^(κ₁ k₁) (a⁺_c ã_d)^(κ₂ k₂))^(κ k)`
(written order `a⁺_a a⁺_c ã_d ã_b`, all ranks), in `C∞v` (`σ π δ`), `C3v` (`a₁ e e`), `O` (`t₂ e`), `D∞h`
(`σ_g π_u π_g`), against the reduced elements on determinants]

**2. One-electron operators of rank `(κ, k)`.** A spatial operator `o^κ_q` (a tensor of rank `κ` of the group) has the
orbital integrals of the Wigner–Eckart form, by Schur's lemma for shells of the tables,

`⟨a_i| o_q |d_l⟩ = o^κ(a, d) B^(κ γ_d → γ_a)[(q, l), i]`, `o^κ(a, d) = (1/[γ_a]) Σ_(q l i) B^(κ γ_d → γ_a)[(q, l), i] ⟨a_i| o_q |d_l⟩`

(zero unless `γ_a ∈ κ ⊗ γ_d`). The spin factor is `s^(0) = 1` or the spin vector `s^(1)_μ` in spherical components,
`s_(+1) = −(s_x + i s_y)/√2`, `s_0 = s_z`, `s_(−1) = (s_x − i s_y)/√2`. Then

`Σ_(i l σ σ′) ⟨a_i| o_q |d_l⟩ ⟨σ| s^(k)_μ |σ′⟩ a⁺_(a i σ) a_(d l σ′) = c o^κ(a, d) (a⁺_a ã_d)^(κ k)_(q μ)`,

`c(κ, k; γ_a, γ_d) = − ε(κ; γ_a, γ_d) √(2[γ_a] / [κ]) × (1 for k = 0, ½ for k = 1)`,

`ε = ±1` defined by `Σ_(q l i) B^(κ γ_d → γ_a)[(q, l), i] B^(γ_a γ_d → κ)[(i, l), q] = ε √([γ_a][κ])`
(`lfrank.eps_sign`). For `κ = A₁`, `k = 0` this is `−√(2[γ_a])` of section 5. [check: every pair of irreps and every
`κ` of the 37 groups of the contract, `k = 0, 1`, 5,574 cases, as polynomials in the creation and annihilation
operators]

**3. The rotations in the basis of the tables.** The spin–orbit operator pairs the spin with spatial operators that
transform as the rotations `(R_x, R_y, R_z)` (an axial vector). Its irreps and their basis are fixed here, for the
contract: the polar vector `(x, y, z)` is subduced as in the table (`"subduction"`, `l = 1`, the order `z, x, y`), and
the axial vector is the polar one times the **pseudoscalar** irrep `P`, the one-dimensional irrep `(−1)^parity` of the
elements (`A₁` for a group without improper elements):

`e^κ_q = Σ_r B^(γ P → κ)[(r, 0), q] C^γ_r`   (`lfrank.axial_basis`, the vectors `e^κ_q` in `(x, y, z)`).

So `R^κ_q = Σ_u e^κ_q[u] R_u` is the component `q` of the irrep `κ` in the basis of the table [check: for all 37
groups, `A(g) E = E D^κ(g)` for every element, `A(g)` the rotation of `(x, y, z)`; the polar vector instead fails].
**The field `"axial"` of the group tables is this convention itself** (contract 1.18, R31): `"pseudoscalar"` `P`,
and per copy of the polar vector `{"irrep": κ, "polar": γ, "polar_copy", "e": [e^κ_q as (x, y, z)]}`, for every single
group with real irreps (27 tables; `tools/gen_groups.py`, `rank_fields`; the same numbers to the bit as hexpr's
`lf2hx.py`) [check: `check_rank_fields.py`]. The table below shows them:

| Groups | `P` | The rotations in the basis of the table |
|---|---|---|
| `C1` | `A` | `A`: R_z; `A`: R_x; `A`: R_y |
| `C2` | `A` | `A`: R_z; `B`: R_x; `B`: R_y |
| `C2h` | `Au` | `Ag`: R_z; `Bg`: R_x; `Bg`: R_y |
| `C2v` | `A2` | `A2`: R_z; `B2`: R_x; `B1`: R_y |
| `C3v`, `C4v` | `A2` | `A2`: R_z; `E`: (R_y, −R_x) |
| `C5v`, `C6v`, `C7v`, `C8v` | `A2` | `A2`: R_z; `E1`: (R_y, −R_x) |
| `Ci` | `Au` | `Ag`: R_z; `Ag`: R_x; `Ag`: R_y |
| `Cinfv` | `Sigma-` | `Sigma-`: R_z; `Pi`: (R_y, −R_x) |
| `Cs` | `A"` | `A"`: R_x; `A"`: R_y; `A'`: R_z |
| `D2` | `A` | `B1`: R_z; `B3`: R_x; `B2`: R_y |
| `D2d` | `B1` | `A2`: R_z; `E`: (R_x, −R_y) |
| `D2h` | `Au` | `B1g`: R_z; `B3g`: R_x; `B2g`: R_y |
| `D3`, `D4` | `A1` | `A2`: R_z; `E`: (R_x, R_y) |
| `D3d`, `D4h` | `A1u` | `A2g`: R_z; `Eg`: (R_x, R_y) |
| `D3h` | `A1"` | `A2'`: R_z; `E"`: (R_y, −R_x) |
| `D4d` | `B1` | `A2`: R_z; `E3`: (R_y, −R_x) |
| `D5`, `D6`, `D7`, `D8` | `A1` | `A2`: R_z; `E1`: (R_x, R_y) |
| `D5d`, `D6h`, `D7d`, `D8h` | `A1u` | `A2g`: R_z; `E1g`: (R_x, R_y) |
| `D5h`, `D7h` | `A1"` | `A2'`: R_z; `E1"`: (R_y, −R_x) |
| `D6d` | `B1` | `A2`: R_z; `E5`: (R_y, −R_x) |
| `Dinfh` | `Sigmau-` | `Sigmag-`: R_z; `Pig`: (R_y, −R_x) |
| `O` | `A1` | `T1`: (R_z, R_x, R_y) |
| `Oh` | `A1u` | `T1g`: (R_z, R_x, R_y) |
| `Td` | `A2` | `T1`: (R_x, −R_y, −R_z) |

**4. The spin–orbit operator.** `H_SO = Σ_u ℓ_u s_u`, the sum over the electrons; `ℓ_u` is the one-electron spatial
operator of the program's spin–orbit term (for example `ξ(r) l_u`, or the one-electron Breit–Pauli term), Hermitian,
purely imaginary between real orbitals, and an axial vector. With `ℓ^κ_q = Σ_u e^κ_q[u] ℓ_u` and its reduced integral
`λ^κ(a, d)` (item 2):

- `λ^κ(a, d)` is imaginary, and `λ^κ(d, a) = − η(κ; γ_d, γ_a) √([γ_a]/[γ_d]) λ^κ(a, d)` (`η` of section 10);
- `H_SO = Σ_(κ) Σ_(a d) c(κ, 1; γ_a, γ_d) λ^κ(a, d) Σ_(q μ) V^κ_(q μ) (a⁺_a ã_d)^(κ 1)_(q μ)`, the sum over the irreps
  `κ` of the rotations (with their copies, for `C1`, `Ci`, `Cs`, `C2`, `C2h`), `V^κ_(q μ)` the coefficients of
  `Σ_u e^κ_q[u] s_u = Σ_μ V^κ_(q μ) s_μ`, from `s_x = (s_(−1) − s_(+1))/√2`, `s_y = i (s_(−1) + s_(+1))/√2`, `s_z = s_0`
  (`lfrank.spin_V`);
- between components of CSFs,

  `⟨Ψ g M| H_SO |Φ g′ M′⟩ = Σ_κ R_κ Σ_(q μ) V^κ_(q μ) B^(κ Γ_Φ → Γ_Ψ)[(q, g′), g] ⟨1 μ S_Φ M′ | S_Ψ M⟩`,
  `R_κ = Σ_(a d) c(κ, 1; γ_a, γ_d) λ^κ(a, d) ⟨Ψ‖(a⁺_a ã_d)^(κ 1)‖Φ⟩`,

  the reduced elements from the chains (item 1). The matrix is complex and Hermitian in the components `(g, M)` of
  the CSFs of `G × SU(2)`; the reduction to the double group is not written here.

[check: atoms with `l = 1` and `l = 2` in `O` and `C∞v`, `ℓ_u = ζ l_u` the true angular momentum of the harmonics of the
table: every element between all components of all CSFs of one and two electrons against `H_SO` on determinants, and
the levels of one electron from the assembled matrix, `ζ/2` (4) and `−ζ` (2) for `p`, `ζ` (6) and `−3ζ/2` (4) for `d`;
random integrals that transform as the rotations in `C3v` (`a₁ e e a₂`) and `D∞h` (`σ_g⁺ π_g π_u σ_g⁻`); 13,772
elements. Controls: `ε` left out of `c`, and the polar vector instead of the axial one, fail.]

Other one-electron operators with a spin, such as the electronic parts of the hyperfine operators, are item 2 with the
irreps of their spatial parts; their coupling with the nuclear spin is outside the electrons and is not written here.

**5. Two-electron spin–orbit and spin–spin operators** (R29). [check] is `check_rank2_ops.py`; `tools/lfrank.py` has
the formulas as programs.

*(a) The operators.* The definitions are hexpr's (2.2), taken as input; electron 1 is in `(pq)`, the integrals are in
the chemists' order, `N` is the normal order, `s_u(pq) = Σ ⟨σ|s_u|σ′⟩ a⁺_(pσ) a_(qσ′)`, `E(rs) = Σ a⁺_(rσ) a_(sσ)`:

- `H_SO2 = Σ_(i≠j) g(i, j)·(s_i + 2 s_j) = Σ_(pqrs) Σ_u G_u(pq|rs) N[s_u(pq) E(rs)]`, `G_u(pq|rs) = g_u(pq|rs) + 2 g_u(rs|pq)`;
- `H_SS = (g_e² α²/8) Σ_(i≠j) Σ_(ab) s_(ia) s_(jb) d_ab(r_ij) = (g_e² α²/8) Σ_(pqrs) Σ_(ab) d_ab(pq|rs) N[s_a(pq) s_b(rs)]`.

[check: as operators on all determinants, each equals hexpr's form with its `O^(10)1`, `O^(11)2`, the spherical
components `G_(±1) = ∓(G_x ± i G_y)/√2`, `d^(2)_m = Σ (1μ 1ν|2m) e_μ·d·e_ν` and the factor `g_e²α²/16`; so `G = g + 2gᵀ`
and `N[[s ⊗ s]²] = ½ O^(11)2` are right.] Not checked here: the names and signs of the integrals of the integral
program (`int2e_p1vxp1`, `int2e_ipip1`, `int2e_ipvip1`) and the integration by parts; hexpr compared these with GAMESS and
ORCA. The delta term of `∂_a ∂_b (1/r)` is `−(4π/3) δ_ab δ(r)`: its tensor is `δ_ab`, which has no part of rank 2, so
the traceless `d` below does not see it.

*(b) The tensors of rank 2 in the basis of the tables.* `d_ab` is a symmetric traceless tensor: polar, of `l = 2`, even
under the inversion. Its five components are fixed, for the contract, as the harmonics of degree 2 of the table
(`"subduction"`, `l = 2`, the order `m = 0, 1, −1, 2, −2`) written as matrices over `(x, y, z)`,

`T^κ_q = Σ_h C[h][q] E_h`,   `E_h` = `z2` `(2zz − xx − yy)/√6`, `xz` `(xz + zx)/√2`, `yz` `(yz + zy)/√2`,
`x2-y2` `(xx − yy)/√2`, `xy` `(xy + yx)/√2`

(`lfrank.polar2_basis`, `lfrank.CART2`). The five `T^κ_q` are orthonormal in `Σ_ab T_ab T′_ab`, and
`R T^κ_q Rᵀ = Σ_q′ T^κ_q′ D^κ(g)_(q′q)` for every element [check: `CART2` against the harmonics of `lftab` for random
rotations; all 37 groups, every element]. **The field `"tensor2"` of the group tables is this convention itself**
(contract 1.18, R31): per copy of `l = 2` in `"subduction"` (in its order) `{"irrep": κ, "copy", "T": [T^κ_q as 3 × 3
matrices over (x, y, z)]}`, in the same 27 tables [check: `check_rank_fields.py`]. With the names of `E_h`:

| Groups | The tensors of rank 2 in the basis of the table |
|---|---|
| `C1`, `Ci` | `A` (`Ag`): z2; xz; yz; x2-y2; xy |
| `C2`, `C2h` | `A` (`Ag`): z2; x2-y2; xy. `B` (`Bg`): xz; yz |
| `C2v` | `A1`: z2; x2-y2. `B1`: xz. `B2`: yz. `A2`: xy |
| `Cs` | `A'`: z2; x2-y2; xy. `A"`: xz; yz |
| `D2`, `D2h` | `A` (`Ag`): z2; x2-y2. `B1` (`B1g`): xy. `B3` (`B3g`): yz. `B2` (`B2g`): xz |
| `C3v` | `A1`: z2. `E`: (xz, yz); (x2-y2, −xy) |
| `D3`, `D3d` | `A1` (`A1g`): z2. `E` (`Eg`): (yz, −xz); (x2-y2, −xy) |
| `D3h` | `A1'`: z2. `E'`: (x2-y2, −xy). `E"`: (xz, yz) |
| `C4v` | `A1`: z2. `E`: (xz, yz). `B1`: x2-y2. `B2`: xy |
| `D4`, `D4h` | `A1` (`A1g`): z2. `E` (`Eg`): (yz, −xz). `B1` (`B1g`): x2-y2. `B2` (`B2g`): xy |
| `D2d` | `A1`: z2. `B2`: xy. `E`: (yz, xz). `B1`: x2-y2 |
| `C5v` … `C8v`, `C∞v` | `A1` (`Σ+`): z2. `E1` (`Π`): (xz, yz). `E2` (`Δ`): (x2-y2, xy) |
| `D5` … `D8` | `A1`: z2. `E1`: (yz, −xz). `E2`: (x2-y2, xy) |
| `D5d`, `D6h`, `D7d`, `D8h` | `A1g`: z2. `E1g`: (yz, −xz). `E2g`: (x2-y2, xy) |
| `D5h`, `D7h` | `A1'`: z2. `E1"`: (xz, yz). `E2'`: (x2-y2, xy) |
| `D4d`, `D6d` | `A1`: z2. `E3` (`E5`): (xz, yz). `E2`: (x2-y2, xy) |
| `D∞h` | `Σg+`: z2. `Πg`: (xz, yz). `Δg`: (x2-y2, xy) |
| `O`, `Oh` | `E` (`Eg`): (z2, x2-y2). `T2` (`T2g`): (xz, yz, xy) |
| `Td` | `T2`: (xy, yz, xz). `E`: (z2, x2-y2) |

Groups with the inversion have `g` labels here, as for the rotations (item 3): both the axial vector and the tensor of
rank 2 are even. For `G × C_i` with the labels of `G` (section 11) the operators carry the parity `+1`, so the reduced
integrals below vanish unless `p_a p_b p_c p_d = +1` (one-electron: `p_a p_d = +1`).

*(c) The spin.* For a symmetric traceless `T` and two vector operators that commute (the spins of the two electrons)

`Σ_ab T_ab s_a s′_b = Σ_m W_m [s ⊗ s′]^(2)_m`,   `[s ⊗ s′]^(2)_m = Σ (1μ 1ν|2m) s_μ s′_ν`

(spherical components as in item 4; the parts of rank 0 and 1 vanish), `W^κ_(qm)` = `lfrank.spin_W(T^κ)` [check: on two
spins 1/2, all components of all groups]. Since `d` is symmetric and traceless,
`Σ_ab d_ab X_a Y_b = Σ_(κ q) d^κ_q Σ_ab T^κ_(q, ab) X_a Y_b` with `d^κ_q = Σ_ab T^κ_(q, ab) d_ab` (the copies of `κ`
counted separately). For the spin–orbit part `G^κ_q = Σ_u e^κ_q[u] G_u` and `V^κ_(qμ)` of items 3 and 4.

*(d) Reduced integrals.* Let `X_q(a_i b_j | c_k d_l)` be the component `q` of a two-electron spatial operator of rank
`κ` between the orbitals of the shells (`G^κ_q` or `d^κ_q`). With

`T^(κ₁κ₂κ)(i, j, k, l, q) = Σ_(q₁ q₂) B^(κ₁ κ₂ → κ)[(q₁, q₂), q] B^(κ₁ γ_b → γ_a)[(q₁, j), i] B^(κ₂ γ_d → γ_c)[(q₂, l), k]`

(norm² `[γ_a][γ_c][κ]/([κ₁][κ₂])`, orthogonal for different `(κ₁, κ₂)`),

`x^(κ₁κ₂)_κ(ab|cd) = ([κ₁][κ₂]/([γ_a][γ_c][κ])) Σ_(ijklq) T^(κ₁κ₂κ)(i, j, k, l, q) X_q(a_i b_j | c_k d_l)`,
`X_q(a_i b_j | c_k d_l) = Σ_(κ₁ ∈ γ_a⊗γ_b, κ₂ ∈ γ_c⊗γ_d) x^(κ₁κ₂)_κ(ab|cd) T^(κ₁κ₂κ)(i, j, k, l, q)`

(`lfrank.reduce_two_body`; the residual `X − Σ x T` is zero for integrals that move as the tables say, and is the test
of the program) [check].

*(e) The operators in the shell form.* With `c₂ = c(κ₁, k₁; γ_a, γ_b) c(κ₂, k₂; γ_c, γ_d)` (item 2) [check: for all
spin ranks `(k₁, k₂, k)`, all `κ₁, κ₂, κ`, random quartets of irreps of all 37 groups and coinciding shells, as
polynomials]:

`H_SO2 = Σ_κ Σ_(abcd) Σ_(κ₁κ₂) c₂ G^(κ₁κ₂)_κ(ab|cd) Σ_(qμ) V^κ_(qμ) ((a⁺_a ã_b)^(κ₁ 1) (a⁺_c ã_d)^(κ₂ 0))^(κ 1)_(qμ)`,
`c₂ = ε(κ₁; γ_a, γ_b) ε(κ₂; γ_c, γ_d) √([γ_a][γ_c]/([κ₁][κ₂]))`;

`H_SS = (g_e²α²/8) Σ_κ Σ_(abcd) Σ_(κ₁κ₂) c₂ d^(κ₁κ₂)_κ(ab|cd) Σ_(qm) W^κ_(qm) ((a⁺_a ã_b)^(κ₁ 1) (a⁺_c ã_d)^(κ₂ 1))^(κ 2)_(qm)`,
`c₂ = ½ ε(κ₁; γ_a, γ_b) ε(κ₂; γ_c, γ_d) √([γ_a][γ_c]/([κ₁][κ₂]))`.

`κ` runs over the irreps of the rotations (item 3) or of the tensors of rank 2 (item (b)), with their copies; the
products are in the written order `a⁺_a a⁺_c ã_d ã_b`, over all ordered shells, coinciding or not, with no
one-electron correction (as in section 5). Between components of CSFs it is item 4 with `R_κ = Σ c₂ x ⟨Ψ‖T‖Φ⟩` and,
for `H_SS`, `W` and `⟨2 m S_Φ M′|S_Ψ M⟩` in place of `V` and `⟨1 μ …⟩`; the reduced elements of the products are those
of item 1 (the chains with the root `(κ, k)`, `k = 1, 2`).

*(f) Which reduced integrals are independent.* hexpr's integrals over real orbitals: `g_u` is imaginary,
antisymmetric in `(pq)` and symmetric in `(rs)`; `d_ab` is real, symmetric in `(pq)`, in `(rs)`, and under
`(pq) ↔ (rs)`. Then, with `s₁, s₂` the signs of `(pq)` and `(rs)` (`−1, +1` for `g`; `+1, +1` for `d`), `η` of
section 10 and `ζ(κ₁, κ₂, κ)` the exchange sign of the couplings (`B^(κ₂κ₁→κ)[(q₂, q₁), q] = ζ B^(κ₁κ₂→κ)[(q₁, q₂), q]`,
`lfshell.swap_sign`):

- `x^(κ₁κ₂)(ba|cd) = s₁ η(κ₁; γ_b, γ_a) √([γ_a]/[γ_b]) x^(κ₁κ₂)(ab|cd)`;
- `x^(κ₁κ₂)(ab|dc) = s₂ η(κ₂; γ_d, γ_c) √([γ_c]/[γ_d]) x^(κ₁κ₂)(ab|cd)`;
- for `d`: `d^(κ₂κ₁)(cd|ab) = ζ(κ₁, κ₂, κ) d^(κ₁κ₂)(ab|cd)`; `g` has no such relation;
- `g^(κ₁κ₂)` is imaginary, `d^(κ₁κ₂)` real;
- `G^(κ₁κ₂)(ab|cd) = g^(κ₁κ₂)(ab|cd) + 2 ζ(κ₁, κ₂, κ) g^(κ₂κ₁)(cd|ab)`, so only `g` is kept (`G` has no symmetry of
  its own under the label permutations).

So `g` needs the unordered pairs `(ab)`, `(cd)` (four-fold), `d` also the unordered pair of pairs (eight-fold, as `X^κ`
of `H`). For `a = b` only the `κ₁` with `s₁ η(κ₁; γ_a, γ_a) = +1` remain (for `g` the antisymmetric part of `γ_a ⊗ γ_a`,
for example `T₁` inside a `t₂` shell); likewise `c = d` with `κ₂`. [check: all of these on the random integrals of
item (h), and the control without `ζ` fails]

*(g) The skeleton of section 17.* It applies unchanged to these integrals. The summand of `x^(κ₁κ₂)_κ` is the
contraction of the integrals with `T^(κ₁κ₂κ)`, which includes the operator component `q`; when the integrals move with
the blocks and their Cartesian components rotate as the operator (the axial vector, the tensor of rank 2, in the frame
of the table), the summand is invariant, so item 2 of section 17 holds with one change: `W` is the group of the
label permutations that leave the **kernel** unchanged up to a sign, and the skeleton takes the integrals on `W Q₀`
with that sign. For `g`: the four permutations inside the pairs, `(pq) → (qp)` with `−1`, `(rs) → (sr)` with `+1`; not
the exchange of the pairs. For `d`: all eight, with `+1`. The weights are those of item 1 for this `W`. Compute `g`
and `d` from the skeleton, then `G` by item (f); all Cartesian components (3 of `g`, 6 of `d`) are needed at each
representative. For `G × C_i` with the labels of `G`, item 2 of section 17 holds as it is (the operators are even).
[check: three H atoms in `C3v` with an `s` and a `p` function on each, so that the group moves `p` blocks between atoms;
random integrals that move as the axial vector (with the symmetry of `g`) and as a tensor of rank 2 (with that of `d`);
shells `a₁ e e a₂` as intertwiners: all reduced integrals from the skeleton (86 orbits of `G × W` for `g`, 50 for `d`,
among 1,296 quartets) equal those from all integrals; the control with the exchange of the pairs put into `W` of `g`
fails.]

*(h) Tests.* `check_rank2_ops.py`: items (a) to (g); the operators of (e) against the definitions of (a) on all
determinants of 2 and 3 electrons and between components of CSFs, with integrals that move as the axial vector and as
the tensor of rank 2 (averages over the group of random integrals with the symmetries of (f)): `C3v` (`a₁ e e a₂`),
`D∞h` (`σg⁺ πg πu σg⁻`), and the shells of the harmonics `l = 1, 2` of `O` and `C∞v`. Controls: `ε` left out of `c₂`,
`ζ` left out of `G`, the sign of `xy` in `CART2` flipped, the exchange of pairs in the skeleton of `g`. Numbers: 5,202 constants `c₂`; the operators agree to 1e-12 on all determinants in the six cases;
11,904 elements between CSFs (2,590 not zero), largest difference 5e-13.

*(i) A closed core* (contract 1.42, hexpr R42) [Lean, `SymCore`: `core_so2`, `so2_core_g`, `core_ss`; check,
`check_core_rank.py`]. Let the spatial orbitals `k ∈ K` be doubly occupied in bra and ket. Written as
`½ Σ V a⁺_a a⁺_c a_d a_b` over spin-orbitals `a = (p, σ)` with `V` symmetrized in the two electrons,

- `H_SO2`: `V(a, b, c, d) = Σ_u [G_u(pq|rs) s_u(σσ′) δ(ττ′) + G_u(rs|pq) s_u(ττ′) δ(σσ′)]`,
- `H_SS`: `V(a, b, c, d) = 2 Σ_ij D_ij(pq|rs) s_i(σσ′) s_j(ττ′)`, `D = (g_e² α²/8) d`,

both satisfy the hypothesis `V(a, b, c, d) = V(c, d, a, b)` of section 9, whatever the symmetry of `G` (for `H_SS` from
`d_ij = d_ji` and `d(pq|rs) = d(rs|pq)`). So section 9 applies: between CSFs whose core is closed in both, the core drops
out and leaves `h_eff(a, b) = Σ_(k∈K, σ) (V(a, b, k, k) − V(a, k, k, b))` and `E_core`.

- For `H_SO2` (`tr s_u = 0`) the core leaves a **one-electron operator of spin rank 1**, added to `ℓ_u` of item 4, and
  **no core energy**:
  `λ_core,u(p, q) = Σ_k [2 G_u(pq|kk) − G_u(pk|kq) − G_u(kq|pk)] = Σ_k [2 g_u(pq|kk) − 3 g_u(pk|kq) − 3 g_u(kq|pk)]`
  (the second form from `G = g + 2gᵀ` and `g(kk|pq) = 0`, `so2_core_g`). This is hexpr's
  `Σ_kl D_kl [g(pq|kl) − 3/2 g(pk|lq) − 3/2 g(lq|pk)]` with `D_kl = 2 δ_kl`.
- For `H_SS` it leaves **nothing**: no one-electron term of any spin rank and no energy. The direct term vanishes with
  `tr s = 0`; the exchange term is `Σ_ij D_ij s_i s_j`, of which only `½{s_i, s_j} = ¼ δ_ij` survives (`D` symmetric
  in `i, j`), and `Σ_i D_ii = 0`.

The hypotheses on `s` in Lean are `tr s_u = 0` and `s_i s_j + s_j s_i = ½ δ_ij` (`spinHalf`: `σ/2` meets them). The
chains are those of section 9: the closed shells are dropped and do not change the coupling of the rest (they are `A₁`,
`S = 0`), also for operators with a rank; for a pair with core excitations, subtract the shells open in that pair from
`λ_core` as in section 9. This is **exact** for a closed core; it is not a mean field of open shells. For atoms, see
section 26, item 8. [check: determinants with 2 core and 3 active orbitals, 1 to 3 active electrons, random `g` and `d`:
`H_SO2` = active + `λ_core` to 4e-15 (core term 17.6), `H_SS` core term 1e-14; controls: the coefficients `(1, 1)`,
`(3/2, −3/2)`, `(1, 2)` in place of `(3/2, 3/2)` and `d` with a trace fail.]

The mean-field approximations of open shells (SOMF and the like) and the reduction to the double group are not written
here; a closed core is item (i).

**6. Form 2 for operators with a rank: the change of shells on the labels** (contract 1.20, hexpr R30). The formulas of
section 16, item 5 hold for every rank. If the shells change by `F′_a = Σ_μ C_μa F_μ` (real `C`, between shells of the
irrep of `a`, the same coefficient for every component),

`λ′^κ(a, d) = Σ C_μa C_νd λ^κ(μ, ν)`   (`γ_μ = γ_a`, `γ_ν = γ_d`; the same `κ` and the same copy of `κ`),

`x′^(κ₁ κ₂)_κ(ab|cd) = Σ C_μa C_νb C_ρc C_σd x^(κ₁ κ₂)_κ(μν|ρσ)`   (the same `κ₁`, `κ₂`, `κ` and copy),

for the one-electron integrals of section 19, items 1–3 (spin–orbit, hyperfine) and the two-electron ones of item 5
(`H_SO2`, `H_SS`) alike [Lean: `OrbShell.reduced_sum`, linear in the shell of one place, applied place by place;
`OrbShell.one_body_rank_sum` for one electron, both places]. The reason is the same as for `X^κ`: the integrals are
linear in each shell, and on every shell they are the reduced number times the same coupling of the table. Hence:

- *The skeleton (section 17, item 4).* Reduce the quartets of the skeleton to the shells `μ` of symmetry orbitals and
  drop the components there, as for `H`; the weights `W` of item 5 (g) (four signed terms for `g`, eight for `d`) and the
  zero of the odd products of `G × C_i` (section 17, item 2) act on the AO quartets and on the labels of `μ`, before
  the change of shells, and do not change. The change needs all ordered labels (`x(νμ|ρσ)` from `x(μν|ρσ)` by `η`),
  as in section 16, item 5.
- *The stored integrals (item 5 (f)).* The independent reduced integrals and the relations `η`, `ζ` depend on the
  irreps only, so they are the same on the shells `μ` and on the shells `a`, and the change commutes with them: the
  stored set of `μ` goes to the stored set of `a`, an odd product stays zero.
- *What fails.* Coefficients that depend on the component (or that mix different irreps, or a shell with another
  basis of its irrep) do not give a shell; then the integrals have no reduced form.

[check: `check_rank_transform.py`: `C3v`, shells `A₁ E A₁ E A₂`, random covariant integrals; one electron (axial), 24
reduced integrals; `H_SO2` 1,200 and `H_SS` 2,001 reduced integrals; the labels against the reduction of the
transformed integrals agree to 2e-15, the relations of `x′` hold; control: coefficients `C (1 + 0.3 i)` give a
residual 0.3 and fail.]


## 20. Time reversal on the CSFs of the shells

(Contract 1.19, hexpr R33. Non-relativistic: real spatial orbitals, the spin carried separately. Checked, except the
law on one spin, which is proved.)

**1. The operator, and its overall phase (the convention of the contract).** `Θ` is antilinear, `Θ |0⟩ = |0⟩`, and

`Θ a⁺_(i ↑) Θ⁻¹ = a⁺_(i ↓)`,   `Θ a⁺_(i ↓) Θ⁻¹ = −a⁺_(i ↑)`,   that is `Θ a⁺_(i m) Θ⁻¹ = (−1)^(½ − m) a⁺_(i, −m)`

for every real spatial orbital `i` (the component `i` of a shell does not change). On a determinant
`a⁺_(p₁) ⋯ a⁺_(pₙ) |0⟩` every factor is replaced in place (no reordering), and the coefficients are conjugated. The same
law holds for `ã` of section 4: `Θ ã_(i m) Θ⁻¹ = (−1)^(½ − m) ã_(i, −m)`; hence for every coupled product of `a⁺` and `ã`
with Condon–Shortley spin couplings and real group couplings, `Θ T^(κ k)_(q μ) Θ⁻¹ = (−1)^(k − μ) T^(κ k)_(q, −μ)`
(from `⟨k₁ −μ₁ k₂ −μ₂ | k −μ⟩ = (−1)^(k₁ + k₂ − k) ⟨k₁ μ₁ k₂ μ₂ | k μ⟩`).

**2. On the CSFs.** For every multiplet whose component `M = S` is a real combination of determinants and whose other
components come from `S₋` with the Condon–Shortley factors (the states of the shells, `tools/gen_shells.py`, and the
CSFs coupled from them, section 4):

`Θ |CSF; g, M⟩ = (−1)^(S − M) |CSF; g, −M⟩`,

with no other phase: it depends neither on the intermediate couplings, nor on the states of the shells, nor on the
component `g` of `Γ`. (Reason: the CSFs coupled electron by electron from `|0⟩` obey it by item 1 and span the spin-`S`
states of each `M = S` space; both sides are linear over the reals, so it holds for every real multiplet.) For a vector
`v = Σ x_(CSF, g, M) |CSF; g, M⟩` in the components of hxsomat, `(Θ v)_(CSF, g, M) = (−1)^(S + M) conj(x_(CSF, g, −M))`.
On one spin `S = n/2` with the weight basis `x^(n−k) y^k` of LeanFS (`Su2Corep.spin`): **`Su2Corep.tr_mono`**,
`T (x^(n−k) y^k) = (−1)^k x^k y^(n−k)`, `k = S − M` (proved; `tr_mono_real` for real multiples).

**3. `Θ² = (−1)^N`** on `N` electrons (from item 1; on a channel `Su2Corep.T_sq`, `T² = (−1)^n`).

**4. The operators.** With real orbitals, the integrals of `l`, `l/r³` and of the two-electron spin–orbit operator
are `i` times real, those of `h`, `1/r₁₂`, `δ(r)`, `∂_a∂_b (1/r)` and of the spin–spin tensor are real. Hence
`Θ O Θ⁻¹ = O` for `H` (one and two electrons), `H_SO` (sections 19.1, 19.4), `H_SO2` and `H_SS` (19.5), and
`Θ F Θ⁻¹ = −F` for the hyperfine operators of section 19.2 (`fc`, `sd`: spin rank 1, real; `pso`: spin rank 0, `i` times
real), and for `S_u`, `L_u`, `J_u`. The rule is: a spin rank `k` gives `(−1)^k`, an imaginary integral gives `−1`.

**5. Linear molecules.** `Θ J_z Θ⁻¹ = −J_z` and `Θ H Θ⁻¹ = H`, so `Θ` maps a level `v` of `J_z = W` to a level of
`J_z = −W` with the same energy; on the real components `(c, s)` of a shell `Θ` acts as the conjugation, so it
exchanges `c ± i s`. For `W = 0` (`N` even, `Θ² = +1`) `Θ` maps the block to itself; a level that is not degenerate in
the block has `Θ v = e^(iφ) v`, and the phase can be made `1` by the choice of `v`: `Θ` gives no label there. `0⁺` and
`0⁻` (`Σ⁺`, `Σ⁻`) are told apart by the reflection `σ_v`, not by `Θ`.

[check: `check_time_reversal.py`: item 2 on all multiplets of the shells and all CSFs of 2 or 3 electrons in eight
spaces (`C3v`, `C4v`, `C∞v`, `O`, `Td`, `D2d`), 98 multiplets of shells and 104 CSFs, largest difference 2e-15; item 3
on random vectors of 0–4 electrons; item 4 for random integrals of each kind on all determinants of 1–3 electrons
(`C3v`, `C∞v`); item 5 with `H = h + H_SO` of the atoms `l = 1, 2` in `C∞v`. Controls: without `(−1)^(S − M)`, and
`H_SO` with a real antisymmetric `l`, fail.]

## 21. Hyperfine operators of equivalent nuclei

(Contract 1.21, hexpr R34. Checked; the formulas are representation theory of the tables, no new Lean statement.)

**1. The set of nuclei as a tensor of the group.** Let the group move the nuclei `{A₁, …, Aₙ}` (one orbit; `A₁` the
representative; `g Aᵢ = A_(π_g i)`). The one-electron operators `o^(Aᵢ)_h` of one kind, `h` the components of its spatial
rank (`fc`: one; `pso`: the axial vector `(x, y, z)`; `sd`: the symmetric traceless tensors `E_h` of `lfrank.CART2`),
move as

`R(g) o^(Aᵢ)_h R(g)⁻¹ = Σ_h′ D(g)_(h′h) o^(A_(π_g i))_h′`

(`D = 1`, `det(R) R`, `D⁽²⁾` on `E_h`), that is with `M(g)` = (the permutation of the nuclei) ⊗ `D(g)` on the index
`(i, h)`. Its parts in the irreps of the table,

`o^(κ r q) = Σ_(i h) c^(κ r q)_(i h) o^(Aᵢ)_h`,   `M(g) c^(κ r q) = Σ_q′ ρ_κ(g)_(q′q) c^(κ r q′)`,

are tensors of the group (irrep `κ`, copy `r`, component `q`) with the spin rank of the kind, so they go to
`hxr_prop` in the form of section 19.2 as they are. **Convention of the contract** (`tools/lfnuclei.py`,
`orbit_tensors`): the copies as the couplings of the tables: candidates `e_(i h)` in lexicographic order (`i` first),
`w = P^κ_00 e` for the first candidate whose projection is independent of the earlier copies (orthogonalized,
normalized), the components `P^κ_q0 w`, `P^κ_kl = (d_κ/|G|) Σ_g ρ_κ(g)_kl M(g)`. The `c` are real, orthonormal and
complete (`n · n_h` of them), so `Σ_(i h) o^(Aᵢ)_h I^(Aᵢ)_h = Σ_(κ r q) o^(κ r q) I^(κ r q)` with the nuclear spins
combined by the same `c`. The number of copies of the unit irrep is the number of components of `D` fixed by the
stabilizer of `A₁` (Frobenius reciprocity); for example `pso` has none in `T_d` (CH₄), `O_h` (H₆⁺), `D₃h`, `D₆h`.

**2. The integrals from the representative nucleus.** With `g_i A₁ = Aᵢ` and the functions of the program moved by
the group (`ρ_AO(g)`, as in section 17),
`⟨p| o^(Aᵢ)_h |q⟩ = Σ_h′ D(g_i)_(h h′) ⟨ρ_AO(g_i)⁻¹ p| o^(A₁)_h′ |ρ_AO(g_i)⁻¹ q⟩`:
the integrals of `A₁` alone give all the others (the origin of the operator moves with the functions). Then
`o^(κ r q)` by item 1, and the reduction to the shells of section 19.2. Summing the nuclei one by one gives the same.

**3. In a level: back to the representative.** For a level of a one-dimensional irrep `Γ` with spin `S`,
`P o^(A₁)_h s_w P = T_(h w) P S_w P` with `T` fixed by the stabilizer (`T = D(s)ᵀ T`), and `T^(i) = D(g_i) T` (the same
for every `g_i` with `g_i A₁ = Aᵢ`). Then `P o^(κ r q) s_w P = t^(κ r q)_w P S_w P` with
`t^(κ r q)_w = Σ c^(κ r q)_(i h) T^(i)_(h w)`, **zero unless `κ` is the unit irrep**, and

`T_(h w) = Σ_r c^(A₁ r)_(1 h) t^(A₁ r)_w`:

the representative from the unit irreps alone. For a level of a degenerate irrep (`E`, `T`) `P o^(Aᵢ) P` is not of the
form `T S` (it has orbital components); then the output is the reduced element of each `o^(κ r q)` between the
components of the level (section 19), and no `T` per nucleus.

**4. Output.** One operator per (kind, orbit, `κ`, `r`) with components `q`, named `<kind>@<orbit>:<κ>.<r>`; for a
one-dimensional level the `t^(A₁ r)` and the `T` of item 3. The orbit is given by its representative and the list
`π_g`. The fixed nuclei (section 19.2 as before) are the orbits of one nucleus.

[check: `check_nuclei.py`: `C2v` (NH₂), `C3v` (NH₃ and a general point), `D₃h`, `T_d` (CH₄), `O_h` (H₆⁺), `D₆h` (the H of
benzene), the kinds `fc`, `pso`, `sd`: 270 combinations, the law of item 1, orthonormal and complete, the copies of the
unit irrep; item 3 with random `T`; item 2 for `fc` with `s` functions on symmetric centres (2e-14). Control: the
permutation taken the other way (`g⁻¹`) fails.]

## 22. Atomic shells `jⁿ`: jj coupling with quasi-spin

A **`j` shell** is the `2j + 1` orbitals of one relativistic subshell `nκ`, `j` half-integer: one irrep of SU(2) with
time reversal and **no spin factor** (the spin is inside `j`). Its system is `sysSU2` (`LeanFS/HoleTop.lean`): the
channels are the doubled angular momenta `2J`, the couplings are the Clebsch–Gordan couplings of Lean (`D = ℝ`, no
multiplicity), and the orbitals of the shell are `V(2j)`. Everything in sections 1–10 that is stated for any `Sys`
holds for `j` shells with `sysSU2` in place of `G × SU(2)`; what changes is only that there is no spin label.

**1. States.** The states of `jⁿ` are labelled `[v, 2J]` (seniority, doubled `J`). For `j ≤ 7/2` the pair fixes a state;
for `j = 9/2` it does not (`(9/2)⁴`, `v = 4`, `J = 4` and `J = 6` twice; `check_j92.py`), and the states are labelled
`[v, 2J, α]` with the rule of item 7.

**2. One step and the chain.** Section 4 with `S = sysSU2`: the factor of a step is `(-1)^(p_B k) r_A r_B` times the
9-Γ, and the 9-Γ of the unitary couplings is `√([θ][Φ_k][g][Ψ′])` times the 9j `{h Θ θ; f Φ Φ_k; g Ψ′ Ψ_k}`
[Lean `orb_step`, `shell_tower_red` for any sequence of `j` shells, `nineU_ninej`; `HexprReduce` computes the same
product for hexpr's orbitals].

**3. Quasi-spin.** For `j` half-integer the form `β_t(u, w) = h(T u, w)` of the shell is antisymmetric
[Lean `Su2Corep.βj_anti`; `βj_eq`: it is `2j + 1` times Lean's form `bl`], nondegenerate and invariant (`βj_nondeg`,
`βj_inv`), with the standard orthonormal basis and its dual basis `T⁻¹ e` (`bj`, `bsj`, `βj_dual`). So the pair
operators `L`, `Λ` generate the quasi-spin (`QuasiSpin`, `Seniority.quasispin`): `n = v + 2k` electrons of seniority
`v` have quasi-spin `Q = (2j + 1 − 2v)/4` and `M_Q = (2n − 2j − 1)/4`.

- **Seniority conventions exist** [Lean `exists_senConv_j`]: for all `n` with `2n ≤ 2j + 1` there are orthonormal
  conventions in which the states of `v + 2k` electrons are the normalized quasi-spin multiplets
  `f_k = Lᵏ p / √(P_A(k))`, `A = 2j + 1 − 2v`, over primitive states `p` of `v` electrons (`senConv`, `ShellSen`).
  Above half filling the normalized seniority conventions are those of the holes (`HoweSenHole`, `Sys.senHi_b_up`).
- **The number of electrons enters only through the quasi-spin factors** [Lean `jcre_same`, `jcre_down`, in the
  seniority conventions built from any conventions of the primitive states]:

  `⟨jⁿ⁺¹ (v+1) k J ‖ a† ‖ jⁿ v k J₀⟩ = √((2j + 1 − 2v − 2k)/(2j + 1 − 2v)) ⟨j^(v+1) (v+1) J ‖ a† ‖ j^v v J₀⟩`,
  `n = v + 2k`, `2(v + 1 + 2k) ≤ 2j + 1`;

  `⟨jⁿ⁺¹ v (k+1) J ‖ a† ‖ jⁿ (v+1) k J₀⟩ = √(k + 1) ⟨j^(v+2) v 1 J ‖ a† ‖ j^(v+1) (v+1) J₀⟩`,
  `n = v + 1 + 2k`, `2(v + 2k + 2) ≤ 2j + 1`.

  So one table of reduced elements per seniority, `v → v ± 1` at the lowest number of electrons, gives all `n` below
  half filling; with item 4 all `n`. These are the quasi-spin Clebsch–Gordan coefficients of `a†` as a quasi-spin
  doublet (`create_norm`).

[check, `check_jshell_qs.py`: on determinants for `j = 3/2, 5/2, 7/2, 9/2`, the dimensions of the primitive spaces
`C(N, v) − C(N, v − 2)` and both factors as identities of matrix elements for random primitive states (1112 elements,
`9/2` included, where the factors do not need labels); in the certified tables `cfp_j*.json` both factors hold exactly
for the squares (6 identities) with the signs of `k = 0`. Control: the factor `1` in place of the quasi-spin factor fails
for every `k ≥ 1`.]

**4. Holes.** `⟨jᵏ⁺¹ … ‖ a† ‖ jᵏ …⟩` against `⟨j^(l+1) … ‖ a† ‖ jˡ …⟩`, `k + 1 + l = 2j + 1`, with the sign
`(-1)^(k + J + J₀ + q)` [Lean `jn_normalized`]; in the seniority conventions the gauge of holes of `v + 2a` electrons
is `(-1)ᵃ` times that of `v` electrons (`Sys.pairMat_senConv`).

**5. Tables.** `tables/lf/cfp_j3_2.json`, `cfp_j5_2.json`, `cfp_j7_2.json`: the reduced elements
`⟨jⁿ x ‖ a† ‖ jⁿ⁻¹ x₀⟩` (new electron first, `R_cfp`), labels `[v, 2J]`, certified (`TabShJ32`, `TabShJ52`,
`TabShJ72`); `atomops_j*.json`: one-body unit tensors and pair operators (not in the contract).

**The operators of a `j` shell** (contract 1.25, corrected in 1.26; relativistic stage step 4b): `tables/lf/shellops_j3_2.json`,
`shellops_j5_2.json`, `shellops_j7_2.json` (kind `shellops_j`, in the list of the contract; `tools/gen_shellops_j.py`).
The orbitals are `|j m⟩`, `m = j − t`, `t = 0 … 2j`; `ã_m = (−1)^(j−m) a_(−m)`; the coupled product with the
operator `A` on the left is `(A B)^k_μ = Σ ⟨k_A μ_A k_B μ_B|k μ⟩ A_(μ_A) B_(μ_B)` (Condon–Shortley); the operators
are `a†`, `ã`, `(a†ã)^k`, `(a†a†)^k`, `(ãã)^k`, `((a†a†)^(k₁) ã)^k`, `(a† (ãã)^(k₁))^k`, `((a†a†)^(k₁) (ãã)^(k₂))^k`,
ranks doubled, those that vanish identically left out (28, 67, 134 operators; 83, 838, 11074 reduced elements). The
reduced element `R` is defined by

`⟨J M| T_μ |J′ M′⟩ = ⟨k μ J′ M′|J M⟩ R`,

between the states of `cfp_j*.json` (all `M`, `J₋` applied to `M = J`). For `a†`, `R = R_cfp / √(2J + 1)`; for
`(a†ã)^k`, `R √(2J + 1) (−1)^(J − J′) = (−1)^(k+1) √(2k + 1) ⟨J‖Uᵏ‖J′⟩` with Racah's reduced element of
`Uᵏ = Σᵢ uᵏ(i)` (`⟨j‖uᵏ‖j⟩ = 1`); for `(a†a†)^J`, `R √(2J + 1)` is the pair element `P^J` of `atomops_j*.json`.
[Lean, certified: `TabOpsJ.J32.main`, `TabOpsJ.J52.main`, `TabOpsJ.J72.main`, every operator of the three tables
(`TabOpsJ.Ctx.Holds`): on every Fock space, every component of every operator has, between the states of the certified
cfp, the matrix elements `⟨k μ J′ M′|J M⟩ R` with the numbers of the table; every element, every zero. `a†`, `ã` are
checked by the kernel on the certified creation matrices (`TabOpsJ.Ctx.holds_dirI`). A product is checked from the
reduced elements of its factors alone (`TabOpsJ.Ctx.holds_rec`, `holds_recI`), with the product formula (all `k`, `J`
in this formula doubled)

`R_(XY)ᵏ (J, J′) = Σ_r (−1)^((k_X + k_Y + J′ + J)/2) √((k + 1)(J_r + 1)) {k_X k_Y k; J′ J J_r} R_X(J, r) R_Y(r, J′)`,

`r` over all terms of the intermediate number of electrons; it follows from the recoupling of two Clebsch–Gordan
coefficients, `RacahGeneral.cg_recouple`, and from the completeness of the states (`TabOpsJ.Ctx.sum_mult`). No matrix
data is trusted. check, `check_shellops_j.py`:
on determinants with orthonormal orbitals, without products of matrices over the states (1.1 million elements);
`a†` against `cfp_j*.json` exactly; `(a†ã)^k` against `Uᵏ`, `(a†a†)^J` against `P^J` of `atomops_j*.json`; the
quasi-spin factor of section 22 in the table; the exact squares (the decimals to 1e-13, the denominators only primes
below 20). Controls: `ã` without its sign, the factor `1` for the quasi-spin, fractions guessed from decimals.]

**The shell `(9/2)ⁿ`** (contract 1.27; step 4c; `tools/gen_jn.py`): `cfp_j9_2.json` (708 elements) and `shellops_j9_2.json`
(22 operators: `a†`, `ã`, `(a†ã)^k`, `(a†a†)^k`, `(ãã)^k`; 11,088 elements), same conventions, labels `[v, 2J, α]`, `bra` and
`ket` are `[n, v, 2J, α]`. Products of three and four operators are not tabulated: the formula above gives them
(`tools/jn.py`, `product`). [Lean, certified: `RedKer.J92.ok`, the numbers of `a†` satisfy the anticommutation relations in
reduced form (sums over terms), and `RedTab.cfp`: then orthonormal states with these reduced elements exist in every Fock
space; `RedKer.J92.main`: every element and every zero of the table. check, `check_jn.py`: all 1024 states on determinants,
`J₋`, `J_z`, the pair operator, every component of every operator.]

**6. At most two electrons, every `j`** (hexpr R35). The states are `|0⟩`, `j`, and `J = 0, 2, …, 2j − 1` once each
(`v = 0` for `J = 0`, else `v = 2`): `[v, 2J]` fixes them, `α = 1`. The reduced elements (in the sense of `R` above) are

| operator | from | to | `R` |
|---|---|---|---|
| `a†` | vacuum | `j` | `1` |
| `a†` | `j` | `J` (even) | `√2` |
| `ã` | `j` | vacuum | `√(2j + 1)` |
| `ã` | `J` (even) | `j` | `−√(2(2J + 1)/(2j + 1))` |

and `0` for odd `J`. [Lean, every `j` and every Fock space: `JPair.pr_orth`, `pr_even`, `acts_zero`, `acts_one`,
`acts_tl_one`, `acts_tl_two`, `tl_vac`; `acts_one` also says that the listed terms are complete.] With quasi-spin: `√2` for
`J = 0` is the factor `√(1/A)`, `A = (2j + 1)/2`, times `√(2j + 1)`. The coupled products at run time are the
product formula [Lean `RacahGeneral.Acts.comp`]; between states of at most two electrons the intermediate term of `(a†ã)^k` is
the vacuum or `j`, and that of `((a†a†)^k₁ (ãã)^k₂)^k` is the vacuum, so there is no sum. Example: `(a†ã)^k` on one electron
has `R = (−1)^(k+1) √((2k + 1)/(2j + 1))`. [check, `check_jn.py`: on determinants for `j = 1/2 … 15/2`.]

**7. The label `α`, and `jⁿ` for any `j` without states.** Where `[v, 2J]` repeats [check, dimensions, `v ≤ 4`,
`j ≤ 15/2`]: never for `j ≤ 7/2`; for `j = 9/2` first at `v = 4` (`J = 4, 6`, so `n = 4, 6`); for `j = 11/2, 13/2, 15/2`
already at `v = 3` (`n = 3`). **One rule for every `j`:**

- Go through the terms `(v − 1, J₀, α₀)` of `v − 1` electrons in this order: `J₀ = j` first, then `J₀` ascending, and
  `α₀` ascending. A term whose vector `[a† × (v − 1, J₀, α₀)]^J`, with its part of lower seniority taken away, is not a
  combination of the earlier ones gives the next state `α = 1, 2, …` (Gram–Schmidt), and the reduced element of `a†` from
  that term to the new state is positive.
- So the matrix of the elements (`α` against the terms) is in echelon form with positive pivots, which fixes it. For
  `(9/2)⁴`, `J = 4, 6`: `α = 1` has a parent `v = 3, J = 9/2`, `α = 2` has none.
- States of `v + 2k` electrons: the pair creation operator `Σ_(t < j) (−1)^t a†_t a†_(2j − t)` applied `k` times, normalized
  with a positive factor.
- **The tables `j ≤ 7/2` keep their signs.** In the signs of this rule these terms would have the opposite sign:
  `j = 5/2`: `[3, 9]`; `j = 7/2`: `[3, 3]`, `[3, 9]`, `[3, 11]`, `[3, 15]`, `[4, 4]`, `[4, 16]`.

The elements of `a†` follow from 6j symbols alone, `A(v) = (2j + 1)/2 − v`, `R₀` the element at the lowest number of electrons:

- `v < n`, the state with `k` pairs: from a term of seniority `v − 1`, `R = R₀ √((A(v − 1) − k)/A(v − 1))`; from a term `q` of
  seniority `v + 1`, `R = (−1)^(j + J − J_q) R₀(q, c) √((2J_q + 1)/(2J + 1) · k/A(v))`;
- `v = n`: from the Gram matrix of the vectors `[a† × p]^J`,
  `G_pp′ = δ_pp′ + (−1)^(J_p + J_p′) √((2J_p + 1)(2J_p′ + 1)) Σ_q {J_q j J_p; J j J_p′} R(p, q) R(p′, q)`, minus the part of the
  states with `v < n`, by the rule above.

`tools/jn.py` computes this exactly: `n ≤ 4` for `j = 15/2` in less than a second, all `n` for `j = 11/2` as well. [check: the
squares of the three certified tables, the sums over the parents; for `9/2` the result is certified. The recursion itself
is not a Lean theorem; `RedTab.cfp` certifies any result of it by a finite check.]

No published table of jj reduced elements has been compared: the references at hand
(`refs/atomic`) describe the method only.

## 23. Atomic shells `lⁿ` of LS coupling, any `l`

The tables `cfp_d`, `cfp_f` end at `l = 3`. This section gives every `l` without a table. It is section 22, items 6 and 7,
with two angular momenta: an electron has `(1/2, l)`, a term has `(S, L)`, and every phase, dimension, Clebsch–Gordan
coefficient and 6j symbol becomes the product of the one for `S` and the one for `L`.

**1. Conventions.** `⟨S M_S L M_L|a†_(m s)|S′ M_S′ L′ M_L′⟩ = ⟨l m L′ M_L′|L M_L⟩ ⟨½ s S′ M_S′|S M_S⟩ R`, and
`ã_(m s) = (−1)^(l − m + ½ − s) a_(−m, −s)`. **`R` is not normalized as in the tables:** the values of `cfp_d.json`,
`cfp_f.json` are `√((2S + 1)(2L + 1)) R`, with `(S, L)` of the term on the left.

**2. At most two electrons.** The terms are `|0⟩`, `(½, l)`, and for two electrons `L = 0, 1, …, 2l` once each, with
`S = 0` for even `L` and `S = 1` for odd `L` (`v = 0` for `L = 0`, else `v = 2`). `(S, L)` fixes them.
**The labels, every `l`** (contract 1.37, hexpr R39, item 3): `[v, 2S, 2L]` = `[0, 0, 0]` for the vacuum, `[1, 1, 2l]` for one
electron, `[0, 0, 0]` and `[2, 2(L mod 2), 2L]`, `L = 1 … 2l`, for two; `α = 1` throughout (written where a table has four
labels). Within each `n` the states are in the order of `(v, 2S, 2L)`, as in `shellops_p` and `shellops_d`. Every element of
`a†` in the table below is positive, and the parts `n ≤ 2` of `cfp_p`, `cfp_d`, `cfp_f`, `shellops_p` and `shellops_d` are these
values with these signs (for `cfp_f` the labels `W, U, τ` are one-to-one with these for `n ≤ 2`), so a shell cut at two
electrons and a table can be mixed [check, `check_cut.py`, `l = 0 … 7`]. The parity of a state is `l n mod 2` (section 24,
item 2). The table of the real harmonics (section 24, item 1) goes to `l = 6`, with the rule for any `l`.

| operator | from | to | `R` |
|---|---|---|---|
| `a†` | vacuum | `(½, l)` | `1` |
| `a†` | `(½, l)` | `(S, L)`, `L + S` even | `√2` |
| `ã` | `(½, l)` | vacuum | `√(2(2l + 1))` |
| `ã` | `(S, L)`, `L + S` even | `(½, l)` | `−√((2S + 1)(2L + 1)/(2l + 1))` |

and `0` for odd `L + S`. [Lean, every `l` and every Fock space: `LSPair.pr_orth`, `pr_even`, `acts_zero`, `acts_one`,
`acts_tl_one`, `acts_tl_two`, `tl_vac`, the values `tl_one_val`, `tl_two_val`. check, `check_lsn.py`: on determinants,
`l = 0 … 6`.]

**3. Coupled products.** `(X Y)^(κ k)`, `X` on the left, has the element `Σ_q R_X(c, q) R_Y(q, p) U_S U_L`, where `U` is the
recoupling coefficient of the product formula of section 22 (`recU`), once with the spins and once with the orbital ranks
[Lean `RacahGeneral.Acts2.comp`]. Up to two electrons the sum has one term for the operators of section 22, item 6.
The six products of section 2 between states with at most two electrons, every `l`, with the intermediate states among
those of 0, 1 and 2 electrons only [Lean, `LSPair.acts_CA_one`, `acts_CA_two`, `acts_CC`, `acts_AA`, `acts_CCA`, `acts_CAA`,
`acts_CCAA`; `rAA_zero`: `(ã ã)^(0 0)` takes only `[0, 0, 0]` to the vacuum. check, `check_cut.py`: every element on
determinants, `p`, `d`, `f`, and `g` (every 5th product of three and four operators), error `1.1e-14`]. On a shell cut at
two electrons these are the elements of the whole shell (section 2, "Shells cut at `N` electrons").

**4. Where `(v, S, L)` repeats** [check, dimensions, `v ≤ 4`, `l ≤ 6`]: never for `l ≤ 2` (for `l = 2` every `n = 0 … 10`
including `v = 5`: the labels `[v, 2S, 2L]` of `shellops_d` are all different and their dimensions add up to `C(10, n)`
[check, `check_lsd.py`]); for `l = 3, 4, 5, 6` already at
`v = 3`, so from three electrons on. For `l = 3` there `²D`, `²G`, `²H` twice each; for `l = 4`: `²D ²F ⁴F ²G ²I ²K ²L` twice,
`²H` three times.

**5. The label `α`, one rule for every `l`.** The labels are `[v, 2S, 2L, α]`, `α = 1, 2, …`. The parents are the terms of
seniority `v − 1` of `v − 1` electrons, in this order: `(S₀, L₀) = (½, l)` first, then `S₀` ascending, then `L₀` ascending,
then `α₀` ascending. Gram–Schmidt in this order; the element of `a†` from the pivot parent is positive. The states of
`v + 2k` electrons come from the pair creation operator `Σ_m (−1)^(l − m) a†_(m ↑) a†_(−m ↓)`, with a positive factor.

- **`cfp_f` keeps its labels** `(W, U, τ)`. For the repeated `(v, S, L)` they are another orthonormal basis of the same space.
  The two bases are connected by one orthogonal matrix per `(v, S, L)`, the same for all `n` [check, `n ≤ 7`].
- **`cfp_d` keeps its signs.** In the signs of this rule these terms `[v, 2S, 2L]` would have the opposite sign: `[3, 1, 8]`,
  `[3, 3, 6]`, `[4, 0, 6]`, `[4, 2, 6]`, `[4, 2, 10]`, `[4, 4, 4]`, `[5, 1, 6]`, `[5, 1, 8]`, `[5, 1, 12]`, `[5, 5, 0]`.
- Do not mix the numbers of `tools/lsn.py` with those of a table inside one shell.

**6. Three and more electrons.** With `A(v) = 2l + 1 − v`, `[t] = (2S + 1)(2L + 1)` and `R₀` the element at the lowest number of
electrons:

- `v < n`, the state with `k` pairs: from a term of seniority `v − 1`, `R = R₀ √((A(v − 1) − k)/A(v − 1))`; from a term `q` of
  seniority `v + 1`, `R = (−1)^(½ + S − S_q + l + L − L_q) R₀(q, c) √([q]/[c] · k/A(v))`;
- `v = n`: the rule of item 5 on the Gram matrix of the vectors `[a† × p]^(S L)`,
  `G_pp′ = δ_pp′ + (−1)^(S_p + S_p′ + L_p + L_p′) √([p][p′]) Σ_q {S_q ½ S_p; S ½ S_p′} {L_q l L_p; L l L_p′} R(p, q) R(p′, q)`,
  minus the part of the states with `v < n`.

`tools/lsn.py` (`shell(l, nmax)`, `annihilation`, `product`, `closed`) computes this exactly, as signed squares of rationals:
`g^(≤4)` (104 terms for `g⁴`, 1,527 elements in all) in 0.3 s, `i^(≤4)` in 3 s. [check, `check_lsn.py`: all squares of `cfp_d`;
`cfp_f` as in item 5; on determinants every component of `a†` for `pⁿ`, `dⁿ`, `f^(≤4)`, `g^(≤4)`, `h^(≤3)`, `i^(≤3)`. The
recursion is not a Lean theorem. `cfp_d`, `cfp_f` are exact and checked, not certified; for `l ≥ 4` there is no table;
for the certified `p` shell see section 24, for the certified `d` shell (`shellops_d`) section 25.]

## 24. Atomic orbitals: the real basis, `O(3) × SU(2)`, the certified `p` shell

hexpr's request R36. Section 23 is written in the standard basis `|l m⟩`; a program uses real orbitals. Items 1 and 2 say
when the numbers of sections 1 to 23 hold for them, item 3 is the first LS shell with a kernel certificate.

**1. The real basis.** `l` is an integer. Time reversal is antilinear, `T|l m⟩ = (−1)^(l − m)|l −m⟩`, `T² = 1`.

- *The basis.* `r` are the real spherical harmonics (Condon–Shortley), components in the order `m = 0, 1c, 1s, 2c, 2s, …`
  (`l = 1`: `z, x, y`): `r_0 = |l 0⟩`, `r_(mc) = (|l −m⟩ + (−1)^m |l m⟩)/√2`, `r_(ms) = i(|l −m⟩ − (−1)^m |l m⟩)/√2`.
  `t = i^(l mod 2) r` is fixed by `T`. [check: `r` from these formulas is the Cartesian table, `l ≤ 6`; `t` is fixed by `T`, `l ≤ 6`.]
- *The table of `r`* (hexpr R38, item 2). On the unit sphere `r = N · P(x, y, z)`; off it divide by `|x|^l`. Every `N` is
  positive; this fixes the sign of every component.

  | `l` | Components | `P` | `N` |
  |---|---|---|---|
  | 0 | `0` | `1` | `√(1/(4π))` |
  | 1 | `0`, `1c`, `1s` | `z`, `x`, `y` | `√(3/(4π))` |
  | 2 | `0` | `3z² − r²` | `√(5/(16π))` |
  | | `1c`, `1s` | `xz`, `yz` | `√(15/(4π))` |
  | | `2c` | `x² − y²` | `√(15/(16π))` |
  | | `2s` | `xy` | `√(15/(4π))` |
  | 3 | `0` | `z(5z² − 3r²)` | `√(7/(16π))` |
  | | `1c`, `1s` | `x(5z² − r²)`, `y(5z² − r²)` | `√(21/(32π))` |
  | | `2c` | `z(x² − y²)` | `√(105/(16π))` |
  | | `2s` | `xyz` | `√(105/(4π))` |
  | | `3c`, `3s` | `x(x² − 3y²)`, `y(3x² − y²)` | `√(35/(32π))` |
  | 4 | `0` | `35z⁴ − 30z²r² + 3r⁴` | `√(9/(256π))` |
  | | `1c`, `1s` | `x(7z³ − 3zr²)`, `y(7z³ − 3zr²)` | `√(45/(32π))` |
  | | `2c`, `2s` | `(7z² − r²)(x² − y²)`, `xy(7z² − r²)` | `√(45/(64π))`, `√(45/(16π))` |
  | | `3c`, `3s` | `z(x³ − 3xy²)`, `z(3x²y − y³)` | `√(315/(32π))` |
  | | `4c`, `4s` | `x⁴ − 6x²y² + y⁴`, `x³y − xy³` | `√(315/(256π))`, `√(315/(16π))` |
  | 5 | `0` | `63z⁵ − 70z³r² + 15zr⁴` | `√(11/(256π))` |
  | | `1c`, `1s` | `x(21z⁴ − 14z²r² + r⁴)`, `y(21z⁴ − 14z²r² + r⁴)` | `√(165/(256π))` |
  | | `2c`, `2s` | `(3z³ − zr²)(x² − y²)`, `xy(3z³ − zr²)` | `√(1155/(64π))`, `√(1155/(16π))` |
  | | `3c`, `3s` | `(9z² − r²)(x³ − 3xy²)`, `(9z² − r²)(3x²y − y³)` | `√(385/(512π))` |
  | | `4c`, `4s` | `z(x⁴ − 6x²y² + y⁴)`, `z(x³y − xy³)` | `√(3465/(256π))`, `√(3465/(16π))` |
  | | `5c`, `5s` | `x⁵ − 10x³y² + 5xy⁴`, `5x⁴y − 10x²y³ + y⁵` | `√(693/(512π))` |
  | 6 | `0` | `231z⁶ − 315z⁴r² + 105z²r⁴ − 5r⁶` | `√(13/(1024π))` |
  | | `1c`, `1s` | `x(33z⁵ − 30z³r² + 5zr⁴)`, `y(33z⁵ − 30z³r² + 5zr⁴)` | `√(273/(256π))` |
  | | `2c`, `2s` | `(33z⁴ − 18z²r² + r⁴)(x² − y²)`, `xy(33z⁴ − 18z²r² + r⁴)` | `√(1365/(2048π))`, `√(1365/(512π))` |
  | | `3c`, `3s` | `(11z³ − 3zr²)(x³ − 3xy²)`, `(11z³ − 3zr²)(3x²y − y³)` | `√(1365/(512π))` |
  | | `4c`, `4s` | `(11z² − r²)(x⁴ − 6x²y² + y⁴)`, `(11z² − r²)(x³y − xy³)` | `√(819/(1024π))`, `√(819/(64π))` |
  | | `5c`, `5s` | `z(x⁵ − 10x³y² + 5xy⁴)`, `z(5x⁴y − 10x²y³ + y⁵)` | `√(9009/(512π))` |
  | | `6c`, `6s` | `x⁶ − 15x⁴y² + 15x²y⁴ − y⁶`, `3x⁵y − 10x³y³ + 3xy⁵` | `√(3003/(2048π))`, `√(3003/(512π))` |

  (`r²` here is `x² + y² + z²`.) A program that takes its orbitals from another code maps them onto this table,
  component by component and with these signs; the radial normalization is separate. [check, `check_realbasis.py`:
  the formulas above give `N · P` on a grid of the sphere, `l ≤ 3`; `CONST` holds the constants; the table
  `real_harmonics.json` against the formulas at random points of the sphere, `l ≤ 6`.]
  **Any `l`** (contract 1.39, hexpr R40, item 1). `P = Q_lm(z, r²) A_m(x, y)` for `mc` (and `m = 0`, `A_0 = 1`) and
  `P = Q_lm(z, r²) B_m(x, y)` for `ms`: `Q_lm` is `d^m P_l(z)/dz^m` made homogeneous of degree `l − m` with `r²`,
  `A_m = Re (x + iy)^m`, `B_m = Im (x + iy)^m`. `Q`, `A`, `B` have integer coefficients with greatest common divisor 1 and
  a positive leading coefficient (the highest power of `z` in `Q`, of `x` in `A_m` and `B_m`); the positive numbers taken
  out go into `N = √((2l + 1)/(4π) · (l − m)!/(l + m)!) · (√2 for m > 0) · (those numbers)`. This gives every row above.
  The table `tables/lf/real_harmonics.json` (kind `real_harmonics`, `tools/gen_realharm.py`) holds the rows for `l ≤ 6`,
  `N²π` exact and the polynomials also expanded in `x, y, z` (their coefficients again with greatest common divisor 1),
  so that a program can compare its orbitals with it: only the signs and the order of the components are to be matched,
  every `N` being positive.
- *(a), (b): the coupling is real.* In bases fixed by `T` the coupling `B^t(l₁ l₂ → L)[(a, b), c] =
  Σ conj(U₁) conj(U₂) ⟨l₁ m₁ l₂ m₂|L M⟩ U` (`U` the columns of `t`) is real: the Clebsch–Gordan coupling commutes with
  `T`, since `⟨−m₁ −m₂|−M⟩ = (−1)^(l₁ + l₂ − L) ⟨m₁ m₂|M⟩` and the phases `(−1)^(l − m)` give the same sign
  [Lean: `RacahGeneral.coup_real`, every `l`]. It is orthogonal and complete [check, `l₁, l₂ ≤ 3`].
- *(c): the space part of `ã` is `a`.* For `t` fixed by `T`, `Σ_m U_m (−1)^(l − m) a_(−m) = Σ_m conj(U_m) a_m = a_t`:
  the component `t` of `ã` is the annihilation operator of `t` itself [Lean: `RacahGeneral.tld_fix`]. The spin part is
  unchanged (`ã_(t, ½) = a_(t, −½)`, `ã_(t, −½) = −a_(t, ½)`). The reduced elements, the 6j and 9j symbols and the exchange
  signs `(−1)^(l₁ + l₂ − L)` are those of the standard basis: the change of basis is the same unitary `U` on every irrep.
- *(d): from `t` to `r`, and its condition.* `t = i r` for odd `l`, a constant phase per irrep: the matrices of the
  representation are the same, so the same `B^t` couples the components of `r`, and the creation operators of `r` obey
  the same algebra (`a_r` is `a_t` renamed). **Condition: `r` everywhere.** The orbitals, the one- and two-electron
  integrals and the components of every shell must all be those of `r`; integrals of `t` are not those of `r` (with one
  odd function in each pair, `(s p|s p)` changes its sign and `(s p|p s)` does not). A program that never forms `t` and
  uses `B^t` with the real integrals of `r` is right.
- *Integrals of `r`, a trap for item 4 of R36.* `r_a r_b` coupled with `B^t` is `r_c` only up to a sign:
  `∫ r_a r_b r_c dΩ = g_L B^t[(a, b), c] i^((l_c mod 2) − (l_a mod 2) − (l_b mod 2))`,
  `g_L = √((2l_a + 1)(2l_b + 1)/(4π(2L + 1))) ⟨l_a 0 l_b 0|L 0⟩` [check: quadrature, `l ≤ 3`]. The phase is `±1`, as
  `l_a + l_b + l_c` is even when `g_L ≠ 0`.
- *(e): parity* is the label `(−1)^l` of an orbital and adds; it enters no sign.

[check: `check_realbasis.py`; controls: `t = r` for odd `l` gives a coupling that is not real; one changed sign of a
harmonic.]

**2. `O(3) × SU(2)` is a `Sys`.** `LS.sysO3 = sysLS.par`: the `LS` terms (`sysLS`, labels `(2L, 2S)`) with a parity
(`Sys.par`); an orbital is `((2l, 1), l mod 2)`. The labels of `sysLS` also contain half-integer `L`, which no orbital
reaches: atoms use only even `2L`. So the statements of sections 1 to 10 for a general `Sys` hold for atoms [Lean:
orthonormal conventions of `lᵏ` with parity, `LS.orthonormal_O3`; the closed shell `l^(4l+2)` is `¹S` with even parity,
`closed_O3`; orthonormal CSFs of two shells, `csf_O3`]. Section 17 (representatives of orbits) is for finite groups acting
on the blocks of several atoms; for one atom it gives nothing beyond the permutations `W` of the labels.

**3. The `p` shell, certified.** Tables `cfp_p.json` (kind `cfp`) and `shellops_p.json` (kind `shellops_ls`),
`tools/gen_lsp.py`, the numbers and signs of `tools/lsn.py` (section 23), labels `[v, 2S, 2L]`; `(S, L)` fixes every term.
Terms for `n = 0 … 6`: `1, 1, 3, 3, 3, 1, 1` (64 states).

- **Normalization.** `shellops_p` has `R` as in section 23, item 1: `⟨S M_S L M_L|T^(k_S k_L)_(μ_S μ_L)|S′ M_S′ L′ M_L′⟩ =
  ⟨k_L μ_L L′ M_L′|L M_L⟩ ⟨k_S μ_S S′ M_S′|S M_S⟩ R`, the operator first in both coefficients. **`cfp_p` has
  `R_cfp = √((2S + 1)(2L + 1)) R`** of `a†`, as `cfp_d.json`.
- **Operators of `shellops_p`.** `C = a†`, `A = ã`, and the coupled products `CA`, `CC`, `AA` of two, `X` on the left, all
  ranks `(k_S, k_L)` (doubled, `"2kS"`, `"2kL"`), those that vanish identically left out: 14 operators, 167 elements.
  Products of three and four: the formula of section 23, item 3.
- **The certificate** is in the basis `t` of item 1, where the shell is one of the kind of sections 1 and 2 (real
  couplings `B^t`, `ã` component by component), with the "group" `SO(3)` restricted to `L ≤ 2`:
  `TabShell.SO3P.main`: in every Fock space of the six spin-orbitals there are orthonormal states, one for each
  component of each term, between which `a†` has the elements of the table; `TabOps.SO3P.main`: every component of every
  operator of `shellops_p` has between these states the elements `B^t ⟨k μ S′ M_S′|S M_S⟩ R` with the numbers `R` of the
  table, every zero included. By item 1 this is the statement of the table in the standard basis. **What is not proved:**
  that the couplings of `TabSO3Data` are `B^t` [check, exact]; `D × D → D` is stored times `√7` (not in the field
  `ℤ[√2, √3, √5, i]`), and `TabOpsSO3P` has `R/√7` with it, so that the products are unchanged.
  [check, `check_lsp.py`: on the 64 determinants of `|1 m⟩ × spin`, every component of every operator of the table;
  the inputs of the certificate; controls: one changed sign in `cfp_p`, one in `shellops_p`.]

**4. What has a certificate.** Among the LS shells `pⁿ` (item 3) and `dⁿ` (`shellops_d`, section 25). `cfp_d`, `cfp_f`
are exact and checked, not certified (section 23; `cfp_d` agrees exactly with the certified `shellops_d`, section 25).
`RedTab.cfp` and `RedKer` (section 22) are for one angular momentum (`jⁿ`); their LS form is `LSRed`, `LSKer`
(section 25); `Acts2.comp` (section 23, item 3) is the product formula for two.

**5. The integrals of an atom** (R36, item 4). Orbitals `φ_(a i) = P_a(r)/r · r_(l_a, i)(Ω)`, `r` of item 1, the couplings
`B^t` of item 1 in the formulas of section 5.

- **One-electron.** `h(a, d) = δ(l_a, l_d) ∫ P_a (−½ d²/dr² + l_a(l_a + 1)/(2r²) − Z/r) P_d dr`: the radial integral
  itself. No sign enters (`r` is real and orthonormal, `h` commutes with rotations).
- **Two-electron.** With the radial integrals in the order of the chemists' notation,
  `R^k(ab; cd) = ∫∫ P_a(r₁) P_b(r₁) (r<^k / r>^(k+1)) P_c(r₂) P_d(r₂) dr₁ dr₂`
  (electron 1 in `a`, `b`; so `F^k(a, c) = R^k(aa; cc)`, `G^k(a, b) = R^k(ab; ba)`):

  `X^κ(ab; cd) = φ_ab φ_cd e^κ(l_a, l_b) e^κ(l_c, l_d) R^κ(ab; cd)`,
  `e^k(l, l′) = √((2l + 1)(2l′ + 1)) ⟨l 0 l′ 0|k 0⟩ / (2k + 1)`, `φ_ab = (−1)^((l_a mod 2)(l_b mod 2))`.

  Only `R^k` with `k = κ` enters `X^κ(ab; cd)`; `X^κ` is zero for `κ` with `l_a + l_b + κ` or `l_c + l_d + κ` odd.
  `φ_ab = −1` exactly when `l_a` and `l_b` are both odd: it is the phase of item 1 for the integrals of `r`. **Example:**
  `X^0(pp; ss) = +√3 R^0(pp; ss)`, since `e^0(1, 1) = −√3` and `φ_pp = −1`; a program that drops `φ` gets `−√3`.
- **Reduced elements of `C^k`.** `e^k(l, l′) = (−1)^(l′) ⟨l‖C^k‖l′⟩ / √(2k + 1)`, with Racah's normalization
  `⟨l‖C^k‖l′⟩ = (−1)^l √((2l + 1)(2l′ + 1)) (l k l′; 0 0 0)` (3j symbol), `C^k_q = √(4π/(2k + 1)) Y_kq`. The coefficients
  `c^k(l m, l′ m′) = ⟨l m|C^k_q|l′ m′⟩` of Condon and Shortley depend on `m`: `c^k(l m, l′ m′) = (−1)^(l − m)
  (l k l′; −m q m′) ⟨l‖C^k‖l′⟩`, `q = m − m′`. Only the `m`-free `⟨l‖C^k‖l′⟩` enters `X^κ`.
- **What holds where.** The formula follows for all `l` from the Laplace expansion of `1/r₁₂` and Gaunt's formula
  (standard analysis; **not shown in Lean**). Numerically checked for `l ≤ 3`: [check, `check_atom_ints.py`: the integrals
  computed by quadrature on two spheres with `P_k(cos γ₁₂)` and the Cartesian harmonics (no Clebsch–Gordan coefficient),
  reduced by section 5 with `B^t`, all `l_a … l_d ≤ 3` and all `κ` (204 cases), and rebuilt from `X^κ` without rest; the
  example; `e^k` and `c^k` against the 3j form, `l ≤ 4` and `l ≤ 3`; the textbook terms: `p²` `F²/25`: `¹S 10`, `¹D 1`,
  `³P −5`; `d²` `F²/441`: `¹S 126`, `³P 63`, `¹D −27`, `³F −72`, `¹G 36`, `F⁴/441`: `¹S 126`, `³P −84`, `¹D 36`, `³F −9`,
  `¹G 1` (there `φ` enters squared; `φ` is tested by the 204 cases). Controls: without `φ`; integrals of `t` in place of `r`.]

**6. The overlap of two coupling trees in closed form** (contract 1.39, hexpr R40, item 3). For `O(3)` in space (the
couplings `B^t`), and for the spins of every group, the overlap `w` of section 6 and of section 19, item 1 (any root) needs
no sum over components. `B^t` is the Clebsch–Gordan coupling up to one unitary matrix per irrep (item 1), so the overlaps
are those of the Clebsch–Gordan trees, and the same formulas serve `L` and `S`. With `[x] = 2x + 1`:

- exchange: `(y x)^z = s(x, y, z) (x y)^z`, `s = (−1)^(x + y − z)`;
- 6j: `F(a, b, c; d)[e, f] = ⟨((a b)^e c)^d | (a (b c)^f)^d⟩ = (−1)^(a + b + c + d) √([e][f]) {a b e; c d f}` (section 4, item 5);
- 9j: `⟨((a b)^e (c d)^f)^g | ((a c)^h (b d)^k)^g⟩ = √([e][f][h][k]) {a b e; c d f; h k g}`.

The chains of section 6 against the source tree `((0 3)^κ₁ (1 2)^κ₂)^κ` fall into four kinds by the shape of the chain
(the 75 cases of `chain_patterns.json`):

| Shape of the chain | Cases | Overlap (exchange signs aside) |
|---|---|---|
| the two pairs `{0 3}`, `{1 2}` | 6 | `δ(e, κ₁) δ(f, κ₂)`, `e`, `f` the labels of the pairs of the chain |
| two other pairs | 13 | one 9j |
| `(((p q)^e r)^f d)^κ`, `{p q}` a source pair | 16 | `δ(e, h) F(e, r, d; κ)[f, k]` |
| the same shape, `{p q}` not a source pair | 40 | `F(q, p, r; f)[e, h] · s(q, h, f) · F(h, q, d; κ)[f, k]` |

In the last two rows `h` and `k` are the labels of the source tree: `h` that of the pair `{p q}` (third row) or of the pair
`{p r}` (fourth row, `p` the leaf that the source pairs with `r`), `k` that of the other pair. An exchange sign `s` is put on
every node, the root included, whose children stand in the other order than the formula needs. No sum over inner labels
occurs; the 9j is one sum of three 6j. The one-electron cases (two leaves) are signs only. `tools/lstrees.py`, `overlap`,
also for trees of three leaves (one 6j) and two different chains of four (a double sum through the trees of two pairs,
not needed for section 6). The 6j itself is proved in Lean as the recoupling coefficient (`recL_sixj`), the 9j as the 9-Γ of
`SU(2)` (`nineU_ninej`); the assembly of the table above is a check. [check, `check_tree_closed.py`: every case of
`chain_patterns.json`, all inner labels and roots, `l ≤ 2` in space with `B^t` and spins `½`, against the contraction of
the couplings (`lfshell.tree_overlap`), 1,126 trees; the 131 spin numbers of the file against `value_ssq`; the sum of the
squares over the chains is 1 for `l = 6`; the counts 6, 13, 16, 40. Control: `s(q, h, f)` left out.]

## 25. The `d` shell of LS coupling, certified on its terms

hexpr's request R37. The `d` shell has 1024 states and `√7`, `√11`, `√13` in its numbers: the certificate of the `p` shell
(section 24, item 3: states and couplings in the field `ℤ[√2, √3, √5, i]`) does not reach it. Here the kernel checks the
terms only, as for `(9/2)ⁿ` (section 22): the relations of creation operators in reduced form, sums over terms with 6j
symbols, now one 6j symbol for `L` and one for `S`.

**1. The table.** `shellops_d.json` (kind `shellops_ls`, as `shellops_p`): `a†`, `ã` and all their coupled products `CA`,
`CC`, `AA` of two, `X` on the left, 22 operators, 5,696 elements; values `R` of section 23, item 1,
`⟨S M_S L M_L|T^(k_S k_L)_(μ_S μ_L)|S′ M_S′ L′ M_L′⟩ = ⟨k_L μ_L L′ M_L′|L M_L⟩ ⟨k_S μ_S S′ M_S′|S M_S⟩ R`. The states are
those of `cfp_d`: labels `[v, 2S, 2L]`, `n = 0 … 10`, the signs of `cfp_d` (section 23, item 5: `tools/lsn.py`, `shell(2)`,
with the 10 terms listed there changed in sign). `tools/gen_lsn.py` (exact, signed squares).

**2. The certificate is on `shellops_d`.** `LSKer.LSD.main` (`LeanFS/TabLSD.lean`): in every Fock space of the 10
spin-orbitals there are orthonormal states, one for each component of each term (`Dat2.orth`), between which every
component of every operator of the table has the elements of item 1 with the numbers `R` of the table, every zero included.
`LSKer.LSD.ok`: the reduced elements of `a†` satisfy, term by term and for every coupled rank `(π, π′)` (doubled), with
the exchange sign `(−1)^((2e − π)/2 + (2f − π′)/2)`, `e = 2l = 4`, `f = 1`: `{a†, a†} = 0` (the ranks with an even
exponent; the others vanish by the exchange), `{a†, a} = δ` (right side `(−1)^(e + f) √((e + 1)(f + 1)) = −√10` for
`π = π′ = 0` and the same term, else `0`), `Σ a† a = n`; `LSRed.RedTab2.cfp` turns them into the matrices of creation
operators, and the states exist (`CfpCar`). The 534 recoupling factors of `L` and the spin factors are checked by the kernel from their formula
(`RedSix`). Build: six modules, about 3 minutes, at most 5.0 GB.
- **`cfp_d` is not the certified table.** `cfp_d.json` (`n ≤ 7`) is `√((2S + 1)(2L + 1))` times the elements of `a†` of
  `shellops_d`, exactly and with all signs [check, `check_lsd.py`, both ways, 393 elements].
- **The basis.** The certificate is in the standard basis `|2 m⟩ × spin`. The real basis `t = i^(l mod 2) r` of section 24,
  item 1 has the same reduced elements (`l = 2` is even, `t = r`; `ã` component by component, `tld_fix`).
- **The label `v` is a name.** The certificate is about `S`, `L` and the numbers; it does not say that `v` is the
  seniority. [check, `check_lsd.py`: on determinants `⟨Q²⟩ = Q(Q + 1)` with `Q = (5 − v)/2` for every state; from the
  table alone, `(CC)^(00) (AA)^(00)` on the terms of `n` electrons is diagonal and equals
  `κ (Q(Q + 1) − Q_z(Q_z − 1))`, `Q_z = (n − 5)/2`, `κ = −2/5` for all terms, which separates the values of `v` in every
  `n`.] Section 23, item 4: `[v, 2S, 2L]` fixes every term of `dⁿ`.

**3. What is not proved.** The recursion of `tools/lsn.py` (it made the numbers; the kernel checked them). That `v` is the
seniority (item 2). That `cfp_d` is `√((2S + 1)(2L + 1))` times `a†` [check]. Before the kernel, `tools/gen_lsn.py` checks
every sum of the kernel exactly and that its terms have one square root (the sums of `RI.addK`); the `p` shell passed the
same generator and the kernel first. [check, `check_lsd.py`: the 1024 states built from `a†` of the table are orthonormal;
every component of every operator on determinants, 5,696 elements, 2e-15; `cfp_d`; the labels; `v`; controls: one changed
sign in `a†`, one in a product, one changed label `v`.]

## 26. Operators with a rank on atoms

hexpr's request R38, item 3. Sections 19 and 20 for `LS.sysO3` in the basis `r` of section 24, item 1 (the orbitals
`φ_(a i) = P_a(r)/r · r_(l_a, i)`, the couplings `B^t`). Here: the components, the signs, the one-electron integrals and
time reversal (step 1 of `notes/PLAN_rank_atoms_20261217_ja.md`), the blocks of `J` (step 2), the spin–spin integrals (step 3), the two-electron
spin–orbit integrals (step 4). Nothing of this section is stated in Lean; every item is checked.

**1. Components and signs.** The components of an operator of rank `κ` are taken in the order of `r`, **without** a
factor `i`:

- the axial vector `(z, x, y)` (the `e` of section 19.3 are the unit vectors in this order), so `ℓ^κ_q = (ℓ_z, ℓ_x, ℓ_y)`;
- the tensors of rank 2 of `lfrank.CART2` (`z2, xz, yz, x2-y2, xy`, section 19.5 (b)), which is the order of `r` for
  `l = 2`: `Σ_ab T_(q, ab) n_a n_b = √(2/3) C²_q(n)`, `C^k_q = √(4π/[k]) r_(k, q)`.

**The table** `rank_O3.json` (kind `rank_O3`; contract 1.41, hexpr R41) holds these components in the form of the fields `"axial"` and `"tensor2"` of the point-group tables (sections 19.3 and 19.5 (b), contract 1.18), with the same keys, so a reader of those reads it unchanged. The irreps of the space part (`L`, parity) are named by the letter of `L` (`S P D F G H I K L M N O Q R T U V`, no `J`) followed by `o` for odd parity (field `"irreps"`): the pseudoscalar is `So` (`L = 0`, odd; character `det R`), the polar vector `Po` (`L = 1`, odd; the harmonics `r` of `l = 1`), the axial vector `P = Po ⊗ So` (`L = 1`, even; `B^t` of this product is the unit matrix, so `e_q` are the unit vectors in the order `(z, x, y)`), the tensor `D` (`L = 2`, even; the matrices of `CART2`, exact in `"T_ssq"`). Generator `tools/gen_rank_o3.py`.
[check, `check_rank_o3.py`: the table as generated, `T = CART2` bit for bit; the labels; for 200 random elements of `O(3)`, 100 improper, the laws of `check_rank_fields.py` with `ρ_(L, p)(R) = det(R)^(L + p) ρ_L(R)`, `ρ_L` the matrices of the harmonics of `real_harmonics.json` (3e-15); orthonormal, symmetric, traceless, `√(2/3) C²_q` (2e-16). Controls: the axial components in the order `(x, y, z)`; the pseudoscalar `S` (no `det`); a tensor with its sign flipped.]

`r` and `t` carry the same matrices of the representation, so components with `i^(κ mod 2)` would also be consistent,
but they change both the reduced integrals and `V`; the contract uses none, so `V`, `W` of section 19 and "`g`
imaginary, `d` real" of section 19.5 (f) hold as written. The signs are closed forms:
`ε(κ; a, d) = η(κ; a, d) = (−1)^(l_a + l_d + κ)` (sections 19.2 and 10), `ζ(κ₁, κ₂, κ) = (−1)^(κ₁ + κ₂ − κ)`
(section 19.5 (f)), so `c(κ, k; a, d) = −(−1)^(l_a + l_d + κ) √(2[l_a]/[κ]) × (1 for k = 0, ½ for k = 1)`.

**2. One-electron reduced integrals** (`o^κ(a, d)` of section 19.2; `p_l = l mod 2`,
`rc(a, k, d) = √([l_d]/[l_a]) ⟨k 0 l_d 0|l_a 0⟩`):

- `g(r) ℓ`, components `(ℓ_z, ℓ_x, ℓ_y)`: `o = +i √(l(l + 1)) δ(l_a, l_d) ∫ P_a g P_d dr`. Spin–orbit: `g` the radial
  function of the program's one-electron spin–orbit term; `pso`: `g = r⁻³`. `o` is imaginary and symmetric in `a, d`,
  as section 19.4 requires (`η = −1`). The phase `i` of the orbitals cancels between bra and ket.
- `g(r) C^k_q`: `o = i^(p_a − p_k − p_d) rc(a, k, d) ∫ P_a g P_d dr`, zero unless `l_a + l_d + k` is even, so the
  phase is `±1`.
- The spin-dipolar kernel `d_ab = (δ_ab r² − 3 r_a r_b)/r⁵` (the electron at `r`, the nucleus at the origin; the form
  of hexpr's R29): `Σ_ab T_(q, ab) d_ab = −√6 C²_q / r³`, so `o = −√6` times the `C²` value with `g = r⁻³`. A program
  whose kernel has the opposite sign changes the sign of `o`.
- The contact term `δ³(r)`: rank `κ = 0`, only between `s` shells, `o = R_a(0) R_d(0)/(4π)`, `R = P/r`
  (`r_0 = 1/√(4π)`; not computed by the check, it is direct).

[check, `check_atom_rank.py`: `ε`, `η`, `ζ` for `l, κ ≤ 4`; `ℓ` applied by differentiation to the Cartesian
polynomials, `l ≤ 3`, and `C^k`, `l_a, k, l_d ≤ 3`, integrated on the sphere, reduced with `B^t`, the rest of the
Wigner–Eckart form zero (4e-14); the identities of `CART2`; section 19.2 assembled for `ℓ s`, `ℓ`, `C⁰ s`, `C² s`,
all `l_a, l_d ≤ 3`, 153 components as matrices on the spin-orbitals of `r` (4e-14); `H_SO = ζ ℓ·s` from section 19.4
equals the direct operator, levels `ζ l/2` and `−ζ(l + 1)/2`, `l ≤ 3`. Controls: the components `(x, y, z)` for `ℓ`; the
phase `i^(…)` left out of `C^k`; `ε` left out of `c`.]

**3. Time reversal.** Section 20 holds as it stands. Its premise is met: the orbitals `r` are real, and the states of
the shells built in `r` from the `a†` of `shellops_p.json`, `shellops_d.json` with the real `B^t` and the spin
Clebsch–Gordan coefficients are real combinations of determinants. So `Θ |T; g, M⟩ = (−1)^(S − M) |T; g, −M⟩` for every
term, and `Θ O Θ⁻¹ = O` for `H_SO`, `= −O` for `pso`, `fc`, `sd` (section 20.4).

[check, `check_atom_rank.py`: all 64 states of `pⁿ` and 1,024 of `dⁿ` built in `r`: orthonormal, real, and `a†` has
between them the elements of the table (so the reduced elements of the tables hold in the basis `r`; for `d` this is
the statement of section 25, item 2, for `p` the renaming of section 24, item 1 (d)); the law of `Θ` on every
component of every term; the one-electron operators of item 2 under `Θ`. Control: `pⁿ` coupled with the couplings of
`r` (phases `i^(…)`) in place of `B^t`: the law fails.]

**4. The blocks of `J`.** An LS CSF `Ψ` has the components `(g, M_S)`, `g` in the basis `t` of `L` (section 24, item 1;
the components of the shells of the tables and of their couplings with `B^t`). Its states of `J` are

`|L M_L⟩ = Σ_g conj(U^t)[M_L, g] |g⟩`,   `|(L S) J M⟩ = Σ ⟨L M_L S M_S|J M⟩ |L M_L⟩ |S M_S⟩`

(`U^t` the columns of `t` in `|L M_L⟩`; with `U^r` the states of terms whose `L` differ in parity differ by a factor `i`,
and the matrices below are no longer real). With the reduced elements `R = ⟨Ψ‖T^(κ k)‖Φ⟩` of section 19.1 (operator
components in the order of item 1):

- **Scalars** (`H_SO`, `H_SO2` of sections 19.4, 19.5 with `V`; `H_SS` with `W`):
  `⟨(LS)JM| Σ V T^(11) |(L′S′)J′M′⟩ = δ_JJ′ δ_MM′ · i (−1)^(L + S′ + J) √([L][S]) {L S J; S′ L′ 1} R`,
  `⟨(LS)JM| Σ W T^(22) |(L′S′)J′M′⟩ = δ_JJ′ δ_MM′ · (−1)^(L + S′ + J) √([L][S]) {L S J; S′ L′ 2} R`.
  `R` is imaginary for the spin–orbit operators and real for `H_SS`, so the blocks are **real**; with `H` (diagonal in
  `(L, S)`, section 5) they are the matrix of the atom in `(J, parity)`, one row per term, independent of `M`. The sign
  `(−1)^(L + S′ + J)` matters for the elements: `(−1)^(L′ + S + J)` gives the same levels (it is a sign `(−1)^(L − S)` per
  term) but other elements.
- **Hyperfine vectors** `F_u` (`u = x, y, z`), spherical components `F_(±1) = ∓(F_x ± i F_y)/√2`, `F_0 = F_z`:
  `⟨(LS)JM| F_Q |(L′S′)J′M′⟩ = f ⟨1 Q J′ M′|J M⟩ √([L][S][1][J′]) {κ k 1; L′ S′ J′; L S J} R` (9j),
  `J′ ≠ J` included, with `f = i` for `pso` (`F_u = g(r) ℓ_u`, `T^(10)_q = g ℓ_q`), `f = 1` for `fc` (`F_u = δ³(r) s_u`,
  `T^(01)_μ = δ³ s_μ`), `f = −√(5/3)` for `sd` (`F_u = Σ_b d_ub s_b`, `T^(21)_(qμ) = d^q s_μ`, `d^q = Σ_ab T_(q, ab) d_ab`).
  The coupling with the nuclear spin (`F = I + J`) is not written here.
- The scalar forms are the 9j form with `K = 0`: `−i√3 √([L][S][J]) {1 1 0; L′ S′ J; L S J} = i (−1)^(L + S′ + J)
  √([L][S]) {L S J; S′ L′ 1}`, and `√5` in place of `−i√3` for rank 2.

[check, `check_atom_j.py`, on the determinants of the real orbitals `r` of `p²`, `p³`, `d²`, `d³` (states of
`shellops_p`, `shellops_d`), `2p 3d`, `2s 2p`, `3d 4s` (one electron per shell, coupled with `B^t`): `H` = Coulomb with
random radial integrals (section 24, item 5) + `ζ ℓ·s` with a random `ζ` per shell; the reduced elements taken from the
determinants have no rest in the Wigner–Eckart form; the blocks of item 4 equal `H` between the states `|(LS)JM⟩` element
by element, are real, and their eigenvalues, each `2J + 1` times, are the spectrum of `H` on all determinants of the
configuration; `pso`, `fc`, `sd`: every element between the states of `J` of a configuration, `J′ ≠ J` included (61,146
elements); the `K = 0` identities, 374 cases. Controls: `U^r` in place of `U^t` (not real); `(−1)^(L′ + S + J)` in
place of `(−1)^(L + S′ + J)` (the elements fail, the spectrum does not).]

**5. The spin–spin integrals of an atom** (hexpr R38, item 3 (c)). The kernel is hexpr's (R29)
`d_ab(r) = (δ_ab r² − 3 r_a r_b)/r⁵`, `r = r₁ − r₂`, `d^q = Σ_ab T_(q, ab) d_ab`, and `x^(κ₁κ₂)(ab|cd)` the reduced
integrals of section 19.5 (d) with `B^t`. With `E(κ; a, b) = i^(p_a − p_κ − p_b) √([l_b]/[l_a]) ⟨κ 0 l_b 0|l_a 0⟩`
(`±` the reduced `C^κ` of item 2) and `c_k = √((2k + 5)!/(20 (2k)!))` (`√6`, `√126`, `√756`, … for `k = 0, 1, 2`):

- **At `r₁ ≠ r₂`** only `(κ₁, κ₂) = (k, k + 2)` (for `r₁ < r₂`) and `(k + 2, k)` (for `r₁ > r₂`) occur:
  `x = −c_k E(κ₁; a, b) E(κ₂; c, d) r<^k / r>^(k + 3)`. So the radial form of the integral is
  `x^(k, k+2)(ab|cd) = −c_k E E ∫∫_(r₁ < r₂) P_a P_b(r₁) P_c P_d(r₂) r₁^k / r₂^(k + 3) dr₁ dr₂`, and `(k + 2, k)` with
  `r₁ > r₂`; every other `(κ₁, κ₂)` is zero in this form.
- **The contact term.** As a distribution, `d_ab` of an integral program is the principal value with a small
  **sphere** around `r₁₂ = 0` (the integration by parts with the trace dropped; Fourier transform
  `4π(k_a k_b/k² − δ_ab/3)`). The radial form leaves out a thin **shell** `r₁ = r₂` instead, and the two differ by
  `c_ab = 4π (n_a n_b − δ_ab/3) δ³(r₁ − r₂)` (`n` the direction of `r₁`), that is `d^q_contact = 4π √(2/3) C²_q(n) δ³`:
  **true integrals = radial form + the reduction of the contact term**, whose integrals are
  `4π √(2/3) ∫ R_a R_b R_c R_d r² dr ∫ r_a r_b C²_q r_c r_d dΩ`. It reaches every `(κ₁, κ₂)` that the couplings allow,
  `κ₁ = κ₂` and `κ₂ = κ₁ ± 2` alike. So **the reduced integrals of the radial form are not those of an integral
  program**, one by one.
- **`H_SS` does not see the contact term.** `δ³(r₁₂)` with the spin rank 2 acts only on triplet pairs, whose spatial
  part is odd under the exchange: the contact term is the zero operator. `H_SS` from the radial form equals `H_SS` from
  the integrals of a program. A program that compares the two compares **matrix elements of `H_SS`**, not reduced
  integrals, and does not mix reduced integrals of the two kinds in one operator unless the mixed set differs from one
  of them by contact terms only.

[check, `check_atom_ss.py`: (1) at `r₁ = 0.35, 1` and `1, 0.35` the kernel on two spheres (no expansion), reduced: all
quartets `l_a … l_d ≤ 3`, 1,440 reduced integrals, the closed form to 2e-12; (2) Gaussian radial parts, `s, p, p′, d, f`,
65 quartets, 298 reduced integrals from the Fourier transform (Hankel transforms, angular integrals over the direction
of `k`) = radial form + contact term to 3e-15; (3) `H_SS` on all determinants of `p p′` (2 and 3 electrons), `p d`, `d²`,
`s p`: the operator from the Fourier integrals equals the one from the radial form to 1e-15, while the integrals differ by
up to 0.065. Controls: the factor `c_0` for every `k`; the contact term with the opposite sign; the part `(0, 2)` of the
radial form with the opposite sign changes `H_SS`.]

**6. The two-electron spin–orbit integrals of an atom** (hexpr R38, item 3 (c)). The integrals are
`⟨a c| [∇₁(1/r₁₂) × p₁]_u |b d⟩` (electron 1 in `a, b`, `p = −i∇`; hexpr's `g_u` of R29 are `α²/2` times these),
components `(z, x, y)`, reduced by section 19.5 (d) with `κ = 1`: `g^(κ₁κ₂)(ab|cd)`. With `f_k = r<^k / r>^(k + 1)`,
`f_k′ = ∂f_k/∂r₁`, `R = P/r`, `rc` of item 2 and `E` of item 5: only `κ₂ = k` (`l_c + l_d + k` even) and
`κ₁ = k − 1, k, k + 1` occur, and

`g^(κ₁ k)(ab|cd) = i · i^(p_a − p_k − p_b) E(k; c, d) ∫∫ R_a(r₁) R_c R_d(r₂) { A [f_k′ R_b + c f_k R_b / r₁] / r₁ + B f_k R_b′ / r₁ } r₁² r₂² dr₁ dr₂`,

- `A = −√([κ₁]/3) rc(a, k, b) √(l_b(l_b + 1)) √([κ₁][l_b]) {k 1 κ₁; l_b l_a l_b}`,
- `c = k + 1`, `1`, `−k` for `κ₁ = k − 1`, `k`, `k + 1`,
- `B = √(k(k + 1)[k]/3) rc(a, k, b)` for `κ₁ = k`, and `0` otherwise.

Since `f_k′ + c f_k/r₁` vanishes on one side, `κ₁ = k − 1` lives on `r₁ < r₂` (`(2k + 1) f_k/r₁`) and `κ₁ = k + 1` on
`r₁ > r₂` (`−(2k + 1) f_k/r₁`); only `κ₁ = k` has the derivative `R_b′`. The values are imaginary, as section 19.5 (f)
says. The kernel `∇₁(1/r₁₂)` is integrable, so there is **no contact term**: the radial form gives the integrals of a
program one by one (unlike item 5). It satisfies `g(ba|cd) = −η(κ₁; b, a) √([l_a]/[l_b]) g(ab|cd)` of section 19.5 (f)
(through the integration by parts of `R_b′`); `G = g + 2ζ gᵀ` and the operator `H_SO2` are those of section 19.5 (f),
(e), whose check covers the assembly.

[check, `check_atom_so2.py`: (1) at `r₁ = 0.35, 1` and `1, 0.35` with three pairs of values `R_b(r₁)`, `R_b′(r₁)`, the
kernel on two spheres (no expansion; the gradient of the orbital by differences of the Cartesian polynomials), reduced:
all quartets `l_a … l_d ≤ 3`, 2,880 reduced integrals, the formula to 6e-10; (2) Gaussian radial parts, `s, p, p′, d`,
22 quartets: the formula integrated over the two sides equals an independent route to 8e-14 (largest value 0.08), the
one-electron integral `∫ φ_a (∇V_cd × p φ_b) d³r` with `V_cd` the potential of the charge `φ_c φ_d` (Laplace) on a 3D
grid; the relation `(ba|cd)` to 2e-15. Controls: the factor `i^(p_a − p_k − p_b)` left out; `c = 1` for every `κ₁`;
`B` left out.] Closed shells: item 8.

**7. Shells cut at two electrons** (contract 1.39, hexpr R40, item 2). Items 2 to 6 and the blocks of `J` of item 4 hold on
shells cut at `N` electrons as on the whole shells, between the CSFs whose cut shells have at most `N` electrons: section 2,
"Shells cut at `N` electrons", item 4, with what it does not cover (second-order sums; closed shells stay in the chains).

**8. A closed core** (contract 1.42, hexpr R42) [check, `check_core_rank.py`; the orbital form is section 19.5 (i),
proved; the forms below are **checked, not proved**]. The shells `c` closed in bra and ket, `[c] = 2 l_c + 1`; the
one-electron term of section 19.5 (i) reduced as `λ^κ(a, b)` of section 19.2 (`κ = 1`):

`λ_core(a, b) = Σ_c { 2[c] g^(1 0)(ab|cc) − 3 (E_c(a, b) + E_c(b, a)) }`,  `E_c(a, b) = Σ_(κ₁κ₂) F(κ₁, κ₂, b; a)[1, c] g^(κ₁κ₂)(ac|cb)`,

`F` of section 24, item 6 (the second exchange term `g(kq|pk)` gives `E_c(b, a)`, with the sign `ζ(κ₁, κ₂, 1)`). It is not
zero only for `l_a = l_b = l ≥ 1` (`κ = 1`, parity). With `L = l(l + 1)`, `C = l_c(l_c + 1)`, `K = k(k + 1)`, `P = r R`,
`f_k`, `f_k′` of item 6, the sum over `κ₁` and the 6j collapse to the **closed form (★)**:

- direct: `2[c] g^(1 0)(ab|cc) = −2[c] i √L ∫ P_a P_b r⁻³ (∫_0^r P_c² dr′) dr` (the screening of the nucleus: outside the
  core `Z → Z − 2[c]`);
- exchange: `E_c(a, b) = (i/√L) [c] Σ_k (l k l_c; 0 0 0)² ∫∫ (P_a(r₁)/r₁) P_c(r₂) P_b(r₂)`
  `{ ½(L + C − K) f_k′ P_c(r₁) + ½(C − L − K) f_k (P_c′(r₁) − P_c(r₁)/r₁) } dr₁ dr₂`,
  `k = |l − l_c| … l + l_c` with `l + l_c + k` even (`R_c′ = (P_c′ − P_c/r)/r`). The terms in `f_k R_c/r₁` of
  `κ₁ = k − 1, k, k + 1` cancel exactly.

Units: those of item 6 (`∇₁(1/r₁₂) × p₁`); hexpr's `g_u` are `α²/2 = 1/(2c²)` times these. With `λ = i v` the radial
spin–orbit factor of the shell `l` gets

`v_core(a, b) = −(1/(2c²)) { 2√L Σ_c [c] ∫ P_a P_b r⁻³ Y_c dr + (3/√L) Σ_c [c] Σ_k (l k l_c; 000)² (I_k(a, b) + I_k(b, a)) }`,

`Y_c = ∫_0^r P_c²`, `I_k` the double integral above. `H_SS` gets nothing (section 19.5 (i)), so items 5 and 6 need no
core term for it. Outside this item: cores that are not closed in both CSFs (section 9, subtraction), mean fields of
open shells, and a proof of (★).
[check, `check_core_rank.py`: the coefficients of `f_k′ R_c`, `f_k R_c/r₁`, `f_k R_c′` summed over `κ₁` are
`(L + C − K)/2`, `0`, `(C − L − K)/2` for `l, l_c ≤ 6` (133 triples, 3e-14); the integrals of (★) equal the sum over
`κ₁` (12 Gaussian cases, 2e-17); `λ_core` of Gaussian shells from the 3D integrals of item 6 equals the reduced form
(active `p`, core `s`; `d`, `p`; `d`, `s`; 4e-13); the exchange contraction `F B^t` (`l ≤ 3`, 462, 9e-16); and (★)
through determinants: `1s` filled with `2p` and with `2p 3p` (Gaussian, not orthogonal; `g` of every quartet from
item 6), `H_SO2` = active + `λ_core` from (★) to 1e-16. Controls: the sign of `F`, the sign of `K`, one exchange term,
the direct term with its sign flipped. Observed: `E_c(a, b) = E_c(b, a)` in these
Gaussian cases. **This is not general**: for Slater functions the two differ, so both exchange terms are needed.]

## 27. Symbolic orbitals: patterns of pairs, and the lists of Liu and Yoshimine

hexpr's request R32 (contract 1.38). The symbolic CI of Liu and Yoshimine (J. Chem. Phys. 74, 612 (1981), LY) and of
Mochizuki et al. (Theor. Chim. Acta 93, 211 (1996), M96) computes one coefficient for a class of pairs of CSFs and
hands it to every pair of the class by renaming the orbitals. Section 8 is the theorem behind it; this section gives
the classes, how many symbolic shells they need, and the lists. Items 1 to 8: the external shells (contract 1.38); item 9:
the core holes of M96 (contract 1.40). [Lean, `LeanFSOps`: `SymPattern`, `SymCore`; check, `check_pattern.py`, `check_core.py`]

**1. Patterns and positions.** The **positions** of a pair are the non-empty shells of the bra, in their order, and
those of the ket. The **pattern** of the pair is: the internal part (unchanged), the states of the shells of the bra at
its positions (irrep, shell state, coupling), those of the ket, and the table of which position of the bra is the same
shell as which position of the ket (`SymPattern.pat`: three lists). **Two pairs with the same pattern have the same
coefficients**, every integral label written in positions instead of shells [Lean: `same_pattern` (any operator, any
components), `same_pattern_label` (the label as a map of the positions), `pat_sound` (equal `pat` gives its hypothesis)].
So a program keys its table of symbolic coefficients on the pattern and stores the labels as positions, `(a, d)` and
`(a, c, d, b)` in the written order of section 5. The renaming of section 8 is the map from the positions of the stored
pair to the shells of the actual pair.

**2. The labels lie on the shells of the pair.** In `Z^κ(a, c, d, b)` of section 5 the operator is normal-ordered,
`a⁺_a a⁺_c ã_d ã_b`; its element vanishes unless `a` and `c` are shells of the bra and `d` and `b` shells of the ket
(with `h(a, d)` the same for `a`, `d`) [Lean: `word_zero`, a normal-ordered word between states on given orbitals;
`chain_WT`, a CSF lies on its shells. That the operators of section 5 are normal-ordered words is read off their
definition]. So every label of a coefficient is a position, and the stored coefficients are all the coefficients.

**3. How many symbolic shells.** Put the shells of every irrep together (the CSFs of section 3 depend on the order,
section 3, item 4; hexpr groups the external shells by irrep). If no irrep has more than `N` positions in a pair,
`N` symbolic shells of every irrep, in the same order of the irreps, carry every pattern with its order [Lean:
`small_space`: any number of irreps, any dimension of the shells]. At most two open shells in the bra and two in the
ket give `N = 4` (LY, M96); an excitation of rank `k` from a common part gives `N = 2k`. Four are needed in `C1`:
with 3 one pattern is missing (item 4).

**4. The external patterns (LY).** External shells, at most two electrons, grouped by irrep. The symbolic basis of one
pair of shells: `[0]`, `[a]`, `[a²]`, `[a b]`; the states of `a²` (section 23, item 2, or the tables) are not counted
here. The external patterns, bra and ket not told apart:

| irreps | symbolic basis | patterns (upper bound) | occur |
|---|---|---|---|
| 1 (`C1`) | 4 | **21** | 21 [Lean: `ly_21`, `ly_complete`; `ly_3`: 20 with three orbitals; `ly_ord`: 33 with bra and ket told apart] |
| 2 | 8 | 69 | 67 in `C3v` (`A₁`, `E`), 65 in `C∞v` (`Σ⁺`, `Π`) [check] |
| 3 | 13 | 160 | 144 for `S`, `P`, `D` of `O(3)` [counted once from hexpr's formula files, 12-17] |
| 4 | 19 | 312 | – |

The upper bound is the count of the patterns; fewer occur because of a **selection rule**: if two electrons move from
two shells of the ket into two other shells of the bra (no external shell in common), a common irrep is needed in
`γ_a ⊗ γ_c` and `γ_b ⊗ γ_d` [check: the missing patterns are exactly those]. `ly_complete` holds over any number of
external orbitals; LY state the number 21 without a list.

**5. The sign of the representative.** After the renaming, a label is brought to its representative with
`X^κ(ba; cd) = s(γa, γb, κ) X^κ(ab; cd)` (section 5): `coefficient(rep(π I)) = sign(π I) × coefficient(I)`
(`tools/gen_csfme.representative`). Since the shells of the bra only and of the ket only may change their order, the
sign is not always `+1`. In `C1` it is; in `C3v` with antisymmetric `κ` it is not [check: left out, 88 of 766 pairs of
`C3v` differ]. A check in `C1` alone does not see it. For operators with a rank the one-electron integrals also change
by a factor (`λ^κ(d, a) = −η √([γa]/[γd]) λ^κ(a, d)`, section 19, item 4), so the labels are best kept in the written
order and brought to a representative by the rule of each kind of integral.

**6. Operators with a rank.** Items 1 to 5 hold component by component (section 8), so for the operators of section 19
and their reduced elements (the Wigner–Eckart form of section 1 divides by a number of the couplings, which the
renaming does not change).

**7. How many classes, counted against hexpr** [checked once, 12-17, with a copy of hexpr_shell 695f46b; not in
`run_all.sh`]. hexpr's types (section 8 with the order of all shells): `C1` 121, `C3v` 731 (684 not zero), `C∞v` 370
(358), `O(3)` with `s p d` 3,034 (2,719). Merged by item 1 (the order of bra only and ket only shells free): 87, 526,
276, 2,137, with 0 differences, and 0, 41, 25, 247 differences when the sign of item 5 is left out. With the external
`A₁` and `E` of `C3v` interleaved: 1,222 (1,147) → 753; grouping by irrep gives fewer.

**8. Not covered.** The link between the CSFs of section 3 (`Sys.csf`)
and the chains of `SymChain` is read off the definitions, not proved. The choice of the first-order interacting space on
the symbolic basis (section 18) is a later question.

**9. Core holes (M96)** (contract 1.40, hexpr R32, item 3) [Lean, `SymCore`; check, `check_core.py`]. CSFs with at most
two holes in the internal (core) shells and at most two electrons in the external shells; the active shells free.
- *Drop the core shells closed in both CSFs first* (section 9). Otherwise nearly every internal shell is a position of the
  pair and four symbolic shells are not enough. What they contribute is `h_eff` and `E_core` of section 9 (`E_core` on the
  diagonal only), and the labels of those terms are on the dropped shells.
- *The positions of a pair* are then the shells that occur in it: the internal shells with a hole in the bra or the ket,
  the active shells, the external shells with an electron in the bra or the ket. A core shell may be closed in one CSF and
  open in the other; **a closed (or empty) shell has no order**: only which shell of the other CSF it is counts, and the
  open shells keep their order [Lean: `same_pattern_closed`, with the positions as one set and the closed steps of each
  CSF in any order (`At`); `pattern_alg` for any polynomials]. Item 2 (`word_zero`) and item 5 (the sign) hold unchanged.
- *How many symbolic shells:* four internal and four external shells of every irrep, the active shells as they are
  (`small_space` with the kinds (internal, γ), each active shell, (external, γ)). The reason is 2 + 2: at most two holes
  in the bra and two in the ket; it does not depend on the dimension of the shells.
- *How many patterns* (`C1`, the active shells not told apart, transposition identified): the internal and the external
  overlap patterns are each one of the 33 of `ly_ord` (holes counted like electrons), 9 of them unchanged by exchanging bra
  and ket, so `(33² + 9²)/2 = 585` pairs [Lean: `ly_sym`, `ly_tr`]; `H` moves at most two electrons, which leaves **337**
  [check: in `C1` with 4 + 4 symbolic shells exactly these 337 have a coefficient; 557 occur]. By the PLT of M96 (the 16
  types internal × external, of the forms `0`, `p`, `p²`, `pq`): A 1; B, C, D, G 2; E, F, H, I 3; J 6 matchings of the
  shells, where M96 counts 1, 3, 5, 13 SLTs. The CSFs of section 3 do not need more.
- *Holes have no convention of their own:* a shell with `k` holes is the state of `n = 2[γ] − k` of its table, at its
  place in the chain; closed shells drop out without a sign (section 3, item 2).
- *The program.* Key the coefficients on the pattern of the remaining shells (internal ones with their hole states), store
  the labels in positions, add for each pair the terms of `h_eff` on its dropped core and, on the diagonal, `E_core`; both
  without a sum over the whole core by the subtraction of section 9. [check, `check_core.py` (a): 3,400 pairs in `C1`
  (two spaces) and `C3v`, 0 differ; `h_eff` left out 582 differ; the sign left out 28 of 278 in `C3v`, none in `C1`.]
- *A core shell cut on the hole side:* from the states with at most `N + 2` holes (section 2, "Shells cut at `N`
  electrons", item 3).
