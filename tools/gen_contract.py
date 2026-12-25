"""The version of the contract between LeanFS and a program for matrix elements between CSFs built from shells:
docs/SHELL_ENGINE.md and the tables it refers to. Writes tables/shell_contract.json. Standard library only.

  "contract": "shell-contract", "version": "<major>.<minor>",
  "history":  [[version, date, what changed]], the newest last,
  "document": "docs/SHELL_ENGINE.md" (its line "Version ..." names the same version),
  "tables":   [{"file", "kind", "sha256"}]: every table of the contract, the path below tables/lf/ and the SHA-256 of
              the bytes of the file (`sha256sum` gives the same).

The rule for the numbers.
  * major: the meaning of a number, a label or a formula changed (a sign, a normalization, an order, a name), or a
    table or a field was removed. A program made for another major version must not be used without changes.
  * minor: something was added or corrected in words; what a program for an earlier minor version reads still has the
    same meaning.
Tables with a field "contract" ("shell-contract/<major>") name the major version whose conventions they follow. The
group tables and the shell tables of older kinds are used by other parts of LeanFS and have no such field; for them
the list here is the reference.

The tables of the contract: the point groups and linear groups (not the double groups) whose irreps are all real and
whose products have no multiplicity, shellops_*.json, chain_patterns.json, csfme_*.json,
real_harmonics.json, rank_O3.json.
The script refuses to write if a table was changed or added and the version is the same (add a line to HISTORY and to
the table in the document), or if a table was removed and the major version is the same.
checks/check_contract.py compares the list with the files and with the document.
Usage: python tools/gen_contract.py
"""
import glob
import hashlib
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import lftab as L  # noqa: E402

NAME = "shell-contract"
HISTORY = [
    ["1.0", "2026-12-11", "The first version: sections 1 to 12, shellops_*.json, chain_patterns.json."],
    ["1.1", "2026-12-11", "Added: test numbers csfme_*.json (section 13), this version number, the field \"contract\" "
                          "in shellops_*.json and chain_patterns.json, the table of what is proved and what is "
                          "checked (section 14). No number and no convention changed."],
    ["1.2", "2026-12-11", "Added: the orbitals of an integral program for linear molecules (section 15); h(a, d) = "
                          "h(d, a) (section 5), the chains of one case as an orthonormal basis (section 6), the spin "
                          "factors of the special cases with a 6j symbol (section 4), parities of operators, integrals "
                          "and CSFs (sections 2 and 11). No number and no convention changed."],
    ["1.3", "2026-12-11", "Added: shells of orbitals as intertwiners, for every group (section 16): symmetry orbitals from "
                          "the generators, the multiplicity space, the reduced integrals under a change of the orbitals, "
                          "the nearest shells, the energy as a function of the orbitals. No number and no convention "
                          "changed."],
    ["1.4", "2026-12-12", "Added: integrals from representatives of the orbits of the group, the skeleton for X^kappa "
                          "and for J, K; the shells of a basis set on the axis of a linear molecule, g and u from two "
                          "atoms (section 17). No number and no convention changed."],
    ["1.5", "2026-12-12", "Added: for G x C_i with the labels of G, X^kappa of odd total parity is set to zero, not "
                          "taken from the skeleton of G x C_i (section 17, item 2). No number and no convention changed."],
    ["1.6", "2026-12-12", "Added: the first-order interacting space of references, its dimension and an orthonormal "
                          "basis for every occupation, a test on labels, the factor of one external electron "
                          "(section 18). No number and no convention changed."],
    ["1.7", "2026-12-12", "Added: operators with a rank: matrix elements and chains with a root (kappa, k), "
                          "one-electron operators of rank (kappa, k), the rotations in the basis of the tables for "
                          "every group, the spin-orbit operator (section 19). No number and no convention changed."],
    ["1.8", "2026-12-12", "Added: kernel certificates of the tables shellops_* of the 12 shells of dimension two "
                          "(sections 2, 14; LeanFSOps); one component or one atom of the first label in X^kappa "
                          "(section 17, item 7). No number and no convention changed."],
    ["1.9", "2026-12-13", "Added: the two-electron spin-orbit and spin-spin operators in the shell form: the tensors "
                          "of rank 2 in the basis of the tables, the spin coefficients, the reduced integrals, the "
                          "constant c2, which reduced integrals are independent, the skeleton for integrals that move "
                          "as a tensor (section 19, item 5). No number and no convention changed."],
    ["1.10", "2026-12-13", "Added: a kernel certificate of the spin recoupling numbers of chain_patterns.json "
                           "(section 6, section 14); the shells of dimension three stay without a certificate, with "
                           "the measured cost (section 2). No number and no convention changed."],
    ["1.11", "2026-12-14", "Added: the product over a sequence of different shells as a theorem "
                           "(shell_tower_red, section 4, section 14). No number and no convention changed."],
    ["1.12", "2026-12-14", "Added: a certified group table as a Sys, in general (TabSys.Table.sys, TabSysQ) and "
                           "for C3v (TabSys.C3v.sys), section 14, item 1. No number and no convention changed."],
    ["1.13", "2026-12-15", "Added: a certified group table times spin as a Sys (TabSys.Table.sysSpin), "
                           "for C3v (TabSys.C3v.sysSpin), section 14, item 1. No number and no convention changed."],
    ["1.14", "2026-12-15", "Added: 21 certified group tables with real irreps as a Sys, alone and with spin "
                           "(TabSys.<G>.sys, TabSys.<G>.sysSpin, tools/gen_lean_tabsys.py), section 14, item 1. "
                           "No number and no convention changed."],
    ["1.15", "2026-12-15", "Added: Oh and D6h as a Sys (23 groups; the intertwining of the couplings now from the "
                           "certificates), section 14, item 1. No number and no convention changed."],
    ["1.16", "2026-12-15", "Added: the certified tables with multiplicity I, Ih as an MSys (TabSys.MTable.msys, "
     "TabSys.I.msys, TabSys.Ih.msys; the copies of the certificate are the couplings of the table times a scale, "
     "check_lean_tabsys.py part 4), section 14, item 1. No number and no convention changed."],
    ["1.17", "2026-12-15", "Added: 13 double groups with time reversal as an MSys with D = R (TabSys.TMTable.msys, "
     "TabSys.<G>Star.msys for C2v*, D2*, C4v*, D2d*, C6v*, D3h*, D6*, D2h*, D4h*, D6h*, O*, Td*, Oh*: every irrep has "
     "a time-reversal matrix T in the table; check_lean_tabsys.py part 5), and 28 groups with complex pairs as a "
     "CMSys with its conjugate by time reversal (TabSys.CMTable.cmsys, TabSys.CTTable.cmsysT, TabSys.<G>.cmsys, "
     "part 6), section 14, item 1. No number and no convention changed."],
    ["1.18", "2026-12-16", "Added: the fields \"axial\" (the pseudoscalar irrep and the rotations R_x, R_y, R_z in "
     "the basis of the table) and \"tensor2\" (the symmetric traceless tensors of rank 2) to the 27 tables of single "
     "groups with real irreps (hexpr R31): they are the conventions of section 19, items 3 and 5 (b), as data; "
     "check_rank_fields.py. No number of the other fields and no convention changed."],
    ["1.19", "2026-12-16", "Added: section 20, time reversal on the CSFs of the shells (hexpr R33): the phase "
     "convention Theta a+_(i m) Theta^-1 = (-1)^(1/2 - m) a+_(i, -m), Theta |0> = |0>; Theta |CSF; g, M> = (-1)^(S - M) "
     "|CSF; g, -M>; Theta^2 = (-1)^N; the operators that are even and odd; linear molecules. Su2Corep.tr_mono "
     "(proved), check_time_reversal.py. No number and no convention changed."],
    ["1.20", "2026-12-16", "Added: section 19, item 6, form 2 for operators with a rank (hexpr R30): the change of "
     "shells acts on the labels only for lambda^kappa and x^(kappa1 kappa2)_kappa, with the skeleton, W and the rules "
     "of storage unchanged (OrbShell.reduced_sum, one_body_rank_sum; check_rank_transform.py). No number and no "
     "convention changed."],
    ["1.21", "2026-12-16", "Added: section 21, hyperfine operators of equivalent nuclei (hexpr R34): the set of "
     "nuclei as a tensor of the group with the copies of tools/lfnuclei.py, the integrals from the representative, "
     "the representative from the unit irreps (check_nuclei.py). No number and no convention changed."],
    ["1.22", "2026-12-16", "Added: section 4, the factor of one step and the chain with copy labels and complex "
     "numbers (hexpr R7, relativistic stage step 3): the sum over the copies of h (x) f -> g and Theta (x) Phi -> Psi', "
     "the 9-Gamma with copies; real for D = R (CMSys.orb_step, CMSys.shell_tower_red, MSys.stepVal_real); the tables "
     "with multiplicity times spin (TabSys.<G>.sysSpin for I, Ih and 13 double groups, MSys.outer); "
     "check_mshell_step.py. No number and no convention changed."],
    ["1.23", "2026-12-16", "Added: section 12, holes and fractional parentage with multiplicity (relativistic stage "
     "step 3b): a one-dimensional channel occurs at most once in any product (MSys.uniq_of_finrank_one, a theorem, "
     "no table check); MSysO.cfp_hole with kappa a real matrix over the copies, MSysO.terms_equal, "
     "MSysO.pairMat_invertible; the tables I, Ih and 13 double groups as MSysO, with and without spin "
     "(TabSys.<G>.msysO, TabSys.<G>.sysSpinO); check_mshell_hole.py. No number and no convention changed."],
    ["1.24", "2026-12-16", "Added: section 22, the atomic shells j^n of jj coupling with quasi-spin (relativistic "
     "stage step 4a): the shell is sysSU2 without a spin factor, beta_t antisymmetric for j half-integer "
     "(Su2Corep.betaj_anti), orthonormal seniority conventions exist (exists_senConv_j), the reduced elements of "
     "a+ depend on the number of electrons only through the quasi-spin factors (jcre_same, jcre_down); "
     "check_jshell_qs.py. No number and no convention changed."],
    ["1.25", "2026-12-16", "Added: section 22, item 5, the tables of operators of the j shells "
     "shellops_j3_2, shellops_j5_2, shellops_j7_2 (relativistic stage step 4b), operator on the left, between the "
     "states of cfp_j*.json, with a kernel certificate for j = 3/2 (TabOpsJ, TabOpsJ32; numbers sum q sqrt r, RadSum), "
     "j = 5/2, 7/2 checked; check_shellops_j.py; the new kind shellops_j in the list. No number and no convention changed."],
    ["1.26", "2026-12-16", "Corrected: section 22, item 5, the exact squares value_ssq of 1421 of the 11074 elements of "
     "shellops_j7_2 (in 1.25 fractions guessed from decimals, with wrong large denominators; read them again); the decimals "
     "value and the tables of 3/2, 5/2 had no such error. Added: kernel certificates of shellops_j5_2, shellops_j7_2 "
     "(TabOpsJ52, TabOpsJ72; product formula TabOpsJ.Ctx.holds_rec from RacahGeneral.cg_recouple). No convention changed."],
    ["1.27", "2026-12-17", "Added: section 22, the shell (9/2)^n (relativistic stage step 4c): the table shellops_j9_2 (a+, a~ and "
     "their products of two; states of cfp_j9_2, labels [v, 2J, alpha]) with a kernel certificate (RedKer.J92.main); item 6, "
     "at most two electrons for every j in closed form (JPair, hexpr R35); item 7, one rule for the label alpha for every j "
     "and the recursion for any j without states (tools/jn.py); check_jn.py. No number and no label of j <= 7/2 changed."],
    ["1.28", "2026-12-17", "Added: section 23, the atomic shells l^n of LS coupling for any l without tables (hexpr R35): at most "
     "two electrons in closed form and the product formula (LSPair), the recursion for more electrons with one rule for the "
     "extra label (tools/lsn.py), check_lsn.py. No table, number or label changed."],
    ["1.29", "2026-12-17", "Added: section 24, atomic orbitals (hexpr R36): the real basis t = i^(l mod 2) r (the coupling is real, RacahGeneral.coup_real; a~ component by component, tld_fix; the condition r everywhere), O(3) x SU(2) as a Sys (LS.sysO3), the p shell: tables cfp_p (kind cfp) and shellops_p (new kind shellops_ls, values R), certified (TabShell.SO3P.main, TabOps.SO3P.main). No other table, number or label changed."],
    ["1.30", "2026-12-17", "Added: section 24, item 5, the integrals of an atom (hexpr R36, item 4): h(a, d) is the radial integral; X^kappa(ab; cd) = phi_ab phi_cd e^kappa(la, lb) e^kappa(lc, ld) R^kappa(ab; cd), phi_ab = (-1)^((la mod 2)(lb mod 2)); the reduced elements of C^k and c^k; checked for l <= 3 (check_atom_ints.py), not in Lean. No table, number or label changed."],
    ["1.31", "2026-12-17", "Added: section 25, the d shell certified on its terms (hexpr R37): table shellops_d (kind shellops_ls, a+, a~ and all their products of two, values R, the signs of cfp_d), certificate LSKer.LSD.main (LS creation operators from reduced relations, LSRed.RedTab2.cfp, checked by the kernel with 6j symbols only); cfp_d (n <= 7) agrees with it exactly (check); the label v is a name, checked by the quasi-spin; section 23, item 4: [v, 2S, 2L] fixes every term of d^n. No other table, number or label changed."],
    ["1.32", "2026-12-17", "Added (hexpr R38, items 1 and 2): section 18, item 7, the first-order interacting space of an atom: items 1 to 6 hold for LS.sysO3 with the integrals of r; the Coulomb operator has only the kappa with la + lb + kappa even, and the space of an atom takes only those (check_fois_atom.py); section 24, item 1, the table of the real harmonics r, l <= 3: order, polynomials and positive constants. No table, number or label changed."],
    ["1.33", "2026-12-17", "Added: section 26, items 1 to 3, operators with a rank on atoms (hexpr R38, item 3, step 1): components in the order of r without i, eps = eta = (-1)^(la + ld + kappa), zeta = (-1)^(k1 + k2 - k); the one-electron reduced integrals of l, C^k, the spin-dipolar kernel and the contact term; section 20 holds for the shells built in r (check_atom_rank.py). No table, number or label changed."],
    ["1.34", "2026-12-17", "Added: section 26, item 4, the blocks of J for atoms (hexpr R38, item 3 (e)): |(LS)JM> from the components t with U^t; the spin-orbit and spin-spin operators as real blocks with a 6j, the hyperfine vectors pso, fc, sd with a 9j, J' != J included (check_atom_j.py). No table, number or label changed."],
    ["1.35", "2026-12-17", "Added: section 26, item 5, the spin-spin integrals of an atom (hexpr R38, item 3 (c)): the radial form with r<^k/r>^(k+3) for (k, k+2), (k+2, k); the contact term 4 pi (n n - delta/3) delta^3 by which the integrals of a program differ from it, in every (k1, k2); H_SS is the same with both (check_atom_ss.py). No table, number or label changed."],
    ["1.36", "2026-12-17", "Added: section 26, item 6, the two-electron spin-orbit integrals of an atom (hexpr R38, item 3 (c)): the radial form with f_k, f_k', R_b' and one 6j, no contact term (check_atom_so2.py). R38 is answered in full. No table, number or label changed."],
    ["1.37", "2026-12-17", "Added (hexpr R39): section 2, shells cut at N electrons: the six products made from the kept states by the product formula are those of the whole shell, and the CSFs and H are those of the CI space restricted by configuration (SymCut, check_cut.py); section 23, items 2 and 3: the labels [v, 2S, 2L] of at most two electrons for every l, their order and signs, and the six products for every l (LSPair.acts_CC ...). No table, number or label changed."],
    ["1.38", "2026-12-17", "Changed: section 8 is a theorem, with a weaker condition (the order of the open shells of the bra and, separately, of the ket; closed and empty shells anywhere) (SymChain, SymOp, check_symbolic.py). Added (hexpr R32, the external shells): section 27, symbolic orbitals: patterns of pairs and labels in positions, the labels on the shells of the pair, four symbolic shells of every irrep, the external patterns (21 in C1, Lean; 67, 65 checked) with the selection rule, the sign of the representative (SymPattern, check_pattern.py). No table, number or label changed."],
    ["1.39", "2026-12-17", "Added (hexpr R40): section 2, shells cut at N electrons, item 4: every operator of sections 19 and 26 and the blocks of J on the cut shells are the submatrices of the whole ones, not second-order sums, closed shells stay in the chains (SymCut.cut_lin, cut_basis, check_cut_rank.py); section 26, item 7; section 24, item 1: the real harmonics r for l <= 6 and the rule for any l, the new table real_harmonics.json (kind real_harmonics; check_realbasis.py); section 24, item 6: the overlaps of coupling trees in closed form, at most two 6j or one 9j (tools/lstrees.py, check_tree_closed.py). No number or label of an earlier table changed."],
    ["1.40", "2026-12-17", "Added (hexpr R32, item 3): section 27, item 9, core holes (M96): the core shells closed in both CSFs dropped first, the positions are the shells of the pair with closed shells without order, four internal and four external shells of every irrep, 585 pairs of patterns of which 337 move at most two electrons (SymCore, check_core.py); section 9 for spin-orbitals as a theorem (core_ham) and h_eff, E_core by subtraction from the whole core; section 2, item 3: a shell cut on the hole side from N + 2 holes (val_cut_ge, trough_six). No table, number or label changed."],
    ["1.41", "2026-12-18", "Added (hexpr R41): section 26, item 1: the table rank_O3.json (kind rank_O3) with the fields \"axial\" and \"tensor2\" of O(3) in the form of the point-group tables (contract 1.18): the pseudoscalar So, the axial vector P (z, x, y), the tensor D (lfrank.CART2), and the names of the irreps of the space part, the letter of L and o for odd parity (check_rank_o3.py). No number or label of an earlier table changed."],
    ["1.42", "2026-12-18", "Added (hexpr R42): section 19.5, item (i), a closed core for H_SO2 and H_SS: section 9 applies, H_SO2 gets a one-electron term of spin rank 1, lam_core,u(p, q) = sum_k [2 g(pq|kk) - 3 g(pk|kq) - 3 g(kq|pk)], and no energy, H_SS gets nothing (SymCore.core_so2, so2_core_g, core_ss); section 26, item 8, the same for atoms: the reduced form and the closed form with one sum over k (check_core_rank.py). No table, number or label changed."]
]
VERSION = HISTORY[-1][0]
PATH = os.path.join(ROOT, "tables", "shell_contract.json")
KINDS = ("shellops", "chains", "csfme", "shellops_j", "shellops_ls", "real_harmonics", "rank_O3")


def in_contract(t):
    if t["kind"] == "group":
        return (not t["group"]["double"] and all(r["real"] and r["fs"] == 1 for r in t["irreps"]) and
                all(c["mult"] == 1 for c in t.get("couplings", [])))
    return t["kind"] in KINDS


def tables():
    out = []
    for p in sorted(glob.glob(os.path.join(ROOT, "tables", "lf", "*.json")), key=os.path.basename):
        raw = open(p, "rb").read()
        t = json.loads(raw.decode("utf-8"))
        if t["kind"] == "group" and t["group"].get("parity_product_of"):
            base = json.load(open(os.path.join(ROOT, "tables", "lf", t["group"]["parity_product_of"] + ".json"),
                                  encoding="utf-8"))
            if not in_contract(base):
                continue
        if in_contract(t):
            out.append({"file": os.path.basename(p), "kind": t["kind"], "sha256": hashlib.sha256(raw).hexdigest()})
    return out


def build():
    return {"contract": NAME, "version": VERSION, "history": HISTORY, "document": "docs/SHELL_ENGINE.md",
            "convention": __doc__.split("The tables of the contract:")[0].strip(), "generator": "tools/gen_contract.py",
            "tables": tables()}


def refusal(old, new):
    """Why the list `new` may not replace `old` ('' if it may)."""
    a = {x["file"]: x["sha256"] for x in old["tables"]}
    b = {x["file"]: x["sha256"] for x in new["tables"]}
    gone = sorted(set(a) - set(b))
    changed = sorted(f for f in a if f in b and a[f] != b[f])
    added = sorted(set(b) - set(a))
    if gone and old["version"].split(".")[0] == new["version"].split(".")[0]:
        return f"tables removed without a new major version: {gone}"
    if (changed or added) and old["version"] == new["version"]:
        return f"the version is still {old['version']}; changed: {changed}, added: {added}"
    return ""


def main():
    assert L.CONTRACT == f"{NAME}/{VERSION.split('.')[0]}"
    new = build()
    if os.path.exists(PATH):
        why = refusal(json.load(open(PATH, encoding="utf-8")), new)
        if why:
            print("refused:", why)
            return 1
    with open(PATH, "w", encoding="utf-8", newline="\n") as fh:
        json.dump(new, fh, indent=1, ensure_ascii=False)
        fh.write("\n")
    n = {k: sum(x["kind"] == k for x in new["tables"]) for k in ("group",) + KINDS}
    print(f"{NAME} {VERSION}: {len(new['tables'])} tables {n} -> {os.path.relpath(PATH, ROOT)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
