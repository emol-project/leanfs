#!/bin/sh
# Build the library, print the axioms of the main theorems, and run the numerical checks.
# Usage: sh checks/run_all.sh [--no-build]   (with --no-build only the Python checks run)
set -e
cd "$(dirname "$0")/.."
if [ "$1" != "--no-build" ]; then
  lake build
  lake env lean checks/Axioms.lean
fi
for s in hop pair twobody three 6j general j2_coulomb j2b_route; do
  echo "== checks/check_$s.py"; python3 "checks/check_$s.py"
done
echo "== checks/check_cfp_d.py"; python3 checks/check_cfp_d.py
# optional: the ATOMCI2 table (not distributed), if ATOMCI2_CFP gives its path
if [ -n "$ATOMCI2_CFP" ]; then echo "== checks/check_atomci_cfp.py"; python3 checks/check_atomci_cfp.py; fi
# optional: the C library hexpr (not distributed here), if HEXPR_C gives its directory libhexpr/c with libhexpr.a
if [ -n "$HEXPR_C" ]; then
  echo "== checks/check_hexpr_c.py"
  T=$(mktemp -d)
  gcc -O2 -std=c11 -I"$HEXPR_C/include" -o "$T/hexpr_c_dump" checks/hexpr_c_dump.c "$HEXPR_C/libhexpr.a" -lm
  "$T/hexpr_c_dump" > "$T/c.txt"
  lake env lean checks/HexprExport.lean > "$T/lean.txt"
  python3 checks/check_hexpr_c.py "$T/lean.txt" "$T/c.txt"
  echo "== checks/check_hexpr_csfdet.py"
  gcc -O2 -std=c11 -I"$HEXPR_C/include" -o "$T/hexpr_c_csfdet" checks/hexpr_c_csfdet.c "$HEXPR_C/libhexpr.a" -lm
  "$T/hexpr_c_csfdet" > "$T/csf.txt"
  python3 checks/check_hexpr_csfdet.py "$T/csf.txt" "$T/c.txt"
  if [ -n "$HEXPR_ROWS" ]; then  # needs the library LeanFSHexpr (the 222 rows), built before
    echo "== checks/check_hexpr_c2e.py"
    gcc -O2 -std=c11 -I"$HEXPR_C/include" -o "$T/hexpr_c_dump2e" checks/hexpr_c_dump2e.c "$HEXPR_C/libhexpr.a" -lm
    "$T/hexpr_c_dump2e" > "$T/c2e.txt"
    lake env lean checks/HexprExport2e.lean > "$T/lean2e.txt"
    python3 checks/check_hexpr_c2e.py "$T/lean2e.txt" "$T/c2e.txt"
  fi
  rm -r "$T"
fi
for s in two_shell_coulomb edmonds explicit spin_orbit linear multiplicity ostar ostar_cfp ostar_sixg istar pentagon_grey hexpr_csf ninej tensor_op hexpr_lj hexpr_exact brooks14 prod_ostar linear_six nine_mult linear_pi parity_nine dihedral dihedral_odd point_groups abelian_pg coulomb_mult coulomb_three istar_wedge3 ps_cfp butler_ostar butler_istar butler_dt tetrahedral howe howe_sp howe_usp threej sixj_assoc j92 fshell g2phi g2dec racah_e phi_unique wedge3 irr27 sym2 iso27 sym3 schur casimir socas irr35 irr105 lftab shells optensor exact_squares spinor_shells lean_tab lean_tabq lean_tabq2 lean_tabk lean_tabi lean_tabis lean_lin lean_dih lean_shell exact_istar branch lean_branch atom lean_cfpj conventions example; do
  echo "== checks/check_$s.py"; python3 "checks/check_$s.py"
done
# shells as units (docs/SHELL_ENGINE.md)
for s in shell_step shellops shell_ham shell_rules linear_closed csfme orbital_frame orbital_molecule intertwiner orbit_reps fois rank_ops rank2_ops rank_fields time_reversal rank_transform nuclei mshell_step mshell_hole jshell_qs shellops_j jn lsn realbasis lsp lsd atom_ints fois_atom atom_rank rank_o3 atom_j atom_ss atom_so2 symbolic cut cut_rank tree_closed pattern core core_rank lean_ops lean_chain lean_tabsys contract; do
  echo "== checks/check_$s.py"; python3 "checks/check_$s.py"
done
