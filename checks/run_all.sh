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
for s in two_shell_coulomb edmonds explicit spin_orbit linear multiplicity ostar ostar_cfp ostar_sixg istar pentagon_grey hexpr_csf ninej tensor_op hexpr_lj brooks14 prod_ostar linear_six nine_mult linear_pi parity_nine dihedral dihedral_odd point_groups abelian_pg coulomb_mult coulomb_three istar_wedge3 ps_cfp butler_ostar butler_istar butler_dt tetrahedral howe howe_sp howe_usp threej sixj_assoc j92 fshell g2phi g2dec racah_e phi_unique wedge3 irr27 sym2 iso27 sym3 schur casimir socas irr35 irr105 lftab shells optensor exact_squares spinor_shells lean_tab lean_tabq lean_tabq2 lean_tabk lean_tabi lean_tabis lean_lin lean_dih lean_shell exact_istar example; do
  echo "== checks/check_$s.py"; python3 "checks/check_$s.py"
done
