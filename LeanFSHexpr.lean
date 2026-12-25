import LeanFS.HexprRows1
import LeanFS.HexprRows2
import LeanFS.HexprRows3
import LeanFS.HexprRows4
import LeanFS.HexprRows5
import LeanFS.HexprRows6
import LeanFS.HexprRows7
import LeanFS.HexprRows8
import LeanFS.HexprRows
import LeanFS.HexprRowsRed

/-!
# Kernel certificate of hexpr's chain table

The 222 rows of hexpr's chain table of the two-electron spin tensors (`rank2e_table.h`) are identities of operators on
the Fock space of their orbitals: `Hexpr.hexpr_rows`, from `Hexpr.Row.sound` (`LeanFS.HexprTable`, in the main library),
each row by a computation in the kernel (`rowNNN_ok`, `decide +kernel`). The modules are written by
`tools/gen_hexpr_rows.py`.

`HexprRowsRed`: so the reduced element of each of these tensors between two CSFs is the combination of the reduced
elements `redQ` of the chains of its row (`Hexpr.hexpr_rows_red`), and with the ket coupled first and the factor
`√(2S'+1)` the reduced element of Edmonds (`Hexpr.hexpr_rows_edmonds`); from `Row.red`, `Row.edmonds` of the main
library. The left side is the product of creation and annihilation operators (`Hexpr.U4_fock`).

A library of its own, not imported by `LeanFS.lean` and not built by `lake build`: about two hours of processor time in
eight modules. With 31 GB two of the eight at a time fit, all eight do not, and `lake build LeanFSHexpr` starts all eight:
build `LeanFS.HexprRows1 LeanFS.HexprRows2`, ..., `LeanFS.HexprRows7 LeanFS.HexprRows8` first, then the library. Its
axioms are printed by `checks/AxiomsHexpr.lean`.
-/
