import LeanFSHexpr
/-! The kernel certificate of hexpr's chain table (`lake build LeanFSHexpr` first) and the axioms it depends on.
Expected: `propext`, `Classical.choice`, `Quot.sound` only. -/
#print axioms Hexpr.row000_ok
#print axioms Hexpr.row221_ok
#print axioms Hexpr.hexpr_rows
#print axioms Hexpr.hexprRows_length
#print axioms Hexpr.hexpr_rows_red
#print axioms Hexpr.hexpr_rows_edmonds
