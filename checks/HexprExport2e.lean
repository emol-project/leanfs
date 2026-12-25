import LeanFS.HexprRows
import LeanFS.HexprEdmonds

/-!
Export of `Hexpr.Row.redR` for the comparison with `hexpr_rank2e_pair` of the C library hexpr
(`checks/check_hexpr_c2e.py`).

For every row of `hexprRows` (the 222 rows of hexpr's chain table, proved in `Hexpr.hexpr_rows`) and every pair of CSFs
with a triangle `(K, S, S')`, one line when some term of the combination is not zero:

`tag norb k1 k2 K i j k l brasteps ketsteps n (sgn num den qnum qden rnum rden)*n`

The value `Row.redR` is the sum of the `n` terms `sgn √(num/den) * (qnum/qden) √(rnum/rden)`: the coefficient of the chain
(`coefQ`) times `redQ` of the chain. The ranks `k1, k2, K` are printed not doubled, the orbitals count from 0.
* tag `R` : the row itself on its own `m + 1` orbitals, the terms of `Row.redR` word for word (`hexpr_rows_red`,
  `hexpr_rows_edmonds` speak of these).
  Chains with a vanishing one-orbital factor (`alive`) are left out.
* tag `S` : the chains of a row of fewer orbitals spread over 2, 3 or 4 orbitals in every increasing way, with spectators
  (`Op.I`) below, between and above. `reduce_correct` covers the reduced element of each such chain; that the operator
  with spectators is the same combination of the spread chains is **not** stated in Lean.
-/

open TensorProduct exteriorPower Corep

namespace Hexpr.Export2e

open Su2Corep Su2Coupling RacahGeneral

/-- A CSF of `m + 1` orbitals: the number of electrons, the doubled spin, the state. -/
abbrev St (m : ℕ) := Σ n : ℕ, Σ y : ℕ, Sys.RS (L := Lab) ROrb m n y

/-- The CSF of the step vector `s` (0 = e, 1 = u, 2 = d, 3 = f), as in `HexprExport.lean`. -/
def mk (s : ℕ → ℕ) : (m : ℕ) → Option (St m)
  | 0 =>
    match s 0 with
    | 0 => some ⟨0, chOrb 0, st 0 (by decide)⟩
    | 1 => some ⟨1, chOrb 1, st 1 (by decide)⟩
    | 3 => some ⟨2, chOrb 2, st 2 (by decide)⟩
    | _ => none
  | m + 1 =>
    match mk s m with
    | none => none
    | some ⟨n, y, prev⟩ =>
      let d := s (m + 1)
      if d = 2 ∧ y = 0 then none
      else
        let k := if d = 0 then 0 else if d = 3 then 2 else 1
        let z := if d = 1 then y + 1 else if d = 2 then y - 1 else y
        if hk : k ≤ 2 then
          if h : IsTri (chOrb k) y z then some ⟨k + n, z, stp k hk prev z h⟩ else none
        else none

def digits : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => (digits n).flatMap fun l => [0, 1, 2, 3].map fun d => l ++ [d]

def str (l : List ℕ) : String := String.join (l.map toString)

def csfs (m : ℕ) : List (List ℕ × St m) :=
  (digits (m + 1)).filterMap fun l => (mk (fun k => l.getD k 0) m).map fun s => (l, s)

/-- The increasing lists of `n` orbitals below `N`. -/
def incr (n N : ℕ) : List (List ℕ) := ((List.range N).sublists).filter fun l => l.length = n

/-- The chain with its operators on the orbitals `o` and the identity elsewhere. -/
def spread (ops : List Op) (ths : List ℕ) (K : ℕ) (o : List ℕ) : Chain :=
  let c := mkChain ops ths K
  let upto : ℕ → ℕ := fun j => (o.filter (· ≤ j)).length
  ⟨fun j => if j ∈ o then c.op (upto j - 1) else Op.I,
   fun j => if upto (j + 1) = 0 then 0 else c.θ (upto (j + 1) - 1)⟩

/-- The number of electrons of a step. -/
def occ (d : ℕ) : ℕ := if d = 0 then 0 else if d = 3 then 2 else 1

/-- No one-orbital factor `valQ` of `redQ` vanishes; otherwise `redQ`, a product with these factors, is zero, and the
9j symbols need not be computed. -/
def alive (c : Chain) (M : ℕ) (lb lk : List ℕ) : Bool :=
  (List.range (M + 1)).all fun j => ((c.op j).valQ (occ (lk.getD j 0)) (occ (lb.getD j 0))).q ≠ 0

/-- The lines of the chains `chs` on `M + 1` orbitals. -/
def lines (tag : String) (M : ℕ) (cs : List (List ℕ × St M)) (r : Row) (lab : List ℕ)
    (chs : List ((ℤ × ℕ × ℕ) × Chain)) : IO Unit := do
  for (lb, ⟨l', y, bra⟩) in cs do
    for (lk, ⟨l, x, ket⟩) in cs do
      if IsTri r.K x y then
        let ts := (chs.filter fun c => alive c.2 M lb lk).map fun c => (c.1, redQ c.2 M l l' y bra x ket)
        let ts := ts.filter fun t => t.2.q ≠ 0 ∧ t.2.r ≠ 0
        if ts ≠ [] then
          let body := ts.map fun t =>
            s!" {t.1.1} {t.1.2.1} {t.1.2.2} {t.2.q.num} {t.2.q.den} {t.2.r.num} {t.2.r.den}"
          let ls := String.join (lab.map fun a => s!" {a}")
          IO.println s!"{tag} {M + 1} {r.k1 / 2} {r.k2 / 2} {r.K / 2}{ls} {str lb} {str lk} {ts.length}{String.join body}"

def dump : IO Unit := do
  for r in hexprRows do
    lines "R" r.m (csfs r.m) r [r.i, r.j, r.k, r.l] (r.chs.map fun c => (c.1, mkChain c.2.1 c.2.2 r.K))
  for M in [1, 2, 3] do
    let cs := csfs M
    for r in hexprRows do
      if r.m < M then
        for o in incr (r.m + 1) (M + 1) do
          lines "S" M cs r ([r.i, r.j, r.k, r.l].map fun a => o.getD a 0)
            (r.chs.map fun c => (c.1, spread c.2.1 c.2.2 r.K o))

end Hexpr.Export2e

#eval IO.println s!"rows {Hexpr.hexprRows.length}"
#eval Hexpr.Export2e.dump
