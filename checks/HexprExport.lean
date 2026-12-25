import LeanFS.HexprReduce

/-!
Export of `Hexpr.redQ` for the comparison with the C library hexpr (`checks/check_hexpr_c.py`).

For 2, 3 and 4 orbitals, every pair of CSFs (step vectors, lowest orbital first: 0 = e, 1 = u, 2 = d, 3 = f), the ranks
`K = 0, 1` and every pair of orbitals `p, q` (from 0), the reduced element of the orbital-ordered chain
* `p > q` : `ã` on `q`, `a†` on `p`, ranks (doubled) 0 below `q`, 1 from `q` to `p - 1`, `2K` from `p` on;
* `p < q` : `a†` on `p`, `ã` on `q`, ranks 0 below `p`, 1 from `p` to `q - 1`, `2K` from `q` on;
* `p = q` : `[a†ã]^K` on `p`, ranks 0 below `p`, `2K` from `p` on;
is printed when it is not zero, one line
`norb K p q brasteps ketsteps qnum qden rnum rden`, the value being `(qnum/qden) √(rnum/rden)`.
Only the pairs with a triangle `(K, S, S')` are evaluated (`reduce_correct` speaks of these only).
-/

open TensorProduct exteriorPower Corep

namespace Hexpr.Export

open Su2Corep Su2Coupling RacahGeneral

/-- A CSF of `m + 1` orbitals: the number of electrons, the doubled spin, the state. -/
abbrev St (m : ℕ) := Σ n : ℕ, Σ y : ℕ, Sys.RS (L := Lab) ROrb m n y

/-- The CSF of the step vector `s` on the orbitals `0, …, m` (`none` if `s` is not a step vector). -/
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

/-- The chain of `(p, q)` with the rank `K` (see the head of the file). -/
def chain (K p q : ℕ) : Chain :=
  let lo := min p q
  let hi := max p q
  let θ : ℕ → ℕ := fun j => if j < lo then 0 else if j < hi then 1 else 2 * K
  ⟨fun j =>
      if p = q then (if j = p then (if K = 0 then Op.CAS else Op.CAT) else Op.I)
      else if j = q then Op.A else if j = p then Op.C else Op.I,
    fun m => θ (m + 1)⟩

/-- All lists of `n` digits `0, …, 3`. -/
def digits : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => (digits n).flatMap fun l => [0, 1, 2, 3].map fun d => l ++ [d]

def str (l : List ℕ) : String := String.join (l.map toString)

/-- The step vectors of `m + 1` orbitals with their CSFs. -/
def csfs (m : ℕ) : List (List ℕ × St m) :=
  (digits (m + 1)).filterMap fun l => (mk (fun k => l.getD k 0) m).map fun s => (l, s)

def dump (m : ℕ) : IO Unit := do
  let cs := csfs m
  for K in [0, 1] do
    for p in List.range (m + 1) do
      for q in List.range (m + 1) do
        let c := chain K p q
        for (lb, ⟨l', y, bra⟩) in cs do
          for (lk, ⟨l, x, ket⟩) in cs do
            if IsTri (2 * K) x y then
              let v := redQ c m l l' y bra x ket
              if v.q ≠ 0 ∧ v.r ≠ 0 then
                IO.println s!"{m + 1} {K} {p} {q} {str lb} {str lk} {v.q.num} {v.q.den} {v.r.num} {v.r.den}"

end Hexpr.Export

#eval Hexpr.Export.dump 1
#eval Hexpr.Export.dump 2
#eval Hexpr.Export.dump 3
