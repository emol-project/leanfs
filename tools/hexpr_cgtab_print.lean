import LeanFS.HexprChainRep

/-! Prints the values of `Hexpr.opM` and `Hexpr.cgK` as the match cases of `LeanFS/HexprCgTab.lean`
(`tools/gen_hexpr_cgtab.py`). -/

open Hexpr Su2Coupling

def showQ (x : ℚ) : String :=
  if x.den = 1 then (if x.num < 0 then s!"({x.num})" else s!"{x.num}")
  else (if x.num < 0 then s!"({x.num} / {x.den})" else s!"{x.num} / {x.den}")

def showQ4 (x : Q4) : String := s!"⟨{showQ x.a}, {showQ x.b}, {showQ x.c}, {showQ x.d}⟩"

def stName : St → String
  | .e => ".e" | .u => ".u" | .d => ".d" | .f => ".f"

def opName : Op → String
  | .I => ".I" | .C => ".C" | .A => ".A" | .CAS => ".CAS" | .CAT => ".CAT" | .CCS => ".CCS" | .AAS => ".AAS"
  | .CCA => ".CCA" | .CAA => ".CAA" | .CCAA => ".CCAA"

def allOps : List Op := [.I, .C, .A, .CAS, .CAT, .CCS, .AAS, .CCA, .CAA, .CCAA]

-- the lists of the operators, zero coefficients dropped
def opLines : List String :=
  allOps.flatMap fun o => (List.finRange (o.rank + 1)).flatMap fun q => [St.e, St.u, St.d, St.f].map fun s =>
    let L := (opM o q s).filter fun p => p.2 ≠ Q4.zero
    let L' := [St.e, St.u, St.d, St.f].filterMap fun t =>
      let c := coef L t
      if c = Q4.zero then none else some s!"({stName t}, {showQ4 c})"
    s!"  | {opName o}, {q.val}, {stName s} => [{", ".intercalate L'}]"

#eval IO.println ("\n".intercalate opLines)

def cgLines : List String :=
  (List.range 3).flatMap fun a => (List.range 5).flatMap fun b => (List.range (min a b + 1)).flatMap fun p =>
    if Q4.IsSq (Q4.sq (normK a b p)) (normK a b p) then
      (List.range (a + b - 2 * p + 1)).flatMap fun q => (List.finRange (a + 1)).flatMap fun q1 =>
        (List.finRange (b + 1)).filterMap fun q2 =>
          let c := cgK a b p q q1 q2
          if c = Q4.zero then none else some s!"  | {a}, {b}, {p}, {q}, {q1.val}, {q2.val} => {showQ4 c}"
    else [s!"-- not in Q4: {a} {b} {p}"]

#eval IO.println ("\n".intercalate cgLines)
