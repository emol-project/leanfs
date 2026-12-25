import LeanFS.RedKer

/-!
# The check of `{a⁺, a} = 1` term by term

`RedKer.Dat.carOK` for one number of electrons is one long computation, too large for one theorem in the middle of a big
shell. `carRow` is its part for one term `c`; **`carOK_of_rows`** puts the parts together.
-/

open RacahGeneral RI
open RS (force)
open TabCertQ (allF allF_of_forall)

namespace RedKer.Dat

/-- The part of `carOK` for the term `c`. -/
def carRow (T : Dat) (G : Six) (n c : ℕ) : Bool := allF (T.L.nt n) fun p => force c fun c => force p fun p =>
  force (T.L.jt n c) fun Jc => force (T.L.jt n p) fun Jp => force T.e fun e => allF (e + e + 1) fun π => force π fun π =>
    !(Tri e e π && Tri π Jp Jc) ||
      loopG G e e π Jp Jc p (fun r N D => loopG G e e π Jp Jc p
        (finR (if Nat.beq π 0 && Nat.beq c p then [(1, 1, e + 1)] else []))
        (T.L.getD (n + 1) []) ((T.A n).getD c []) (T.C n) r (if Nat.beq (((e + e - π) / 2) % 2) 0 then N else -N) D)
        (T.low n) ((T.C (n - 1)).getD c []) (T.A (n - 1)) 0 0 1

theorem carOK_of_rows {T : Dat} {G : Six} {n : ℕ} (h : ∀ c < T.L.nt n, T.carRow G n c = true) : T.carOK G n = true :=
  allF_of_forall fun c => h c c.2

end RedKer.Dat
