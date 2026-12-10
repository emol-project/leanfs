import LeanFS.TabCol

/-!
# The intertwining check of `TabCol` in pieces

`TabCol.TabC.genX s x` checks in one declaration that every coupling out of `x ⊗ y` intertwines the matrices of
every generator. For the irrep `H` of the icosahedral group `I` (dimension 5, its couplings dense up to their norms)
the kernel needs about 12 GB for it. Here the same check is split by the generator `k` and the irrep `y`
(`genKY`), one declaration each, and `genX_of_pieces` assembles them: the kernel's caches grow within a
declaration, not across them.
-/

namespace TabCol

open TabCertQ TabPent

namespace TabC

variable (T : TabC)

/-- The part of `genX s x` for the generator `k` and the irrep `y` (the same body). -/
def genKY (s : ℤ) (x : T.L) (k : Fin T.ng) (y : T.L) : Bool :=
  allF T.n fun z => allF (T.mult x y z) fun r =>
    allF (T.dim x) fun i => allF (T.dim y) fun j => allF (T.dim z) fun q =>
      OQ.eq (sumV (T.dim x) fun i' => sumV (T.dim y) fun j' =>
          OQ.mul (OQ.mul (cjV (T.gen k x i i')) (cjV (T.gen k y j j'))) (cjV (T.ce x y z r i' j' q)))
        (scV s (sumV (T.dim z) fun q' => OQ.mul (cjV (T.ce x y z r i j q')) (cjV (T.gen k z q' q))))

variable {T}

theorem genX_of_pieces {s : ℤ} {x : T.L} (h : ∀ k y, T.genKY s x k y = true) : T.genX s x = true :=
  allF_of_forall fun k => allF_of_forall fun y => h k y

end TabC

end TabCol
