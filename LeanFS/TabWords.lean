import LeanFS.TabCertQ

/-!
# The words of the elements, row by row

`TabCertQ.wordCheck` runs over all pairs of elements in one declaration. For a group of order 240 that is 2 minutes
and 20 GB, since the caches of the kernel grow with every term of one declaration. Here the same check in ranges of
rows (`wordRow`, `words_of_rows`), put together by `allFrom_append`.
-/

namespace TabCertQ

variable {N k : ℕ}

/-- Row `g` of `wordCheck`. -/
def wordRow (mul : Fin N → Fin N → Fin N) (e : Fin N) (S : Fin k → Fin N) (pred : Fin N → Fin N) (gi : Fin N → Fin k)
    (rk : Fin N → ℕ) (g : Fin N) : Bool :=
  decide (mul e g = g) && decide (mul g e = g) &&
    allF N fun h => decide (h = e) || (decide (mul g h = mul (mul g (pred h)) (S (gi h))) && decide (rk (pred h) < rk h))

theorem words_of_rows {mul : Fin N → Fin N → Fin N} {e : Fin N} {S : Fin k → Fin N} {pred : Fin N → Fin N}
    {gi : Fin N → Fin k} {rk : Fin N → ℕ} (h : allFrom (wordRow mul e S pred gi rk) N 0 = true) :
    wordCheck mul e S pred gi rk = true := h

end TabCertQ
