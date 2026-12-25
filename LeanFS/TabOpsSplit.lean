import LeanFS.TabOps

/-!
# The checks of `TabOps` in slices (hexpr R36, item 3)

For a shell of 64 states one check `Ctx.weOK` or `Ctx.chk` of a whole operator makes the kernel's caches grow past
10 GB. Here the same checks for one component `q`, `t` and one number of electrons `n` at a time; each slice is its
own theorem, and these lemmas put them together. Nothing new is assumed.

* `weOKAt`, **`weOK_of_at`** : the Wigner–Eckart check of one slice; all slices give `weOK`.
* `boxOK`, `nodeOKAt`, **`nodeOK_of_at`** : the same for the check of the rows of a product; `chk_cp` : a product of
  two of `a⁺`, `ã` is checked by its node alone.
-/

open TabCertQ TabShell

namespace TabOps

namespace Ctx

variable (X : Ctx)

/-- The Wigner–Eckart check of the component `q`, `t` of `op` from `n` electrons. -/
def weOKAt (W : Wig) (o : ℕ) (op : Op) (q t n : ℕ) : Bool :=
  allF (X.dim (op.tgt n)) fun c => allF (X.dim n) fun p =>
    OQ.eq (scV (X.sB * X.D * W.sR) (ent (X.rows op q t n c) p)) (scV (X.scl op) (X.weV W o op q t n c p)) &&
      (OQ.eq (W.Rv o (op.tgt n) (W.lab (op.tgt n) c).j n (W.lab n p).j) V.z ||
        inBox X.N op.spn (W.lab n p).S (pW op (W.lab n p) (W.lab (op.tgt n) c)) t (dn (W.lab n p))
          (dn (W.lab (op.tgt n) c)))

/-- **All slices give the whole check.** -/
theorem weOK_of_at {W : Wig} {o : ℕ} {op : Op}
    (h : ∀ q, q < X.dimI (X.kap op) → ∀ t, t < op.spn + 1 → ∀ n, n < X.T.dims.length → X.weOKAt W o op q t n = true) :
    X.weOK W o op = true :=
  allF_of_forall fun q => allF_of_forall fun t => allF_of_forall fun n => h q q.2 t t.2 n n.2

/-- The coefficients of a product are in the box. -/
def boxOK (x y : Op) (k : ℕ) : Bool :=
  allF (x.spn + 1) fun ta => allF (y.spn + 1) fun tb => allF (k + 1) fun t =>
    inBox X.N (x.spn) (y.spn) (pk x y k) ta tb t

/-- The check of the rows of the component `q`, `t` of a product from `n` electrons. -/
def nodeOKAt (x y : Op) (κ k id q t n : ℕ) : Bool :=
  allF (X.dim (Op.tgt (.cp x y κ k id) n)) fun c =>
    bnd (X.dim n) (X.Mx id q t n c) &&
      allF (X.dim n) fun p => OQ.eq (ent (X.Mx id q t n c) p) (X.prodSum x y κ k q t n c p)

/-- **All slices give the check of a product.** -/
theorem nodeOK_of_at {x y : Op} {κ k id : ℕ} (hb : X.boxOK x y k = true)
    (h : ∀ q, q < X.dimI κ → ∀ t, t < k + 1 → ∀ n, n < X.T.dims.length → X.nodeOKAt x y κ k id q t n = true) :
    X.nodeOK x y κ k id = true :=
  Bool.and_eq_true_iff.2 ⟨hb, allF_of_forall fun q => allF_of_forall fun t => allF_of_forall fun n =>
    h q q.2 t t.2 n n.2⟩

/-- A product of two operators without products inside is checked by its node. -/
theorem chk_cp {x y : Op} {κ k id : ℕ} (h : X.nodeOK x y κ k id = true) (hx : X.chk x = true) (hy : X.chk y = true) :
    X.chk (.cp x y κ k id) = true := by
  simp only [chk, h, hx, hy, Bool.and_self]

end Ctx

end TabOps
