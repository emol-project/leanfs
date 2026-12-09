import LeanFS.TabPent

/-!
# Recouplings from the first column (stage B4, the first-column form)

`TabPent` checks the recouplings `s L i = ∑ j, G i j • R j` of a table entry by entry. Both sides are
intertwiners `X_d → X_a ⊗ X_b ⊗ X_c`, and an intertwiner out of an irrep is fixed by its first column: if
`X e₀ = 0` and `X ρ_d(g) = u⁻¹ ρ(g) X` for the generators `g`, then `X` vanishes on every `ρ_d(g₁) ⋯ ρ_d(gₖ) e₀`,
and when `d` of these vectors span (a right inverse `Q` with `P Q = t 1`, `t` a nonzero integer), `X = 0`. So the
kernel only needs the first column of each recoupling, the couplings' intertwining at the generators (no group
law: the matrices `ρ_x(g)` of the generators are all that is used), and the spanning words of each irrep.

* Over any commutative ring: `IntAt` (the couplings intertwine the matrices of one element), and from it the
  trees and their differences intertwine (`ltr_int`, `rtr'_int`, `diff_int`); an intertwiner that kills `e₀`
  kills the words (`mulVec_closed`) and vanishes if they span (`zero_of_words`); **`isSix_of`**.
* `TabC`: a `TabPent.Tab` with partners `cpd` of the couplings (for a unitary table the couplings themselves;
  in general `Bd x y z r * B x y z' r' = δ s² 1` is all that is asked), the matrices `gen k x` of the generators,
  and for every irrep words `wvec x l = ρ_x(g_{wgen x l}) wvec x (wpar x l)` from `wvec x 0 = e₀`, with a right
  inverse `cq x`, `∑ l, wvec x l ⊗ cq x l = ct x • 1`.
* The checks `genX`, `cycX`, `orthX` (one irrep each), `colABC` (the recouplings at the first column only) and the conclusion
  **`TabC.isSix`**, **`TabC.pentagon`**.
-/

open Matrix
open scoped Kronecker

namespace TabCol

open TabCertQ PentMat TabPent

/-! ## Over a commutative ring -/

section Ring

variable {K : Type*} [CommRing K] {C : Type*}
variable {V : C → Type*} [∀ x, Fintype (V x)] [∀ x, DecidableEq (V x)]
variable {M : C → C → C → Type*}
variable (B : ∀ x y z, M x y z → Matrix (V x × V y) (V z) K)

/-- The couplings intertwine the matrices `ρ x` of one group element, with scale `u`. -/
def IntAt (u : K) (ρ : ∀ x, Matrix (V x) (V x) K) : Prop :=
  ∀ x y z (r : M x y z), (ρ x ⊗ₖ ρ y) * B x y z r = u • (B x y z r * ρ z)

variable {B}

theorem ltr_int {u : K} {ρ : ∀ x, Matrix (V x) (V x) K} (h : IntAt B u ρ) (a b c d : C)
    (i : Lx M a b c d) :
    ((ρ a ⊗ₖ ρ b) ⊗ₖ ρ c) * ltr B a b c d i = (u * u) • (ltr B a b c d i * ρ d) := by
  obtain ⟨e, r, q⟩ := i
  have e1 : ((ρ a ⊗ₖ ρ b) ⊗ₖ ρ c) * (B a b e r ⊗ₖ (1 : Matrix (V c) (V c) K)) =
      u • ((B a b e r ⊗ₖ (1 : Matrix (V c) (V c) K)) * (ρ e ⊗ₖ ρ c)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, h, Matrix.mul_one, Matrix.one_mul, smul_kronecker]
  change ((ρ a ⊗ₖ ρ b) ⊗ₖ ρ c) * ((B a b e r ⊗ₖ (1 : Matrix (V c) (V c) K)) * B e c d q) =
    (u * u) • (((B a b e r ⊗ₖ (1 : Matrix (V c) (V c) K)) * B e c d q) * ρ d)
  rw [← Matrix.mul_assoc, e1, Matrix.smul_mul, Matrix.mul_assoc, h, Matrix.mul_smul, smul_smul,
    Matrix.mul_assoc]

theorem rtr_int {u : K} {ρ : ∀ x, Matrix (V x) (V x) K} (h : IntAt B u ρ) (a b c d : C)
    (j : Rx M a b c d) :
    (ρ a ⊗ₖ (ρ b ⊗ₖ ρ c)) * rtr B a b c d j = (u * u) • (rtr B a b c d j * ρ d) := by
  obtain ⟨f, r, q⟩ := j
  have e1 : (ρ a ⊗ₖ (ρ b ⊗ₖ ρ c)) * ((1 : Matrix (V a) (V a) K) ⊗ₖ B b c f r) =
      u • (((1 : Matrix (V a) (V a) K) ⊗ₖ B b c f r) * (ρ a ⊗ₖ ρ f)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, h, Matrix.mul_one, Matrix.one_mul, kronecker_smul]
  change (ρ a ⊗ₖ (ρ b ⊗ₖ ρ c)) * (((1 : Matrix (V a) (V a) K) ⊗ₖ B b c f r) * B a f d q) =
    (u * u) • ((((1 : Matrix (V a) (V a) K) ⊗ₖ B b c f r) * B a f d q) * ρ d)
  rw [← Matrix.mul_assoc, e1, Matrix.smul_mul, Matrix.mul_assoc, h, Matrix.mul_smul, smul_smul,
    Matrix.mul_assoc]

theorem rtr'_int {u : K} {ρ : ∀ x, Matrix (V x) (V x) K} (h : IntAt B u ρ) (a b c d : C)
    (j : Rx M a b c d) :
    ((ρ a ⊗ₖ ρ b) ⊗ₖ ρ c) * rtr' B a b c d j = (u * u) • (rtr' B a b c d j * ρ d) := by
  rw [rtr', kron_assoc', Matrix.submatrix_mul_equiv, rtr_int h, sub_smul', sub_mul']

/-- The difference of the two sides of a recoupling intertwines. -/
theorem diff_int [Fintype C] [∀ x y z, Fintype (M x y z)] {u : K} {ρ : ∀ x, Matrix (V x) (V x) K} (h : IntAt B u ρ) (s : K)
    (G : ∀ a b c d : C, Matrix (Lx M a b c d) (Rx M a b c d) K) (a b c d : C) (i : Lx M a b c d) :
    ((ρ a ⊗ₖ ρ b) ⊗ₖ ρ c) * (s • ltr B a b c d i - ∑ j, G a b c d i j • rtr' B a b c d j) =
      (u * u) • ((s • ltr B a b c d i - ∑ j, G a b c d i j • rtr' B a b c d j) * ρ d) := by
  rw [Matrix.mul_sub, Matrix.mul_smul, ltr_int h, Matrix.mul_sum, Matrix.sub_mul, Matrix.sum_mul, smul_sub,
    Finset.smul_sum, Matrix.smul_mul, smul_comm s (u * u)]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_smul, rtr'_int h, Matrix.smul_mul, smul_comm]

/-- `u` cancels from the vectors indexed by `W`. -/
def Cancels (u : K) (W : Type*) : Prop := ∀ y : W → K, u • y = 0 → y = 0

/-- `Q` is a right inverse of `P` up to `t`. -/
def RInv {n κ : Type*} [Fintype κ] [DecidableEq n] (P : Matrix n κ K) (Q : Matrix κ n K) (t : K) : Prop :=
  P * Q = t • 1

/-- The columns of `P` are words in the matrices `ρ k` (`k < ng`) applied to `e₀`. -/
def Words {n : Type*} [Fintype n] [DecidableEq n] {κ : ℕ} (ρ : ℕ → Matrix n n K) (ng : ℕ) (e0 : n)
    (P : Matrix n (Fin κ) K) : Prop :=
  ∀ l : Fin κ, (∀ q, P q l = if q = e0 then 1 else 0) ∨
    ∃ k < ng, ∃ l' : Fin κ, l' < l ∧ ∀ q, P q l = (ρ k *ᵥ fun q' => P q' l') q

variable (B) in
/-- The first columns of the recouplings vanish. -/
def ColZero [Fintype C] [∀ x y z, Fintype (M x y z)] (s : K)
    (G : ∀ a b c d : C, Matrix (Lx M a b c d) (Rx M a b c d) K) (e0 : ∀ x, V x) : Prop :=
  ∀ a b c d (i : Lx M a b c d) (p : (V a × V b) × V c),
    (s • ltr B a b c d i - ∑ j, G a b c d i j • rtr' B a b c d j) p (e0 d) = 0

theorem Cancels.mul {u v : K} {W : Type*} (hu : Cancels u W) (hv : Cancels v W) : Cancels (u * v) W :=
  fun y hy => hv y (hu _ (by rw [smul_smul, hy]))

/-- If `A X = u X ρ` and `u` cancels, the kernel of `X` is stable under `ρ`. -/
theorem mulVec_closed {W n : Type*} [Fintype W] [Fintype n] {X : Matrix W n K} {A : Matrix W W K}
    {ρ : Matrix n n K} {u : K} (hu : Cancels u W) (hX : A * X = u • (X * ρ))
    {v : n → K} (hv : X *ᵥ v = 0) : X *ᵥ (ρ *ᵥ v) = 0 := by
  apply hu
  rw [Matrix.mulVec_mulVec, ← Matrix.smul_mulVec, ← hX, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]

/-- **An intertwiner out of an irrep is fixed by its first column**: if `X` intertwines the matrices `ρ k`
(`A X = u X ρ k`) and kills `e₀`, it kills the words, and if these span, `X = 0`. -/
theorem zero_of_words {W n : Type*} [Fintype W] [Fintype n] [DecidableEq n] {κ : ℕ}
    {ρ : ℕ → Matrix n n K} {ng : ℕ} {e0 : n} {P : Matrix n (Fin κ) K} {Q : Matrix (Fin κ) n K} {t u : K}
    (hw : Words ρ ng e0 P) (hPQ : RInv P Q t) (ht : Cancels t W) (hu : Cancels u W) {X : Matrix W n K}
    (hA : ∀ k, k < ng → ∃ A : Matrix W W K, A * X = u • (X * ρ k)) (h0 : ∀ p, X p e0 = 0) : X = 0 := by
  have hcol : ∀ m, ∀ l : Fin κ, l.val < m → X *ᵥ (fun q => P q l) = 0 := by
    intro m
    induction m with
    | zero => intro l hl; omega
    | succ m ih =>
      intro l hl
      rcases hw l with h | ⟨k, hk, l', hl', h⟩
      · have e : (fun q => P q l) = fun q => if q = e0 then 1 else 0 := funext h
        rw [e]
        funext p
        simp [Matrix.mulVec, dotProduct, h0]
      · have e : (fun q => P q l) = ρ k *ᵥ fun q' => P q' l' := funext h
        rw [e]
        obtain ⟨A, hA'⟩ := hA k hk
        exact mulVec_closed hu hA' (ih l' (by have : l'.val < l.val := hl'; omega))
  have hXP : X * P = 0 := Matrix.ext fun p l => by
    have := congrFun (hcol (l.val + 1) l (Nat.lt_succ_self _)) p
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using this
  have h2 : t • X = 0 := by
    rw [← Matrix.mul_one X, ← Matrix.mul_smul, ← hPQ, ← Matrix.mul_assoc, hXP, Matrix.zero_mul]
  refine Matrix.ext fun p q => ?_
  have := congrFun (ht (fun p => X p q) (funext fun p => by
    have := congrFun (congrFun h2 p) q
    simpa using this)) p
  simpa using this

/-- **The recouplings from their first columns**: if the couplings intertwine the generators, every irrep is
spanned by words in the generators, and the first columns of the recouplings vanish, the blocks recouple. -/
theorem isSix_of [Fintype C] [∀ x y z, Fintype (M x y z)] {s u : K}
    {G : ∀ a b c d : C, Matrix (Lx M a b c d) (Rx M a b c d) K} {ng : ℕ} {ρ : ℕ → ∀ x, Matrix (V x) (V x) K}
    (hint : ∀ k, k < ng → IntAt B u (ρ k)) (e0 : ∀ x, V x) {κ : C → ℕ}
    (P : ∀ x, Matrix (V x) (Fin (κ x)) K) (Q : ∀ x, Matrix (Fin (κ x)) (V x) K) (t : C → K)
    (hw : ∀ x, Words (fun k => ρ k x) ng (e0 x) (P x)) (hPQ : ∀ x, RInv (P x) (Q x) (t x))
    (ht : ∀ a b c d, Cancels (t d) ((V a × V b) × V c)) (hu : ∀ a b c, Cancels (u * u) ((V a × V b) × V c))
    (hcol : ColZero B s G e0) : IsSix B s G := by
  intro a b c d i
  rw [← sub_eq_zero]
  exact zero_of_words (hw d) (hPQ d) (ht a b c d) (hu a b c)
    (fun k hk => ⟨(ρ k a ⊗ₖ ρ k b) ⊗ₖ ρ k c, diff_int (hint k hk) s G a b c d i⟩) (hcol a b c d i)

end Ring

/-! ## Tables with generators and words -/

/-- A `TabPent.Tab` with partners of the couplings, the matrices of the generators, and spanning words. -/
structure TabC extends Tab where
  /-- the partners, in the layout of `cpl`: `Bd x y z k q (i, j) = cpd x y z k (i * dim y + j) q` -/
  cpd : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → V
  /-- the number of generators -/
  ng : ℕ
  /-- `gen k x p q`: the entry `(p, q)` of the matrix of the generator `k` in the irrep `x` -/
  gen : ℕ → ℕ → ℕ → ℕ → V
  /-- the number of words of the irrep `x` -/
  nw : ℕ → ℕ
  /-- the word `l` is the generator `wgen x l` applied to the word `wpar x l` -/
  wpar : ℕ → ℕ → ℕ
  wgen : ℕ → ℕ → ℕ
  /-- the vector of the word `l` (word `0` is `e₀`) -/
  wvec : ℕ → ℕ → ℕ → V
  /-- the right inverse: `∑ l, wvec x l p * cq x l q = δ (ct x)` -/
  cq : ℕ → ℕ → ℕ → V
  ct : ℕ → ℤ

namespace TabC

variable (T : TabC)

/-- The entry of a partner. -/
def ced (x y z : T.L) (r : T.Mt x y z) (i : T.Vt x) (j : T.Vt y) (q : T.Vt z) : V :=
  T.cpd x y z r (i.val * T.dim y + j.val) q

/-- The partners. -/
def Bd' (x y z : T.L) (r : T.Mt x y z) : Matrix (T.Vt z) (T.Vt x × T.Vt y) Zq :=
  fun q p => dq (T.ced x y z r p.1 p.2 q)

/-- The conjugate matrix of the generator `k` in the irrep `x`. -/
def Rb (k : ℕ) (x : T.L) : Matrix (T.Vt x) (T.Vt x) Zq := fun p q => dq (cjV (T.gen k x p q))

/-- The vector of the word `l` of the irrep `x`. -/
def wv (x : T.L) (l : ℕ) : T.Vt x → Zq := fun q => dq (T.wvec x l q)

/-- The words of the irrep `x` as the columns of a matrix. -/
def Pm (x : T.L) : Matrix (T.Vt x) (Fin (T.nw x)) Zq := fun q l => T.wv x l q

/-- Their right inverse. -/
def Qm (x : T.L) : Matrix (Fin (T.nw x)) (T.Vt x) Zq := fun l q => dq (T.cq x l q)

/-! ### The checks -/

/-- `Bd x y z r * B x y z' r' = δ s² 1` for all couplings of every `x ⊗ y`, for one `x` (one declaration per
`x` in the kernel). -/
def orthX (s : ℤ) (x : T.L) : Bool :=
  allF T.n fun y => allF T.n fun z => allF T.n fun z' =>
    allF (T.mult x y z) fun r => allF (T.mult x y z') fun r' =>
      allF (T.dim z) fun q => allF (T.dim z') fun q' =>
        OQ.eq (sumV (T.dim x) fun i => sumV (T.dim y) fun j =>
            OQ.mul (T.ced x y z r i j q) (cjV (T.ce x y z' r' i j q')))
          (if z = z' ∧ r.val = r'.val ∧ q.val = q'.val then OQ.lit (s ^ 2) else V.z)

/-- The conjugate couplings intertwine the generators with scale `s`, entry by entry, for the couplings
`x ⊗ y → z` (one declaration per `x` in the kernel). -/
def genX (s : ℤ) (x : T.L) : Bool :=
  allF T.ng fun k => allF T.n fun y => allF T.n fun z => allF (T.mult x y z) fun r =>
    allF (T.dim x) fun i => allF (T.dim y) fun j => allF (T.dim z) fun q =>
      OQ.eq (sumV (T.dim x) fun i' => sumV (T.dim y) fun j' =>
          OQ.mul (OQ.mul (cjV (T.gen k x i i')) (cjV (T.gen k y j j'))) (cjV (T.ce x y z r i' j' q)))
        (scV s (sumV (T.dim z) fun q' => OQ.mul (cjV (T.ce x y z r i j q')) (cjV (T.gen k z q' q))))

/-- The words of the irrep `x` start at `e₀`, follow the generators, and span (a right inverse). -/
def cycX (x : T.L) : Bool :=
  decide (T.ct x ≠ 0) &&
  (allF (T.dim x) fun q => OQ.eq (T.wvec x 0 q) (if q.val = 0 then OQ.lit 1 else V.z)) &&
  (allF (T.nw x) fun l => decide (l.val = 0) ||
    (decide (T.wpar x l < l.val) && decide (T.wgen x l < T.ng) &&
      allF (T.dim x) fun q => OQ.eq (T.wvec x l q)
        (sumV (T.dim x) fun q' => OQ.mul (cjV (T.gen (T.wgen x l) x q q')) (T.wvec x (T.wpar x l) q')))) &&
  (allF (T.dim x) fun p => allF (T.dim x) fun q =>
    OQ.eq (sumV (T.nw x) fun l => OQ.mul (T.wvec x l p) (T.cq x l q))
      (if p = q then OQ.lit (T.ct x) else V.z))

/-- The recouplings `s L i = ∑ j, G i j • R j` of the block `(a b c d)` at the first column. -/
def colD (s : ℤ) (a b c d : T.L) : Bool :=
  if h : 0 < T.dim d then
    allF T.n fun e => allF (T.mult a b e) fun k1 => allF (T.mult e c d) fun k2 =>
      allF (T.dim a) fun u => allF (T.dim b) fun v => allF (T.dim c) fun w =>
        OQ.eq (scV s (T.tL a b c d e k1 k2 u v w ⟨0, h⟩))
          (sumV T.n fun f => sumV (T.mult b c f) fun k3 => sumV (T.mult a f d) fun k4 =>
            OQ.mul (T.six a b c d (T.posL a b c d e k1 k2) (T.posR a b c d f k3 k4))
              (T.tR a b c d f k3 k4 u v w ⟨0, h⟩))
  else true

/-- The recouplings of the blocks `(a b c d)` for all `d`, at the first column (one declaration per `a b c` in
the kernel, or per `a b c d` through `allF_of_forall`). -/
def colABC (s : ℤ) (a b c : T.L) : Bool :=
  allF T.n fun d => T.colD s a b c d

/-! ### Soundness -/

variable {T}

theorem orth' {s : ℤ} (h : ∀ x, T.orthX s x = true) : Orth T.B T.Bd' (s : Zq) := by
  have entry : ∀ (x y z z' : T.L) (r : T.Mt x y z) (r' : T.Mt x y z') (q : T.Vt z) (q' : T.Vt z'),
      (T.Bd' x y z r * T.B x y z' r') q q' =
        if z = z' ∧ r.val = r'.val ∧ q.val = q'.val then ((s ^ 2 : ℤ) : Zq) else 0 := by
    intro x y z z' r r' q q'
    have e := dq_eq.1 (allF_sound (allF_sound (allF_sound (allF_sound (allF_sound (allF_sound
      (allF_sound (h x) y) z) z') r) r') q) q')
    have e2 : (T.Bd' x y z r * T.B x y z' r') q q' = dq (sumV (T.dim x) fun i => sumV (T.dim y) fun j =>
        OQ.mul (T.ced x y z r i j q) (cjV (T.ce x y z' r' i j q'))) := by
      simp only [Matrix.mul_apply, Bd', Tab.B, Fintype.sum_prod_type, dq_sumV, dq_mul]
    rw [e2, e]
    split_ifs
    · exact dq_lit _
    · exact dq_z
  refine ⟨fun x y z r r' => Matrix.ext fun q q' => ?_, fun x y z z' r r' hz => Matrix.ext fun q q' => ?_⟩
  · rw [entry]
    by_cases hr : r = r'
    · subst hr
      by_cases hq : q = q'
      · subst hq; simp
      · simp [hq, Fin.val_inj]
    · simp [hr, Fin.val_inj]
  · rw [entry]
    simp [hz]

theorem intAt {s : ℤ} (h : ∀ x, T.genX s x = true) (k : ℕ) (hk : k < T.ng) :
    IntAt T.B (s : Zq) (T.Rb k) := by
  intro x y z r
  refine Matrix.ext fun p q => ?_
  obtain ⟨i, j⟩ := p
  have e := dq_eq.1 (allF_sound (allF_sound (allF_sound (allF_sound (allF_sound (allF_sound (allF_sound
    (h x) ⟨k, hk⟩) y) z) r) i) j) q)
  simp only [dq_sumV, dq_mul, scV, dq_lit] at e
  simp only [Matrix.mul_apply, Matrix.smul_apply, kroneckerMap_apply, Fintype.sum_prod_type, Rb, Tab.B,
    smul_eq_mul]
  rw [e]

/-- `cycX` in the form of `Words`, `RInv`. -/
theorem cyc_facts {x : T.L} (h : T.cycX x = true) (hd : 0 < T.dim x) :
    T.ct x ≠ 0 ∧ Words (fun k => T.Rb k x) T.ng ⟨0, hd⟩ (T.Pm x) ∧ RInv (T.Pm x) (T.Qm x) (T.ct x : Zq) := by
  simp only [cycX, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, fun l => ?_, Matrix.ext fun p q => ?_⟩
  · by_cases hl : l.val = 0
    · left
      intro q
      have e := dq_eq.1 (allF_sound h2 q)
      simp only [Pm, wv]
      rw [hl, e]
      by_cases hq : q.val = 0
      · have : q = ⟨0, hd⟩ := Fin.ext hq
        simp only [this, ↓reduceIte, dq_lit, Int.cast_one]
      · have : q ≠ ⟨0, hd⟩ := fun e' => hq (by rw [e'])
        simp only [hq, this, ↓reduceIte, dq_z]
    · right
      have e := allF_sound h3 l
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, hl, false_or] at e
      obtain ⟨⟨e1, e2⟩, e3⟩ := e
      refine ⟨T.wgen x l, e2, ⟨T.wpar x l, by omega⟩, e1, fun q => ?_⟩
      have e4 := dq_eq.1 (allF_sound e3 q)
      simp only [dq_sumV, dq_mul] at e4
      simp only [Pm, wv]
      rw [e4]
      simp only [Matrix.mulVec, dotProduct, Rb]
  · have e := dq_eq.1 (allF_sound (allF_sound h4 p) q)
    simp only [dq_sumV, dq_mul] at e
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
    simp only [Pm, Qm, wv]
    rw [e]
    split_ifs
    · rw [dq_lit, smul_eq_mul, mul_one]
    · rw [dq_z, smul_eq_mul, mul_zero]

theorem cancels {t : ℤ} (ht : t ≠ 0) (W : Type*) : Cancels (t : Zq) W := by
  intro y hy
  funext i
  have e := congrFun hy i
  rw [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e
  exact cancel_int ht (by rw [mul_comm, e, Pi.zero_apply, zero_mul])


/-- The first columns of the recouplings, from `colABC`. -/
theorem colZero {s : ℤ} (hdim : ∀ x : T.L, 0 < T.dim x) (h : ∀ a b c, T.colABC s a b c = true) :
    ColZero T.B (s : Zq) T.G fun x => ⟨0, hdim x⟩ := by
  intro a b c d i p
  obtain ⟨e, k1, k2⟩ := i
  obtain ⟨⟨u, v⟩, w⟩ := p
  have h1 := allF_sound (h a b c) d
  simp only [colD, hdim d, ↓reduceDIte] at h1
  have h0 := dq_eq.1 (allF_sound (allF_sound (allF_sound (allF_sound (allF_sound (allF_sound h1 e) k1) k2)
    u) v) w)
  rw [dq_sc, dq_sumV] at h0
  simp only [dq_sumV, dq_mul] at h0
  rw [Matrix.sub_apply, sub_eq_zero, Matrix.smul_apply, Tab.ltr_apply, Matrix.sum_apply, Fintype.sum_sigma]
  dsimp only
  rw [smul_eq_mul, ← zsmul_eq_mul, h0]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k3 _ => Finset.sum_congr rfl fun k4 _ => ?_
  rw [Matrix.smul_apply, Tab.rtr'_apply, smul_eq_mul, Tab.G]

/-- **The recouplings of a table certified at the first columns.** -/
theorem isSix {s sg : ℤ} (hsg : sg ≠ 0) (hdim : ∀ x : T.L, 0 < T.dim x) (hg : ∀ x, T.genX sg x = true)
    (hc : ∀ x, T.cycX x = true) (h : ∀ a b c, T.colABC s a b c = true) : IsSix T.B (s : Zq) T.G :=
  isSix_of (intAt hg) (fun x => ⟨0, hdim x⟩) T.Pm T.Qm (fun x => (T.ct x : Zq))
    (fun x => (cyc_facts (hc x) (hdim x)).2.1) (fun x => (cyc_facts (hc x) (hdim x)).2.2)
    (fun _ _ _ d => cancels (cyc_facts (hc d) (hdim d)).1 _) (fun _ _ _ => (cancels hsg _).mul (cancels hsg _)) (colZero hdim h)

variable (T)

/-- The pentagon equation of the table with scale `s`. -/
def Pent (s : ℤ) : Prop := PentEq (s : Zq) T.G

variable {T}

/-- **The pentagon of a table certified at the first columns.** -/
theorem pentagon {s sg : ℤ} (hs : s ≠ 0) (hsg : sg ≠ 0) (hdim : ∀ x : T.L, 0 < T.dim x)
    (ho : ∀ x, T.orthX s x = true) (hg : ∀ x, T.genX sg x = true) (hc : ∀ x, T.cycX x = true)
    (h6 : ∀ a b c, T.colABC s a b c = true) : T.Pent s :=
  pentEq_of T.B T.Bd' (isSix hsg hdim hg hc h6) (orth' ho) (Tab.cancel6 hs) fun e => ⟨0, hdim e⟩

end TabC

end TabCol
