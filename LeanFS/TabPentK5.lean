import LeanFS.TabCertK5
import LeanFS.PentMat

/-!
# The pentagon of a certified table (stage B4, part P2)

(written by `tools/gen_lean_field.py` from `LeanFS/TabPent.lean`; do not edit)

`PentMat.pentagon` derives the pentagon equation from two facts about a table: its blocks recouple the trees
(`PentMat.IsSix`), and the couplings are orthogonal to their partners. Here both are checked in the kernel for a
table over `ℤ[√2, √5, √(10 + 2√5), i]` given on raw indices (`Tab`), and the pentagon follows (`Tab.pentagon`).

* A `Tab` gives the number `n` of irreps, their dimensions, the multiplicities, the entries of the couplings
  (`cpl x y z k` with rows `i * dim y + j`, as in `TabCertK5`), and the 6-Γ blocks `six a b c d` on the
  positions `posL`, `posR` of the trees: the left trees `(ab)_e c` in the order of `e`, then of the two
  multiplicities, and likewise the right trees `a (bc)_f`.
* The table's block `F` gives the right trees in terms of the left ones, `R j = ∑ i, F i j • L i`. For a unitary
  `F` the conjugate equation is `conj L i = ∑ j, F i j • conj R j`: so `Tab.B` takes the **conjugates** of the
  couplings, and then `Tab.G` is the table's `F` itself (for a real table nothing changes).
* `orthOK` checks `Bdᴴ B = δ s² 1` for all couplings of each `x ⊗ y` (the partner `Tab.Bd` is the transpose),
  `sixABC s a b c` the recouplings of the blocks `(a b c d)` entry by entry; `orth` and `isSix` are their soundness.
* The conclusion is stated through `PentEq`, `Orth`, `Canc6` (over any commutative ring), so that the instances
  of `Zq` are those of `CommRing`: written out for `Zq` directly, the elaborator has to unfold the tower of
  quadratic algebras to match `s ^ 6` and runs out of time.
-/

open Matrix
open scoped Kronecker

namespace TabPentK5

open TabCertK5 PentMat

/-- `∑ i < k, f i` on numerals. -/
def sumN (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sumN f k + f k

/-- The entry `(i, j)` of a matrix over `V`, `0` outside. -/
def getW {m n : ℕ} (A : MV m n) (i j : ℕ) : V := if h : i < m ∧ j < n then A ⟨i, h.1⟩ ⟨j, h.2⟩ else V.z

/-- The pentagon equation of blocks `G` with scale `s`, as `PentMat.pentagon` gives it: for the trees
`((ab)_x c)_y d → e` and `a (b (cd)_h)_g → e`. -/
def PentEq {K : Type*} [CommRing K] {C : Type*} [Fintype C] {M : C → C → C → Type*}
    [∀ x y z, Fintype (M x y z)] (s : K) (G : ∀ a b c d : C, Matrix (Lx M a b c d) (Rx M a b c d) K) : Prop :=
  ∀ (a b c d e x : C) (r : M a b x) (y : C) (i : M x c y) (q : M y d e)
    (h : C) (r1 : M c d h) (g : C) (r2 : M b h g) (q2 : M a g e),
    s * ∑ q1 : M x h e, G x c d e ⟨y, i, q⟩ ⟨h, r1, q1⟩ * G a b h e ⟨x, r, q1⟩ ⟨g, r2, q2⟩ =
      ∑ f : C, ∑ rf : M b c f, ∑ ry : M a f y, ∑ rg : M f d g,
        G a b c y ⟨x, r, i⟩ ⟨f, rf, ry⟩ * G a f d e ⟨y, ry, q⟩ ⟨g, rg, q2⟩ * G b c d g ⟨f, rf, rg⟩ ⟨h, r1, r2⟩

/-- The partners `Bd` are orthogonal to the couplings `B`: `Bd x y z r * B x y z' r' = δ s² 1`. -/
def Orth {K : Type*} [CommRing K] {C : Type*} {V : C → Type*} [∀ x, Fintype (V x)] [∀ x, DecidableEq (V x)]
    {M : C → C → C → Type*} [∀ x y z, DecidableEq (M x y z)] (B : ∀ x y z, M x y z → Matrix (V x × V y) (V z) K)
    (Bd : ∀ x y z, M x y z → Matrix (V z) (V x × V y) K) (s : K) : Prop :=
  (∀ x y z (r r' : M x y z), Bd x y z r * B x y z r' = if r = r' then s ^ 2 • (1 : Matrix (V z) (V z) K) else 0) ∧
    ∀ x y z z' (r : M x y z) (r' : M x y z'), z ≠ z' → Bd x y z r * B x y z' r' = 0

/-- `s⁶` cancels. -/
def Canc6 {K : Type*} [CommRing K] (s : K) : Prop := ∀ t : K, s ^ 6 * t = 0 → t = 0

/-- `PentMat.pentagon` for all labels at once. -/
theorem pentEq_of {K : Type*} [CommRing K] {C : Type*} [Fintype C] [DecidableEq C] {V : C → Type*}
    [∀ x, Fintype (V x)] [∀ x, DecidableEq (V x)] {M : C → C → C → Type*} [∀ x y z, Fintype (M x y z)]
    [∀ x y z, DecidableEq (M x y z)] (B : ∀ x y z, M x y z → Matrix (V x × V y) (V z) K)
    (Bd : ∀ x y z, M x y z → Matrix (V z) (V x × V y) K) {s : K}
    {G : ∀ a b c d : C, Matrix (Lx M a b c d) (Rx M a b c d) K} (hG : IsSix B s G) (ho : Orth B Bd s)
    (hK : Canc6 s) (v : ∀ x, V x) : PentEq s G :=
  fun a b c d e x r y i q h r1 g r2 q2 =>
    PentMat.pentagon B a b c d e Bd hG ho.1 ho.2 hK (v e) x r y i q h r1 g r2 q2

/-- A table on raw indices (all matrices times a scale `s`). -/
structure Tab where
  /-- the number of irreps -/
  n : ℕ
  /-- their dimensions -/
  dim : ℕ → ℕ
  /-- the multiplicity of `z` in `x ⊗ y` -/
  mult : ℕ → ℕ → ℕ → ℕ
  /-- `cpl x y z k p q`: the entry `(p, q)` of the coupling `k` of `x ⊗ y → z`, row `p = i * dim y + j` -/
  cpl : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → V
  /-- `six a b c d i j`: the entry of the block `(a b c d)` at the positions `i = posL …`, `j = posR …` -/
  six : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → V

namespace Tab

variable (T : Tab)

/-- The labels of the irreps. -/
abbrev L := Fin T.n
/-- The basis of an irrep. -/
abbrev Vt (x : T.L) : Type := Fin (T.dim x)
/-- The multiplicity labels. -/
abbrev Mt (x y z : T.L) : Type := Fin (T.mult x y z)

/-- The position of the left tree `(e, k1, k2)` of the block `(a b c d)`. -/
def posL (a b c d e k1 k2 : ℕ) : ℕ := sumN (fun e' => T.mult a b e' * T.mult e' c d) e + k1 * T.mult e c d + k2

/-- The position of the right tree `(f, k3, k4)` of the block `(a b c d)`. -/
def posR (a b c d f k3 k4 : ℕ) : ℕ := sumN (fun f' => T.mult b c f' * T.mult a f' d) f + k3 * T.mult a f d + k4

/-- The entry of a coupling at the row `(i, j)`. -/
def ce (x y z : T.L) (r : T.Mt x y z) (i : T.Vt x) (j : T.Vt y) (q : T.Vt z) : V :=
  T.cpl x y z r (i.val * T.dim y + j.val) q

/-- The conjugates of the couplings. -/
def B (x y z : T.L) (r : T.Mt x y z) : Matrix (T.Vt x × T.Vt y) (T.Vt z) Zq :=
  fun p q => dq (cjV (T.ce x y z r p.1 p.2 q))

/-- Their partners, the transposes of the couplings. -/
def Bd (x y z : T.L) (r : T.Mt x y z) : Matrix (T.Vt z) (T.Vt x × T.Vt y) Zq :=
  fun q p => dq (T.ce x y z r p.1 p.2 q)

/-- The table's 6-Γ blocks. -/
def G (a b c d : T.L) : Matrix (Lx T.Mt a b c d) (Rx T.Mt a b c d) Zq :=
  fun i j => dq (T.six a b c d (T.posL a b c d i.1 i.2.1 i.2.2) (T.posR a b c d j.1 j.2.1 j.2.2))

/-! ## The checks -/

/-- `Bd x y z r * B x y z' r' = δ s² 1` for all couplings of every `x ⊗ y`. -/
def orthOK (s : ℤ) : Bool :=
  allF T.n fun x => allF T.n fun y => allF T.n fun z => allF T.n fun z' =>
    allF (T.mult x y z) fun r => allF (T.mult x y z') fun r' =>
      allF (T.dim z) fun q => allF (T.dim z') fun q' =>
        OQ.eq (sumV (T.dim x) fun i => sumV (T.dim y) fun j =>
            OQ.mul (T.ce x y z r i j q) (cjV (T.ce x y z' r' i j q')))
          (if z = z' ∧ r.val = r'.val ∧ q.val = q'.val then OQ.lit (s ^ 2) else V.z)

/-- The entry `((u, v), w), t` of the conjugate left tree `(e, k1, k2)`. -/
def tL (a b c d e : T.L) (k1 : T.Mt a b e) (k2 : T.Mt e c d) (u : T.Vt a) (v : T.Vt b) (w : T.Vt c)
    (t : T.Vt d) : V :=
  sumV (T.dim e) fun x => OQ.mul (cjV (T.ce a b e k1 u v x)) (cjV (T.ce e c d k2 x w t))

/-- The entry `(u, (v, w)), t` of the conjugate right tree `(f, k3, k4)`. -/
def tR (a b c d f : T.L) (k3 : T.Mt b c f) (k4 : T.Mt a f d) (u : T.Vt a) (v : T.Vt b) (w : T.Vt c)
    (t : T.Vt d) : V :=
  sumV (T.dim f) fun y => OQ.mul (cjV (T.ce b c f k3 v w y)) (cjV (T.ce a f d k4 u y t))

/-- The recouplings `s L i = ∑ j, G i j • R j` of the blocks `(a b c d)` for all `d`, entry by entry (one
declaration per `a b c` in the kernel: the caches grow within a declaration). -/
def sixABC (s : ℤ) (a b c : T.L) : Bool :=
  allF T.n fun d => allF T.n fun e =>
    allF (T.mult a b e) fun k1 => allF (T.mult e c d) fun k2 =>
      allF (T.dim a) fun u => allF (T.dim b) fun v => allF (T.dim c) fun w => allF (T.dim d) fun t =>
        OQ.eq (scV s (T.tL a b c d e k1 k2 u v w t))
          (sumV T.n fun f => sumV (T.mult b c f) fun k3 => sumV (T.mult a f d) fun k4 =>
            OQ.mul (T.six a b c d (T.posL a b c d e k1 k2) (T.posR a b c d f k3 k4))
              (T.tR a b c d f k3 k4 u v w t))

/-! ## Soundness -/

theorem Bd_mul_B (x y z z' : T.L) (r : T.Mt x y z) (r' : T.Mt x y z') (q : T.Vt z) (q' : T.Vt z') :
    (T.Bd x y z r * T.B x y z' r') q q' = dq (sumV (T.dim x) fun i => sumV (T.dim y) fun j =>
      OQ.mul (T.ce x y z r i j q) (cjV (T.ce x y z' r' i j q'))) := by
  simp only [Matrix.mul_apply, Bd, B, Fintype.sum_prod_type, dq_sumV, dq_mul]

variable {T}

theorem orth_entry {s : ℤ} (h : T.orthOK s = true) (x y z z' : T.L) (r : T.Mt x y z) (r' : T.Mt x y z')
    (q : T.Vt z) (q' : T.Vt z') :
    (T.Bd x y z r * T.B x y z' r') q q' =
      if z = z' ∧ r.val = r'.val ∧ q.val = q'.val then ((s ^ 2 : ℤ) : Zq) else 0 := by
  have e := dq_eq.1 (allF_sound (allF_sound (allF_sound (allF_sound (allF_sound (allF_sound (allF_sound
    (allF_sound h x) y) z) z') r) r') q) q')
  rw [Bd_mul_B, e]
  split_ifs
  · exact dq_lit _
  · exact dq_z

theorem orth {s : ℤ} (h : T.orthOK s = true) : Orth T.B T.Bd (s : Zq) := by
  refine ⟨fun x y z r r' => Matrix.ext fun q q' => ?_, fun x y z z' r r' hz => Matrix.ext fun q q' => ?_⟩
  · rw [orth_entry h]
    by_cases hr : r = r'
    · subst hr
      by_cases hq : q = q'
      · subst hq; simp
      · simp [hq, Fin.val_inj]
    · simp [hr, Fin.val_inj]
  · rw [orth_entry h]
    simp [hz]

theorem ltr_apply (a b c d : T.L) (i : Lx T.Mt a b c d) (u : T.Vt a) (v : T.Vt b) (w : T.Vt c) (t : T.Vt d) :
    ltr T.B a b c d i ((u, v), w) t = dq (T.tL a b c d i.1 i.2.1 i.2.2 u v w t) := by
  simp [ltr, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, tL, dq_sumV, dq_mul, B]

theorem rtr'_apply (a b c d : T.L) (j : Rx T.Mt a b c d) (u : T.Vt a) (v : T.Vt b) (w : T.Vt c) (t : T.Vt d) :
    rtr' T.B a b c d j ((u, v), w) t = dq (T.tR a b c d j.1 j.2.1 j.2.2 u v w t) := by
  simp [rtr', rtr, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, tR, dq_sumV, dq_mul, B]

theorem isSix {s : ℤ} (h : ∀ a b c, T.sixABC s a b c = true) : IsSix T.B (s : Zq) T.G := by
  intro a b c d i
  obtain ⟨e, k1, k2⟩ := i
  refine Matrix.ext fun p t => ?_
  obtain ⟨⟨u, v⟩, w⟩ := p
  have h0 := dq_eq.1 (allF_sound (allF_sound (allF_sound (allF_sound (allF_sound (allF_sound (allF_sound
    (allF_sound (h a b c) d) e) k1) k2) u) v) w) t)
  rw [dq_sc, dq_sumV] at h0
  simp only [dq_sumV, dq_mul] at h0
  rw [Matrix.smul_apply, ltr_apply, Matrix.sum_apply, Fintype.sum_sigma]
  dsimp only
  rw [smul_eq_mul, ← zsmul_eq_mul, h0]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k3 _ => Finset.sum_congr rfl fun k4 _ => ?_
  rw [Matrix.smul_apply, rtr'_apply, smul_eq_mul, G]

/-- `s⁶` cancels in `Zq`. -/
theorem cancel6 {s : ℤ} (hs : s ≠ 0) : Canc6 (s : Zq) := by
  intro t h
  exact cancel_int (t := s ^ 6) (pow_ne_zero 6 hs) (by push_cast; rw [mul_comm, h, zero_mul])

variable (T)

/-- The pentagon equation of the table `T` with scale `s` (the form of `PentMat.pentagon`). -/
def Pent (s : ℤ) : Prop := PentEq (s : Zq) T.G

variable {T}

/-- **The pentagon of a certified table**: if the couplings pass `orthOK` and the blocks `sixABC`, the blocks
satisfy the pentagon equation. -/
theorem pentagon {s : ℤ} (hs : s ≠ 0) (hdim : ∀ x : T.L, 0 < T.dim x) (ho : T.orthOK s = true)
    (h6 : ∀ a b c, T.sixABC s a b c = true) : T.Pent s :=
  pentEq_of T.B T.Bd (isSix h6) (orth ho) (cancel6 hs) fun e => ⟨0, hdim e⟩

end Tab

end TabPentK5
