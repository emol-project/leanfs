import LeanFS.TabMod
import LeanFS.TabColGen
import LeanFS.TabChiRow

/-!
# The checks of the tables by one residue

`TabMod.exists_hom` gives a homomorphism `φ : Zq → ℤ/M` that tells elements of small size apart. Here the checks of
`TabCertQ` and `TabCol` (`repGenRow`, `intRow`, `chiRow`, `genKY`, `orthX`, `cycX`, `colD`) are restated on natural
numbers (`…W`): the residue `P.aW v` of an entry `v : V`, that of its conjugate `P.bW v`, and its size `szW v`. Each
`…W` check implies the original one (`…_of_W`), so everything proved from the original checks stands as it is.
-/

namespace TabMod

open TabCertQ TabCol TabPent

/-! ## Residues and sizes of the entries -/

/-- The residue of an integer. -/
def intM (M : ℕ) (n : ℤ) : ℕ := (n % (M : ℤ)).toNat

namespace Res

variable (P : Res)

def a0 (v : V) : ℕ := intM P.M v.val
def a1 (v : V) : ℕ := P.a0 v.fst + P.a0 v.snd * P.r2
def a2 (v : V) : ℕ := P.a1 v.fst + P.a1 v.snd * P.r3
def a3 (v : V) : ℕ := P.a2 v.fst + P.a2 v.snd * P.r5

/-- The residue of an entry. -/
def aW : V → ℕ
  | V.z => 0
  | v => (P.a3 v.fst + P.a3 v.snd * P.ri) % P.M

/-- The residue of the conjugate of an entry. -/
def bW : V → ℕ
  | V.z => 0
  | v => (P.a3 v.fst + P.a3 v.snd * (P.M - P.ri)) % P.M

end Res

def z1 (v : V) : ℕ := v.fst.val.natAbs + 2 * v.snd.val.natAbs
def z2 (v : V) : ℕ := z1 v.fst + 2 * z1 v.snd
def z3 (v : V) : ℕ := z2 v.fst + 3 * z2 v.snd

/-- The size of an entry. -/
def szW : V → ℕ
  | V.z => 0
  | v => z3 v.fst + z3 v.snd

/-- The sizes of both sides of an identity must add up to at most `H`. -/
def okH (P : Res) (H : ℕ) : Bool := P.ok && Nat.ble P.ri P.M && Nat.ble (H ^ 16 + 1) P.M && Nat.ble 1 P.M

/-- What is used of the homomorphism. -/
structure Hom (P : Res) (H : ℕ) (φ : Zq →+* ZMod P.M) : Prop where
  inj : ∀ x, φ x = 0 → sq x ≤ H → x = 0
  a : ∀ v, φ (dq v) = P.aW v
  b : ∀ v, φ (dq (cjV v)) = P.bW v

theorem cast_intM {M : ℕ} (hM : 0 < M) (n : ℤ) : ((intM M n : ℕ) : ZMod M) = n := by
  have h : ((intM M n : ℕ) : ℤ) = n % M := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  rw [← Int.cast_natCast, h]
  exact (ZMod.intCast_eq_intCast_iff _ _ _).2 (Int.mod_modEq _ _)

theorem exists_homW {P : Res} {H : ℕ} (h : okH P H = true) : ∃ φ, Hom P H φ := by
  simp only [okH, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h0, hr⟩, hH⟩, hM⟩ := h
  have hr := Nat.le_of_ble_eq_true hr
  have hH := Nat.le_of_ble_eq_true hH
  have hM : 0 < P.M := Nat.le_of_ble_eq_true hM
  obtain ⟨φ, hf, hφ⟩ := exists_hom h0
  have ha3 : ∀ v : V, ((P.a3 v : ℕ) : ZMod P.M) =
      ((((d3 v).re.re.re : ZMod P.M) + (d3 v).re.re.im * P.r2) +
        (((d3 v).re.im.re : ZMod P.M) + (d3 v).re.im.im * P.r2) * P.r3) +
      ((((d3 v).im.re.re : ZMod P.M) + (d3 v).im.re.im * P.r2) +
        (((d3 v).im.im.re : ZMod P.M) + (d3 v).im.im.im * P.r2) * P.r3) * P.r5 := by
    intro v
    simp only [Res.a3, Res.a2, Res.a1, Res.a0, Nat.cast_add, Nat.cast_mul, cast_intM hM]
    rfl
  have key : ∀ v, φ (dq v) = (P.a3 v.fst : ZMod P.M) + P.a3 v.snd * P.ri := by
    intro v
    rw [hφ, ha3, ha3]
    rfl
  have ez : φ (dq V.z) = 0 := by rw [dq_z, map_zero]
  refine ⟨φ, fun x hx hs => hf x hx ?_, fun v => ?_, fun v => ?_⟩
  · exact lt_of_le_of_lt (Nat.pow_le_pow_left hs 16) hH
  · cases v with
    | z => rw [ez]; simp [Res.aW]
    | n x => rw [key, show P.aW (V.n x) = _ % P.M from rfl, ZMod.natCast_mod]; push_cast; rfl
    | p x y => rw [key, show P.aW (V.p x y) = _ % P.M from rfl, ZMod.natCast_mod]; push_cast; rfl
  · have kb : φ (dq (cjV v)) = (P.a3 v.fst : ZMod P.M) + P.a3 v.snd * ((P.M - P.ri : ℕ) : ZMod P.M) := by
      have e1 : d3 (O3.neg v.snd) = -d3 v.snd := mq3.neg _
      rw [key, cjV, V.fst_mk, V.snd_mk, ha3 (O3.neg v.snd), e1, ha3 v.snd, Nat.cast_sub hr, ZMod.natCast_self]
      simp only [QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg, Int.cast_neg]
      ring
    cases v with
    | z => rw [dq_cj, dq_z]; simp [Res.bW, cj]
    | n x => rw [kb, show P.bW (V.n x) = _ % P.M from rfl, ZMod.natCast_mod]; push_cast; rfl
    | p x y => rw [kb, show P.bW (V.p x y) = _ % P.M from rfl, ZMod.natCast_mod]; push_cast; rfl

theorem sq_le (v : V) : sq (dq v) ≤ szW v := by
  cases v with
  | z => rw [dq_z, sizeq.zero]; exact Nat.zero_le _
  | n x => exact (show sq (dq (V.n x)) = z3 (V.n x).fst + 1 * z3 (V.n x).snd from rfl).le.trans (by rw [one_mul]; rfl)
  | p x y => exact (show sq (dq (V.p x y)) = z3 x + 1 * z3 y from rfl).le.trans (by rw [one_mul]; rfl)

theorem sq_cj (x : Zq) : sq (cj x) = sq x := by
  simp only [sq, sS, cj, size3.neg]

/-! ## Expressions -/

/-- `x` has size at most `s` and residue `a`. -/
def Rl {P : Res} (φ : Zq →+* ZMod P.M) (s a : ℕ) (x : Zq) : Prop := sq x ≤ s ∧ φ x = a

variable {P : Res} {H : ℕ} {φ : Zq →+* ZMod P.M}

theorem Rl.leaf (h : Hom P H φ) (v : V) : Rl φ (szW v) (P.aW v) (dq v) := ⟨sq_le v, h.a v⟩

theorem Rl.leafc (h : Hom P H φ) (v : V) : Rl φ (szW v) (P.bW v) (dq (cjV v)) :=
  ⟨by rw [dq_cj, sq_cj]; exact sq_le v, h.b v⟩

/-- A product, over any ring (for `Zq` directly the elaborator unfolds the tower). -/
theorem model_mul {o : V.Ops} {R : Type} [CommRing R] {den : V → R} (hm : V.Model o R den) {z : R → ℕ}
    (hz : Size z) {M : ℕ} {ψ : R →+* ZMod M} {s a t b : ℕ} {u v : V} (h1 : z (den u) ≤ s ∧ ψ (den u) = a)
    (h2 : z (den v) ≤ t ∧ ψ (den v) = b) : z (den (o.mul u v)) ≤ s * t ∧ ψ (den (o.mul u v)) = (a * b : ℕ) := by
  rw [hm.mul]
  exact ⟨(hz.mul _ _).trans (Nat.mul_le_mul h1.1 h2.1), by rw [map_mul, h1.2, h2.2, Nat.cast_mul]⟩

theorem Rl.mul {s a t b : ℕ} {u v : V} (h1 : Rl φ s a (dq u)) (h2 : Rl φ t b (dq v)) :
    Rl φ (s * t) (a * b) (dq (OQ.mul u v)) :=
  model_mul mq sizeq h1 h2

theorem sq_nat (n : ℕ) : sq ((n : ℤ) : Zq) = n := by
  rw [sq, sS, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast, s3_int, size3.zero]; simp

theorem Rl.lit (n : ℕ) : Rl φ n n (dq (OQ.lit (n : ℤ))) := by
  rw [dq_lit]
  exact ⟨(sq_nat n).le, by rw [map_intCast, Int.cast_natCast]⟩

theorem Rl.z : Rl φ 0 0 (dq V.z) := by
  rw [dq_z]; exact ⟨sizeq.zero.le, by simp⟩

theorem Rl.sc {s a : ℕ} {u : V} (n : ℕ) (h : Rl φ s a (dq u)) : Rl φ (n * s) (n * a) (dq (scV (n : ℤ) u)) :=
  (Rl.lit n).mul h

/-- `∑ i < n, f i` on natural numbers, by the loop of `sumV`. -/
def sNF {n : ℕ} (f : Fin n → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, i => (if h : i < n then f ⟨i, h⟩ else 0) + sNF f k (i + 1)

def sN (n : ℕ) (f : Fin n → ℕ) : ℕ := sNF f n 0

theorem Rl.sum {n : ℕ} {s a : Fin n → ℕ} {f : Fin n → V} (h : ∀ i, Rl φ (s i) (a i) (dq (f i))) :
    Rl φ (sN n s) (sN n a) (dq (sumV n f)) := by
  have g : ∀ k i, Rl φ (sNF s k i) (sNF a k i) (dq (sumFrom f k i)) := by
    intro k
    induction k with
    | zero => exact fun i => Rl.z
    | succ k ih =>
      intro i
      rw [sumFrom, dq_add]
      refine ⟨(sizeq.add _ _).trans (Nat.add_le_add ?_ (ih _).1), ?_⟩
      · split_ifs with hi
        · exact (h _).1
        · exact (Rl.z (φ := φ)).1
      · rw [map_add, (ih _).2, sNF, Nat.cast_add]
        congr 1
        split_ifs with hi
        · exact (h _).2
        · exact (Rl.z (φ := φ)).2
  exact g n 0

/-- The check of an identity: equal residues, small sizes. -/
def eqN (P : Res) (H s a t b : ℕ) : Bool := Nat.beq (a % P.M) (b % P.M) && Nat.ble (s + t) H

theorem eq_of (h : Hom P H φ) {s a t b : ℕ} {u v : V} (h1 : Rl φ s a (dq u)) (h2 : Rl φ t b (dq v))
    (e : eqN P H s a t b = true) : OQ.eq u v = true := by
  simp only [eqN, Bool.and_eq_true] at e
  refine dq_eq.2 (sub_eq_zero.1 (h.inj _ ?_ ?_))
  · rw [map_sub, h1.2, h2.2, root e.1, sub_self]
  · rw [sub_eq_add_neg]
    refine (sizeq.add _ _).trans ?_
    rw [sizeq.neg]
    exact (Nat.add_le_add h1.1 h2.1).trans (Nat.le_of_ble_eq_true e.2)

/-- `if c then n else 0` -/
theorem Rl.ite {c : Prop} [Decidable c] (n : ℕ) :
    Rl φ (if c then n else 0) (if c then n else 0) (dq (if c then OQ.lit (n : ℤ) else V.z)) := by
  split_ifs
  · exact Rl.lit n
  · exact Rl.z

/-- `if c then n else 0` for an integer `n`. -/
theorem Rl.iteZ {c : Prop} [Decidable c] (hM : 0 < P.M) (n : ℤ) :
    Rl φ (if c then n.natAbs else 0) (if c then intM P.M n else 0) (dq (if c then OQ.lit n else V.z)) := by
  split_ifs
  · rw [dq_lit]
    refine ⟨?_, by rw [map_intCast, cast_intM hM]⟩
    rw [sq, sS, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast, s3_int, size3.zero]; simp
  · exact Rl.z

/-! ## The checks -/

section Rep

variable {N k : ℕ}

/-- `repGenRow` by residues. -/
def repGenRowW (P : Res) (H s : ℕ) {n : ℕ} (mul : Fin N → Fin N → Fin N) (S : Fin k → Fin N) (r : Fin N → MV n n)
    (g : Fin N) : Bool :=
  (allF n fun i => allF n fun j =>
    eqN P H (sN n fun t => szW (r g i t) * szW (r g j t)) (sN n fun t => P.aW (r g i t) * P.bW (r g j t))
      (s ^ 2) (s ^ 2 * if i = j then 1 else 0)) &&
    allF k fun l => allF n fun i => allF n fun j =>
      eqN P H (s * szW (r (mul g (S l)) i j)) (s * P.aW (r (mul g (S l)) i j))
        (sN n fun t => szW (r g i t) * szW (r (S l) t j)) (sN n fun t => P.aW (r g i t) * P.aW (r (S l) t j))

theorem repGenRow_of_W (h : Hom P H φ) {s n : ℕ} {mul : Fin N → Fin N → Fin N} {S : Fin k → Fin N}
    {r : Fin N → MV n n} {g : Fin N} (e : repGenRowW P H s mul S r g = true) :
    repGenRow (s : ℤ) mul S r g = true := by
  simp only [repGenRowW, Bool.and_eq_true] at e
  simp only [repGenRow, Bool.and_eq_true]
  refine ⟨allF_of_forall fun i => allF_of_forall fun j => ?_,
    allF_of_forall fun l => allF_of_forall fun i => allF_of_forall fun j => ?_⟩
  · refine eq_of h (Rl.sum fun t => (Rl.leaf h _).mul (Rl.leafc h _)) ?_ (allF_sound (allF_sound e.1 i) j)
    have e2 : ((s : ℤ) ^ 2) = ((s ^ 2 : ℕ) : ℤ) := by push_cast; rfl
    rw [e2]
    have := Rl.sc (φ := φ) (s ^ 2) (Rl.ite (φ := φ) (c := i = j) 1)
    exact ⟨this.1.trans (by split_ifs <;> simp), this.2⟩
  · exact eq_of h (Rl.sc s (Rl.leaf h _)) (Rl.sum fun t => (Rl.leaf h _).mul (Rl.leaf h _))
      (allF_sound (allF_sound (allF_sound e.2 l) i) j)

/-- `intRow` by residues. -/
def intRowW (P : Res) (H s : ℕ) {p q n : ℕ} (rx : Fin N → MV p p) (ry : Fin N → MV q q) (rz : Fin N → MV n n)
    (c : MV (p * q) n) (g : Fin N) : Bool :=
  allF (p * q) fun i => allF n fun j =>
    eqN P H (sN (p * q) fun t => szW (rx g i.divNat t.divNat) * szW (ry g i.modNat t.modNat) * szW (c t j))
      (sN (p * q) fun t => P.aW (rx g i.divNat t.divNat) * P.aW (ry g i.modNat t.modNat) * P.aW (c t j))
      (s * sN n fun t => szW (c i t) * szW (rz g t j)) (s * sN n fun t => P.aW (c i t) * P.aW (rz g t j))

theorem intRow_of_W (h : Hom P H φ) {s p q n : ℕ} {rx : Fin N → MV p p} {ry : Fin N → MV q q} {rz : Fin N → MV n n}
    {c : MV (p * q) n} {g : Fin N} (e : intRowW P H s rx ry rz c g = true) :
    intRow (s : ℤ) rx ry rz c g = true :=
  allF_of_forall fun i => allF_of_forall fun j =>
    eq_of h (Rl.sum fun _ => ((Rl.leaf h _).mul (Rl.leaf h _)).mul (Rl.leaf h _))
      (Rl.sc s (Rl.sum fun _ => (Rl.leaf h _).mul (Rl.leaf h _))) (allF_sound (allF_sound e i) j)

/-- `chiRow` by residues. -/
def chiRowW (P : Res) (H t : ℕ) (chi : Fin k → Fin N → V) (x : Fin k) : Bool :=
  allF k fun y => eqN P H (sN N fun g => szW (chi x g) * szW (chi y g)) (sN N fun g => P.aW (chi x g) * P.bW (chi y g))
    (if x = y then t else 0) (if x = y then t else 0)

theorem chiRow_of_W (h : Hom P H φ) {t : ℕ} {chi : Fin k → Fin N → V} {x : Fin k}
    (e : chiRowW P H t chi x = true) : chiRow (t : ℤ) chi x = true :=
  allF_of_forall fun y => eq_of h (Rl.sum fun _ => (Rl.leaf h _).mul (Rl.leafc h _)) (Rl.ite t) (allF_sound e y)

end Rep

section Tab

variable (P H) (T : TabC)

/-- `genKY` by residues. -/
def genKYW (s : ℕ) (x : T.L) (k : Fin T.ng) (y : T.L) : Bool :=
  allF T.n fun z => allF (T.mult x y z) fun r =>
    allF (T.dim x) fun i => allF (T.dim y) fun j => allF (T.dim z) fun q =>
      eqN P H
        (sN (T.dim x) fun i' => sN (T.dim y) fun j' =>
          szW (T.gen k x i i') * szW (T.gen k y j j') * szW (T.ce x y z r i' j' q))
        (sN (T.dim x) fun i' => sN (T.dim y) fun j' =>
          P.bW (T.gen k x i i') * P.bW (T.gen k y j j') * P.bW (T.ce x y z r i' j' q))
        (s * sN (T.dim z) fun q' => szW (T.ce x y z r i j q') * szW (T.gen k z q' q))
        (s * sN (T.dim z) fun q' => P.bW (T.ce x y z r i j q') * P.bW (T.gen k z q' q))

/-- The part of `orthX s x` for the irrep `y`, by residues. -/
def orthXYW (s : ℕ) (x y : T.L) : Bool :=
  allF T.n fun z => allF T.n fun z' =>
    allF (T.mult x y z) fun r => allF (T.mult x y z') fun r' =>
      allF (T.dim z) fun q => allF (T.dim z') fun q' =>
        eqN P H
          (sN (T.dim x) fun i => sN (T.dim y) fun j => szW (T.ced x y z r i j q) * szW (T.ce x y z' r' i j q'))
          (sN (T.dim x) fun i => sN (T.dim y) fun j => P.aW (T.ced x y z r i j q) * P.bW (T.ce x y z' r' i j q'))
          (if z = z' ∧ r.val = r'.val ∧ q.val = q'.val then s ^ 2 else 0)
          (if z = z' ∧ r.val = r'.val ∧ q.val = q'.val then s ^ 2 else 0)

/-- `cycX` by residues; `ct` is the determinant `T.ct x`. -/
def cycXW (ct : ℤ) (x : T.L) : Bool :=
  decide (T.ct x = ct) && decide (ct ≠ 0) && Nat.ble 1 P.M &&
  (allF (T.dim x) fun q => OQ.eq (T.wvec x 0 q) (if q.val = 0 then OQ.lit 1 else V.z)) &&
  (allF (T.nw x) fun l => decide (l.val = 0) ||
    (decide (T.wpar x l < l.val) && decide (T.wgen x l < T.ng) &&
      allF (T.dim x) fun q => eqN P H (szW (T.wvec x l q)) (P.aW (T.wvec x l q))
        (sN (T.dim x) fun q' => szW (T.gen (T.wgen x l) x q q') * szW (T.wvec x (T.wpar x l) q'))
        (sN (T.dim x) fun q' => P.bW (T.gen (T.wgen x l) x q q') * P.aW (T.wvec x (T.wpar x l) q')))) &&
  (allF (T.dim x) fun p => allF (T.dim x) fun q =>
    eqN P H (sN (T.nw x) fun l => szW (T.wvec x l p) * szW (T.cq x l q))
      (sN (T.nw x) fun l => P.aW (T.wvec x l p) * P.aW (T.cq x l q)) (if p = q then ct.natAbs else 0)
      (if p = q then intM P.M ct else 0))

/-- `colD` by residues. -/
def colDW (s : ℕ) (a b c d : T.L) : Bool :=
  if h : 0 < T.dim d then
    allF T.n fun e => allF (T.mult a b e) fun k1 => allF (T.mult e c d) fun k2 =>
      allF (T.dim a) fun u => allF (T.dim b) fun v => allF (T.dim c) fun w =>
        eqN P H
          (s * sN (T.dim e) fun x => szW (T.ce a b e k1 u v x) * szW (T.ce e c d k2 x w ⟨0, h⟩))
          (s * sN (T.dim e) fun x => P.bW (T.ce a b e k1 u v x) * P.bW (T.ce e c d k2 x w ⟨0, h⟩))
          (sN T.n fun f => sN (T.mult b c f) fun k3 => sN (T.mult a f d) fun k4 =>
            szW (T.six a b c d (T.posL a b c d e k1 k2) (T.posR a b c d f k3 k4)) *
              sN (T.dim f) fun y => szW (T.ce b c f k3 v w y) * szW (T.ce a f d k4 u y ⟨0, h⟩))
          (sN T.n fun f => sN (T.mult b c f) fun k3 => sN (T.mult a f d) fun k4 =>
            P.aW (T.six a b c d (T.posL a b c d e k1 k2) (T.posR a b c d f k3 k4)) *
              sN (T.dim f) fun y => P.bW (T.ce b c f k3 v w y) * P.bW (T.ce a f d k4 u y ⟨0, h⟩))
  else true

variable {P H T}

theorem genKY_of_W (h : Hom P H φ) {s : ℕ} {x : T.L} {k : Fin T.ng} {y : T.L}
    (e : genKYW P H T s x k y = true) : T.genKY (s : ℤ) x k y = true :=
  allF_of_forall fun z => allF_of_forall fun r => allF_of_forall fun i => allF_of_forall fun j =>
    allF_of_forall fun q =>
      eq_of h (Rl.sum fun _ => Rl.sum fun _ => ((Rl.leafc h _).mul (Rl.leafc h _)).mul (Rl.leafc h _))
        (Rl.sc s (Rl.sum fun _ => (Rl.leafc h _).mul (Rl.leafc h _)))
        (allF_sound (allF_sound (allF_sound (allF_sound (allF_sound e z) r) i) j) q)

theorem orthX_of_W (h : Hom P H φ) {s : ℕ} {x : T.L} (e : ∀ y, orthXYW P H T s x y = true) :
    T.orthX (s : ℤ) x = true :=
  allF_of_forall fun y => allF_of_forall fun z => allF_of_forall fun z' => allF_of_forall fun r =>
    allF_of_forall fun r' => allF_of_forall fun q => allF_of_forall fun q' => by
      have e2 : ((s : ℤ) ^ 2) = ((s ^ 2 : ℕ) : ℤ) := by push_cast; rfl
      rw [e2]
      exact eq_of h (Rl.sum fun _ => Rl.sum fun _ => (Rl.leaf h _).mul (Rl.leafc h _)) (Rl.ite (s ^ 2))
        (allF_sound (allF_sound (allF_sound (allF_sound (allF_sound (allF_sound (e y) z) z') r) r') q) q')

theorem cycX_of_W (h : Hom P H φ) {ct : ℤ} {x : T.L} (e : cycXW P H T ct x = true) : T.cycX x = true := by
  simp only [cycXW, Bool.and_eq_true, decide_eq_true_eq] at e
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, hM⟩, h3⟩, h4⟩, h5⟩ := e
  simp only [TabC.cycX, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨by rw [h1]; exact h2, h3⟩, allF_of_forall fun l => ?_⟩,
    allF_of_forall fun p => allF_of_forall fun q => ?_⟩
  · have e := allF_sound h4 l
    simp only [Bool.or_eq_true, Bool.and_eq_true] at e ⊢
    refine e.imp id fun e => ⟨e.1, allF_of_forall fun q => ?_⟩
    exact eq_of h (Rl.leaf h _) (Rl.sum fun _ => (Rl.leafc h _).mul (Rl.leaf h _)) (allF_sound e.2 q)
  · rw [h1]
    exact eq_of h (Rl.sum fun _ => (Rl.leaf h _).mul (Rl.leaf h _)) 
      (Rl.iteZ (Nat.le_of_ble_eq_true hM) ct) (allF_sound (allF_sound h5 p) q)

theorem colD_of_W (h : Hom P H φ) {s : ℕ} {a b c d : T.L} (e : colDW P H T s a b c d = true) :
    T.colD (s : ℤ) a b c d = true := by
  unfold colDW at e
  unfold TabC.colD
  split_ifs at e ⊢ with hd
  · exact allF_of_forall fun x => allF_of_forall fun k1 => allF_of_forall fun k2 => allF_of_forall fun u =>
      allF_of_forall fun v => allF_of_forall fun w =>
        eq_of h (Rl.sc s (Rl.sum fun _ => (Rl.leafc h _).mul (Rl.leafc h _)))
          (Rl.sum fun _ => Rl.sum fun _ => Rl.sum fun _ => (Rl.leaf h _).mul
            (Rl.sum fun _ => (Rl.leafc h _).mul (Rl.leafc h _)))
          (allF_sound (allF_sound (allF_sound (allF_sound (allF_sound (allF_sound e x) k1) k2) u) v) w)
  · rfl

end Tab

/-! ## As used by the generated modules (`okP : okH P H = true`) -/

theorem allFrom_mono {n : ℕ} {p q : Fin n → Bool} (h : ∀ i, p i = true → q i = true) :
    ∀ k i, allFrom p k i = true → allFrom q k i = true
  | 0, _, _ => rfl
  | k + 1, i, e => by
    simp only [allFrom, Bool.and_eq_true] at e ⊢
    refine ⟨?_, allFrom_mono h k (i + 1) e.2⟩
    split_ifs with hi
    · have e1 := e.1
      rw [dite_eq_left hi] at e1
      exact h _ e1
    · rfl

theorem rowsW {P : Res} {H : ℕ} (hP : okH P H = true) (s : ℕ) {N k n c i : ℕ} {mul : Fin N → Fin N → Fin N}
    {S : Fin k → Fin N} {r : Fin N → MV n n} (e : allFrom (repGenRowW P H s mul S r) c i = true) :
    allFrom (repGenRow (s : ℤ) mul S r) c i = true := by
  obtain ⟨φ, h⟩ := exists_homW hP
  exact allFrom_mono (fun _ => repGenRow_of_W h) c i e

theorem intGenW {P : Res} {H : ℕ} (hP : okH P H = true) (s : ℕ) {N k p q n : ℕ} {S : Fin k → Fin N}
    {rx : Fin N → MV p p} {ry : Fin N → MV q q} {rz : Fin N → MV n n} {c : MV (p * q) n}
    (e : allF k (fun j => intRowW P H s rx ry rz c (S j)) = true) : intGenCheck (s : ℤ) S rx ry rz c = true := by
  obtain ⟨φ, h⟩ := exists_homW hP
  exact allF_of_forall fun j => intRow_of_W h (allF_sound e j)

theorem chiW {P : Res} {H : ℕ} (hP : okH P H = true) (t : ℕ) {N k : ℕ} {chi : Fin k → Fin N → V} {x : Fin k}
    (e : chiRowW P H t chi x = true) : chiRow (t : ℤ) chi x = true := by
  obtain ⟨φ, h⟩ := exists_homW hP
  exact chiRow_of_W h e

section

variable {P : Res} {H : ℕ} {T : TabC}

theorem genW (hP : okH P H = true) (s : ℕ) {x : T.L} {k : Fin T.ng} {y : T.L} (e : genKYW P H T s x k y = true) :
    T.genKY (s : ℤ) x k y = true := by
  obtain ⟨φ, h⟩ := exists_homW hP
  exact genKY_of_W h e

theorem orthW (hP : okH P H = true) (s : ℕ) {x : T.L} (e : ∀ y, orthXYW P H T s x y = true) :
    T.orthX (s : ℤ) x = true := by
  obtain ⟨φ, h⟩ := exists_homW hP
  exact orthX_of_W h e

theorem cycW (hP : okH P H = true) (ct : ℤ) {x : T.L} (e : cycXW P H T ct x = true) : T.cycX x = true := by
  obtain ⟨φ, h⟩ := exists_homW hP
  exact cycX_of_W h e

theorem colW (hP : okH P H = true) (s : ℕ) {a b c d : T.L} (e : colDW P H T s a b c d = true) :
    T.colD (s : ℤ) a b c d = true := by
  obtain ⟨φ, h⟩ := exists_homW hP
  exact colD_of_W h e

theorem colABCW (hP : okH P H = true) (s : ℕ) {a b c : T.L} (e : allF T.n (colDW P H T s a b c) = true) :
    T.colABC (s : ℤ) a b c = true :=
  allF_of_forall fun d => colW hP s (allF_sound e d)

end

end TabMod
