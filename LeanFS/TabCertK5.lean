import LeanFS.RacahGauge
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic

/-!
# Kernel certificates for the coupling tables over `ℤ[√2, √5, √(10 + 2√5), i]`

(written by `tools/gen_lean_field.py` from `LeanFS/TabCertQ.lean`; do not edit)

The same definitions and soundness lemmas as `TabCertQ`, over another tower, for the tables whose numbers
need `sin 72° = √(10 + 2√5)/4` (the five-fold groups `C₅ᵥ`, `D₅`, `D₅ₕ`, `D₅d` and their double groups), which is not in `ℚ(√2, √3, √5, i)`.

* The level `√r` has a radicand `r` in the level below: `V.Ops.liftV` and `V.Model.succV` (as
  `V.Ops.lift`, `V.Model.succ`, with an element `r : V` in place of an integer). The tower: `Q2 = ℤ[√2, √5]`, `Q3 = Q2[√r5]` with `r5 = 10 + 2√5` (`R5`, `d2_r5`), `Zq = Q3[i]`;
  `mq : Model OQ Zq dq` as before.
* Complex conjugation is that of the top level, as in `TabCertQ`. A term `t m c` is `c` times the monomial
  of the bits of `m`: `√2, √5, √r5, i`.
* The tables over `ℤ[√2, √3, √5, i]` stay with `TabCertQ`; the modules over this tower are those of
  `tools/gen_lean_tabq.py --field=K5`.
-/

open Matrix

namespace TabCertK5

/-- `ℤ[√2]`. -/
abbrev Q1 := QuadraticAlgebra ℤ (2 : ℤ) 0
/-- `ℤ[√2, √5]`. -/
abbrev Q2 := QuadraticAlgebra Q1 ((5 : ℤ) : Q1) 0

/-- Sparse elements of a tower of quadratic extensions: `z` zero, `n x` an integer, `p a b = a + b √r`. -/
inductive V where
  | z : V
  | n : ℤ → V
  | p : V → V → V

namespace V

def fst : V → V
  | p a _ => a
  | v => v

def snd : V → V
  | p _ b => b
  | _ => z

def val : V → ℤ
  | z => 0
  | n x => x
  | p _ _ => 0

def lit0 (x : ℤ) : V := if x = 0 then z else n x

def mk : V → V → V
  | z, z => z
  | a, b => p a b

@[simp] theorem fst_mk (a b : V) : fst (mk a b) = a := by cases a <;> cases b <;> rfl
@[simp] theorem snd_mk (a b : V) : snd (mk a b) = b := by cases a <;> cases b <;> rfl
@[simp] theorem fst_z : fst z = z := rfl
@[simp] theorem snd_z : snd z = z := rfl
@[simp] theorem fst_n (x : ℤ) : fst (n x) = n x := rfl
@[simp] theorem snd_n (x : ℤ) : snd (n x) = z := rfl
@[simp] theorem fst_p (a b : V) : fst (p a b) = a := rfl
@[simp] theorem snd_p (a b : V) : snd (p a b) = b := rfl

/-- The operations at one level of the tower. They are built level by level from those below without any
recursion (`Ops.lift`), so that the kernel unfolds them directly. -/
structure Ops where
  lit : ℤ → V
  neg : V → V
  add : V → V → V
  mul : V → V → V
  eq : V → V → Bool

/-- `ℤ`. -/
def Ops.base : Ops where
  lit := lit0
  neg u := lit0 (-val u)
  add u v := lit0 (val u + val v)
  mul u v := lit0 (val u * val v)
  eq u v := val u == val v

def liftNeg (neg : V → V) (u : V) : V :=
  match u with
  | z => z
  | u => mk (neg (fst u)) (neg (snd u))

def liftAdd (add : V → V → V) (u v : V) : V :=
  match u, v with
  | z, v => v
  | u, z => u
  | u, v => mk (add (fst u) (fst v)) (add (snd u) (snd v))

def liftMul (add mul : V → V → V) (r : V) (u v : V) : V :=
  match u, v with
  | z, _ => z
  | _, z => z
  | u, v => mk (add (mul (fst u) (fst v)) (mul r (mul (snd u) (snd v))))
      (add (mul (fst u) (snd v)) (mul (snd u) (fst v)))

def liftEq (eq : V → V → Bool) (u v : V) : Bool :=
  match u, v with
  | z, z => true
  | u, v => eq (fst u) (fst v) && eq (snd u) (snd v)

/-- `a + b √r` over the ring of `o`. -/
def Ops.lift (o : Ops) (r : ℤ) : Ops where
  lit x := V.mk (o.lit x) V.z
  neg := liftNeg o.neg
  add := liftAdd o.add
  mul := liftMul o.add o.mul (o.lit r)
  eq := liftEq o.eq

/-- `den` carries the operations `o` to those of `R`. -/
structure Model (o : Ops) (R : Type) [CommRing R] (den : V → R) : Prop where
  z : den z = 0
  lit : ∀ x, den (o.lit x) = x
  neg : ∀ u, den (o.neg u) = -den u
  add : ∀ u v, den (o.add u v) = den u + den v
  mul : ∀ u v, den (o.mul u v) = den u * den v
  eq : ∀ u v, o.eq u v = true ↔ den u = den v

theorem val_lit0 (x : ℤ) : val (lit0 x) = x := by
  unfold lit0; split_ifs with h <;> simp [val, h]

theorem Model.base : Model Ops.base ℤ val where
  z := rfl
  lit x := val_lit0 x
  neg u := val_lit0 _
  add u v := val_lit0 _
  mul u v := val_lit0 _
  eq u v := by simp [Ops.base]

/-- One more quadratic extension. -/
def denS {R : Type} [CommRing R] (den : V → R) (r : R) (v : V) : QuadraticAlgebra R r 0 :=
  ⟨den (fst v), den (snd v)⟩

theorem Model.succ {o : Ops} {R : Type} [CommRing R] {den : V → R} (h : Model o R den) (r : ℤ) :
    Model (o.lift r) (QuadraticAlgebra R (r : R) 0) (denS den (r : R)) where
  z := by ext <;> simp [denS, h.z]
  lit x := by ext <;> simp [Ops.lift, denS, h.lit, h.z]
  neg u := by
    cases u <;> simp only [Ops.lift, liftNeg] <;> ext <;> simp [denS, h.neg, h.z]
  add u v := by
    cases u <;> cases v <;> simp only [Ops.lift, liftAdd] <;> ext <;> simp [denS, h.add, h.z]
  mul u v := by
    cases u <;> cases v <;> simp only [Ops.lift, liftMul] <;> ext <;>
      simp [denS, h.add, h.mul, h.lit, h.z]
    ring
  eq u v := by
    cases u <;> cases v <;> simp only [Ops.lift, liftEq] <;>
      simp [denS, h.eq, h.z, QuadraticAlgebra.ext_iff]

/-- `a + b √r` over the ring of `o`, for an element `r` of that ring (the radicand need not be an integer). -/
def Ops.liftV (o : Ops) (r : V) : Ops where
  lit x := V.mk (o.lit x) V.z
  neg := liftNeg o.neg
  add := liftAdd o.add
  mul := liftMul o.add o.mul r
  eq := liftEq o.eq

/-- One more quadratic extension, by the square root of `r' = den r`. -/
theorem Model.succV {o : Ops} {R : Type} [CommRing R] {den : V → R} (h : Model o R den) (r : V) (r' : R)
    (hr : den r = r') : Model (o.liftV r) (QuadraticAlgebra R r' 0) (denS den r') where
  z := by ext <;> simp [denS, h.z]
  lit x := by ext <;> simp [Ops.liftV, denS, h.lit, h.z]
  neg u := by
    cases u <;> simp only [Ops.liftV, liftNeg] <;> ext <;> simp [denS, h.neg, h.z]
  add u v := by
    cases u <;> cases v <;> simp only [Ops.liftV, liftAdd] <;> ext <;> simp [denS, h.add, h.z]
  mul u v := by
    subst hr
    cases u <;> cases v <;> simp only [Ops.liftV, liftMul] <;> ext <;>
      simp [denS, h.add, h.mul, h.z]
    ring
  eq u v := by
    cases u <;> cases v <;> simp only [Ops.liftV, liftEq] <;>
      simp [denS, h.eq, h.z, QuadraticAlgebra.ext_iff]

end V

/-- The operations of `ℤ[√2, √5]`. -/
def O2 : V.Ops := (V.Ops.base.lift 2).lift 5

/-- The element of `ℤ[√2, √5]`. -/
def d2 : V → Q2 := V.denS (V.denS V.val ((2 : ℤ) : ℤ)) ((5 : ℤ) : Q1)

theorem mq2 : V.Model O2 Q2 d2 := (V.Model.base.succ 2).succ 5

/-- `r5 = 10 + 2√5` as a sparse element of `ℤ[√2, √5]`: the square of `4 sin 72°`. -/
def r5 : V := V.p (V.p (V.n 10) V.z) (V.p (V.n 2) V.z)

/-- `10 + 2√5` in `ℤ[√2, √5]`. -/
irreducible_def R5 : Q2 := ⟨10, 2⟩

theorem d2_r5 : d2 r5 = R5 := by
  rw [R5_def]; rfl

/-- `ℤ[√2, √5, √r5]`. -/
abbrev Q3 := QuadraticAlgebra Q2 R5 0

/-- `ℤ[√2, √5, √r5, i]`. -/
abbrev Zq := QuadraticAlgebra Q3 ((-1 : ℤ) : Q3) 0

/-- The operations of `ℤ[√2, √5, √r5]`. -/
def O3 : V.Ops := O2.liftV r5

/-- The operations of `Zq = ℤ[√2, √5, √r5, i]`. -/
def OQ : V.Ops := O3.lift (-1)

/-- The element of `ℤ[√2, √5, √r5]`. -/
def d3 : V → Q3 := V.denS d2 R5

/-- The element of `Zq`. -/
def dq : V → Zq := V.denS d3 ((-1 : ℤ) : Q3)

theorem mq3 : V.Model O3 Q3 d3 := mq2.succV r5 R5 d2_r5

theorem mq : V.Model OQ Zq dq := mq3.succ (-1)

/-! ## Complex conjugation, matrices -/

/-- Complex conjugation `i ↦ -i`. -/
def cj (x : Zq) : Zq := ⟨x.re, -x.im⟩

/-- The conjugate transpose. -/
def adj {m n : ℕ} (M : Matrix (Fin m) (Fin n) Zq) : Matrix (Fin n) (Fin m) Zq := fun i j => cj (M j i)

/-- The Kronecker product on flat indices: row `i * p + i'` is the pair `(i, i')`. -/
def kr {m n p q : ℕ} (A : Matrix (Fin m) (Fin n) Zq) (B : Matrix (Fin p) (Fin q) Zq) :
    Matrix (Fin (m * p)) (Fin (n * q)) Zq :=
  fun i j => A i.divNat j.divNat * B i.modNat j.modNat

/-- The left tree `(B₁ ⊗ 1_c) B₂ : d → a ⊗ b ⊗ c` of `a ⊗ b → e`, `e ⊗ c → d`. -/
def lt {a b c e d : ℕ} (B₁ : Matrix (Fin (a * b)) (Fin e) Zq) (B₂ : Matrix (Fin (e * c)) (Fin d) Zq) :
    Matrix (Fin (a * b * c)) (Fin d) Zq :=
  kr B₁ (1 : Matrix (Fin c) (Fin c) Zq) * B₂

/-- The right tree `(1_a ⊗ B₁) B₂ : d → a ⊗ b ⊗ c` of `b ⊗ c → f`, `a ⊗ f → d`. -/
def rt {a b c f d : ℕ} (B₁ : Matrix (Fin (b * c)) (Fin f) Zq) (B₂ : Matrix (Fin (a * f)) (Fin d) Zq) :
    Matrix (Fin (a * (b * c))) (Fin d) Zq :=
  kr (1 : Matrix (Fin a) (Fin a) Zq) B₁ * B₂

/-- With scale `s`: `s L = F R`, `F Fᴴ = s² 1`, and `tr (R iᴴ R j) = s⁴ d δ`. For `L = s² L₀`, `R = s² R₀`,
`F = s F₀` this says that `F₀` recouples `L₀` to `R₀`, is unitary, and the `R₀` are orthonormal. -/
def SixZ {n N d : ℕ} (s : ℤ) (L R : Fin n → Matrix (Fin N) (Fin d) Zq) (F : Matrix (Fin n) (Fin n) Zq) :
    Prop :=
  (∀ i, s • L i = RacahGauge.gauge F R i) ∧ F * adj F = s ^ 2 • (1 : Matrix (Fin n) (Fin n) Zq) ∧
    ∀ i j, trace (adj (R i) * R j) = if i = j then ((s ^ 4 * d : ℤ) : Zq) else 0

/-! ## Reflection -/

theorem dq_z : dq V.z = 0 := mq.z
theorem dq_add (u v : V) : dq (OQ.add u v) = dq u + dq v := mq.add u v
set_option maxHeartbeats 4000000 in
theorem dq_mul (u v : V) : dq (OQ.mul u v) = dq u * dq v := mq.mul u v
theorem dq_lit (x : ℤ) : dq (OQ.lit x) = x := mq.lit x
theorem dq_eq {u v : V} : OQ.eq u v = true ↔ dq u = dq v := mq.eq u v

/-- Complex conjugation on `V`. -/
def cjV (u : V) : V := V.mk (V.fst u) (O3.neg (V.snd u))

theorem dq_cj (u : V) : dq (cjV u) = cj (dq u) := by
  simp only [cjV, dq, cj, V.denS, V.fst_mk, V.snd_mk, mq3.neg]

/-- `t • u`. -/
def scV (t : ℤ) (u : V) : V := OQ.mul (OQ.lit t) u

theorem dq_sc (t : ℤ) (u : V) : dq (scV t u) = t • dq u := by
  rw [scV, dq_mul, dq_lit, zsmul_eq_mul]

/-- `∑ i < n, f i` by a loop over `i = 0, 1, …`: in the kernel the index stays a numeral. -/
def sumFrom {n : ℕ} (f : Fin n → V) : ℕ → ℕ → V
  | 0, _ => V.z
  | k + 1, i => OQ.add (if h : i < n then f ⟨i, h⟩ else V.z) (sumFrom f k (i + 1))

def sumV (n : ℕ) (f : Fin n → V) : V := sumFrom f n 0

theorem dq_sumFrom {n : ℕ} (f : Fin n → V) : ∀ k i, dq (sumFrom f k i) =
    ∑ j ∈ Finset.range k, if h : i + j < n then dq (f ⟨i + j, h⟩) else 0
  | 0, i => by simp [sumFrom, dq_z]
  | k + 1, i => by
    rw [sumFrom, dq_add, dq_sumFrom f k (i + 1), Finset.sum_range_succ']
    have e : ∀ j, i + 1 + j = i + (j + 1) := fun j => by omega
    simp only [e, Nat.add_zero]
    rw [add_comm]
    congr 1
    split_ifs <;> simp [dq_z]

theorem dq_sumV (n : ℕ) (f : Fin n → V) : dq (sumV n f) = ∑ i, dq (f i) := by
  rw [sumV, dq_sumFrom, Finset.sum_range (fun j => if h : 0 + j < n then dq (f ⟨0 + j, h⟩) else 0)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [i.isLt]

/-- `∀ i < n, p i` by a loop over `i = 0, 1, …`. -/
def allFrom {n : ℕ} (p : Fin n → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, i => (if h : i < n then p ⟨i, h⟩ else true) && allFrom p k (i + 1)

def allF (n : ℕ) (p : Fin n → Bool) : Bool := allFrom p n 0

theorem allFrom_sound {n : ℕ} {p : Fin n → Bool} : ∀ k i, allFrom p k i = true →
    ∀ j : Fin n, i ≤ j.val → j.val < i + k → p j = true
  | 0, _, _, _, h1, h2 => absurd h2 (by omega)
  | k + 1, i, h, j, h1, h2 => by
    simp only [allFrom, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with e | e
    · obtain ⟨j, hj⟩ := j
      simp only at e
      subst e
      simpa [hj] using h.1
    · exact allFrom_sound k (i + 1) h.2 j (by omega) (by omega)

theorem allF_sound {n : ℕ} {p : Fin n → Bool} (h : allF n p = true) (i : Fin n) : p i = true :=
  allFrom_sound n 0 h i (Nat.zero_le _) (by omega)

theorem allFrom_of_forall {n : ℕ} {p : Fin n → Bool} (hp : ∀ i, p i = true) : ∀ k i, allFrom p k i = true
  | 0, _ => rfl
  | k + 1, i => by
    simp only [allFrom, Bool.and_eq_true]
    exact ⟨by split_ifs <;> simp [hp], allFrom_of_forall hp k (i + 1)⟩

theorem allF_of_forall {n : ℕ} {p : Fin n → Bool} (hp : ∀ i, p i = true) : allF n p = true :=
  allFrom_of_forall hp n 0

/-- A table indexed by numerals, looked up through the binary digits of the index (`log₂` steps in the
kernel, where `![…]` takes one step per entry). -/
inductive BT (α : Type) where
  | lf : α → BT α
  | nd : BT α → BT α → BT α

/-- The entry `k`: even indices to the left, odd to the right. -/
def BT.get {α : Type} : BT α → ℕ → α
  | lf a, _ => a
  | nd l r, k => if k % 2 = 0 then BT.get l (k / 2) else BT.get r (k / 2)

/-- Matrices over `V`. -/
abbrev MV (m n : ℕ) := Fin m → Fin n → V

/-- The matrix over `Zq`. -/
def Mof {m n : ℕ} (A : MV m n) : Matrix (Fin m) (Fin n) Zq := fun i j => dq (A i j)

def eqW {m n : ℕ} (A B : MV m n) : Bool := allF m fun i => allF n fun j => OQ.eq (A i j) (B i j)
def mmW {m k n : ℕ} (A : MV m k) (B : MV k n) : MV m n := fun i j => sumV k fun t => OQ.mul (A i t) (B t j)
def krW {m n p q : ℕ} (A : MV m n) (B : MV p q) : MV (m * p) (n * q) :=
  fun i j => OQ.mul (A i.divNat j.divNat) (B i.modNat j.modNat)
def adjW {m n : ℕ} (A : MV m n) : MV n m := fun i j => cjV (A j i)
def scW {m n : ℕ} (s : ℤ) (A : MV m n) : MV m n := fun i j => scV s (A i j)
def addW {m n : ℕ} (A B : MV m n) : MV m n := fun i j => OQ.add (A i j) (B i j)
def oneW {n : ℕ} : MV n n := fun i j => if i = j then OQ.lit 1 else V.z
def trW {n : ℕ} (A : MV n n) : V := sumV n fun i => A i i
def ltW {a b c e d : ℕ} (B₁ : MV (a * b) e) (B₂ : MV (e * c) d) : MV (a * b * c) d := mmW (krW B₁ oneW) B₂
def rtW {a b c f d : ℕ} (B₁ : MV (b * c) f) (B₂ : MV (a * f) d) : MV (a * (b * c)) d := mmW (krW oneW B₁) B₂
/-- `∑ j, F i j • R j`. -/
def gaugeW {n N d : ℕ} (F : MV n n) (R : Fin n → MV N d) (i : Fin n) : MV N d :=
  fun p q => sumV n fun j => OQ.mul (F i j) (R j p q)
/-- `tr (Aᴴ B)` without the off-diagonal entries of `Aᴴ B`. -/
def ipW {N d : ℕ} (A B : MV N d) : V :=
  sumV d fun q => sumV N fun p => OQ.mul (cjV (A p q)) (B p q)

theorem eqW_sound {m n : ℕ} {A B : MV m n} (h : eqW A B = true) : Mof A = Mof B := by
  funext i j
  exact dq_eq.1 (allF_sound (allF_sound h i) j)

theorem eqW_of_eq {m n : ℕ} {A B : MV m n} (h : Mof A = Mof B) : eqW A B = true :=
  allF_of_forall fun i => allF_of_forall fun j => dq_eq.2 (congrFun (congrFun h i) j)

theorem Mof_mm {m k n : ℕ} (A : MV m k) (B : MV k n) : Mof (mmW A B) = Mof A * Mof B := by
  funext i j; simp only [Mof, mmW, Matrix.mul_apply, dq_sumV, dq_mul]

theorem Mof_kr {m n p q : ℕ} (A : MV m n) (B : MV p q) : Mof (krW A B) = kr (Mof A) (Mof B) := by
  funext i j; simp only [Mof, krW, kr, dq_mul]

theorem Mof_adj {m n : ℕ} (A : MV m n) : Mof (adjW A) = adj (Mof A) := by
  funext i j; simp only [Mof, adjW, adj, dq_cj]

theorem Mof_sc {m n : ℕ} (s : ℤ) (A : MV m n) : Mof (scW s A) = s • Mof A := by
  funext i j; simp only [Mof, scW, dq_sc, Matrix.smul_apply]

theorem Mof_add {m n : ℕ} (A B : MV m n) : Mof (addW A B) = Mof A + Mof B := by
  funext i j; simp only [Mof, addW, dq_add, Matrix.add_apply]

theorem Mof_one {n : ℕ} : Mof (oneW : MV n n) = 1 := by
  funext i j; simp only [Mof, oneW, Matrix.one_apply]; split_ifs
  · rw [dq_lit, Int.cast_one]
  · exact dq_z

theorem dq_trW {n : ℕ} (A : MV n n) : dq (trW A) = trace (Mof A) := by
  simp only [trW, dq_sumV, Matrix.trace, Matrix.diag, Mof]

theorem dq_ipW {N d : ℕ} (A B : MV N d) : dq (ipW A B) = trace (adj (Mof A) * Mof B) := by
  simp only [ipW, dq_sumV, dq_mul, dq_cj, Matrix.trace, Matrix.diag, Matrix.mul_apply, adj, Mof]

theorem Mof_lt {a b c e d : ℕ} (B₁ : MV (a * b) e) (B₂ : MV (e * c) d) :
    Mof (ltW (c := c) B₁ B₂) = lt (Mof B₁) (Mof B₂) := by
  simp only [ltW, lt, Mof_mm, Mof_kr, Mof_one]

theorem Mof_rt {a b c f d : ℕ} (B₁ : MV (b * c) f) (B₂ : MV (a * f) d) :
    Mof (rtW (a := a) B₁ B₂) = rt (Mof B₁) (Mof B₂) := by
  simp only [rtW, rt, Mof_mm, Mof_kr, Mof_one]

theorem Mof_gauge {n N d : ℕ} (F : MV n n) (R : Fin n → MV N d) (i : Fin n) :
    Mof (gaugeW F R i) = RacahGauge.gauge (Mof F) (fun j => Mof (R j)) i := by
  funext p q
  simp only [Mof, gaugeW, RacahGauge.gauge, dq_sumV, dq_mul, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]

/-! ## Checks and their soundness -/

/-- A check over all group elements, split into ranges: each range is its own declaration, so that the
kernel's caches (which grow with every term it evaluates in one declaration) stay small. -/
theorem allFrom_append {n : ℕ} {p : Fin n → Bool} :
    ∀ {a b i : ℕ}, allFrom p a i = true → allFrom p b (i + a) = true → allFrom p (a + b) i = true
  | 0, b, i, _, h2 => by simpa using h2
  | a + 1, b, i, h1, h2 => by
    simp only [allFrom, Bool.and_eq_true] at h1
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [allFrom, Bool.and_eq_true]
    exact ⟨h1.1, allFrom_append h1.2 (by rw [show i + 1 + a = i + (a + 1) by omega]; exact h2)⟩

/-- Row `g` of the check that the irrep `r` (scale `s`) is a homomorphism on `mul` and unitary. -/
def repRow {N n : ℕ} (s : ℤ) (mul : Fin N → Fin N → Fin N) (r : Fin N → MV n n) (g : Fin N) : Bool :=
  eqW (mmW (r g) (adjW (r g))) (scW (s ^ 2) oneW) && allF N fun h => eqW (scW s (r (mul g h))) (mmW (r g) (r h))

def repCheck {N n : ℕ} (s : ℤ) (mul : Fin N → Fin N → Fin N) (r : Fin N → MV n n) : Bool :=
  allF N (repRow s mul r)

theorem rep_of_check {N n : ℕ} {s : ℤ} {mul : Fin N → Fin N → Fin N} {r : Fin N → MV n n}
    (h : repCheck s mul r = true) (g g' : Fin N) :
    s • Mof (r (mul g g')) = Mof (r g) * Mof (r g') ∧ Mof (r g) * adj (Mof (r g)) = s ^ 2 • 1 := by
  have h' := allF_sound h g
  simp only [repRow, Bool.and_eq_true] at h'
  refine ⟨?_, ?_⟩
  · rw [← Mof_sc, ← Mof_mm]; exact eqW_sound (allF_sound h'.2 g')
  · rw [← Mof_adj, ← Mof_mm, ← Mof_one, ← Mof_sc]; exact eqW_sound h'.1

/-- Row `g` of the check that the coupling `c` (scale `s`) intertwines `rx ⊗ ry` with `rz`. -/
def intRow {N p q n : ℕ} (s : ℤ) (rx : Fin N → MV p p) (ry : Fin N → MV q q) (rz : Fin N → MV n n)
    (c : MV (p * q) n) (g : Fin N) : Bool :=
  eqW (mmW (krW (rx g) (ry g)) c) (scW s (mmW c (rz g)))

def intCheck {N p q n : ℕ} (s : ℤ) (rx : Fin N → MV p p) (ry : Fin N → MV q q) (rz : Fin N → MV n n)
    (c : MV (p * q) n) : Bool :=
  allF N (intRow s rx ry rz c)

theorem int_of_check {N p q n : ℕ} {s : ℤ} {rx : Fin N → MV p p} {ry : Fin N → MV q q}
    {rz : Fin N → MV n n} {c : MV (p * q) n} (h : intCheck s rx ry rz c = true) (g : Fin N) :
    kr (Mof (rx g)) (Mof (ry g)) * Mof c = s • (Mof c * Mof (rz g)) := by
  rw [← Mof_kr, ← Mof_mm, ← Mof_mm, ← Mof_sc]; exact eqW_sound (allF_sound h g)

/-- `Aᴴ B = t 1`. -/
theorem adj_mul_of_check {m n : ℕ} {A B : MV m n} {t : ℤ} (h : eqW (mmW (adjW A) B) (scW t oneW) = true) :
    adj (Mof A) * Mof B = t • 1 := by
  rw [← Mof_adj, ← Mof_mm, ← Mof_one, ← Mof_sc]; exact eqW_sound h

/-- The check of `SixZ`. -/
def sixCheck {n N d : ℕ} (s : ℤ) (L R : Fin n → MV N d) (F : MV n n) : Bool :=
  allF n (fun i => eqW (scW s (L i)) (gaugeW F R i)) && eqW (mmW F (adjW F)) (scW (s ^ 2) oneW) &&
    allF n fun i => allF n fun j =>
      OQ.eq (ipW (R i) (R j)) (if i = j then OQ.lit (s ^ 4 * d) else V.z)

theorem sixZ_of_check {n N d : ℕ} {s : ℤ} {L R : Fin n → MV N d} {F : MV n n}
    (h : sixCheck s L R F = true) : SixZ s (fun i => Mof (L i)) (fun i => Mof (R i)) (Mof F) := by
  simp only [sixCheck, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun i => ?_, ?_, fun i j => ?_⟩
  · rw [← Mof_sc, ← Mof_gauge]; exact eqW_sound (allF_sound h1 i)
  · rw [← Mof_adj, ← Mof_mm, ← Mof_one, ← Mof_sc]; exact eqW_sound h2
  · have e := dq_eq.1 (allF_sound (allF_sound h3 i) j)
    rw [dq_ipW] at e
    rw [e]
    split_ifs
    · exact dq_lit _
    · exact dq_z

/-- The characters (scaled) are orthogonal with norm `t`. -/
def chiCheck {N k : ℕ} (t : ℤ) (chi : Fin k → Fin N → V) : Bool :=
  allF k fun x => allF k fun y =>
    OQ.eq (sumV N fun g => OQ.mul (chi x g) (cjV (chi y g))) (if x = y then OQ.lit t else V.z)

theorem chi_of_check {N k : ℕ} {t : ℤ} {chi : Fin k → Fin N → V} (h : chiCheck t chi = true) (x y : Fin k) :
    ∑ g, dq (chi x g) * cj (dq (chi y g)) = if x = y then (t : Zq) else 0 := by
  have e := dq_eq.1 (allF_sound (allF_sound h x) y)
  simp only [dq_sumV, dq_mul, dq_cj] at e
  rw [e]
  split_ifs
  · exact dq_lit _
  · exact dq_z

/-- Row `g` of the check that the irrep `r` separates the elements. -/
def faithRow {N n : ℕ} (r : Fin N → MV n n) (g : Fin N) : Bool :=
  allF N fun h => !eqW (r g) (r h) || decide (g = h)

def faithCheck {N n : ℕ} (r : Fin N → MV n n) : Bool :=
  allF N (faithRow r)

theorem faith_of_check {N n : ℕ} {r : Fin N → MV n n} (h : faithCheck r = true) (g g' : Fin N)
    (e : Mof (r g) = Mof (r g')) : g = g' := by
  have h' := allF_sound (allF_sound h g) g'
  rw [eqW_of_eq e] at h'
  simpa using h'

/-! ## The 6-Γ is determined -/

/-- No `ℤ`-torsion passes to a quadratic extension. -/
theorem noTors_succ {R : Type} [CommRing R] {r : R} (hR : ∀ (u : R) (t : ℤ), t ≠ 0 → u * t = 0 → u = 0)
    (u : QuadraticAlgebra R r 0) (t : ℤ) (ht : t ≠ 0) (hu : u * t = 0) : u = 0 := by
  have h1 := congrArg QuadraticAlgebra.re hu
  have h2 := congrArg QuadraticAlgebra.im hu
  simp [QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast] at h1 h2
  ext
  · exact hR _ t ht h1
  · exact hR _ t ht h2

theorem noTors_int (u t : ℤ) (ht : t ≠ 0) (hu : u * t = 0) : u = 0 := by
  simpa [ht] using hu

/-- `Zq` has no `ℤ`-torsion: a nonzero integer cancels. -/
theorem cancel_int {x y : Zq} {t : ℤ} (ht : t ≠ 0) (h : x * t = y * t) : x = y :=
  sub_eq_zero.1 (noTors_succ (noTors_succ (noTors_succ (noTors_succ noTors_int))) (x - y) t ht
    (by rw [sub_mul, h, sub_self]))

/-- The pairing with an orthogonal family picks out the coefficient. -/
theorem trace_gauge {n N d : ℕ} {R : Fin n → Matrix (Fin N) (Fin d) Zq} {t : Zq}
    (hR : ∀ i j, trace (adj (R i) * R j) = if i = j then t else 0)
    (G : Matrix (Fin n) (Fin n) Zq) (i j : Fin n) :
    trace (adj (R j) * RacahGauge.gauge G R i) = G i j * t := by
  simp only [RacahGauge.gauge, Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul, hR,
    smul_eq_mul, mul_ite, mul_zero]
  simp [Finset.sum_ite_eq]

/-- **The 6-Γ is determined**: with orthogonal right trees, `F` is the only matrix with `s L = F R`. -/
theorem SixZ.unique {n N d : ℕ} {s : ℤ} {L R : Fin n → Matrix (Fin N) (Fin d) Zq}
    {F F' : Matrix (Fin n) (Fin n) Zq} (hs : s ≠ 0) (hd : d ≠ 0) (h : SixZ s L R F)
    (h' : ∀ i, s • L i = RacahGauge.gauge F' R i) : F' = F := by
  obtain ⟨hL, -, hR⟩ := h
  have ht : s ^ 4 * (d : ℤ) ≠ 0 := mul_ne_zero (pow_ne_zero 4 hs) (by exact_mod_cast hd)
  refine Matrix.ext fun i j => ?_
  have e1 := trace_gauge hR F i j
  have e2 := trace_gauge hR F' i j
  rw [← hL] at e1
  rw [← h'] at e2
  exact cancel_int ht (by push_cast at e1 e2 ⊢; exact e2.symm.trans e1)

/-! ## From generators to the group

For the irreps and couplings of a group of order `N` the checks over all pairs `(g, h)` cost `N²` matrix
products in the kernel. With generators `S` it is enough to check the products `(g, S j)`: every `h ≠ e` is
`(pred h) (S (gi h))` with `pred h` of smaller rank (`wordCheck`, numerals only), and induction on the rank
does the rest (`rep_of_gens`, `int_of_gens`; for the couplings through the mixed product `kr_mul_mul`). -/

theorem kr_eq {m n p q : ℕ} (A : Matrix (Fin m) (Fin n) Zq) (B : Matrix (Fin p) (Fin q) Zq) :
    kr A B = (Matrix.kroneckerMap (· * ·) A B).submatrix finProdFinEquiv.symm finProdFinEquiv.symm := by
  funext i j
  simp only [kr, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  rfl

/-- The mixed product. -/
theorem kr_mul_mul {m n k p q r : ℕ} (A : Matrix (Fin m) (Fin n) Zq) (B : Matrix (Fin n) (Fin k) Zq)
    (C : Matrix (Fin p) (Fin q) Zq) (D : Matrix (Fin q) (Fin r) Zq) :
    kr (A * B) (C * D) = kr A C * kr B D := by
  rw [kr_eq, kr_eq, kr_eq, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul]

theorem kr_one {m n : ℕ} : kr (1 : Matrix (Fin m) (Fin m) Zq) (1 : Matrix (Fin n) (Fin n) Zq) = 1 := by
  funext i j
  simp only [kr, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · have h' : ¬ (i.divNat = j.divNat ∧ i.modNat = j.modNat) := fun ⟨a, b⟩ =>
      h (finProdFinEquiv.symm.injective (show finProdFinEquiv.symm i = finProdFinEquiv.symm j from Prod.ext a b))
    simp only [h, ↓reduceIte]
    split_ifs with h1 h2 <;> simp_all

theorem kr_smul_smul {m n p q : ℕ} (a b : ℤ) (A : Matrix (Fin m) (Fin n) Zq) (B : Matrix (Fin p) (Fin q) Zq) :
    kr (a • A) (b • B) = (a * b) • kr A B := by
  funext i j
  simp only [kr, Matrix.smul_apply, zsmul_eq_mul, Int.cast_mul]
  ring

/-- A nonzero integer cancels from matrices over `Zq`. -/
theorem smul_cancel {m n : ℕ} {t : ℤ} (ht : t ≠ 0) {A B : Matrix (Fin m) (Fin n) Zq} (h : t • A = t • B) :
    A = B := by
  funext i j
  have e := congrFun (congrFun h i) j
  simp only [Matrix.smul_apply, zsmul_eq_mul] at e
  exact cancel_int ht (by rw [mul_comm, e, mul_comm])

/-- `mul` has identity `e`, and every `h ≠ e` is `(pred h) (S (gi h))`, compatibly with any left factor `g`,
with `rk (pred h) < rk h`. -/
def wordCheck {N k : ℕ} (mul : Fin N → Fin N → Fin N) (e : Fin N) (S : Fin k → Fin N) (pred : Fin N → Fin N)
    (gi : Fin N → Fin k) (rk : Fin N → ℕ) : Bool :=
  allF N fun g => decide (mul e g = g) && decide (mul g e = g) && allF N fun h =>
    decide (h = e) || (decide (mul g h = mul (mul g (pred h)) (S (gi h))) && decide (rk (pred h) < rk h))

section Words

variable {N k : ℕ} {mul : Fin N → Fin N → Fin N} {e : Fin N} {S : Fin k → Fin N} {pred : Fin N → Fin N}
  {gi : Fin N → Fin k} {rk : Fin N → ℕ}

theorem word_facts (hw : wordCheck mul e S pred gi rk = true) (g h : Fin N) :
    mul e g = g ∧ mul g e = g ∧
      (h ≠ e → mul g h = mul (mul g (pred h)) (S (gi h)) ∧ rk (pred h) < rk h) := by
  have h1 := allF_sound hw g
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨⟨a, b⟩, c⟩ := h1
  have c' := allF_sound c h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at c'
  exact ⟨a, b, fun hne => c'.resolve_left hne⟩

theorem word_ind (hw : wordCheck mul e S pred gi rk = true) {P : Fin N → Prop} (he : P e)
    (hs : ∀ h, h ≠ e → P (pred h) → P h) (h : Fin N) : P h := by
  suffices ∀ n, ∀ h, rk h < n → P h from this _ h (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro h hh; omega
  | succ n ih =>
    intro h hh
    by_cases e' : h = e
    · exact e' ▸ he
    · exact hs h e' (ih _ (by have := ((word_facts hw e h).2.2 e').2; omega))

/-- Row `g` of the check of an irrep on the generators: unitary, and `s r (g (S j)) = r g r (S j)`. -/
def repGenRow (s : ℤ) {n : ℕ} (mul : Fin N → Fin N → Fin N) (S : Fin k → Fin N) (r : Fin N → MV n n)
    (g : Fin N) : Bool :=
  eqW (mmW (r g) (adjW (r g))) (scW (s ^ 2) oneW) &&
    allF k fun j => eqW (scW s (r (mul g (S j)))) (mmW (r g) (r (S j)))

theorem rep_of_gens {n : ℕ} {s : ℤ} {r : Fin N → MV n n} (hs : s ≠ 0)
    (hw : wordCheck mul e S pred gi rk = true) (h0 : eqW (r e) (scW s oneW) = true)
    (h1 : allF N (repGenRow s mul S r) = true) (g g' : Fin N) :
    s • Mof (r (mul g g')) = Mof (r g) * Mof (r g') ∧ Mof (r g) * adj (Mof (r g)) = s ^ 2 • 1 := by
  have row : ∀ g, Mof (r g) * adj (Mof (r g)) = s ^ 2 • 1 ∧
      ∀ j, s • Mof (r (mul g (S j))) = Mof (r g) * Mof (r (S j)) := by
    intro g
    have h' := allF_sound h1 g
    simp only [repGenRow, Bool.and_eq_true] at h'
    refine ⟨?_, fun j => ?_⟩
    · rw [← Mof_adj, ← Mof_mm, ← Mof_one, ← Mof_sc]; exact eqW_sound h'.1
    · rw [← Mof_sc, ← Mof_mm]; exact eqW_sound (allF_sound h'.2 j)
  have hre : Mof (r e) = s • 1 := by rw [← Mof_one, ← Mof_sc]; exact eqW_sound h0
  refine ⟨?_, (row g).1⟩
  revert g
  refine word_ind hw (P := fun h => ∀ g, s • Mof (r (mul g h)) = Mof (r g) * Mof (r h)) ?_ ?_ g'
  · intro g
    rw [(word_facts hw g e).2.1, hre, Matrix.mul_smul, Matrix.mul_one]
  · intro h hne ih g
    have hgh := ((word_facts hw g h).2.2 hne).1
    have hh : h = mul (pred h) (S (gi h)) := by
      have := ((word_facts hw e h).2.2 hne).1
      rwa [(word_facts hw h h).1, (word_facts hw (pred h) h).1] at this
    apply smul_cancel hs
    calc s • s • Mof (r (mul g h)) = s • (Mof (r (mul g (pred h))) * Mof (r (S (gi h)))) := by
          rw [hgh, (row _).2]
      _ = (s • Mof (r (mul g (pred h)))) * Mof (r (S (gi h))) := by rw [Matrix.smul_mul]
      _ = Mof (r g) * (Mof (r (pred h)) * Mof (r (S (gi h)))) := by rw [ih, Matrix.mul_assoc]
      _ = s • (Mof (r g) * Mof (r h)) := by
          rw [← (row _).2, ← hh, Matrix.mul_smul]

/-- The check of a coupling on the generators. -/
def intGenCheck {p q n : ℕ} (s : ℤ) (S : Fin k → Fin N) (rx : Fin N → MV p p) (ry : Fin N → MV q q)
    (rz : Fin N → MV n n) (c : MV (p * q) n) : Bool :=
  allF k fun j => intRow s rx ry rz c (S j)

theorem int_of_gens {p q n : ℕ} {s : ℤ} {rx : Fin N → MV p p} {ry : Fin N → MV q q} {rz : Fin N → MV n n}
    {c : MV (p * q) n} (hs : s ≠ 0) (hw : wordCheck mul e S pred gi rk = true)
    (hx : ∀ g h, s • Mof (rx (mul g h)) = Mof (rx g) * Mof (rx h))
    (hy : ∀ g h, s • Mof (ry (mul g h)) = Mof (ry g) * Mof (ry h))
    (hz : ∀ g h, s • Mof (rz (mul g h)) = Mof (rz g) * Mof (rz h))
    (h0x : eqW (rx e) (scW s oneW) = true) (h0y : eqW (ry e) (scW s oneW) = true)
    (h0z : eqW (rz e) (scW s oneW) = true) (h1 : intGenCheck s S rx ry rz c = true) (g : Fin N) :
    kr (Mof (rx g)) (Mof (ry g)) * Mof c = s • (Mof c * Mof (rz g)) := by
  have gen : ∀ j, kr (Mof (rx (S j))) (Mof (ry (S j))) * Mof c = s • (Mof c * Mof (rz (S j))) := by
    intro j
    rw [← Mof_kr, ← Mof_mm, ← Mof_mm, ← Mof_sc]; exact eqW_sound (allF_sound h1 j)
  have hss : s * s ≠ 0 := mul_ne_zero hs hs
  refine word_ind hw (P := fun h => kr (Mof (rx h)) (Mof (ry h)) * Mof c = s • (Mof c * Mof (rz h))) ?_ ?_ g
  · have ex : Mof (rx e) = s • 1 := by rw [← Mof_one, ← Mof_sc]; exact eqW_sound h0x
    have ey : Mof (ry e) = s • 1 := by rw [← Mof_one, ← Mof_sc]; exact eqW_sound h0y
    have ez : Mof (rz e) = s • 1 := by rw [← Mof_one, ← Mof_sc]; exact eqW_sound h0z
    rw [ex, ey, ez, kr_smul_smul, kr_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one,
      smul_smul]
  · intro h hne ih
    have hh : h = mul (pred h) (S (gi h)) := by
      have := ((word_facts hw e h).2.2 hne).1
      rwa [(word_facts hw h h).1, (word_facts hw (pred h) h).1] at this
    set h' := pred h
    set t := S (gi h)
    have K : (s * s) • kr (Mof (rx h)) (Mof (ry h)) = kr (Mof (rx h')) (Mof (ry h')) * kr (Mof (rx t)) (Mof (ry t)) := by
      rw [← kr_smul_smul, hh, hx, hy, kr_mul_mul]
    apply smul_cancel hss
    have hzt := hz h' t
    rw [← hh] at hzt
    calc (s * s) • (kr (Mof (rx h)) (Mof (ry h)) * Mof c)
        = kr (Mof (rx h')) (Mof (ry h')) * (kr (Mof (rx t)) (Mof (ry t)) * Mof c) := by
          rw [← Matrix.smul_mul, K, Matrix.mul_assoc]
      _ = s • ((kr (Mof (rx h')) (Mof (ry h')) * Mof c) * Mof (rz t)) := by
          rw [gen, Matrix.mul_smul, Matrix.mul_assoc]
      _ = s • s • (Mof c * (Mof (rz h') * Mof (rz t))) := by
          rw [ih, Matrix.smul_mul, Matrix.mul_assoc]
      _ = (s * s) • (s • (Mof c * Mof (rz h))) := by
          rw [← hzt, Matrix.mul_smul, smul_smul, smul_smul]

end Words

/-! ## Literals -/

/-- `c √2^b₀ √5^b₁ √r5^b₂ i^b₃` for the bits `b` of `m` (outermost bit first in `bs`). -/
def tm : List Bool → ℤ → V
  | [], c => V.n c
  | b :: bs, c => if b then V.p V.z (tm bs c) else V.p (tm bs c) V.z

/-- One term: `t m c = c √2^b₀ √5^b₁ √r5^b₂ i^b₃`, `m = b₀ + 2 b₁ + 4 b₂ + 8 b₃`. -/
def t (m : ℕ) (c : ℤ) : V := tm [m.testBit 3, m.testBit 2, m.testBit 1, m.testBit 0] c

/-- A sum of terms. -/
def ts : List (ℕ × ℤ) → V
  | [] => V.z
  | (m, c) :: l => OQ.add (t m c) (ts l)

end TabCertK5
