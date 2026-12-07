import LeanFS.RacahGauge
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic

/-!
# Kernel certificates for the coupling tables: definitions (stage B1)

The tables of `tables/lf/` hold couplings and 6-Γ in floating point. For a table whose numbers, times a scale `s`
(a power of 2), lie in `ℤ[√2, i]`, `tools/gen_lean_tab.py` writes the scaled numbers exactly and states the facts
behind the table as theorems about matrices over `Z8 = ℤ[√2][i]`; the true matrices are the scaled ones divided by
`s` (each coupling, irrep matrix and 6-Γ block carries one factor `s`).

The kernel does not evaluate Mathlib's matrices over `Z8` fast (rational or integer arithmetic through the instance
hierarchy, sums over `Finset.univ`): about 7 s for one homomorphism check of a 2 × 2 irrep, 36 s over `ℚ(√2, i)`.
So the facts are checked by reflection: `W` holds the four integer coordinates, `mmW`, `krW`, `adjW`, … compute
with plain recursion, and a check function returns a `Bool` that `decide +kernel` evaluates (about 1 s for the same
fact). The soundness lemmas carry the `Bool` back to Mathlib's matrices.

* `Z8 = QuadraticAlgebra (QuadraticAlgebra ℤ 2 0) (-1) 0`, `cj` complex conjugation, `adj` the conjugate
  transpose, `kr` the Kronecker product on flat indices (`(i, j) ↦ i * p + j`, as in `tools/lftab.py`),
  `lt`, `rt` the left tree `(B₁ ⊗ 1) B₂` of `(ab)c → d` and the right tree `(1 ⊗ B₁) B₂` of `a(bc) → d`.
* `W`, `W.ι : W → Z8` (a ring isomorphism on the operations used), matrices `MW m n`, `Mof : MW m n → Matrix`;
  `Mof_mm`, `Mof_kr`, `Mof_adj`, `Mof_sc`, `Mof_one`, `Mof_lt`, `Mof_rt`, `Mof_gauge`, `ι_trW`.
* `SixZ s L R F` : `s L = F R` (`RacahGauge.gauge`), `F Fᴴ = s² 1`, `tr (R iᴴ R j) = s⁴ d δ`.
  **`SixZ.unique`** : then `F` is the only matrix with `s L = F R`.
* `sixZ_of_check`, `rep_of_check`, `cg_of_check`, … : the `Bool` checks imply the statements.
-/

open Matrix

namespace TabCert

/-- `ℤ[√2]`. -/
abbrev Z2 := QuadraticAlgebra ℤ 2 0
/-- `ℤ[√2][i] = ℤ[√2, i]`; it contains `ℤ[ζ₈]`. -/
abbrev Z8 := QuadraticAlgebra Z2 (-1) 0

/-- Complex conjugation `i ↦ -i`. -/
def cj (z : Z8) : Z8 := ⟨z.re, -z.im⟩

/-- The conjugate transpose. -/
def adj {m n : ℕ} (M : Matrix (Fin m) (Fin n) Z8) : Matrix (Fin n) (Fin m) Z8 := fun i j => cj (M j i)

/-- The Kronecker product on flat indices: row `i * p + i'` is the pair `(i, i')`. -/
def kr {m n p q : ℕ} (A : Matrix (Fin m) (Fin n) Z8) (B : Matrix (Fin p) (Fin q) Z8) :
    Matrix (Fin (m * p)) (Fin (n * q)) Z8 :=
  fun i j => A i.divNat j.divNat * B i.modNat j.modNat

/-- The left tree `(B₁ ⊗ 1_c) B₂ : d → a ⊗ b ⊗ c` of `a ⊗ b → e`, `e ⊗ c → d`. -/
def lt {a b c e d : ℕ} (B₁ : Matrix (Fin (a * b)) (Fin e) Z8) (B₂ : Matrix (Fin (e * c)) (Fin d) Z8) :
    Matrix (Fin (a * b * c)) (Fin d) Z8 :=
  kr B₁ (1 : Matrix (Fin c) (Fin c) Z8) * B₂

/-- The right tree `(1_a ⊗ B₁) B₂ : d → a ⊗ b ⊗ c` of `b ⊗ c → f`, `a ⊗ f → d`. -/
def rt {a b c f d : ℕ} (B₁ : Matrix (Fin (b * c)) (Fin f) Z8) (B₂ : Matrix (Fin (a * f)) (Fin d) Z8) :
    Matrix (Fin (a * (b * c))) (Fin d) Z8 :=
  kr (1 : Matrix (Fin a) (Fin a) Z8) B₁ * B₂

/-- With scale `s`: `s L = F R`, `F Fᴴ = s² 1`, and `tr (R iᴴ R j) = s⁴ d δ`. For `L = s² L₀`, `R = s² R₀`,
`F = s F₀` this says that `F₀` recouples `L₀` to `R₀`, is unitary, and the `R₀` are orthonormal. -/
def SixZ {n N d : ℕ} (s : ℤ) (L R : Fin n → Matrix (Fin N) (Fin d) Z8) (F : Matrix (Fin n) (Fin n) Z8) :
    Prop :=
  (∀ i, s • L i = RacahGauge.gauge F R i) ∧ F * adj F = s ^ 2 • (1 : Matrix (Fin n) (Fin n) Z8) ∧
    ∀ i j, trace (adj (R i) * R j) = if i = j then ((s ^ 4 * d : ℤ) : Z8) else 0

/-! ## Reflection: integer coordinates -/

/-- `a + b √2 + i (c + d √2)`. -/
structure W where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
deriving DecidableEq

namespace W

def zero : W := ⟨0, 0, 0, 0⟩
def one : W := ⟨1, 0, 0, 0⟩
def add (x y : W) : W := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩
def mul (x y : W) : W :=
  ⟨x.a * y.a + 2 * x.b * y.b - x.c * y.c - 2 * x.d * y.d, x.a * y.b + x.b * y.a - x.c * y.d - x.d * y.c,
    x.a * y.c + 2 * x.b * y.d + x.c * y.a + 2 * x.d * y.b, x.a * y.d + x.b * y.c + x.c * y.b + x.d * y.a⟩
def cj (x : W) : W := ⟨x.a, x.b, -x.c, -x.d⟩
def sc (n : ℤ) (x : W) : W := ⟨n * x.a, n * x.b, n * x.c, n * x.d⟩

/-- The element of `Z8`. -/
def ι (x : W) : Z8 := ⟨⟨x.a, x.b⟩, ⟨x.c, x.d⟩⟩

theorem ι_zero : ι zero = 0 := rfl
theorem ι_one : ι one = 1 := rfl
theorem ι_add (x y : W) : ι (add x y) = ι x + ι y := rfl
theorem ι_mul (x y : W) : ι (mul x y) = ι x * ι y := by
  simp only [ι, mul, QuadraticAlgebra.mk_mul_mk]
  ext <;> simp <;> ring
theorem ι_cj (x : W) : ι (cj x) = TabCert.cj (ι x) := by
  simp only [ι, cj, TabCert.cj]; ext <;> simp
theorem ι_sc (n : ℤ) (x : W) : ι (sc n x) = n • ι x := by
  simp only [ι, sc]; ext <;> simp
theorem ι_inj {x y : W} (h : ι x = ι y) : x = y := by
  have h1 := congrArg (fun z : Z8 => z.re.re) h
  have h2 := congrArg (fun z : Z8 => z.re.im) h
  have h3 := congrArg (fun z : Z8 => z.im.re) h
  have h4 := congrArg (fun z : Z8 => z.im.im) h
  cases x; cases y; simp_all [ι]

end W

/-- `∑ i < n, f i` by recursion. -/
def sumW : (n : ℕ) → (Fin n → W) → W
  | 0, _ => W.zero
  | n + 1, f => W.add (f 0) (sumW n fun i => f i.succ)

theorem ι_sumW : ∀ (n : ℕ) (f : Fin n → W), (sumW n f).ι = ∑ i, (f i).ι
  | 0, _ => by simp [sumW, W.ι_zero]
  | n + 1, f => by rw [sumW, W.ι_add, ι_sumW n, Fin.sum_univ_succ]

/-- `∀ i < n, p i` by recursion. -/
def allF : (n : ℕ) → (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p 0 && allF n fun i => p i.succ

theorem allF_sound : ∀ {n : ℕ} {p : Fin n → Bool}, allF n p = true → ∀ i, p i = true
  | 0, _, _, i => i.elim0
  | n + 1, p, h, i => by
    simp only [allF, Bool.and_eq_true] at h
    cases i using Fin.cases with
    | zero => exact h.1
    | succ i => exact allF_sound h.2 i

/-- Matrices of integer coordinates. -/
abbrev MW (m n : ℕ) := Fin m → Fin n → W

/-- The matrix over `Z8`. -/
def Mof {m n : ℕ} (A : MW m n) : Matrix (Fin m) (Fin n) Z8 := fun i j => (A i j).ι

def eqW {m n : ℕ} (A B : MW m n) : Bool := allF m fun i => allF n fun j => decide (A i j = B i j)
def mmW {m k n : ℕ} (A : MW m k) (B : MW k n) : MW m n := fun i j => sumW k fun t => W.mul (A i t) (B t j)
def krW {m n p q : ℕ} (A : MW m n) (B : MW p q) : MW (m * p) (n * q) :=
  fun i j => W.mul (A i.divNat j.divNat) (B i.modNat j.modNat)
def adjW {m n : ℕ} (A : MW m n) : MW n m := fun i j => W.cj (A j i)
def scW {m n : ℕ} (s : ℤ) (A : MW m n) : MW m n := fun i j => W.sc s (A i j)
def addW {m n : ℕ} (A B : MW m n) : MW m n := fun i j => W.add (A i j) (B i j)
def oneW {n : ℕ} : MW n n := fun i j => if i = j then W.one else W.zero
def trW {n : ℕ} (A : MW n n) : W := sumW n fun i => A i i
def ltW {a b c e d : ℕ} (B₁ : MW (a * b) e) (B₂ : MW (e * c) d) : MW (a * b * c) d := mmW (krW B₁ oneW) B₂
def rtW {a b c f d : ℕ} (B₁ : MW (b * c) f) (B₂ : MW (a * f) d) : MW (a * (b * c)) d := mmW (krW oneW B₁) B₂
/-- `∑ j, F i j • R j`. -/
def gaugeW {n N d : ℕ} (F : MW n n) (R : Fin n → MW N d) (i : Fin n) : MW N d :=
  fun p q => sumW n fun j => W.mul (F i j) (R j p q)

theorem eqW_sound {m n : ℕ} {A B : MW m n} (h : eqW A B = true) : A = B := by
  funext i j
  exact of_decide_eq_true (allF_sound (allF_sound h i) j)

theorem Mof_eq {m n : ℕ} {A B : MW m n} (h : eqW A B = true) : Mof A = Mof B := by rw [eqW_sound h]

theorem Mof_mm {m k n : ℕ} (A : MW m k) (B : MW k n) : Mof (mmW A B) = Mof A * Mof B := by
  funext i j; simp only [Mof, mmW, Matrix.mul_apply, ι_sumW, W.ι_mul]

theorem Mof_kr {m n p q : ℕ} (A : MW m n) (B : MW p q) : Mof (krW A B) = kr (Mof A) (Mof B) := by
  funext i j; simp only [Mof, krW, kr, W.ι_mul]

theorem Mof_adj {m n : ℕ} (A : MW m n) : Mof (adjW A) = adj (Mof A) := by
  funext i j; simp only [Mof, adjW, adj, W.ι_cj]

theorem Mof_sc {m n : ℕ} (s : ℤ) (A : MW m n) : Mof (scW s A) = s • Mof A := by
  funext i j; simp only [Mof, scW, W.ι_sc, Matrix.smul_apply]

theorem Mof_add {m n : ℕ} (A B : MW m n) : Mof (addW A B) = Mof A + Mof B := by
  funext i j; simp only [Mof, addW, W.ι_add, Matrix.add_apply]

theorem Mof_one {n : ℕ} : Mof (oneW : MW n n) = 1 := by
  funext i j; simp only [Mof, oneW, Matrix.one_apply]; split_ifs <;> rfl

theorem ι_trW {n : ℕ} (A : MW n n) : (trW A).ι = trace (Mof A) := by
  simp only [trW, ι_sumW, Matrix.trace, Matrix.diag, Mof]

theorem Mof_lt {a b c e d : ℕ} (B₁ : MW (a * b) e) (B₂ : MW (e * c) d) :
    Mof (ltW (c := c) B₁ B₂) = lt (Mof B₁) (Mof B₂) := by
  simp only [ltW, lt, Mof_mm, Mof_kr, Mof_one]

theorem Mof_rt {a b c f d : ℕ} (B₁ : MW (b * c) f) (B₂ : MW (a * f) d) :
    Mof (rtW (a := a) B₁ B₂) = rt (Mof B₁) (Mof B₂) := by
  simp only [rtW, rt, Mof_mm, Mof_kr, Mof_one]

theorem Mof_gauge {n N d : ℕ} (F : MW n n) (R : Fin n → MW N d) (i : Fin n) :
    Mof (gaugeW F R i) = RacahGauge.gauge (Mof F) (fun j => Mof (R j)) i := by
  funext p q
  simp only [Mof, gaugeW, RacahGauge.gauge, ι_sumW, W.ι_mul, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]

/-! ## Checks and their soundness -/

/-- The irrep `r` (scale `s`) is a homomorphism on `mul` and unitary. -/
def repCheck {N n : ℕ} (s : ℤ) (mul : Fin N → Fin N → Fin N) (r : Fin N → MW n n) : Bool :=
  allF N fun g => allF N fun h =>
    eqW (scW s (r (mul g h))) (mmW (r g) (r h)) && eqW (mmW (r g) (adjW (r g))) (scW (s ^ 2) oneW)

theorem rep_of_check {N n : ℕ} {s : ℤ} {mul : Fin N → Fin N → Fin N} {r : Fin N → MW n n}
    (h : repCheck s mul r = true) (g g' : Fin N) :
    s • Mof (r (mul g g')) = Mof (r g) * Mof (r g') ∧ Mof (r g) * adj (Mof (r g)) = s ^ 2 • 1 := by
  have h' := allF_sound (allF_sound h g) g'
  rw [Bool.and_eq_true] at h'
  refine ⟨?_, ?_⟩
  · rw [← Mof_sc, ← Mof_mm]; exact Mof_eq h'.1
  · rw [← Mof_adj, ← Mof_mm, ← Mof_one, ← Mof_sc]; exact Mof_eq h'.2

/-- The coupling `c` (scale `s`) intertwines `rx ⊗ ry` with `rz`. -/
def intCheck {N p q n : ℕ} (s : ℤ) (rx : Fin N → MW p p) (ry : Fin N → MW q q) (rz : Fin N → MW n n)
    (c : MW (p * q) n) : Bool :=
  allF N fun g => eqW (mmW (krW (rx g) (ry g)) c) (scW s (mmW c (rz g)))

theorem int_of_check {N p q n : ℕ} {s : ℤ} {rx : Fin N → MW p p} {ry : Fin N → MW q q}
    {rz : Fin N → MW n n} {c : MW (p * q) n} (h : intCheck s rx ry rz c = true) (g : Fin N) :
    kr (Mof (rx g)) (Mof (ry g)) * Mof c = s • (Mof c * Mof (rz g)) := by
  rw [← Mof_kr, ← Mof_mm, ← Mof_mm, ← Mof_sc]; exact Mof_eq (allF_sound h g)

/-- `Aᴴ B = t 1`. -/
theorem adj_mul_of_check {m n : ℕ} {A B : MW m n} {t : ℤ} (h : eqW (mmW (adjW A) B) (scW t oneW) = true) :
    adj (Mof A) * Mof B = t • 1 := by
  rw [← Mof_adj, ← Mof_mm, ← Mof_one, ← Mof_sc]; exact Mof_eq h

/-- The check of `SixZ`. -/
def sixCheck {n N d : ℕ} (s : ℤ) (L R : Fin n → MW N d) (F : MW n n) : Bool :=
  allF n (fun i => eqW (scW s (L i)) (gaugeW F R i)) && eqW (mmW F (adjW F)) (scW (s ^ 2) oneW) &&
    allF n fun i => allF n fun j =>
      decide (trW (mmW (adjW (R i)) (R j)) = if i = j then W.sc (s ^ 4 * d) W.one else W.zero)

theorem sixZ_of_check {n N d : ℕ} {s : ℤ} {L R : Fin n → MW N d} {F : MW n n}
    (h : sixCheck s L R F = true) : SixZ s (fun i => Mof (L i)) (fun i => Mof (R i)) (Mof F) := by
  simp only [sixCheck, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun i => ?_, ?_, fun i j => ?_⟩
  · rw [← Mof_sc, ← Mof_gauge]; exact Mof_eq (allF_sound h1 i)
  · rw [← Mof_adj, ← Mof_mm, ← Mof_one, ← Mof_sc]; exact Mof_eq h2
  · have e := congrArg W.ι (of_decide_eq_true (allF_sound (allF_sound h3 i) j))
    rw [ι_trW, Mof_mm, Mof_adj] at e
    rw [e]
    split_ifs
    · rw [W.ι_sc, W.ι_one, zsmul_eq_mul, mul_one]
    · rfl

/-- The characters (scaled) are orthogonal with norm `t`. -/
def chiCheck {N k : ℕ} (t : ℤ) (chi : Fin k → Fin N → W) : Bool :=
  allF k fun x => allF k fun y =>
    decide (sumW N (fun g => W.mul (chi x g) (W.cj (chi y g))) = if x = y then W.sc t W.one else W.zero)

theorem chi_of_check {N k : ℕ} {t : ℤ} {chi : Fin k → Fin N → W} (h : chiCheck t chi = true) (x y : Fin k) :
    ∑ g, (chi x g).ι * cj (chi y g).ι = if x = y then (t : Z8) else 0 := by
  have e := congrArg W.ι (of_decide_eq_true (allF_sound (allF_sound h x) y))
  simp only [ι_sumW, W.ι_mul, W.ι_cj] at e
  rw [e]
  split_ifs
  · rw [W.ι_sc, W.ι_one, zsmul_eq_mul, mul_one]
  · rfl

theorem allF_of_forall : ∀ {n : ℕ} {p : Fin n → Bool}, (∀ i, p i = true) → allF n p = true
  | 0, _, _ => rfl
  | n + 1, p, h => by
    simp only [allF, Bool.and_eq_true]
    exact ⟨h 0, allF_of_forall fun i => h i.succ⟩

theorem eqW_self {m n : ℕ} (A : MW m n) : eqW A A = true :=
  allF_of_forall fun _ => allF_of_forall fun _ => decide_eq_true rfl

theorem Mof_inj {m n : ℕ} {A B : MW m n} (h : Mof A = Mof B) : A = B := by
  funext i j; exact W.ι_inj (congrFun (congrFun h i) j)

/-- The irrep `r` separates the elements. -/
def faithCheck {N n : ℕ} (r : Fin N → MW n n) : Bool :=
  allF N fun g => allF N fun h => !eqW (r g) (r h) || decide (g = h)

theorem faith_of_check {N n : ℕ} {r : Fin N → MW n n} (h : faithCheck r = true) (g g' : Fin N)
    (e : Mof (r g) = Mof (r g')) : g = g' := by
  have h' := allF_sound (allF_sound h g) g'
  rw [Mof_inj e, eqW_self] at h'
  simpa using h'

/-! ## The 6-Γ is determined -/

/-- `Z8` has no `ℤ`-torsion: a nonzero integer cancels. -/
theorem cancel_int {x y : Z8} {t : ℤ} (ht : t ≠ 0) (h : x * t = y * t) : x = y := by
  have e1 := congrArg (fun z : Z8 => z.re.re) h
  have e2 := congrArg (fun z : Z8 => z.re.im) h
  have e3 := congrArg (fun z : Z8 => z.im.re) h
  have e4 := congrArg (fun z : Z8 => z.im.im) h
  simp at e1 e2 e3 e4
  ext <;> simp_all

/-- The pairing with an orthogonal family picks out the coefficient. -/
theorem trace_gauge {n N d : ℕ} {R : Fin n → Matrix (Fin N) (Fin d) Z8} {t : Z8}
    (hR : ∀ i j, trace (adj (R i) * R j) = if i = j then t else 0)
    (G : Matrix (Fin n) (Fin n) Z8) (i j : Fin n) :
    trace (adj (R j) * RacahGauge.gauge G R i) = G i j * t := by
  simp only [RacahGauge.gauge, Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul, hR,
    smul_eq_mul, mul_ite, mul_zero]
  simp [Finset.sum_ite_eq]

/-- **The 6-Γ is determined**: with orthogonal right trees, `F` is the only matrix with `s L = F R`. -/
theorem SixZ.unique {n N d : ℕ} {s : ℤ} {L R : Fin n → Matrix (Fin N) (Fin d) Z8}
    {F F' : Matrix (Fin n) (Fin n) Z8} (hs : s ≠ 0) (hd : d ≠ 0) (h : SixZ s L R F)
    (h' : ∀ i, s • L i = RacahGauge.gauge F' R i) : F' = F := by
  obtain ⟨hL, -, hR⟩ := h
  have ht : s ^ 4 * (d : ℤ) ≠ 0 := mul_ne_zero (pow_ne_zero 4 hs) (by exact_mod_cast hd)
  refine Matrix.ext fun i j => ?_
  have e1 := trace_gauge hR F i j
  have e2 := trace_gauge hR F' i j
  rw [← hL] at e1
  rw [← h'] at e2
  exact cancel_int ht (by push_cast at e1 e2 ⊢; exact e2.symm.trans e1)

end TabCert
