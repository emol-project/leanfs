import LeanFS.TabSys
import LeanFS.TabLin

/-!
# A system of couplings from the certificates of a group table (hexpr R19 (c), the bridge)

The certificates of `LeanFSTables` hold a group table over `ℤ[√2, √3, √5, i]`: the multiplication table, the irreps and
the couplings times a scale `s`. This file turns them into the data of `TabSys.Table` (or `TabSys.MTable`, with
multiplicity) over `ℂ`, so that `Table.sys` (or `MTable.msys`) applies:
* `QIrr` : the irreps as the certificates hold them (`r x g` times `s`); `QIrr.Facts` : what the certificates prove
  (the homomorphism, unitary, and a faithful family of irreps, `rep_<x>`, `faithful`) and the checks the kernel runs
  (`oneCheck`, `invCheck`, `idCheck`, `realCheck`, `burnCheck`, `chiCheckQ`); `QIrr.toIrr` : the irreps over `ℂ`,
  `s⁻¹ r`. The lemmas `cg_of`, `cgReal_of`, `iso_of` turn the facts of one coupling matrix into those over `ℂ`.
* `QTab` : a table without multiplicity (`c x y z` times `s`, flat indices `i * d y + j`); `QTab.Facts` adds the
  couplings (they intertwine, `kr (r x) (r y) c = s c (r z)`, `cg_<x>_<y>_<z>`) and the checks `cgRealCheck`,
  `isoCheck`, `labCheck`, `dimCheck`. The direction `Table.cg` needs, `ρ_z cᴴ = cᴴ (ρ_x ⊗ ρ_y)`, follows from the
  certified one at `g⁻¹` (`cg_of`), so it is not checked again. **`QTab.toTable`**, **`QTab.sys`** : the `Sys`.
* `MQTab` : a table **with multiplicity** (`m x y z` copies, the copy `k` is `c x y z k`); `MQTab.Facts` : every copy
  intertwines (`cg_<x>_<y>_<z>`, one conjunct per copy), and the checks `cgRealCheck`, `isoCheck` (the copies are
  orthogonal with the norms `nu`: `c_kᴴ c_l = δ_kl nu_k`), `nuCheck` (`nu_k nw_k` is an integer `≠ 0`), `dimCheck`. **`MQTab.toMTable`**, **`MQTab.msys`** : the `MSys`.
-/

open TabCertQ TabLin Matrix ComplexConjugate

namespace TabSys

/-- The irreps of a group table over `ℤ[√2, √3, √5, i]`, times the scale `s`. -/
structure QIrr where
  N : ℕ
  mul : Fin N → Fin N → Fin N
  e : Fin N
  inv : Fin N → Fin N
  n : ℕ
  d : Fin n → ℕ
  s : ℤ
  r : ∀ x, Fin N → MV (d x) (d x)

/-- The data of a group table without multiplicity, times the scale `s`. -/
structure QTab extends QIrr where
  m : Fin n → Fin n → Fin n → Bool
  c : ∀ x y z, MV (d x * d y) (d z)
  o : Fin n

/-- The data of a group table **with multiplicity**, times the scale `s`: the copy `k < m x y z` of `z` in `x ⊗ y`
is `c x y z k`. -/
structure MQTab extends QIrr where
  m : Fin n → Fin n → Fin n → ℕ
  c : ∀ x y z, ℕ → MV (d x * d y) (d z)
  /-- The norm of a copy, times `s²`: `c_kᴴ c_k = nu k`. -/
  nu : Fin n → Fin n → Fin n → ℕ → V
  /-- A witness that `nu k ≠ 0`: `nu k * nw k = nN k`, an integer `≠ 0` (a product of conjugates). -/
  nw : Fin n → Fin n → Fin n → ℕ → V
  nN : Fin n → Fin n → Fin n → ℕ → ℤ

/-- The certified intertwining of a coupling, `kr A B c = s (c Z)` (`cg_<x>_<y>_<z>` of the certificates). A structure,
so that the elaborator matches a certificate against it argument by argument instead of unfolding `•` down to the
entries of the matrices. -/
structure QTab.CGP {a b k : ℕ} (A : Matrix (Fin a) (Fin a) Zq) (B : Matrix (Fin b) (Fin b) Zq)
    (Cm : Matrix (Fin (a * b)) (Fin k) Zq) (Z : Matrix (Fin k) (Fin k) Zq) (s : ℤ) : Prop where
  eq : kr A B * Cm = s • (Cm * Z)

namespace QIrr

/-! ### Generic lemmas -/

lemma and_l {a b : Bool} (h : (a && b) = true) : a = true := by simp_all
lemma and_r {a b : Bool} (h : (a && b) = true) : b = true := by simp_all
lemma or_r {a b : Bool} (h : (!a || b) = true) (ha : a = true) : b = true := by simp_all

lemma C_sc {m n : ℕ} (t : ℤ) (A : MV m n) : C (scW t A) = (t : ℂ) • C A := by
  ext i j
  simp only [C, Mof_sc, Matrix.map_apply, Matrix.smul_apply, zsmul_eq_mul, map_mul, map_intCast, smul_eq_mul]

lemma C_real {v : V} (h : OQ.eq (cjV v) v = true) : conj (emb (dq v)) = emb (dq v) := by
  rw [← emb_cj, ← dq_cj, dq_eq.1 h]

lemma conj_sinv (s : ℤ) (z : ℂ) : conj ((s : ℂ)⁻¹ * z) = (s : ℂ)⁻¹ * conj z := by
  rw [map_mul, map_inv₀, map_intCast]

lemma emb_trace {k : ℕ} (A : MV k k) : emb (trace (Mof A)) = trace (C A) := by
  simp only [Matrix.trace, map_sum, C, Matrix.diag_apply, Matrix.map_apply]

lemma mul_sub {l m n o : Type*} [Fintype m] (A : Matrix l m ℂ) (M : Matrix m n ℂ) (e : o ≃ n) :
    A * M.submatrix id e = (A * M).submatrix id e := by
  ext i j; simp [Matrix.mul_apply]

lemma kron_kc {m n p q : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (B : Matrix (Fin p) (Fin q) ℂ) :
    kronecker A B = (kc A B).submatrix finProdFinEquiv finProdFinEquiv := by
  rw [kc_eq, Matrix.submatrix_submatrix, Equiv.symm_comp_self, Equiv.symm_comp_self, Matrix.submatrix_id_id]
  rfl

lemma star_sinv (s : ℤ) : star ((s : ℂ)⁻¹) = (s : ℂ)⁻¹ := by
  change conj ((s : ℂ)⁻¹) = _
  rw [map_inv₀, map_intCast]

lemma kc_H {m n p q : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (B : Matrix (Fin p) (Fin q) ℂ) :
    (kc A B)ᴴ = kc Aᴴ Bᴴ := by
  ext i j
  simp only [kc, Matrix.conjTranspose_apply, star_mul']

variable (Q : QIrr)

/-! ### The checks -/

def oneCheck : Bool := allF Q.N fun g => decide (Q.mul Q.e g = g)
def invCheck : Bool := allF Q.N fun g => decide (Q.mul (Q.inv g) g = Q.e)
def idCheck : Bool := allF Q.n fun x => eqW (Q.r x Q.e) (scW Q.s oneW)
def realCheck : Bool := allF Q.n fun x => allF Q.N fun g => allF (Q.d x) fun i => allF (Q.d x) fun j =>
  OQ.eq (cjV (Q.r x g i j)) (Q.r x g i j)

/-- The matrix unit. -/
def unitW {k : ℕ} (i j : Fin k) : MV k k := fun a b => if a = i ∧ b = j then OQ.lit 1 else V.z

/-- `∑_g conj(r(g)_ij) r(g)`. -/
def burnW (x : Fin Q.n) (i j : Fin (Q.d x)) : MV (Q.d x) (Q.d x) := fun a b =>
  sumV Q.N fun g => OQ.mul (cjV (Q.r x g i j)) (Q.r x g a b)

/-- Burnside for one row `i` of the irrep `x`: `d ∑_g conj(r(g)_ij) r(g) = N s² E_ij` for all `j`. -/
def burnRow (x : Fin Q.n) (i : Fin (Q.d x)) : Bool := allF (Q.d x) fun j =>
  eqW (scW (Q.d x) (Q.burnW x i j)) (scW (Q.N * Q.s ^ 2) (unitW i j))

/-- Burnside: `d ∑_g conj(r(g)_ij) r(g) = N s² E_ij`. -/
def burnCheck : Bool := allF Q.n fun x => allF (Q.d x) fun i => Q.burnRow x i

def chiCheckQ : Bool := chiCheck (Q.N * Q.s ^ 2) fun x g => trW (Q.r x g)

/-- What the certificates prove and the kernel checks, for complex irreps. -/
structure CFacts : Prop where
  s_ne : Q.s ≠ 0
  hom : ∀ x g h, Q.s • Mof (Q.r x (Q.mul g h)) = Mof (Q.r x g) * Mof (Q.r x h)
  faith : ∀ g h, (∀ x, Mof (Q.r x g) = Mof (Q.r x h)) → g = h
  one : Q.oneCheck = true
  inv : Q.invCheck = true
  id : Q.idCheck = true
  burn : Q.burnCheck = true
  chi : Q.chiCheckQ = true
  unit : ∀ x g, Mof (Q.r x g) * adj (Mof (Q.r x g)) = Q.s ^ 2 • 1

/-- What the certificates prove and the kernel checks, for real irreps. -/
structure Facts : Prop extends Q.CFacts where
  real : Q.realCheck = true

variable {Q}

/-! ### Over `ℂ` -/

/-- The irreps over `ℂ`. -/
noncomputable def ρC (Q : QIrr) (x : Fin Q.n) (g : Fin Q.N) : Matrix (Fin (Q.d x)) (Fin (Q.d x)) ℂ :=
  (Q.s : ℂ)⁻¹ • C (Q.r x g)

/-- A coupling matrix over `ℂ`, on the pairs `(i, j)`. -/
noncomputable def CCof (Q : QIrr) {x y z : Fin Q.n} (c : MV (Q.d x * Q.d y) (Q.d z)) :
    Matrix (Fin (Q.d x) × Fin (Q.d y)) (Fin (Q.d z)) ℂ :=
  ((Q.s : ℂ)⁻¹ • C c).submatrix finProdFinEquiv id

lemma N_ne (Q : QIrr) : (Q.N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fin.pos Q.e).ne'

lemma trace_ρC (x : Fin Q.n) (g : Fin Q.N) :
    trace (ρC Q x g) = (Q.s : ℂ)⁻¹ * emb (dq (trW (Q.r x g))) := by
  rw [ρC, Matrix.trace_smul, dq_trW, emb_trace, smul_eq_mul]

lemma CCof_H {x y z : Fin Q.n} (c : MV (Q.d x * Q.d y) (Q.d z)) :
    (CCof Q c)ᴴ = ((Q.s : ℂ)⁻¹ • (C c)ᴴ).submatrix id finProdFinEquiv := by
  rw [CCof, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_smul, star_sinv]

variable (h : Q.CFacts)
include h

lemma s_ne' : (Q.s : ℂ) ≠ 0 := Int.cast_ne_zero.2 h.s_ne

lemma C_hom (x : Fin Q.n) (g k : Fin Q.N) : (Q.s : ℂ) • C (Q.r x (Q.mul g k)) = C (Q.r x g) * C (Q.r x k) := by
  have e := congrArg (fun M => M.map emb) (h.hom x g k)
  rw [Matrix.map_mul] at e
  change _ = (Mof (Q.r x g)).map emb * (Mof (Q.r x k)).map emb
  rw [← e]
  ext i j
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  rw [zsmul_eq_mul, map_mul, map_intCast]
  rfl

lemma ρC_mul (x : Fin Q.n) (g k : Fin Q.N) : ρC Q x (Q.mul g k) = ρC Q x g * ρC Q x k := by
  have e := C_hom h x g k
  have e' : C (Q.r x (Q.mul g k)) = (Q.s : ℂ)⁻¹ • (C (Q.r x g) * C (Q.r x k)) := by
    rw [← e, smul_smul, inv_mul_cancel₀ (s_ne' h), one_smul]
  simp only [ρC, e', Matrix.smul_mul, Matrix.mul_smul, smul_smul]

lemma ρC_one (x : Fin Q.n) : ρC Q x Q.e = 1 := by
  have e := C_eq (allF_sound h.id x)
  rw [C_one] at e
  rw [ρC, e, smul_smul, inv_mul_cancel₀ (s_ne' h), one_smul]

lemma assoc (a b c : Fin Q.N) : Q.mul (Q.mul a b) c = Q.mul a (Q.mul b c) := by
  apply h.faith
  intro x
  have hs : Q.s * Q.s ≠ 0 := mul_ne_zero h.s_ne h.s_ne
  apply smul_cancel hs
  rw [mul_smul, mul_smul, h.hom x (Q.mul a b) c, ← smul_mul_assoc, h.hom x a b, h.hom x a (Q.mul b c),
    ← Matrix.mul_smul, h.hom x b c, Matrix.mul_assoc]

lemma burn_C (x : Fin Q.n) (i j : Fin (Q.d x)) :
    (Q.d x : ℂ) • (∑ g, conj (C (Q.r x g) i j) • C (Q.r x g)) = ((Q.N : ℂ) * (Q.s : ℂ) ^ 2) • Matrix.single i j 1 := by
  have e := C_eq (allF_sound (allF_sound (allF_sound h.burn x) i) j)
  rw [C_sc, C_sc] at e
  have hb : C (Q.burnW x i j) = ∑ g, conj (C (Q.r x g) i j) • C (Q.r x g) := by
    ext a b
    simp only [C, Matrix.map_apply, Mof, burnW, dq_sumV, dq_mul, dq_cj, map_sum, map_mul, emb_cj,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hu : C (unitW i j : MV (Q.d x) (Q.d x)) = Matrix.single i j 1 := by
    ext a b
    simp only [C, Matrix.map_apply, Mof, unitW, Matrix.single_apply]
    split_ifs with h1 h2 h2
    · rw [dq_lit, map_intCast]; simp
    · exact absurd ⟨h1.1.symm, h1.2.symm⟩ h2
    · exact absurd ⟨h2.1.symm, h2.2.symm⟩ h1
    · rw [dq_z, map_zero]
  rw [hb, hu] at e
  push_cast at e
  exact e

lemma burn_ex (x : Fin Q.n) (i j : Fin (Q.d x)) :
    ∃ c : Fin Q.N → ℂ, ∑ g, c g • ρC Q x g = Matrix.single i j 1 := by
  have hs := s_ne' h
  have hN := N_ne Q
  refine ⟨fun g => ((Q.d x : ℂ) * (Q.s : ℂ) / ((Q.N : ℂ) * (Q.s : ℂ) ^ 2)) * conj (C (Q.r x g) i j), ?_⟩
  have key : ∑ g, (((Q.d x : ℂ) * (Q.s : ℂ) / ((Q.N : ℂ) * (Q.s : ℂ) ^ 2)) * conj (C (Q.r x g) i j)) • ρC Q x g =
      ((Q.N : ℂ) * (Q.s : ℂ) ^ 2)⁻¹ • ((Q.d x : ℂ) • ∑ g, conj (C (Q.r x g) i j) • C (Q.r x g)) := by
    simp only [ρC, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun g _ => ?_
    congr 1
    field_simp
  rw [key, burn_C h, smul_smul, inv_mul_cancel₀ (mul_ne_zero hN (pow_ne_zero _ hs)), one_smul]

lemma chi_C (x y : Fin Q.n) :
    ∑ g, trace (ρC Q x g) * conj (trace (ρC Q y g)) = if x = y then (Q.N : ℂ) else 0 := by
  have hs := s_ne' h
  have hg : ∀ g, trace (ρC Q x g) * conj (trace (ρC Q y g)) =
      ((Q.s : ℂ) ^ 2)⁻¹ * (emb (dq (trW (Q.r x g))) * conj (emb (dq (trW (Q.r y g))))) := fun g => by
    rw [trace_ρC, trace_ρC, conj_sinv]
    field_simp
  rw [Finset.sum_congr rfl fun g _ => hg g, ← Finset.mul_sum]
  have e : (∑ g, emb (dq (trW (Q.r x g))) * conj (emb (dq (trW (Q.r y g))))) =
      emb (if x = y then ((Q.N * Q.s ^ 2 : ℤ) : Zq) else 0) := by
    rw [← chi_of_check h.chi x y]
    simp only [map_sum, map_mul, emb_cj]
  rw [e]
  split_ifs
  · rw [map_intCast]
    push_cast
    field_simp
  · rw [map_zero, mul_zero]

lemma unit_C (x : Fin Q.n) (g : Fin Q.N) : ρC Q x g * (ρC Q x g)ᴴ = 1 := by
  have hs := s_ne' h
  have e : Mof (mmW (Q.r x g) (adjW (Q.r x g))) = Mof (scW (Q.s ^ 2) (oneW : MV (Q.d x) (Q.d x))) := by
    rw [Mof_mm, Mof_adj, Mof_sc, Mof_one]; exact h.unit x g
  have e2 : C (mmW (Q.r x g) (adjW (Q.r x g))) = C (scW (Q.s ^ 2) (oneW : MV (Q.d x) (Q.d x))) := by
    rw [C, e, C]
  rw [C_mm, C_adj, C_one] at e2
  rw [ρC, Matrix.conjTranspose_smul, star_sinv, Matrix.smul_mul, Matrix.mul_smul, smul_smul, e2, smul_smul]
  push_cast
  rw [show (Q.s : ℂ)⁻¹ * (Q.s : ℂ)⁻¹ * (Q.s : ℂ) ^ 2 = 1 by field_simp, one_smul]

lemma inv_mul (g : Fin Q.N) : Q.mul (Q.inv g) g = Q.e := of_decide_eq_true (allF_sound h.inv g)

lemma ρC_inv (x : Fin Q.n) (g : Fin Q.N) : ρC Q x (Q.inv g) = (ρC Q x g)ᴴ := by
  have e : ρC Q x (Q.inv g) * ρC Q x g = 1 := by rw [← ρC_mul h, inv_mul h, ρC_one h]
  calc ρC Q x (Q.inv g) = ρC Q x (Q.inv g) * (ρC Q x g * (ρC Q x g)ᴴ) := by rw [unit_C h, Matrix.mul_one]
    _ = (ρC Q x g)ᴴ := by rw [← Matrix.mul_assoc, e, Matrix.one_mul]

/-- **The complex irreps over `ℂ`**, given that the dimensions are positive. -/
noncomputable def toCIrr (hd : ∀ x, 0 < Q.d x) : CIrr where
  N := Q.N
  mul := Q.mul
  e := Q.e
  n := Q.n
  d := Q.d
  ρ := ρC Q
  hom := ρC_mul h
  one := ρC_one h
  assoc := assoc h
  one_mul a := of_decide_eq_true (allF_sound h.one a)
  inv g := ⟨Q.inv g, of_decide_eq_true (allF_sound h.inv g)⟩
  burn := burn_ex h
  chi := chi_C h
  d_pos := hd

/-! ### One coupling matrix -/

/-- The certified intertwining over `ℂ`: `(ρ_x ⊗ ρ_y) c = c ρ_z`. -/
lemma cgF_of {x y z : Fin Q.n} (c : MV (Q.d x * Q.d y) (Q.d z))
    (hc : ∀ g, QTab.CGP (Mof (Q.r x g)) (Mof (Q.r y g)) (Mof c) (Mof (Q.r z g)) Q.s) (g : Fin Q.N) :
    kc (ρC Q x g) (ρC Q y g) * ((Q.s : ℂ)⁻¹ • C c) = ((Q.s : ℂ)⁻¹ • C c) * ρC Q z g := by
  have hs := s_ne' h
  have e : Mof (mmW (krW (Q.r x g) (Q.r y g)) c) = Mof (scW Q.s (mmW c (Q.r z g))) := by
    rw [Mof_mm, Mof_kr, Mof_sc, Mof_mm]; exact (hc g).eq
  have e2 : C (mmW (krW (Q.r x g) (Q.r y g)) c) = C (scW Q.s (mmW c (Q.r z g))) := by
    rw [C, e, C]
  rw [C_mm, C_kr, C_sc, C_mm] at e2
  simp only [ρC, kc_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, e2]
  congr 1
  field_simp

/-- The direction the tables over `ℂ` need, from the certified one at `g⁻¹`: `ρ_z cᴴ = cᴴ (ρ_x ⊗ ρ_y)`. -/
lemma cg_of {x y z : Fin Q.n} (c : MV (Q.d x * Q.d y) (Q.d z))
    (hc : ∀ g, QTab.CGP (Mof (Q.r x g)) (Mof (Q.r y g)) (Mof c) (Mof (Q.r z g)) Q.s) (g : Fin Q.N) :
    ρC Q z g * (CCof Q c)ᴴ = (CCof Q c)ᴴ * kronecker (ρC Q x g) (ρC Q y g) := by
  have e := congrArg Matrix.conjTranspose (cgF_of h c hc (Q.inv g))
  simp only [ρC_inv h, Matrix.conjTranspose_mul, kc_H, Matrix.conjTranspose_conjTranspose] at e
  rw [Matrix.conjTranspose_smul, star_sinv] at e
  rw [CCof_H, mul_sub, kron_kc, Matrix.submatrix_mul_equiv]
  congr 1
  exact e.symm

omit h in
lemma cgReal_of {x y z : Fin Q.n} (c : MV (Q.d x * Q.d y) (Q.d z))
    (hr : ∀ i k, OQ.eq (cjV (c i k)) (c i k) = true) (i : Fin (Q.d x) × Fin (Q.d y)) (k : Fin (Q.d z)) :
    conj (CCof Q c i k) = CCof Q c i k := by
  simp only [CCof, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, id]
  rw [conj_sinv]
  exact congrArg _ (C_real (hr _ k))

/-- From the check `aᴴ b = t 1` (times `s²`). -/
lemma iso_of {x y z : Fin Q.n} (a b : MV (Q.d x * Q.d y) (Q.d z)) (t : ℤ)
    (hi : eqW (mmW (adjW a) b) (scW t oneW) = true) :
    (CCof Q a)ᴴ * CCof Q b = ((t : ℂ) * ((Q.s : ℂ) ^ 2)⁻¹) • 1 := by
  have hs := s_ne' h
  have e := C_eq hi
  rw [C_mm, C_adj, C_one] at e
  rw [CCof_H, CCof, Matrix.submatrix_mul_equiv, Matrix.smul_mul, Matrix.mul_smul, smul_smul, e, smul_smul]
  have : (Q.s : ℂ)⁻¹ * (Q.s : ℂ)⁻¹ * (t : ℂ) = (t : ℂ) * ((Q.s : ℂ) ^ 2)⁻¹ := by field_simp
  rw [this]
  rfl

end QIrr

namespace QIrr

open QIrr

variable {Q : QIrr}

lemma real_C (h : Q.Facts) (x : Fin Q.n) (g : Fin Q.N) (i j : Fin (Q.d x)) :
    conj (ρC Q x g i j) = ρC Q x g i j := by
  simp only [ρC, Matrix.smul_apply, smul_eq_mul]
  rw [conj_sinv]
  exact congrArg _ (C_real (allF_sound (allF_sound (allF_sound (allF_sound h.real x) g) i) j))

/-- **The real irreps over `ℂ`**, given that the dimensions are positive. -/
noncomputable def toIrr (h : Q.Facts) (hd : ∀ x, 0 < Q.d x) : Irr :=
  { toCIrr h.toCFacts hd with real := real_C h }

end QIrr

namespace QTab

open QIrr

variable (Q : QTab)

/-! ### The checks of the couplings -/

def cgRealCheck : Bool := allF Q.n fun x => allF Q.n fun y => allF Q.n fun z =>
  allF (Q.d x * Q.d y) fun i => allF (Q.d z) fun k => OQ.eq (cjV (Q.c x y z i k)) (Q.c x y z i k)

def isoCheck : Bool := allF Q.n fun x => allF Q.n fun y => allF Q.n fun z => !Q.m x y z ||
  eqW (mmW (adjW (Q.c x y z)) (Q.c x y z)) (scW (Q.s ^ 2) oneW)

def labCheck : Bool := allF Q.n fun x => allF Q.n fun y => Q.m x x Q.o && (!Q.m x y Q.o || decide (x = y))

def dimCheck : Bool := allF Q.n fun x => decide (0 < Q.d x) && allF Q.n fun y =>
  decide (∑ z ∈ Finset.univ.filter (fun z => Q.m x y z = true), Q.d z = Q.d x * Q.d y)

/-- What the certificates prove and the kernel checks. -/
structure Facts : Prop extends QIrr.Facts Q.toQIrr where
  cg : ∀ x y z, Q.m x y z = true → ∀ g, CGP (Mof (Q.r x g)) (Mof (Q.r y g)) (Mof (Q.c x y z)) (Mof (Q.r z g)) Q.s
  cgReal : Q.cgRealCheck = true
  iso : Q.isoCheck = true
  lab : Q.labCheck = true
  dim : Q.dimCheck = true

variable {Q}

/-- The couplings over `ℂ`, on the pairs `(i, j)`. -/
noncomputable def CC (Q : QTab) (x y z : Fin Q.n) : Matrix (Fin (Q.d x) × Fin (Q.d y)) (Fin (Q.d z)) ℂ :=
  CCof Q.toQIrr (Q.c x y z)

variable (h : Q.Facts)
include h

lemma iso_C (x y z : Fin Q.n) (hm : Q.m x y z = true) : (CC Q x y z)ᴴ * CC Q x y z = 1 := by
  have hs := s_ne' h.toFacts.toCFacts
  rw [CC, iso_of h.toFacts.toCFacts _ _ _ (or_r (allF_sound (allF_sound (allF_sound h.iso x) y) z) hm)]
  push_cast
  rw [mul_inv_cancel₀ (pow_ne_zero _ hs), one_smul]

/-- **The table over `ℂ`.** -/
noncomputable def toTable : Table :=
  { QIrr.toIrr h.toFacts (fun x => of_decide_eq_true (and_l (allF_sound h.dim x))) with
    m := Q.m
    C := CC Q
    o := Q.o
    cg := fun x y z hm g => cg_of h.toFacts.toCFacts (Q.c x y z) (h.cg x y z hm) g
    cg_real := fun x y z => cgReal_of (Q.c x y z)
      (fun i k => allF_sound (allF_sound (allF_sound (allF_sound (allF_sound h.cgReal x) y) z) i) k)
    cg_iso := iso_C h
    dim := fun x y => of_decide_eq_true (allF_sound (and_r (allF_sound h.dim x)) y)
    lab0 := fun x => and_l (allF_sound (allF_sound h.lab x) x)
    eq_of_lab := fun x y hm => of_decide_eq_true (or_r (and_r (allF_sound (allF_sound h.lab x) y)) hm) }

end QTab

/-- **The `Sys` of a certified table.** -/
noncomputable def QTab.sys {Q : QTab} (h : Q.Facts) : Sys (QTab.toTable h).τ (QTab.toTable h).L :=
  (QTab.toTable h).sys

namespace MQTab

open QIrr

variable (Q : MQTab)

/-! ### The checks of the copies -/

def cgRealCheck : Bool := allF Q.n fun x => allF Q.n fun y => allF Q.n fun z => allF (Q.m x y z) fun k =>
  allF (Q.d x * Q.d y) fun i => allF (Q.d z) fun j => OQ.eq (cjV (Q.c x y z k i j)) (Q.c x y z k i j)

/-- The diagonal matrix with entry `v`. -/
def dgW {k : ℕ} (v : V) : MV k k := fun i j => if i = j then v else V.z

/-- The copies are orthogonal with the norms `nu`: `c_kᴴ c_l = δ_kl nu k`. -/
def isoCheck : Bool := allF Q.n fun x => allF Q.n fun y => allF Q.n fun z => allF (Q.m x y z) fun k =>
  allF (Q.m x y z) fun l =>
    eqW (mmW (adjW (Q.c x y z k)) (Q.c x y z l)) (dgW (if k = l then Q.nu x y z k else V.z))

/-- The norms are not zero: `nu k * nw k = nN k ≠ 0`. -/
def nuCheck : Bool := allF Q.n fun x => allF Q.n fun y => allF Q.n fun z => allF (Q.m x y z) fun k =>
  OQ.eq (OQ.mul (Q.nu x y z k) (Q.nw x y z k)) (OQ.lit (Q.nN x y z k)) && decide (Q.nN x y z k ≠ 0)

def dimCheck : Bool := allF Q.n fun x => decide (0 < Q.d x) && allF Q.n fun y =>
  decide (∑ z, Q.m x y z * Q.d z = Q.d x * Q.d y)

/-- What the certificates prove and the kernel checks, with multiplicity. -/
structure Facts : Prop extends QIrr.Facts Q.toQIrr where
  cg : ∀ x y z (k : Fin (Q.m x y z)) g,
    QTab.CGP (Mof (Q.r x g)) (Mof (Q.r y g)) (Mof (Q.c x y z k)) (Mof (Q.r z g)) Q.s
  cgReal : Q.cgRealCheck = true
  iso : Q.isoCheck = true
  nu : Q.nuCheck = true
  dim : Q.dimCheck = true

variable {Q}

/-- The copies over `ℂ`, on the pairs `(i, j)`. -/
noncomputable def CC (Q : MQTab) (x y z : Fin Q.n) (k : Fin (Q.m x y z)) :
    Matrix (Fin (Q.d x) × Fin (Q.d y)) (Fin (Q.d z)) ℂ :=
  CCof Q.toQIrr (Q.c x y z k)

lemma C_dg {k : ℕ} (v : V) : C (dgW v : MV k k) = emb (dq v) • (1 : Matrix (Fin k) (Fin k) ℂ) := by
  ext a b
  simp only [C, Matrix.map_apply, Mof, dgW, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs
  · rw [mul_one]
  · rw [dq_z, map_zero, mul_zero]

/-- The norm of a copy over `ℂ`. -/
noncomputable def nrmC (Q : MQTab) (x y z : Fin Q.n) (k : Fin (Q.m x y z)) : ℂ :=
  ((Q.s : ℂ)⁻¹ * (Q.s : ℂ)⁻¹) * emb (dq (Q.nu x y z k))

lemma iso_C (hi : Q.isoCheck = true) (x y z : Fin Q.n) (k l : Fin (Q.m x y z)) :
    (CC Q x y z k)ᴴ * CC Q x y z l = if k = l then nrmC Q x y z k • 1 else 0 := by
  have e := C_eq (allF_sound (allF_sound (allF_sound (allF_sound (allF_sound hi x) y) z) k) l)
  rw [C_mm, C_adj, C_dg] at e
  rw [CC, CC, CCof_H, CCof, Matrix.submatrix_mul_equiv, Matrix.smul_mul, Matrix.mul_smul, smul_smul, e, smul_smul]
  split_ifs with hkl
  · subst hkl
    rfl
  · rw [dq_z, map_zero, mul_zero, zero_smul]
    rfl

lemma nrmC_ne (hs0 : Q.s ≠ 0) (hn : Q.nuCheck = true) (x y z : Fin Q.n) (k : Fin (Q.m x y z)) :
    nrmC Q x y z k ≠ 0 := by
  have hs : (Q.s : ℂ) ≠ 0 := Int.cast_ne_zero.2 hs0
  have hc := allF_sound (allF_sound (allF_sound (allF_sound hn x) y) z) k
  have e := congrArg emb (dq_eq.1 (and_l hc))
  rw [dq_mul, dq_lit, map_mul, map_intCast] at e
  have hN : ((Q.nN x y z k : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 (of_decide_eq_true (and_r hc))
  have h0 : emb (dq (Q.nu x y z k)) ≠ 0 := fun h0 => hN (by rw [← e, h0, zero_mul])
  exact mul_ne_zero (mul_ne_zero (inv_ne_zero hs) (inv_ne_zero hs)) h0

variable (h : Q.Facts)
include h

/-- **The table with multiplicity over `ℂ`.** -/
noncomputable def toMTable : MTable :=
  { QIrr.toIrr h.toFacts (fun x => of_decide_eq_true (and_l (allF_sound h.dim x))) with
    m := Q.m
    C := CC Q
    nrm := nrmC Q
    nrm_ne := nrmC_ne h.s_ne h.nu
    cg := fun x y z k g => cg_of h.toFacts.toCFacts (Q.c x y z k) (h.cg x y z k) g
    cg_real := fun x y z k => cgReal_of (Q.c x y z k)
      (fun i j => allF_sound (allF_sound (allF_sound (allF_sound (allF_sound (allF_sound h.cgReal x) y) z) k) i) j)
    cg_iso := iso_C h.iso
    dim := fun x y => of_decide_eq_true (allF_sound (and_r (allF_sound h.dim x)) y) }

end MQTab

/-- **The `MSys` of a certified table with multiplicity.** -/
noncomputable def MQTab.msys {Q : MQTab} (h : Q.Facts) : MSys (MQTab.toMTable h).τ (MQTab.toMTable h).L :=
  (MQTab.toMTable h).msys

end TabSys
