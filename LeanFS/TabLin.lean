import LeanFS.TabCertQ
import LeanFS.LinSys
import Mathlib.Analysis.Real.Pi.Irrational

/-!
# Certified tables of the linear groups

The tables `Cinfv.json`, `Cinfv_double.json` list matrices for a finite group (`C₂₅ᵥ`, `C₂₅ᵥ*`) that stands for the
linear group. The certificates are about the linear group itself, `LinMol.axial`: all `diag(a, ā)` and
`(0, -b̄; b, 0)` in SU(2), infinitely many elements. The kernel checks finitely many identities in
`ℤ[√2, √3, √5, i]` (`TabCertQ`), the rest is proved here once.

* `emb` : the embedding `ℤ[√2, √3, √5, i] → ℂ`, `emb_cj`: it respects the complex conjugation.
* `std c g` : **the irreps in the weight basis**: `1` on `0⁺`, the sign `eps` on `0⁻`, the entries to the power `m`
  (`LinMol.pw`) on `E_m`; `std_mul`, `std_unitary`, `std_schur` (an intertwiner between two channels is `0`, or a
  scalar for the same channel: irreducible and pairwise inequivalent).
* `rep c s T g = T (std c g) Tᴴ / s²` : **the irrep of the table**; the columns of `T / s` are the weight basis.
  `rep_mul`, `rep_unitary`, `rep_schur` from `unitOK s T`.
* `cplOK` : the check of a coupling: in the weight bases its entries vanish unless the weights add up, and it commutes
  with the one element `(0, -1; 1, 0)`. **`intertwines`**: then it commutes with every element of the group.
* `Irr`, `Cpl`, `cpl_of` : the irreps and couplings of a table (the generated files use these).
* `Irr.par` : the product with the inversion (`D∞h = C∞v × Cᵢ`): `par_mul`, `par_schur_ne`, `par_schur_eq`, and
  **`Cpl.par`**: the couplings of `C∞v` couple the irreps of `D∞h` whose parities multiply.
-/

open Matrix LinMol TabCertQ
open scoped ComplexConjugate

namespace TabLin

/-! ### The embedding into `ℂ` -/

/-- `a + b √r ↦ φ a + φ b ρ`. -/
def phiC {R : Type} [CommRing R] {r : R} (φ : R →+* ℂ) (ρ : ℂ) (hρ : ρ * ρ = φ r) :
    QuadraticAlgebra R r 0 →+* ℂ where
  toFun x := φ x.re + φ x.im * ρ
  map_zero' := by
    change φ (0 : QuadraticAlgebra R r 0).re + φ (0 : QuadraticAlgebra R r 0).im * ρ = 0
    rw [QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero, map_zero, zero_mul, add_zero]
  map_one' := by
    change φ (1 : QuadraticAlgebra R r 0).re + φ (1 : QuadraticAlgebra R r 0).im * ρ = 1
    rw [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, map_zero, map_one, zero_mul, add_zero]
  map_add' x y := by
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, map_add]
    ring
  map_mul' x y := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, map_add, map_mul, zero_mul, add_zero, ← hρ]
    ring

lemma sqrt_sq (n : ℕ) : ((Real.sqrt n : ℝ) : ℂ) * (Real.sqrt n : ℝ) = n := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  simp

/-- `ℤ[√2] → ℂ`. -/
noncomputable def e1 : Q1 →+* ℂ :=
  phiC (Int.castRingHom ℂ) (Real.sqrt (2 : ℕ) : ℝ) (by rw [sqrt_sq]; simp)
/-- `ℤ[√2, √3] → ℂ`. -/
noncomputable def e2 : Q2 →+* ℂ :=
  phiC e1 (Real.sqrt (3 : ℕ) : ℝ) (by rw [sqrt_sq, map_intCast]; simp)
/-- `ℤ[√2, √3, √5] → ℂ`. -/
noncomputable def e3 : Q3 →+* ℂ :=
  phiC e2 (Real.sqrt (5 : ℕ) : ℝ) (by rw [sqrt_sq, map_intCast]; simp)
/-- **The embedding** `ℤ[√2, √3, √5, i] → ℂ`. -/
noncomputable def emb : Zq →+* ℂ := phiC e3 Complex.I (by rw [Complex.I_mul_I, map_intCast]; simp)

lemma e1_real (x : Q1) : conj (e1 x) = e1 x := by
  change conj (((x.re : ℤ) : ℂ) + ((x.im : ℤ) : ℂ) * (Real.sqrt (2 : ℕ) : ℝ)) = _
  rw [map_add, map_mul, Complex.conj_ofReal, map_intCast, map_intCast]
  rfl
lemma e2_real (x : Q2) : conj (e2 x) = e2 x := by
  change conj (e1 x.re + e1 x.im * (Real.sqrt (3 : ℕ) : ℝ)) = _
  rw [map_add, map_mul, Complex.conj_ofReal, e1_real, e1_real]
  rfl
lemma e3_real (x : Q3) : conj (e3 x) = e3 x := by
  change conj (e2 x.re + e2 x.im * (Real.sqrt (5 : ℕ) : ℝ)) = _
  rw [map_add, map_mul, Complex.conj_ofReal, e2_real, e2_real]
  rfl

theorem emb_cj (x : Zq) : emb (cj x) = conj (emb x) := by
  change e3 x.re + e3 (-x.im) * Complex.I = conj (e3 x.re + e3 x.im * Complex.I)
  rw [map_add, map_mul, Complex.conj_I, e3_real, e3_real, map_neg]
  ring

/-- A matrix of the table in `ℂ`. -/
noncomputable def C {m n : ℕ} (A : MV m n) : Matrix (Fin m) (Fin n) ℂ := (Mof A).map emb

lemma C_mm {m k n : ℕ} (A : MV m k) (B : MV k n) : C (mmW A B) = C A * C B := by
  rw [C, Mof_mm, Matrix.map_mul]
  rfl

lemma C_adj {m n : ℕ} (A : MV m n) : C (adjW A) = (C A)ᴴ := by
  rw [C, Mof_adj]
  ext i j
  exact emb_cj _

lemma C_one {n : ℕ} (s : ℤ) : C (scW s (oneW : MV n n)) = (s : ℂ) • 1 := by
  rw [C, Mof_sc, Mof_one]
  ext i j
  change emb ((s • (1 : Matrix (Fin n) (Fin n) Zq)) i j) = ((s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) i j
  rw [Matrix.smul_apply, Matrix.smul_apply, zsmul_eq_mul, map_mul, map_intCast, Matrix.one_apply, Matrix.one_apply,
    smul_eq_mul]
  split_ifs <;> simp

/-- The Kronecker product on flat indices, as `TabCertQ.kr`. -/
def kc {m n p q : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (B : Matrix (Fin p) (Fin q) ℂ) :
    Matrix (Fin (m * p)) (Fin (n * q)) ℂ :=
  fun i j => A i.divNat j.divNat * B i.modNat j.modNat

lemma C_kr {m n p q : ℕ} (A : MV m n) (B : MV p q) : C (krW A B) = kc (C A) (C B) := by
  rw [C, Mof_kr]
  ext i j
  simp only [Matrix.map_apply, kr, kc, C, map_mul]

lemma C_eq {m n : ℕ} {A B : MV m n} (h : eqW A B = true) : C A = C B := by rw [C, eqW_sound h, C]

lemma kc_eq {m n p q : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (B : Matrix (Fin p) (Fin q) ℂ) :
    kc A B = (Matrix.kroneckerMap (· * ·) A B).submatrix finProdFinEquiv.symm finProdFinEquiv.symm := rfl

lemma kc_mul {m n k p q r : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (B : Matrix (Fin n) (Fin k) ℂ)
    (A' : Matrix (Fin p) (Fin q) ℂ) (B' : Matrix (Fin q) (Fin r) ℂ) :
    kc (A * B) (A' * B') = kc A A' * kc B B' := by
  rw [kc_eq, kc_eq, kc_eq, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul]

lemma kc_smul {m n p q : ℕ} (a b : ℂ) (A : Matrix (Fin m) (Fin n) ℂ) (B : Matrix (Fin p) (Fin q) ℂ) :
    kc (a • A) (b • B) = (a * b) • kc A B := by
  ext i j
  simp only [kc, Matrix.smul_apply, smul_eq_mul]
  ring

/-! ### The irreps in the weight basis -/

/-- The weights (twice the projection on the axis). -/
def wt : (c : Ch) → Fin (dim c) → ℤ
  | .zp, _ => 0
  | .zm, _ => 0
  | .e k, i => if i.val = 0 then (k : ℤ) + 1 else -((k : ℤ) + 1)

/-- **The irreps in the weight basis.** -/
noncomputable def std : (c : Ch) → axial → Matrix (Fin (dim c)) (Fin (dim c)) ℂ
  | .zp, _ => 1
  | .zm, g => eps g.1.1 • 1
  | .e k, g => pw (k + 1) g.1.1

theorem std_one : ∀ c, std c 1 = 1
  | .zp => rfl
  | .zm => by
    change eps (1 : Matrix (Fin 2) (Fin 2) ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) = 1
    simp [eps]
  | .e k => pw_one k

theorem std_mul : ∀ (c : Ch) (g h : axial), std c (g * h) = std c g * std c h
  | .zp, _, _ => (Matrix.one_mul 1).symm
  | .zm, g, h => by
    change eps (g.1.1 * h.1.1) • (1 : Matrix (Fin 1) (Fin 1) ℂ) = (eps g.1.1 • 1) * (eps h.1.1 • 1)
    rw [eps_mul, Matrix.smul_mul, Matrix.one_mul, smul_smul]
  | .e k, g, h => pw_mul k g h

lemma axial_norm (g : axial) : (g.1.1 0 1 = 0 ∧ g.1.1 1 0 = 0 ∧ conj (g.1.1 0 0) * g.1.1 0 0 = 1 ∧
      g.1.1 1 1 = conj (g.1.1 0 0)) ∨
    (g.1.1 0 0 = 0 ∧ g.1.1 1 1 = 0 ∧ conj (g.1.1 1 0) * g.1.1 1 0 = 1 ∧ g.1.1 0 1 = -conj (g.1.1 1 0)) := by
  obtain ⟨h1, h2⟩ := Su2Corep.su2_form g.1
  have hd := axial_det g
  rcases axial_cases g with ⟨a, b⟩ | ⟨a, b⟩
  · refine Or.inl ⟨a, b, ?_, h2⟩
    rw [a, zero_mul, sub_zero, h2, mul_comm] at hd
    exact hd
  · refine Or.inr ⟨a, b, ?_, h1⟩
    rw [a, zero_mul, zero_sub, h1, neg_mul, neg_neg] at hd
    exact hd

theorem std_unitary : ∀ (c : Ch) (g : axial), (std c g)ᴴ * std c g = 1
  | .zp, _ => by simp [std]
  | .zm, g => by
    change (eps g.1.1 • (1 : Matrix (Fin 1) (Fin 1) ℂ))ᴴ * (eps g.1.1 • 1) = 1
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.one_mul, smul_smul]
    change (conj (eps g.1.1) * eps g.1.1) • _ = _
    rw [eps_real, eps_sq, one_smul]
  | .e k, g => by
    change (pw (k + 1) g.1.1)ᴴ * pw (k + 1) g.1.1 = 1
    rcases axial_norm g with ⟨a, b, h, d⟩ | ⟨a, b, h, d⟩
    · have h' : conj (g.1.1 0 0 ^ (k + 1)) * g.1.1 0 0 ^ (k + 1) = 1 := by rw [map_pow, ← mul_pow, h, one_pow]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [pw, Matrix.mul_apply, Fin.sum_univ_two, a, b, d, ← mul_pow, h, mul_comm (g.1.1 0 0)]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [pw, Matrix.mul_apply, Fin.sum_univ_two, a, b, d, ← mul_pow, h, mul_comm (g.1.1 1 0)]

/-! ### Generators: the rotations and one perpendicular axis -/

/-- The rotation `diag(a, ā)`. -/
noncomputable def rot (a : ℂ) (ha : conj a * a = 1) : axial :=
  ⟨⟨!![a, 0; 0, conj a], by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    constructor
    · rw [Matrix.mem_unitaryGroup_iff']
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ha, mul_comm a]
    · rw [Matrix.det_fin_two]
      simp [mul_comm a, ha]⟩, Or.inl (by simp)⟩

/-- The element `(0, -1; 1, 0)`. -/
noncomputable def flip : axial :=
  ⟨⟨!![0, -1; 1, 0], by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    constructor
    · rw [Matrix.mem_unitaryGroup_iff']
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · rw [Matrix.det_fin_two]
      simp⟩, Or.inr (by simp)⟩

/-- **Every element is a rotation, or a rotation times `flip`.** -/
theorem gen_cases (g : axial) : (∃ a ha, g = rot a ha) ∨ ∃ a ha, g = rot a ha * flip := by
  rcases axial_norm g with ⟨a, b, h, d⟩ | ⟨a, b, h, d⟩
  · refine Or.inl ⟨g.1.1 0 0, h, Subtype.ext (Subtype.ext ?_)⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rot, a, b, d]
  · refine Or.inr ⟨conj (g.1.1 1 0), by simpa [mul_comm] using h, Subtype.ext (Subtype.ext ?_)⟩
    change g.1.1 = !![conj (g.1.1 1 0), 0; 0, conj (conj (g.1.1 1 0))] * !![0, -1; 1, 0]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, a, b, d]

lemma std_rot : ∀ (c : Ch) (a : ℂ) (ha : conj a * a = 1), std c (rot a ha) = Matrix.diagonal fun i => a ^ wt c i
  | .zp, a, ha => by
    change (1 : Matrix (Fin 1) (Fin 1) ℂ) = Matrix.diagonal fun _ => a ^ (0 : ℤ)
    simp
  | .zm, a, ha => by
    change eps !![a, 0; 0, conj a] • (1 : Matrix (Fin 1) (Fin 1) ℂ) = Matrix.diagonal fun _ => a ^ (0 : ℤ)
    simp [eps, mul_comm a, ha]
  | .e k, a, ha => by
    have h1 : conj a = a⁻¹ := eq_inv_of_mul_eq_one_left ha
    change pw (k + 1) !![a, 0; 0, conj a] =
      Matrix.diagonal fun i : Fin 2 => a ^ (if i.val = 0 then (k : ℤ) + 1 else -((k : ℤ) + 1))
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pw, h1]
    · exact_mod_cast (zpow_natCast a (k + 1)).symm
    · rw [← neg_add_rev, _root_.zpow_neg]
      exact_mod_cast congrArg _ (zpow_natCast a (k + 1)).symm

/-- `std c flip` as a matrix of numerals. -/
def flipV : (c : Ch) → MV (dim c) (dim c)
  | .zp => fun _ _ => OQ.lit 1
  | .zm => fun _ _ => OQ.lit (-1)
  | .e k => fun i j => if i.val = j.val then V.z else if i.val = 0 then OQ.lit (if k % 2 = 0 then -1 else 1)
      else OQ.lit 1

lemma C_lit (x : ℤ) : emb (dq (OQ.lit x)) = x := by rw [dq_lit, map_intCast]

instance : Subsingleton (Fin (dim .zp)) := inferInstanceAs (Subsingleton (Fin 1))
instance : Subsingleton (Fin (dim .zm)) := inferInstanceAs (Subsingleton (Fin 1))

lemma std_zm_flip : std .zm flip = (-1 : ℂ) • 1 := by
  change eps !![0, -1; 1, 0] • (1 : Matrix (Fin (dim .zm)) (Fin (dim .zm)) ℂ) = _
  simp [eps]

lemma std_flip : ∀ c, std c flip = C (flipV c)
  | .zp => by
    ext i j
    change (1 : Matrix (Fin (dim .zp)) (Fin (dim .zp)) ℂ) i j = emb (dq (OQ.lit 1))
    rw [C_lit, Subsingleton.elim i j]
    simp
  | .zm => by
    ext i j
    change std .zm flip i j = emb (dq (OQ.lit (-1)))
    rw [C_lit, std_zm_flip, Subsingleton.elim i j]
    simp
  | .e k => by
    have hz : emb (dq V.z) = 0 := by rw [dq_z, map_zero]
    ext i j
    fin_cases i <;> fin_cases j
    · change (0 : ℂ) ^ (k + 1) = emb (dq V.z)
      rw [hz, zero_pow (Nat.succ_ne_zero k)]
    · change (-1 : ℂ) ^ (k + 1) = emb (dq (OQ.lit (if k % 2 = 0 then -1 else 1)))
      rw [C_lit]
      rcases Nat.mod_two_eq_zero_or_one k with h | h
      · rw [ite_eq_left h, (Nat.even_iff.2 h).add_one.neg_one_pow]
        simp
      · rw [ite_eq_right (by omega), (Nat.odd_iff.2 h).add_one.neg_one_pow]
        simp
    · change (1 : ℂ) ^ (k + 1) = emb (dq (OQ.lit 1))
      rw [C_lit]
      simp
    · change (0 : ℂ) ^ (k + 1) = emb (dq V.z)
      rw [hz, zero_pow (Nat.succ_ne_zero k)]

/-! ### Irreducible and inequivalent -/

/-- `e^i`, of infinite order. -/
lemma expI_norm : conj (Complex.exp Complex.I) * Complex.exp Complex.I = 1 := by
  rw [← Complex.exp_conj, Complex.conj_I, ← Complex.exp_add]
  simp

lemma expI_inj {a b : ℤ} (h : Complex.exp Complex.I ^ a = Complex.exp Complex.I ^ b) : a = b := by
  rw [← Complex.exp_int_mul, ← Complex.exp_int_mul, Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨n, hn⟩ := h
  have h1 : (a : ℂ) = b + n * (2 * Real.pi) := by
    have := congrArg (· * (-Complex.I)) hn
    ring_nf at this
    simp only [Complex.I_sq] at this
    linear_combination this
  have h2 : (a : ℝ) = b + n * (2 * Real.pi) := by exact_mod_cast h1
  by_contra hab
  have hn0 : n ≠ 0 := fun h0 => hab (by rw [h0] at h2; simpa using h2)
  refine irrational_pi ⟨((a - b : ℤ) : ℚ) / ((2 * n : ℤ) : ℚ), ?_⟩
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
  push_cast
  field_simp
  linarith

/-- An intertwiner vanishes between different weights. -/
lemma weight_zero {c d : Ch} {M : Matrix (Fin (dim d)) (Fin (dim c)) ℂ} (h : ∀ g, std d g * M = M * std c g)
    {i : Fin (dim d)} {j : Fin (dim c)} (hw : wt d i ≠ wt c j) : M i j = 0 := by
  have e := congrFun (congrFun (h (rot _ expI_norm)) i) j
  rw [std_rot, std_rot, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm] at e
  by_contra hm
  exact hw (expI_inj (mul_left_cancel₀ hm e))

/-- **Schur**: an intertwiner between two different channels vanishes. -/
theorem std_schur_ne {c d : Ch} (hcd : c ≠ d) {M : Matrix (Fin (dim d)) (Fin (dim c)) ℂ}
    (h : ∀ g, std d g * M = M * std c g) : M = 0 := by
  ext i j
  by_cases hw : wt d i = wt c j
  swap
  · exact weight_zero h hw
  rcases c with _ | _ | k <;> rcases d with _ | _ | l
  · exact absurd rfl hcd
  · have e := congrFun (congrFun (h flip) i) j
    rw [std_zm_flip, show std .zp flip = 1 from rfl, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul] at e
    have e' : -M i j = M i j := by simpa using e
    simpa using neg_eq_self.1 e'
  · exfalso
    simp only [wt] at hw
    split_ifs at hw <;> omega
  · have e := congrFun (congrFun (h flip) i) j
    rw [std_zm_flip, show std .zp flip = 1 from rfl, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at e
    have e' : -M i j = M i j := by simpa using e.symm
    simpa using neg_eq_self.1 e'
  · exact absurd rfl hcd
  · exfalso
    simp only [wt] at hw
    split_ifs at hw <;> omega
  · exfalso
    simp only [wt] at hw
    split_ifs at hw <;> omega
  · exfalso
    simp only [wt] at hw
    split_ifs at hw <;> omega
  · exfalso
    refine hcd (congrArg Ch.e ?_)
    simp only [wt] at hw
    split_ifs at hw <;> omega

lemma scalar_one (M : Matrix (Fin 1) (Fin 1) ℂ) : ∃ t : ℂ, M = t • 1 := ⟨M 0 0, by
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp⟩

/-- **Schur**: an endomorphism of a channel is a scalar. -/
theorem std_schur_eq : ∀ {c : Ch} {M : Matrix (Fin (dim c)) (Fin (dim c)) ℂ}
    (_ : ∀ g, std c g * M = M * std c g), ∃ t : ℂ, M = t • 1
  | .zp, M, _ => scalar_one M
  | .zm, M, _ => scalar_one M
  | .e k, M, h => by
    change Matrix (Fin 2) (Fin 2) ℂ at M
    have h01 : M 0 1 = 0 := weight_zero (c := .e k) (d := .e k) h (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by
      change (k : ℤ) + 1 ≠ -((k : ℤ) + 1)
      omega)
    have h10 : M 1 0 = 0 := weight_zero (c := .e k) (d := .e k) h (i := (1 : Fin 2)) (j := (0 : Fin 2)) (by
      change -((k : ℤ) + 1) ≠ (k : ℤ) + 1
      omega)
    have e : (pw (k + 1) !![0, -1; 1, 0] * M) 1 0 = (M * pw (k + 1) !![0, -1; 1, 0]) 1 0 :=
      congrFun (congrFun (h flip) (1 : Fin 2)) (0 : Fin 2)
    simp [pw, Matrix.mul_apply, Fin.sum_univ_two] at e
    refine ⟨M 0 0, ?_⟩
    change M = M 0 0 • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h01, h10, e]

/-! ### The irreps of the table -/

/-- The check `Tᴴ T = s²`. -/
def unitOK (s : ℤ) {n : ℕ} (T : MV n n) : Bool := eqW (mmW (adjW T) T) (scW (s ^ 2) oneW)

/-- **The irrep of the table**: `T (std c g) Tᴴ / s²`. -/
noncomputable def rep (c : Ch) (s : ℤ) (T : MV (dim c) (dim c)) (g : axial) : Matrix (Fin (dim c)) (Fin (dim c)) ℂ :=
  ((s : ℂ) ^ 2)⁻¹ • (C T * std c g * (C T)ᴴ)

section Rep

variable {s : ℤ} {c d : Ch} {T : MV (dim c) (dim c)} {U : MV (dim d) (dim d)}

lemma unit_left {n : ℕ} {T : MV n n} (h : unitOK s T = true) : (C T)ᴴ * C T = ((s : ℂ) ^ 2) • 1 := by
  rw [← C_adj, ← C_mm, C_eq h, C_one]
  push_cast
  rfl

lemma sq_ne (hs : s ≠ 0) : ((s : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Int.cast_ne_zero.2 hs)

lemma unit_right (hs : s ≠ 0) {n : ℕ} {T : MV n n} (h : unitOK s T = true) : C T * (C T)ᴴ = ((s : ℂ) ^ 2) • 1 := by
  have e : (((s : ℂ) ^ 2)⁻¹ • (C T)ᴴ) * C T = 1 := by
    rw [Matrix.smul_mul, unit_left h, smul_smul, inv_mul_cancel₀ (sq_ne hs), one_smul]
  have e' := _root_.mul_eq_one_comm.1 e
  rw [Matrix.mul_smul] at e'
  rw [← e', smul_smul, mul_inv_cancel₀ (sq_ne hs), one_smul]

theorem rep_one (hs : s ≠ 0) (h : unitOK s T = true) : rep c s T 1 = 1 := by
  rw [rep, std_one, Matrix.mul_one, unit_right hs h, smul_smul, inv_mul_cancel₀ (sq_ne hs), one_smul]

/-- `rep g (T x) = T (std g x)`. -/
lemma rep_mul_T (hs : s ≠ 0) (h : unitOK s T = true) (g : axial) : rep c s T g * C T = C T * std c g := by
  rw [rep, Matrix.smul_mul, Matrix.mul_assoc _ (C T)ᴴ, unit_left h, Matrix.mul_smul, Matrix.mul_one, smul_smul,
    inv_mul_cancel₀ (sq_ne hs), one_smul]

lemma T_mul_rep (hs : s ≠ 0) (h : unitOK s T = true) (g : axial) : (C T)ᴴ * rep c s T g = std c g * (C T)ᴴ := by
  rw [rep, Matrix.mul_smul, Matrix.mul_assoc (C T), ← Matrix.mul_assoc, unit_left h, Matrix.smul_mul, Matrix.one_mul,
    smul_smul, inv_mul_cancel₀ (sq_ne hs), one_smul]

/-- **A homomorphism.** -/
theorem rep_mul (hs : s ≠ 0) (h : unitOK s T = true) (g g' : axial) :
    rep c s T (g * g') = rep c s T g * rep c s T g' := by
  rw [show rep c s T g' = ((s : ℂ) ^ 2)⁻¹ • (C T * std c g' * (C T)ᴴ) from rfl, Matrix.mul_smul, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, rep_mul_T hs h, Matrix.mul_assoc (C T), ← std_mul]
  rfl

/-- **Unitary.** -/
theorem rep_unitary (hs : s ≠ 0) (h : unitOK s T = true) (g : axial) : (rep c s T g)ᴴ * rep c s T g = 1 := by
  have e : (rep c s T g)ᴴ = ((s : ℂ) ^ 2)⁻¹ • (C T * (std c g)ᴴ * (C T)ᴴ) := by
    rw [rep, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    congr 1
    simp
  rw [e, Matrix.smul_mul, Matrix.mul_assoc _ (C T)ᴴ, T_mul_rep hs h, ← Matrix.mul_assoc, Matrix.mul_assoc (C T),
    std_unitary, Matrix.mul_one, unit_right hs h, smul_smul, inv_mul_cancel₀ (sq_ne hs), one_smul]

/-- An intertwiner of the table's irreps in the weight bases. -/
lemma to_std (hs : s ≠ 0) (h : unitOK s T = true) (h' : unitOK s U = true)
    {M : Matrix (Fin (dim d)) (Fin (dim c)) ℂ} (hM : ∀ g, rep d s U g * M = M * rep c s T g) (g : axial) :
    std d g * ((C U)ᴴ * M * C T) = ((C U)ᴴ * M * C T) * std c g := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← T_mul_rep hs h', Matrix.mul_assoc (C U)ᴴ, hM, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ (rep c s T g), rep_mul_T hs h, ← Matrix.mul_assoc]

lemma from_std (hs : s ≠ 0) (h : unitOK s T = true) (h' : unitOK s U = true)
    (M : Matrix (Fin (dim d)) (Fin (dim c)) ℂ) :
    M = (((s : ℂ) ^ 2)⁻¹ * ((s : ℂ) ^ 2)⁻¹) • (C U * ((C U)ᴴ * M * C T) * (C T)ᴴ) := by
  rw [Matrix.mul_assoc (C U), Matrix.mul_assoc ((C U)ᴴ * M), unit_right hs h, Matrix.mul_smul, Matrix.mul_one,
    Matrix.mul_smul, ← Matrix.mul_assoc, unit_right hs h', Matrix.smul_mul, Matrix.one_mul, smul_smul, smul_smul]
  have := sq_ne hs
  rw [show ((s : ℂ) ^ 2)⁻¹ * ((s : ℂ) ^ 2)⁻¹ * (s : ℂ) ^ 2 * (s : ℂ) ^ 2 = 1 by field_simp, one_smul]

/-- **Pairwise inequivalent.** -/
theorem rep_schur_ne (hs : s ≠ 0) (hcd : c ≠ d) (h : unitOK s T = true) (h' : unitOK s U = true)
    {M : Matrix (Fin (dim d)) (Fin (dim c)) ℂ} (hM : ∀ g, rep d s U g * M = M * rep c s T g) : M = 0 := by
  rw [from_std hs h h' M, std_schur_ne hcd (to_std hs h h' hM), Matrix.mul_zero, Matrix.zero_mul, smul_zero]

/-- **Irreducible.** -/
theorem rep_schur_eq (hs : s ≠ 0) (h : unitOK s T = true) {M : Matrix (Fin (dim c)) (Fin (dim c)) ℂ}
    (hM : ∀ g, rep c s T g * M = M * rep c s T g) : ∃ t : ℂ, M = t • 1 := by
  obtain ⟨t, ht⟩ := std_schur_eq (to_std hs h h hM)
  refine ⟨((s : ℂ) ^ 2)⁻¹ * ((s : ℂ) ^ 2)⁻¹ * (t * (s : ℂ) ^ 2), ?_⟩
  conv_lhs => rw [from_std hs h h M, ht]
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, unit_right hs h, smul_smul, smul_smul, mul_assoc _ t]

end Rep

/-! ### The couplings -/

/-- The coupling in the weight bases. -/
def wb {x y z : ℕ} (Tx : MV x x) (Ty : MV y y) (Tz : MV z z) (A : MV (x * y) z) : MV (x * y) z :=
  mmW (adjW (krW Tx Ty)) (mmW A Tz)

/-- The entries vanish unless the weights add up. -/
def wtOK {x y z : ℕ} (wx : Fin x → ℤ) (wy : Fin y → ℤ) (wz : Fin z → ℤ) (A : MV (x * y) z) : Bool :=
  allF (x * y) fun p => allF z fun r => decide (wx p.divNat + wy p.modNat = wz r) || OQ.eq (A p r) V.z

/-- **The check of a coupling** `x ⊗ y → z`: the weights, and the element `flip`. -/
def cplOK (x y z : Ch) (Tx : MV (dim x) (dim x)) (Ty : MV (dim y) (dim y)) (Tz : MV (dim z) (dim z))
    (A : MV (dim x * dim y) (dim z)) : Bool :=
  wtOK (wt x) (wt y) (wt z) (wb Tx Ty Tz A) &&
    eqW (mmW (krW (flipV x) (flipV y)) (wb Tx Ty Tz A)) (mmW (wb Tx Ty Tz A) (flipV z))

section Cpl

variable {s : ℤ} {x y z : Ch} {Tx : MV (dim x) (dim x)} {Ty : MV (dim y) (dim y)} {Tz : MV (dim z) (dim z)}
  {A : MV (dim x * dim y) (dim z)}

lemma kc_diag {m n : ℕ} (u : Fin m → ℂ) (v : Fin n → ℂ) :
    kc (Matrix.diagonal u) (Matrix.diagonal v) = Matrix.diagonal fun p => u p.divNat * v p.modNat := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [kc]
  · have h' : ¬ (i.divNat = j.divNat ∧ i.modNat = j.modNat) := fun ⟨a, b⟩ =>
      h (finProdFinEquiv.symm.injective (show finProdFinEquiv.symm i = finProdFinEquiv.symm j from Prod.ext a b))
    rw [Matrix.diagonal_apply_ne _ h]
    simp only [kc, Matrix.diagonal_apply]
    split_ifs with h1 h2 <;> simp_all

lemma ne_of_norm {a : ℂ} (ha : conj a * a = 1) : a ≠ 0 := right_ne_zero_of_mul_eq_one ha

/-- In the weight bases the coupling commutes with the group. -/
theorem wb_comm {B : MV (dim x * dim y) (dim z)} (hw : wtOK (wt x) (wt y) (wt z) B = true)
    (hf : eqW (mmW (krW (flipV x) (flipV y)) B) (mmW B (flipV z)) = true) (g : axial) :
    kc (std x g) (std y g) * C B = C B * std z g := by
  have h1 : ∀ a ha, kc (std x (rot a ha)) (std y (rot a ha)) * C B = C B * std z (rot a ha) := fun a ha => by
    rw [std_rot, std_rot, std_rot, kc_diag]
    ext p r
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    have e := allF_sound (allF_sound hw p) r
    rcases Bool.or_eq_true_iff.1 e with e | e
    · rw [← of_decide_eq_true e, zpow_add₀ (ne_of_norm ha), mul_comm]
    · have e0 : C B p r = 0 := by
        change emb (dq (B p r)) = 0
        rw [dq_eq.1 e, dq_z, map_zero]
      rw [e0, mul_zero, zero_mul]
  have h2 : kc (std x flip) (std y flip) * C B = C B * std z flip := by
    rw [std_flip, std_flip, std_flip, ← C_kr, ← C_mm, ← C_mm, C_eq hf]
  rcases gen_cases g with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
  · exact h1 a ha
  · rw [std_mul, std_mul, std_mul, kc_mul, Matrix.mul_assoc, h2, ← Matrix.mul_assoc, h1, Matrix.mul_assoc]

lemma kc_adj {m n p q : ℕ} (P : Matrix (Fin m) (Fin n) ℂ) (Q : Matrix (Fin p) (Fin q) ℂ) :
    (kc P Q)ᴴ = kc Pᴴ Qᴴ := by
  ext i j
  simp [kc, Matrix.conjTranspose_apply]

lemma kc_one_smul {m n : ℕ} (a b : ℂ) :
    kc (a • (1 : Matrix (Fin m) (Fin m) ℂ)) (b • (1 : Matrix (Fin n) (Fin n) ℂ)) = (a * b) • 1 := by
  rw [kc_smul, ← Matrix.diagonal_one, ← Matrix.diagonal_one, kc_diag]
  simp [Matrix.diagonal_one]

/-- **A checked coupling commutes with every element of the linear group**: `(ρ_x ⊗ ρ_y)(g) A = A ρ_z(g)`. -/
theorem intertwines (hs : s ≠ 0) (hx : unitOK s Tx = true) (hy : unitOK s Ty = true) (hz : unitOK s Tz = true)
    (h : cplOK x y z Tx Ty Tz A = true) (g : axial) :
    kc (rep x s Tx g) (rep y s Ty g) * C A = C A * rep z s Tz g := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
  have e := wb_comm h1 h2 g
  have eb : C (wb Tx Ty Tz A) = (kc (C Tx) (C Ty))ᴴ * (C A * C Tz) := by
    rw [wb, C_mm, C_adj, C_kr, C_mm]
  have u : kc (C Tx) (C Ty) * (kc (C Tx) (C Ty))ᴴ = ((s : ℂ) ^ 2 * (s : ℂ) ^ 2) • 1 := by
    rw [kc_adj, ← kc_mul, unit_right hs hx, unit_right hs hy, kc_one_smul]
  have n0 : ((s : ℂ) ^ 2 * (s : ℂ) ^ 2) ≠ 0 := mul_ne_zero (sq_ne hs) (sq_ne hs)
  -- the coupling from its form in the weight bases
  have ea : C A * C Tz = ((s : ℂ) ^ 2 * (s : ℂ) ^ 2)⁻¹ • (kc (C Tx) (C Ty) * C (wb Tx Ty Tz A)) := by
    rw [eb, ← Matrix.mul_assoc, u, Matrix.smul_mul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ n0, one_smul]
  have e3 : kc (rep x s Tx g) (rep y s Ty g) * (C A * C Tz) = C A * C Tz * std z g := by
    rw [ea, Matrix.mul_smul, ← Matrix.mul_assoc, ← kc_mul, rep_mul_T hs hx, rep_mul_T hs hy, kc_mul, Matrix.mul_assoc, e,
      ← Matrix.mul_assoc, Matrix.smul_mul]
  calc kc (rep x s Tx g) (rep y s Ty g) * C A
      = ((s : ℂ) ^ 2)⁻¹ • (kc (rep x s Tx g) (rep y s Ty g) * (C A * C Tz) * (C Tz)ᴴ) := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc (C A), unit_right hs hz, Matrix.mul_smul, Matrix.mul_one,
          Matrix.mul_smul, smul_smul, inv_mul_cancel₀ (sq_ne hs), one_smul]
    _ = C A * rep z s Tz g := by
        rw [e3, rep, Matrix.mul_smul, Matrix.mul_assoc (C A), Matrix.mul_assoc (C A)]

end Cpl

/-! ### The irreps and couplings of a table -/

/-- An irrep of a table: its channel and the matrix `T` of its weight basis (times the scale). -/
structure Irr where
  /-- the channel -/
  ch : Ch
  /-- the weight basis -/
  T : MV (dim ch) (dim ch)

/-- The matrices of the irrep. -/
noncomputable abbrev Irr.rep (s : ℤ) (x : Irr) := TabLin.rep x.ch s x.T

/-- **The coupling `A`** (times the scale `s`) **of `x ⊗ y → z`**: it commutes with every element of the linear group,
and its columns are orthonormal. -/
def Cpl (s : ℤ) (x y z : Irr) (A : MV (dim x.ch * dim y.ch) (dim z.ch)) : Prop :=
  (∀ g, kc (x.rep s g) (y.rep s g) * C A = C A * z.rep s g) ∧ adj (Mof A) * Mof A = s ^ 2 • 1

theorem cpl_of {s : ℤ} (hs : s ≠ 0) {x y z : Irr} {A : MV (dim x.ch * dim y.ch) (dim z.ch)}
    (hx : unitOK s x.T = true) (hy : unitOK s y.T = true) (hz : unitOK s z.T = true)
    (h : (cplOK x.ch y.ch z.ch x.T y.T z.T A && eqW (mmW (adjW A) A) (scW (s ^ 2) oneW)) = true) : Cpl s x y z A :=
  ⟨intertwines hs hx hy hz (Bool.and_eq_true_iff.1 h).1, adj_mul_of_check (Bool.and_eq_true_iff.1 h).2⟩

/-! ### The product with the inversion -/

/-- The sign of the irreps `u` (`true`) under the inversion. -/
def psg (u : Bool) (a : Multiplicative (ZMod 2)) : ℂ := if u = true ∧ a ≠ 1 then -1 else 1

/-- The inversion. -/
def inv2 : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1

lemma psg_mul (u : Bool) (a b : Multiplicative (ZMod 2)) : psg u (a * b) = psg u a * psg u b := by
  have hz : ∀ t : Multiplicative (ZMod 2), t = 1 ∨ t = inv2 := by decide
  have h1 : inv2 ≠ 1 := by decide
  have h2 : inv2 * inv2 = 1 := by decide
  rcases hz a with rfl | rfl <;> rcases hz b with rfl | rfl <;> cases u <;> simp [psg, h1, h2]

lemma psg_xor (u v : Bool) (a : Multiplicative (ZMod 2)) : psg u a * psg v a = psg (xor u v) a := by
  by_cases h : a = 1 <;> cases u <;> cases v <;> simp [psg, h]

/-- **The irrep `(x, g/u)` of `D∞h = C∞v × Cᵢ`**: the inversion acts by `1` (`u = false`) or `-1`. -/
noncomputable def Irr.par (s : ℤ) (x : Irr) (u : Bool) (g : axial × Multiplicative (ZMod 2)) :
    Matrix (Fin (dim x.ch)) (Fin (dim x.ch)) ℂ := psg u g.2 • x.rep s g.1

theorem par_mul {s : ℤ} (hs : s ≠ 0) {x : Irr} (h : unitOK s x.T = true) (u : Bool)
    (g g' : axial × Multiplicative (ZMod 2)) : x.par s u (g * g') = x.par s u g * x.par s u g' := by
  simp only [Irr.par, Irr.rep, Prod.fst_mul, Prod.snd_mul]
  rw [rep_mul hs h, psg_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-- **The couplings of `C∞v` couple the irreps of `D∞h`** whose parities multiply. -/
theorem Cpl.par {s : ℤ} {x y z : Irr} {A : MV (dim x.ch * dim y.ch) (dim z.ch)} (h : Cpl s x y z A) (u v : Bool)
    (g : axial × Multiplicative (ZMod 2)) :
    kc (x.par s u g) (y.par s v g) * C A = C A * z.par s (xor u v) g := by
  simp only [Irr.par]
  rw [kc_smul, Matrix.smul_mul, h.1, Matrix.mul_smul, psg_xor]

/-- The irreps of `D∞h` are pairwise inequivalent. -/
theorem par_schur_ne {s : ℤ} (hs : s ≠ 0) {x y : Irr} {u v : Bool} (hxy : x.ch ≠ y.ch ∨ (x = y ∧ u ≠ v))
    (hx : unitOK s x.T = true) (hy : unitOK s y.T = true) {M : Matrix (Fin (dim y.ch)) (Fin (dim x.ch)) ℂ}
    (hM : ∀ g, y.par s v g * M = M * x.par s u g) : M = 0 := by
  have p1 : ∀ u, psg u 1 = 1 := fun u => by simp [psg]
  have h1 : ∀ g, y.rep s g * M = M * x.rep s g := fun g => by
    have := hM (g, 1)
    simpa only [Irr.par, p1, one_smul] using this
  rcases hxy with h | ⟨rfl, huv⟩
  · exact rep_schur_ne hs h hx hy h1
  · have e := hM (1, inv2)
    have h2 : inv2 ≠ 1 := by decide
    simp only [Irr.par, Irr.rep, rep_one hs hx, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one] at e
    ext i j
    have e' := congrFun (congrFun e i) j
    cases u <;> cases v <;> try exact absurd rfl huv
    · simp only [psg, Bool.false_eq_true, false_and, ↓reduceIte, true_and, ne_eq, h2, not_false_eq_true,
        Matrix.smul_apply, smul_eq_mul, neg_mul, one_mul] at e'
      simpa using neg_eq_self.1 e'
    · simp only [psg, Bool.false_eq_true, false_and, ↓reduceIte, true_and, ne_eq, h2, not_false_eq_true,
        Matrix.smul_apply, smul_eq_mul, neg_mul, one_mul] at e'
      simpa using neg_eq_self.1 e'.symm

/-- The irreps of `D∞h` are irreducible. -/
theorem par_schur_eq {s : ℤ} (hs : s ≠ 0) {x : Irr} {u : Bool} (hx : unitOK s x.T = true)
    {M : Matrix (Fin (dim x.ch)) (Fin (dim x.ch)) ℂ} (hM : ∀ g, x.par s u g * M = M * x.par s u g) :
    ∃ t : ℂ, M = t • 1 :=
  rep_schur_eq hs hx fun g => by
    have := hM (g, 1)
    simpa [Irr.par, psg] using this

end TabLin
