import LeanFS.TabLin
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.GroupTheory.SpecificGroups.Quaternion

/-!
# Certified tables of the dihedral double groups, for every `n`

The matrices of `D_n*` contain `cos (π k / n)`, which for `n = 7, 9, …` is no expression in square roots. In the weight
basis the rotations are diagonal, and the couplings commute with them as soon as the weights add up modulo `2 n`; so no
cosine enters the checks, and the numbers of the couplings and of the 6-Γ stay in `ℤ[√2, √3, √5, i]` (`TabCertQ`).

The group is Mathlib's `QuaternionGroup n`, of order `4 n`: `a k` is the rotation by `2 π k / n` about the axis,
`diag(ζ^k, ζ^-k)` in SU(2) with `ζ = exp (i π / n)`, and `xa k` is `x a^k` with a rotation `x` by `π` about a
perpendicular axis, `x² = a^n = -1`.

* `Irr` : an irrep: its weights `w` (modulo `2 n`), the matrix `J` of `x`, and the weight basis `T` in the basis of the
  table. `Irr.std` : the matrices in the weight basis, `a k ↦ diag ζ^(w k)`, `xa k ↦ J diag ζ^(w k)`.
* `irrOK` : the finite check, then **`rep_mul`**, **`rep_unitary`**, **`rep_schur_eq`** (irreducible).
* `neOK` : then **`rep_schur_ne`** (inequivalent).
* `cplOK` : the check of a coupling: the weights add up modulo `2 n`, and it commutes with `x`. **`cpl_of`**: then it
  commutes with every element of the group (`Cpl`).
* `Irr.par`, `par_mul`, `Cpl.par`, `par_schur_ne`, `par_schur_eq` : the product with the inversion.
-/

open Matrix TabCertQ
open TabLin (emb C kc unitOK wb)
open scoped ComplexConjugate

namespace TabDih

/-! ### The rotations -/

section Phase

variable (n : ℕ) [NeZero n]

/-- `ζ^(w k)`, `ζ = exp (i π / n)`. -/
noncomputable def ph (w : ℕ) (k : ZMod (2 * n)) : ℂ := ZMod.stdAddChar ((w : ZMod (2 * n)) * k)

variable {n}

lemma ph_zero (w : ℕ) : ph n w 0 = 1 := by rw [ph, mul_zero, AddChar.map_zero_eq_one]

lemma ph_add (w : ℕ) (j k : ZMod (2 * n)) : ph n w (j + k) = ph n w j * ph n w k := by
  rw [ph, mul_add, AddChar.map_add_eq_mul]
  rfl

lemma char_norm (x : ZMod (2 * n)) : conj (ZMod.stdAddChar x : ℂ) * ZMod.stdAddChar x = 1 := by
  rw [ZMod.stdAddChar_apply, ← Complex.normSq_eq_conj_mul_self, Circle.normSq_coe, Complex.ofReal_one]

lemma ph_norm (w : ℕ) (k : ZMod (2 * n)) : conj (ph n w k) * ph n w k = 1 := char_norm _

omit [NeZero n] in
/-- Weights equal modulo `2 n`. -/
lemma cast_of_mod {u v : ℕ} (h : u % (2 * n) = v % (2 * n)) : (u : ZMod (2 * n)) = v :=
  (ZMod.natCast_eq_natCast_iff' u v (2 * n)).2 h

lemma ph_neg {u v : ℕ} (h : (u + v) % (2 * n) = 0) (k : ZMod (2 * n)) : ph n u k = ph n v (-k) := by
  have e : (u : ZMod (2 * n)) + v = 0 := by
    have := cast_of_mod (n := n) (u := u + v) (v := 0) (by rw [h, Nat.zero_mod])
    simpa using this
  rw [ph, ph, mul_neg, ← neg_mul, ← eq_neg_of_add_eq_zero_left e]

/-- `ζ^n = -1`. -/
lemma ph_n (w : ℕ) : ph n w (n : ZMod (2 * n)) = (-1) ^ w := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  rw [ph, show (w : ZMod (2 * n)) * (n : ZMod (2 * n)) = ((w * n : ℤ) : ZMod (2 * n)) by push_cast; rfl,
    ZMod.stdAddChar_coe, ← Complex.exp_pi_mul_I, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

lemma ph_one_inj {u v : ℕ} (h : ph n u 1 = ph n v 1) : u % (2 * n) = v % (2 * n) := by
  rw [ph, ph, mul_one, mul_one] at h
  exact (ZMod.natCast_eq_natCast_iff' u v (2 * n)).1 (ZMod.injective_stdAddChar h)

end Phase

/-! ### The irreps -/

/-- An irrep of a table: the weights, the matrix of `x` in the weight basis (its true entries), and the weight basis
(times the scale). -/
structure Irr where
  /-- the dimension -/
  d : ℕ
  /-- the weights -/
  w : Fin d → ℕ
  /-- the matrix of `x` -/
  J : MV d d
  /-- the weight basis -/
  T : MV d d

/-- The check of an irrep. -/
def irrOK (n : ℕ) (s : ℤ) (x : Irr) : Bool :=
  unitOK s x.T && (eqW (mmW (adjW x.J) x.J) oneW &&
    ((allF x.d fun p => allF x.d fun q => decide ((x.w p + x.w q) % (2 * n) = 0) || OQ.eq (x.J p q) V.z) &&
      (eqW (mmW x.J x.J) (fun p q => if p = q then OQ.lit (if x.w p % 2 = 0 then 1 else -1) else V.z) &&
        ((allF x.d fun p => allF x.d fun q => decide (p = q) || decide (x.w p % (2 * n) ≠ x.w q % (2 * n))) &&
          allF x.d fun p => allF x.d fun q => decide (q.val ≠ 0) || (decide (p = q) ||
            OQ.eq (OQ.mul (cjV (x.J p q)) (x.J p q)) (OQ.lit 1))))))

/-- The diagonal of the rotation `a k`. -/
noncomputable def dg (n : ℕ) [NeZero n] {d : ℕ} (w : Fin d → ℕ) (k : ZMod (2 * n)) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.diagonal fun i => ph n (w i) k

/-- **The irreps in the weight basis.** -/
noncomputable def Irr.std (n : ℕ) [NeZero n] (x : Irr) : QuaternionGroup n → Matrix (Fin x.d) (Fin x.d) ℂ
  | .a k => dg n x.w k
  | .xa k => C x.J * dg n x.w k

section Std

variable {n : ℕ} [NeZero n] {s : ℤ} {x y z : Irr}

lemma dg_add {d : ℕ} (w : Fin d → ℕ) (j k : ZMod (2 * n)) : dg n w (j + k) = dg n w j * dg n w k := by
  rw [dg, dg, dg, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  exact ph_add _ j k

lemma dg_zero {d : ℕ} (w : Fin d → ℕ) : dg n w 0 = 1 := by
  rw [dg, ← Matrix.diagonal_one]
  congr 1
  funext i
  exact ph_zero _

lemma dg_unit {d : ℕ} (w : Fin d → ℕ) (k : ZMod (2 * n)) : (dg n w k)ᴴ * dg n w k = 1 := by
  rw [dg, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  exact ph_norm _ k

/-- The facts of `irrOK`. -/
structure Facts (n : ℕ) (s : ℤ) (x : Irr) : Prop where
  unit : unitOK s x.T = true
  junit : (C x.J)ᴴ * C x.J = 1
  jwt : ∀ p q, (x.w p + x.w q) % (2 * n) = 0 ∨ C x.J p q = 0
  jsq : C x.J * C x.J = Matrix.diagonal fun p => (-1 : ℂ) ^ x.w p
  wne : ∀ p q, p = q ∨ x.w p % (2 * n) ≠ x.w q % (2 * n)
  jne : ∀ p q : Fin x.d, q.val ≠ 0 ∨ p = q ∨ C x.J p q ≠ 0

lemma C_zero {m k : ℕ} {A : MV m k} {i : Fin m} {j : Fin k} (h : OQ.eq (A i j) V.z = true) : C A i j = 0 := by
  change emb (dq (A i j)) = 0
  rw [dq_eq.1 h, dq_z, map_zero]

lemma C_oneW {d : ℕ} : C (oneW : MV d d) = 1 := by
  ext i j
  change emb (Mof oneW i j) = _
  rw [Mof_one, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

omit [NeZero n] in
theorem facts (h : irrOK n s x = true) : Facts n s x := by
  simp only [irrOK, Bool.and_eq_true_iff] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, ?_, fun p q => ?_, ?_, fun p q => ?_, fun p q => ?_⟩
  · rw [← TabLin.C_adj, ← TabLin.C_mm, TabLin.C_eq h2, C_oneW]
  · rcases Bool.or_eq_true_iff.1 (allF_sound (allF_sound h3 p) q) with e | e
    · exact Or.inl (of_decide_eq_true e)
    · exact Or.inr (C_zero e)
  · rw [← TabLin.C_mm, TabLin.C_eq h4]
    ext p q
    change emb (dq (if p = q then OQ.lit (if x.w p % 2 = 0 then 1 else -1) else V.z)) = _
    rw [Matrix.diagonal_apply]
    by_cases hpq : p = q
    · rw [ite_eq_left hpq, ite_eq_left hpq, dq_lit, map_intCast]
      rcases Nat.mod_two_eq_zero_or_one (x.w p) with e | e
      · rw [ite_eq_left e, (Nat.even_iff.2 e).neg_one_pow, Int.cast_one]
      · rw [ite_eq_right (by omega), (Nat.odd_iff.2 e).neg_one_pow]
        simp
    · rw [ite_eq_right hpq, ite_eq_right hpq, dq_z, map_zero]
  · rcases Bool.or_eq_true_iff.1 (allF_sound (allF_sound h5 p) q) with e | e
    · exact Or.inl (of_decide_eq_true e)
    · exact Or.inr (of_decide_eq_true e)
  · rcases Bool.or_eq_true_iff.1 (allF_sound (allF_sound h6 p) q) with e | e
    · exact Or.inl (of_decide_eq_true e)
    rcases Bool.or_eq_true_iff.1 e with e | e
    · exact Or.inr (Or.inl (of_decide_eq_true e))
    · refine Or.inr (Or.inr fun h0 => ?_)
      have e' := congrArg emb (dq_eq.1 e)
      rw [dq_mul, dq_lit, map_mul, map_intCast, show emb (dq (x.J p q)) = 0 from h0, mul_zero] at e'
      simp at e'

/-- `ζ^(w k) J = J ζ^(-w k)`. -/
lemma dg_J (h : Facts n s x) (k : ZMod (2 * n)) : dg n x.w k * C x.J = C x.J * dg n x.w (-k) := by
  ext p q
  rw [dg, dg, Matrix.diagonal_mul, Matrix.mul_diagonal]
  rcases h.jwt p q with e | e
  · rw [ph_neg e k, mul_comm]
  · rw [e, mul_zero, zero_mul]

lemma J_J (h : Facts n s x) : C x.J * C x.J = dg n x.w (n : ZMod (2 * n)) := by
  rw [h.jsq, dg]
  congr 1
  funext i
  exact (ph_n _).symm

theorem std_one (x : Irr) : x.std n 1 = 1 := dg_zero _

theorem std_mul (h : Facts n s x) (g g' : QuaternionGroup n) : x.std n (g * g') = x.std n g * x.std n g' := by
  rcases g with i | i <;> rcases g' with j | j
  · exact dg_add _ i j
  · change C x.J * dg n x.w (j - i) = dg n x.w i * (C x.J * dg n x.w j)
    rw [← Matrix.mul_assoc, dg_J h, Matrix.mul_assoc, ← dg_add, neg_add_eq_sub]
  · change C x.J * dg n x.w (i + j) = C x.J * dg n x.w i * dg n x.w j
    rw [dg_add, Matrix.mul_assoc]
  · change dg n x.w (n + j - i) = C x.J * dg n x.w i * (C x.J * dg n x.w j)
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (dg n x.w i), dg_J h, Matrix.mul_assoc (C x.J) _ (dg n x.w j), ← dg_add,
      ← Matrix.mul_assoc, J_J h, ← dg_add]
    congr 1
    ring

theorem std_unitary (h : Facts n s x) (g : QuaternionGroup n) : (x.std n g)ᴴ * x.std n g = 1 := by
  rcases g with i | i
  · exact dg_unit _ i
  · change (C x.J * dg n x.w i)ᴴ * (C x.J * dg n x.w i) = 1
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (C x.J), h.junit, Matrix.one_mul, dg_unit]

/-! ### Irreducible and inequivalent -/

/-- An intertwiner vanishes between different weights. -/
lemma weight_zero {M : Matrix (Fin y.d) (Fin x.d) ℂ} (h : ∀ g, y.std n g * M = M * x.std n g) {i : Fin y.d}
    {j : Fin x.d} (hw : y.w i % (2 * n) ≠ x.w j % (2 * n)) : M i j = 0 := by
  have e := congrFun (congrFun (h (.a 1)) i) j
  change (dg n y.w 1 * M) i j = (M * dg n x.w 1) i j at e
  rw [dg, dg, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm] at e
  by_contra hm
  exact hw (ph_one_inj (mul_left_cancel₀ hm e))

lemma comm_J {M : Matrix (Fin y.d) (Fin x.d) ℂ} (h : ∀ g, y.std n g * M = M * x.std n g) :
    C y.J * M = M * C x.J := by
  have e := h (.xa 0)
  change C y.J * dg n y.w 0 * M = M * (C x.J * dg n x.w 0) at e
  rwa [dg_zero, dg_zero, Matrix.mul_one, Matrix.mul_one] at e

/-- **Schur**: an endomorphism is a scalar. -/
theorem std_schur_eq (hx : Facts n s x) {M : Matrix (Fin x.d) (Fin x.d) ℂ} (h : ∀ g, x.std n g * M = M * x.std n g) :
    ∃ t : ℂ, M = t • 1 := by
  have hd : ∀ i j, i ≠ j → M i j = 0 := fun i j hij => weight_zero h ((hx.wne i j).resolve_left hij)
  by_cases h0 : 0 < x.d
  swap
  · exact ⟨0, by ext i; exact absurd (i.pos) h0⟩
  refine ⟨M ⟨0, h0⟩ ⟨0, h0⟩, ?_⟩
  ext i j
  rw [Matrix.smul_apply, Matrix.one_apply]
  by_cases hij : i = j
  swap
  · rw [hd i j hij, ite_eq_right hij, smul_zero]
  subst hij
  rw [ite_eq_left rfl, smul_eq_mul, mul_one]
  rcases hx.jne i ⟨0, h0⟩ with e | e | e
  · exact absurd rfl e
  · rw [e]
  · have c := congrFun (congrFun (comm_J h) i) ⟨0, h0⟩
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single ⟨0, h0⟩, Finset.sum_eq_single i] at c
    · rw [mul_comm] at c
      exact (mul_right_cancel₀ e c).symm
    · intro b _ hb
      rw [hd i b (Ne.symm hb), zero_mul]
    · exact fun hb => absurd (Finset.mem_univ _) hb
    · intro b _ hb
      rw [hd b _ hb, mul_zero]
    · exact fun hb => absurd (Finset.mem_univ _) hb

/-- The check that two irreps are inequivalent: the weights differ, or both are one-dimensional with opposite `x`. -/
def neOK (n : ℕ) (x y : Irr) : Bool := allF y.d fun i => allF x.d fun j =>
  decide (y.w i % (2 * n) ≠ x.w j % (2 * n)) || (decide (x.d = 1 ∧ y.d = 1) &&
    OQ.eq (y.J i i) (OQ.mul (OQ.lit (-1)) (x.J j j)))

/-- **Schur**: an intertwiner between two different irreps vanishes. -/
theorem std_schur_ne (hx : Facts n s x) (hn : neOK n x y = true) {M : Matrix (Fin y.d) (Fin x.d) ℂ}
    (h : ∀ g, y.std n g * M = M * x.std n g) : M = 0 := by
  ext i j
  rcases Bool.or_eq_true_iff.1 (allF_sound (allF_sound hn i) j) with e | e
  · exact weight_zero h (of_decide_eq_true e)
  obtain ⟨e1, e2⟩ := Bool.and_eq_true_iff.1 e
  obtain ⟨dx, dy⟩ := of_decide_eq_true e1
  have sx : ∀ a b : Fin x.d, a = b := fun a b => Fin.ext (by omega)
  have sy : ∀ a b : Fin y.d, a = b := fun a b => Fin.ext (by omega)
  have c := congrFun (congrFun (comm_J h) i) j
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single i (fun b _ hb => absurd (sy b i) hb)
    (fun hb => absurd (Finset.mem_univ _) hb), Finset.sum_eq_single j (fun b _ hb => absurd (sx b j) hb)
    (fun hb => absurd (Finset.mem_univ _) hb)] at c
  have e3 : C y.J i i = -C x.J j j := by
    have := congrArg emb (dq_eq.1 e2)
    rw [dq_mul, dq_lit, map_mul, map_intCast] at this
    change emb (dq (y.J i i)) = -emb (dq (x.J j j))
    rw [this]
    simp
  have e4 : C x.J j j ≠ 0 := fun h0 => by
    have u := congrFun (congrFun hx.junit j) j
    rw [Matrix.mul_apply, Finset.sum_eq_single j (fun b _ hb => absurd (sx b j) hb)
      (fun hb => absurd (Finset.mem_univ _) hb), h0, mul_zero, Matrix.one_apply_eq] at u
    exact zero_ne_one u
  rw [e3] at c
  have c' : (2 * C x.J j j) * M i j = 0 := by linear_combination -c
  exact (mul_eq_zero.1 c').resolve_left (mul_ne_zero two_ne_zero e4)

end Std

/-! ### The irreps in the basis of the table -/

/-- **The irrep of the table**, `T std Tᴴ / s²`. -/
noncomputable def Irr.rep (n : ℕ) [NeZero n] (s : ℤ) (x : Irr) (g : QuaternionGroup n) :
    Matrix (Fin x.d) (Fin x.d) ℂ := ((s : ℂ) ^ 2)⁻¹ • (C x.T * x.std n g * (C x.T)ᴴ)

section Rep

variable {n : ℕ} [NeZero n] {s : ℤ} {x y z : Irr}

open TabLin (unit_left unit_right sq_ne)

theorem rep_one (hs : s ≠ 0) (h : irrOK n s x = true) : x.rep n s 1 = 1 := by
  rw [Irr.rep, std_one, Matrix.mul_one, unit_right hs (facts h).unit, smul_smul, inv_mul_cancel₀ (sq_ne hs), one_smul]

/-- `rep g T = T std g`. -/
lemma rep_mul_T (hs : s ≠ 0) (h : irrOK n s x = true) (g : QuaternionGroup n) :
    x.rep n s g * C x.T = C x.T * x.std n g := by
  rw [Irr.rep, Matrix.smul_mul, Matrix.mul_assoc _ (C x.T)ᴴ, unit_left (facts h).unit, Matrix.mul_smul, Matrix.mul_one,
    smul_smul, inv_mul_cancel₀ (sq_ne hs), one_smul]

lemma T_mul_rep (hs : s ≠ 0) (h : irrOK n s x = true) (g : QuaternionGroup n) :
    (C x.T)ᴴ * x.rep n s g = x.std n g * (C x.T)ᴴ := by
  rw [Irr.rep, Matrix.mul_smul, Matrix.mul_assoc (C x.T), ← Matrix.mul_assoc, unit_left (facts h).unit,
    Matrix.smul_mul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ (sq_ne hs), one_smul]

/-- **A homomorphism.** -/
theorem rep_mul (hs : s ≠ 0) (h : irrOK n s x = true) (g g' : QuaternionGroup n) :
    x.rep n s (g * g') = x.rep n s g * x.rep n s g' := by
  rw [show x.rep n s g' = ((s : ℂ) ^ 2)⁻¹ • (C x.T * x.std n g' * (C x.T)ᴴ) from rfl, Matrix.mul_smul,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, rep_mul_T hs h, Matrix.mul_assoc (C x.T), ← std_mul (facts h)]
  rfl

/-- **Unitary.** -/
theorem rep_unitary (hs : s ≠ 0) (h : irrOK n s x = true) (g : QuaternionGroup n) :
    (x.rep n s g)ᴴ * x.rep n s g = 1 := by
  have e : (x.rep n s g)ᴴ = ((s : ℂ) ^ 2)⁻¹ • (C x.T * (x.std n g)ᴴ * (C x.T)ᴴ) := by
    rw [Irr.rep, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    congr 1
    simp
  rw [e, Matrix.smul_mul, Matrix.mul_assoc _ (C x.T)ᴴ, T_mul_rep hs h, ← Matrix.mul_assoc, Matrix.mul_assoc (C x.T),
    std_unitary (facts h), Matrix.mul_one, unit_right hs (facts h).unit, smul_smul, inv_mul_cancel₀ (sq_ne hs),
    one_smul]

/-- An intertwiner of the table's irreps in the weight bases. -/
lemma to_std (hs : s ≠ 0) (h : irrOK n s x = true) (h' : irrOK n s y = true) {M : Matrix (Fin y.d) (Fin x.d) ℂ}
    (hM : ∀ g, y.rep n s g * M = M * x.rep n s g) (g : QuaternionGroup n) :
    y.std n g * ((C y.T)ᴴ * M * C x.T) = ((C y.T)ᴴ * M * C x.T) * x.std n g := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← T_mul_rep hs h', Matrix.mul_assoc (C y.T)ᴴ, hM, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ (x.rep n s g), rep_mul_T hs h, ← Matrix.mul_assoc]

omit [NeZero n] in
lemma from_std (hs : s ≠ 0) (h : irrOK n s x = true) (h' : irrOK n s y = true) (M : Matrix (Fin y.d) (Fin x.d) ℂ) :
    M = (((s : ℂ) ^ 2)⁻¹ * ((s : ℂ) ^ 2)⁻¹) • (C y.T * ((C y.T)ᴴ * M * C x.T) * (C x.T)ᴴ) := by
  rw [Matrix.mul_assoc (C y.T), Matrix.mul_assoc ((C y.T)ᴴ * M), unit_right hs (facts h).unit, Matrix.mul_smul,
    Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc, unit_right hs (facts h').unit, Matrix.smul_mul,
    Matrix.one_mul, smul_smul, smul_smul]
  have := sq_ne hs
  rw [show ((s : ℂ) ^ 2)⁻¹ * ((s : ℂ) ^ 2)⁻¹ * (s : ℂ) ^ 2 * (s : ℂ) ^ 2 = 1 by field_simp, one_smul]

/-- **Inequivalent.** -/
theorem rep_schur_ne (hs : s ≠ 0) (hn : neOK n x y = true) (h : irrOK n s x = true) (h' : irrOK n s y = true)
    {M : Matrix (Fin y.d) (Fin x.d) ℂ} (hM : ∀ g, y.rep n s g * M = M * x.rep n s g) : M = 0 := by
  rw [from_std hs h h' M, std_schur_ne (facts h) hn (to_std hs h h' hM), Matrix.mul_zero, Matrix.zero_mul, smul_zero]

/-- **Irreducible.** -/
theorem rep_schur_eq (hs : s ≠ 0) (h : irrOK n s x = true) {M : Matrix (Fin x.d) (Fin x.d) ℂ}
    (hM : ∀ g, x.rep n s g * M = M * x.rep n s g) : ∃ t : ℂ, M = t • 1 := by
  obtain ⟨t, ht⟩ := std_schur_eq (facts h) (to_std hs h h hM)
  refine ⟨((s : ℂ) ^ 2)⁻¹ * ((s : ℂ) ^ 2)⁻¹ * (t * (s : ℂ) ^ 2), ?_⟩
  conv_lhs => rw [from_std hs h h M, ht]
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, unit_right hs (facts h).unit, smul_smul, smul_smul,
    mul_assoc _ t]

end Rep

/-! ### The couplings -/

/-- The entries vanish unless the weights add up modulo `2 n`. -/
def wtOK (n : ℕ) {x y z : ℕ} (wx : Fin x → ℕ) (wy : Fin y → ℕ) (wz : Fin z → ℕ) (A : MV (x * y) z) : Bool :=
  allF (x * y) fun p => allF z fun r =>
    decide ((wx p.divNat + wy p.modNat) % (2 * n) = wz r % (2 * n)) || OQ.eq (A p r) V.z

/-- **The check of a coupling** `x ⊗ y → z`: the weights, the element `x`, and orthonormal columns. -/
def cplOK (n : ℕ) (s : ℤ) (x y z : Irr) (A : MV (x.d * y.d) z.d) : Bool :=
  (wtOK n x.w y.w z.w (wb x.T y.T z.T A) &&
    eqW (mmW (krW x.J y.J) (wb x.T y.T z.T A)) (mmW (wb x.T y.T z.T A) z.J)) &&
  eqW (mmW (adjW A) A) (scW (s ^ 2) oneW)

/-- **The coupling `A`** (times the scale `s`) **of `x ⊗ y → z`**: it commutes with every element of `D_n*`, and its
columns are orthonormal. -/
def Cpl (n : ℕ) [NeZero n] (s : ℤ) (x y z : Irr) (A : MV (x.d * y.d) z.d) : Prop :=
  (∀ g, kc (x.rep n s g) (y.rep n s g) * C A = C A * z.rep n s g) ∧ adj (Mof A) * Mof A = s ^ 2 • 1

section Cpl

variable {n : ℕ} [NeZero n] {s : ℤ} {x y z : Irr} {A : MV (x.d * y.d) z.d}

open TabLin (unit_left unit_right sq_ne C_mm C_adj C_kr C_eq kc_diag kc_mul kc_adj kc_one_smul kc_smul)

/-- In the weight bases the coupling commutes with the group. -/
theorem wb_comm {B : MV (x.d * y.d) z.d} (hw : wtOK n x.w y.w z.w B = true)
    (hf : eqW (mmW (krW x.J y.J) B) (mmW B z.J) = true) (g : QuaternionGroup n) :
    kc (x.std n g) (y.std n g) * C B = C B * z.std n g := by
  have h1 : ∀ k, kc (dg n x.w k) (dg n y.w k) * C B = C B * dg n z.w k := fun k => by
    rw [dg, dg, dg, kc_diag]
    ext p r
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    rcases Bool.or_eq_true_iff.1 (allF_sound (allF_sound hw p) r) with e | e
    · have e' := cast_of_mod (n := n) (of_decide_eq_true e)
      rw [mul_comm]
      congr 1
      rw [ph, ph, ph, ← e', Nat.cast_add, add_mul, AddChar.map_add_eq_mul]
    · rw [C_zero e, mul_zero, zero_mul]
  have h2 : kc (C x.J) (C y.J) * C B = C B * C z.J := by rw [← C_kr, ← C_mm, ← C_mm, C_eq hf]
  rcases g with k | k
  · exact h1 k
  · change kc (C x.J * dg n x.w k) (C y.J * dg n y.w k) * C B = C B * (C z.J * dg n z.w k)
    rw [kc_mul, Matrix.mul_assoc, h1, ← Matrix.mul_assoc, h2, Matrix.mul_assoc]

/-- **A checked coupling commutes with every element of the group.** -/
theorem cpl_of (hs : s ≠ 0) (hx : irrOK n s x = true) (hy : irrOK n s y = true) (hz : irrOK n s z = true)
    (h : cplOK n s x y z A = true) : Cpl n s x y z A := by
  obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h12
  refine ⟨fun g => ?_, adj_mul_of_check h3⟩
  have e := wb_comm h1 h2 g
  have eb : C (wb x.T y.T z.T A) = (kc (C x.T) (C y.T))ᴴ * (C A * C z.T) := by rw [wb, C_mm, C_adj, C_kr, C_mm]
  have u : kc (C x.T) (C y.T) * (kc (C x.T) (C y.T))ᴴ = ((s : ℂ) ^ 2 * (s : ℂ) ^ 2) • 1 := by
    rw [kc_adj, ← kc_mul, unit_right hs (facts hx).unit, unit_right hs (facts hy).unit, kc_one_smul]
  have n0 : ((s : ℂ) ^ 2 * (s : ℂ) ^ 2) ≠ 0 := mul_ne_zero (sq_ne hs) (sq_ne hs)
  have ea : C A * C z.T = ((s : ℂ) ^ 2 * (s : ℂ) ^ 2)⁻¹ • (kc (C x.T) (C y.T) * C (wb x.T y.T z.T A)) := by
    rw [eb, ← Matrix.mul_assoc, u, Matrix.smul_mul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ n0, one_smul]
  have e3 : kc (x.rep n s g) (y.rep n s g) * (C A * C z.T) = C A * C z.T * z.std n g := by
    rw [ea, Matrix.mul_smul, ← Matrix.mul_assoc, ← kc_mul, rep_mul_T hs hx, rep_mul_T hs hy, kc_mul, Matrix.mul_assoc,
      e, ← Matrix.mul_assoc, Matrix.smul_mul]
  calc kc (x.rep n s g) (y.rep n s g) * C A
      = ((s : ℂ) ^ 2)⁻¹ • (kc (x.rep n s g) (y.rep n s g) * (C A * C z.T) * (C z.T)ᴴ) := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc (C A), unit_right hs (facts hz).unit, Matrix.mul_smul, Matrix.mul_one,
          Matrix.mul_smul, smul_smul, inv_mul_cancel₀ (sq_ne hs), one_smul]
    _ = C A * z.rep n s g := by
        rw [e3, Irr.rep, Matrix.mul_smul, Matrix.mul_assoc (C A), Matrix.mul_assoc (C A)]

end Cpl

/-! ### The product with the inversion -/

open TabLin (psg inv2 psg_mul psg_xor kc_smul)

/-- **The irrep `(x, g/u)` of `G × Cᵢ`**: the inversion acts by `1` (`u = false`) or `-1`. -/
noncomputable def Irr.par (n : ℕ) [NeZero n] (s : ℤ) (x : Irr) (u : Bool)
    (g : QuaternionGroup n × Multiplicative (ZMod 2)) : Matrix (Fin x.d) (Fin x.d) ℂ := psg u g.2 • x.rep n s g.1

section Par

variable {n : ℕ} [NeZero n] {s : ℤ} {x y z : Irr}

theorem par_mul (hs : s ≠ 0) (h : irrOK n s x = true) (u : Bool) (g g' : QuaternionGroup n × Multiplicative (ZMod 2)) :
    x.par n s u (g * g') = x.par n s u g * x.par n s u g' := by
  simp only [Irr.par, Prod.fst_mul, Prod.snd_mul]
  rw [rep_mul hs h, psg_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-- **The couplings of `G` couple the irreps of `G × Cᵢ`** whose parities multiply. -/
theorem Cpl.par {A : MV (x.d * y.d) z.d} (h : Cpl n s x y z A) (u v : Bool)
    (g : QuaternionGroup n × Multiplicative (ZMod 2)) :
    kc (x.par n s u g) (y.par n s v g) * C A = C A * z.par n s (xor u v) g := by
  simp only [Irr.par]
  rw [kc_smul, Matrix.smul_mul, h.1, Matrix.mul_smul, psg_xor]

/-- The irreps of `G × Cᵢ` are pairwise inequivalent. -/
theorem par_schur_ne (hs : s ≠ 0) {u v : Bool} (hxy : neOK n x y = true ∨ (x = y ∧ u ≠ v)) (hx : irrOK n s x = true)
    (hy : irrOK n s y = true) {M : Matrix (Fin y.d) (Fin x.d) ℂ}
    (hM : ∀ g, y.par n s v g * M = M * x.par n s u g) : M = 0 := by
  have p1 : ∀ u, psg u 1 = 1 := fun u => by simp [psg]
  have h1 : ∀ g, y.rep n s g * M = M * x.rep n s g := fun g => by
    have := hM (g, 1)
    simpa only [Irr.par, p1, one_smul] using this
  rcases hxy with h | ⟨rfl, huv⟩
  · exact rep_schur_ne hs h hx hy h1
  · have e := hM (1, inv2)
    have h2 : inv2 ≠ 1 := by decide
    simp only [Irr.par, rep_one hs hx, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one] at e
    ext i j
    have e' := congrFun (congrFun e i) j
    cases u <;> cases v <;> try exact absurd rfl huv
    · simp only [psg, Bool.false_eq_true, false_and, ↓reduceIte, true_and, ne_eq, h2, not_false_eq_true,
        Matrix.smul_apply, smul_eq_mul, neg_mul, one_mul] at e'
      simpa using neg_eq_self.1 e'
    · simp only [psg, Bool.false_eq_true, false_and, ↓reduceIte, true_and, ne_eq, h2, not_false_eq_true,
        Matrix.smul_apply, smul_eq_mul, neg_mul, one_mul] at e'
      simpa using neg_eq_self.1 e'.symm

/-- The irreps of `G × Cᵢ` are irreducible. -/
theorem par_schur_eq (hs : s ≠ 0) {u : Bool} (hx : irrOK n s x = true) {M : Matrix (Fin x.d) (Fin x.d) ℂ}
    (hM : ∀ g, x.par n s u g * M = M * x.par n s u g) : ∃ t : ℂ, M = t • 1 :=
  rep_schur_eq hs hx fun g => by
    have p1 : psg u 1 = 1 := by simp [psg]
    have := hM (g, 1)
    simpa only [Irr.par, p1, one_smul] using this

end Par

end TabDih
