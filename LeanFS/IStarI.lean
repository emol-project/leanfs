import LeanFS.IStar

/-!
# Spin `5/2` is irreducible on `I*`: the channel `I′`

No element of `I*` separates the monomials of `V 5` (the orders are at most `10`): `S5` has the eigenvalue `1` on both
`x⁵` and `y⁵`. The argument:
* `ext5` : an `S5`-invariant subspace contains the components `c₁ x⁴y, …, c₄ xy⁴` and `c₀ x⁵ + c₅ y⁵` of its elements;
* `T5_0`, …, `T5_5` : the columns `colT0`, …, `colT5` of the matrix of Klein's `T` on `V 5`
  (`T = (a, b; b, -a)`, `a = aT`, `b = bT` purely imaginary,
  `a² + b² = -1`, `a² b² = 1/5`);
* from a nonzero vector of `⟨x⁵, y⁵⟩`, `T` gives `x⁴y` or `x³y²`; from any middle monomial `T` gives `x⁴y`; from `x⁴y`
  all middle monomials; from `x⁴y`, `x³y²` both `x⁵` and `y⁵` (two `2 × 2` determinants, `-50 a⁴b⁴ (a²+b²)`).
* **`irr_I5`, `endo_I5`** : spin `5/2` is irreducible on `I*` (already for the linear elements), `D = ℝ`.
-/

open ComplexConjugate MvPolynomial

namespace IStar

open Corep Su2Corep SpinRestrict

/-! ### `T` and its entries -/

lemma aT_conj' : conj aT = -aT := by
  rw [aT_conj, aT]
  linear_combination (-1 / 5 * ε - 1 / 5 * ε ^ 2 + 4 / 5 * ε ^ 3 - 2 / 5 * ε ^ 4 - 1 / 5 * ε ^ 6 - 1 / 5 * ε ^ 7
    + 2 / 5 * ε ^ 8 - 1 / 5 * ε ^ 11 + 1 / 5 * ε ^ 12) * eps_sum

lemma bT_conj' : conj bT = -bT := by
  rw [bT_conj, bT]
  linear_combination (2 / 5 * ε - 3 / 5 * ε ^ 2 + 2 / 5 * ε ^ 3 - 1 / 5 * ε ^ 4 + 2 / 5 * ε ^ 6 - 3 / 5 * ε ^ 7
    + 1 / 5 * ε ^ 8 + 2 / 5 * ε ^ 11 - 2 / 5 * ε ^ 12) * eps_sum

lemma t2_00 : t2.1.1 0 0 = aT := by simp [t2, T2, mk]
lemma t2_01 : t2.1.1 0 1 = bT := by simp [t2, T2, mk, bT_conj']
lemma t2_10 : t2.1.1 1 0 = bT := by simp [t2, T2, mk]
lemma t2_11 : t2.1.1 1 1 = -aT := by simp [t2, T2, mk, aT_conj']

lemma ab_sum : aT ^ 2 + bT ^ 2 = -1 := by
  have h := T_det
  rw [aT_conj', bT_conj'] at h
  linear_combination -h

lemma ab_prod : aT ^ 2 * bT ^ 2 = 1 / 5 := by
  rw [aT, bT]
  linear_combination (-1 / 5 + 1 / 5 * ε + 4 / 625 * ε ^ 4 - 117 / 625 * ε ^ 5 + 102 / 625 * ε ^ 6
    - 19 / 625 * ε ^ 7 + 7 / 125 * ε ^ 8 - 19 / 625 * ε ^ 9 - 23 / 625 * ε ^ 10 + 8 / 625 * ε ^ 11
    + 4 / 625 * ε ^ 12) * eps_sum

/-- `p A - q B ≠ 0` for `A = a²`, `B = b²` and the four pairs used below (`A + B = -1`, `A B = 1/5`). -/
lemma lin_ne {p q : ℂ} (hpq : p + q ≠ 0) (h5 : 5 * p * q ≠ (p + q) ^ 2) : p * aT ^ 2 - q * bT ^ 2 ≠ 0 := by
  intro h
  have hB : bT ^ 2 = -p / (p + q) := by
    field_simp
    linear_combination -h + p * ab_sum
  have hA : aT ^ 2 = -q / (p + q) := by
    field_simp
    linear_combination h + q * ab_sum
  have := ab_prod
  rw [hA, hB] at this
  field_simp at this
  exact h5 (by linear_combination this)

/-! ### The matrix of `T` on `V 5` -/

lemma sub_mono5 (j : Fin 6) : sub t2.1.1 (mono 5 j).1 =
    (C aT * X 0 + C bT * X 1) ^ (5 - (j : ℕ)) * (C bT * X 0 - C aT * X 1) ^ (j : ℕ) := by
  change sub t2.1.1 (X 0 ^ (5 - (j : ℕ)) * X 1 ^ (j : ℕ)) = _
  rw [map_mul, map_pow, map_pow, sub_X, sub_X]
  simp only [Fin.sum_univ_two, t2_00, t2_01, t2_10, t2_11, map_neg]
  ring

lemma mono_val (k : Fin 6) : (mono 5 k).1 = X 0 ^ (5 - (k : ℕ)) * X 1 ^ (k : ℕ) := rfl

/-- Column 0 of the matrix of `T` on `V 5`. -/
noncomputable def colT0 : Fin 6 → ℂ :=
  ![aT ^ 5, 5 * aT ^ 4 * bT, 10 * aT ^ 3 * bT ^ 2,
    10 * aT ^ 2 * bT ^ 3, 5 * aT * bT ^ 4, bT ^ 5]

lemma T5_0 : (spinH Istar 5).op (t2, 1) (mono 5 0) = ∑ i, colT0 i • mono 5 i := by
  apply Subtype.ext
  rw [spinH_lin, sub_mono5, AddSubmonoidClass.coe_finsetSum, Fin.sum_univ_six]
  simp only [colT0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.cons_val, Submodule.coe_smul, smul_eq_C_mul, mono_val, map_mul, map_pow, map_ofNat]
  norm_num [map_ofNat]
  ring

/-- Column 1 of the matrix of `T` on `V 5`. -/
noncomputable def colT1 : Fin 6 → ℂ :=
  ![aT ^ 4 * bT, 4 * aT ^ 3 * bT ^ 2 - aT ^ 5, 6 * aT ^ 2 * bT ^ 3 - 4 * aT ^ 4 * bT,
    4 * aT * bT ^ 4 - 6 * aT ^ 3 * bT ^ 2, bT ^ 5 - 4 * aT ^ 2 * bT ^ 3, -aT * bT ^ 4]

lemma T5_1 : (spinH Istar 5).op (t2, 1) (mono 5 1) = ∑ i, colT1 i • mono 5 i := by
  apply Subtype.ext
  rw [spinH_lin, sub_mono5, AddSubmonoidClass.coe_finsetSum, Fin.sum_univ_six]
  simp only [colT1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.cons_val, Submodule.coe_smul, smul_eq_C_mul, mono_val, map_sub, map_mul, map_pow,
    map_neg, map_ofNat]
  norm_num [map_ofNat]
  ring

/-- Column 2 of the matrix of `T` on `V 5`. -/
noncomputable def colT2 : Fin 6 → ℂ :=
  ![aT ^ 3 * bT ^ 2, 3 * aT ^ 2 * bT ^ 3 - 2 * aT ^ 4 * bT, 3 * aT * bT ^ 4 - 6 * aT ^ 3 * bT ^ 2 + aT ^ 5,
    bT ^ 5 - 6 * aT ^ 2 * bT ^ 3 + 3 * aT ^ 4 * bT, -2 * aT * bT ^ 4 + 3 * aT ^ 3 * bT ^ 2, aT ^ 2 * bT ^ 3]

lemma T5_2 : (spinH Istar 5).op (t2, 1) (mono 5 2) = ∑ i, colT2 i • mono 5 i := by
  apply Subtype.ext
  rw [spinH_lin, sub_mono5, AddSubmonoidClass.coe_finsetSum, Fin.sum_univ_six]
  simp only [colT2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.cons_val, Submodule.coe_smul, smul_eq_C_mul, mono_val, map_sub, map_mul, map_pow,
    map_ofNat]
  norm_num [map_ofNat]
  ring

/-- Column 3 of the matrix of `T` on `V 5`. -/
noncomputable def colT3 : Fin 6 → ℂ :=
  ![aT ^ 2 * bT ^ 3, 2 * aT * bT ^ 4 - 3 * aT ^ 3 * bT ^ 2, bT ^ 5 - 6 * aT ^ 2 * bT ^ 3 + 3 * aT ^ 4 * bT,
    -3 * aT * bT ^ 4 + 6 * aT ^ 3 * bT ^ 2 - aT ^ 5, 3 * aT ^ 2 * bT ^ 3 - 2 * aT ^ 4 * bT, -aT ^ 3 * bT ^ 2]

lemma T5_3 : (spinH Istar 5).op (t2, 1) (mono 5 3) = ∑ i, colT3 i • mono 5 i := by
  apply Subtype.ext
  rw [spinH_lin, sub_mono5, AddSubmonoidClass.coe_finsetSum, Fin.sum_univ_six]
  simp only [colT3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.cons_val, Submodule.coe_smul, smul_eq_C_mul, mono_val, map_sub, map_mul, map_pow,
    map_neg, map_ofNat]
  norm_num [map_ofNat]
  ring

/-- Column 4 of the matrix of `T` on `V 5`. -/
noncomputable def colT4 : Fin 6 → ℂ :=
  ![aT * bT ^ 4, bT ^ 5 - 4 * aT ^ 2 * bT ^ 3, -4 * aT * bT ^ 4 + 6 * aT ^ 3 * bT ^ 2,
    6 * aT ^ 2 * bT ^ 3 - 4 * aT ^ 4 * bT, -4 * aT ^ 3 * bT ^ 2 + aT ^ 5, aT ^ 4 * bT]

lemma T5_4 : (spinH Istar 5).op (t2, 1) (mono 5 4) = ∑ i, colT4 i • mono 5 i := by
  apply Subtype.ext
  rw [spinH_lin, sub_mono5, AddSubmonoidClass.coe_finsetSum, Fin.sum_univ_six]
  simp only [colT4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.cons_val, Submodule.coe_smul, smul_eq_C_mul, mono_val, map_sub, map_mul, map_pow,
    map_ofNat]
  norm_num [map_ofNat]
  ring

/-- Column 5 of the matrix of `T` on `V 5`. -/
noncomputable def colT5 : Fin 6 → ℂ :=
  ![bT ^ 5, -5 * aT * bT ^ 4, 10 * aT ^ 2 * bT ^ 3,
    -10 * aT ^ 3 * bT ^ 2, 5 * aT ^ 4 * bT, -aT ^ 5]

lemma T5_5 : (spinH Istar 5).op (t2, 1) (mono 5 5) = ∑ i, colT5 i • mono 5 i := by
  apply Subtype.ext
  rw [spinH_lin, sub_mono5, AddSubmonoidClass.coe_finsetSum, Fin.sum_univ_six]
  simp only [colT5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.cons_val, Submodule.coe_smul, smul_eq_C_mul, mono_val, map_mul, map_pow, map_neg,
    map_ofNat]
  norm_num [map_ofNat]
  ring

/-! ### Extraction by `S5` -/

lemma eps_pow (k : ℕ) : ε ^ k = ε ^ (k % 5) := by
  conv_lhs => rw [← Nat.div_add_mod k 5, pow_add, pow_mul, eps5, one_pow, one_mul]

lemma S5_mono (q : Fin 6) : (spinH Istar 5).op (s5, 1) (mono 5 q) = ε ^ ((4 * (q : ℕ)) % 5) • mono 5 q := by
  rw [op_diagH s5 q s5_01 s5_10, s5_00, s5_11, ← pow_mul, ← pow_mul, ← pow_add, eps_pow]
  fin_cases q <;> rfl

lemma eps_inj : Function.Injective fun w : Fin 5 => ε ^ (w : ℕ) := fun k l h =>
  Fin.ext (eps_prim.pow_inj k.2 l.2 h)



/-- The components of `∑ c q • mono 5 q` by the eigenvalues `1, ε, ε², ε³, ε⁴` of `S5`. -/
noncomputable def xs5 (c : Fin 6 → ℂ) : Fin 5 → V 5 :=
  ![c 0 • mono 5 0 + c 5 • mono 5 5, c 4 • mono 5 4, c 3 • mono 5 3, c 2 • mono 5 2, c 1 • mono 5 1]

lemma S5_smul (d : ℂ) (q : Fin 6) (w : ℕ) (hw : (4 * (q : ℕ)) % 5 = w) :
    (spinH Istar 5).op (s5, 1) (d • mono 5 q) = ε ^ w • d • mono 5 q := by
  rw [spinH_smul, S5_mono, hw, smul_comm]

lemma xs5_eigen (c : Fin 6 → ℂ) (w : Fin 5) (d : ℂ) :
    (spinH Istar 5).op (s5, 1) (d • xs5 c w) = (d * ε ^ (w : ℕ)) • xs5 c w := by
  rw [spinH_smul, mul_smul]
  congr 1
  fin_cases w
  · change (spinH Istar 5).op (s5, 1) (c 0 • mono 5 0 + c 5 • mono 5 5) = ε ^ 0 • (c 0 • mono 5 0 + c 5 • mono 5 5)
    rw [map_add, S5_smul _ 0 0 rfl, S5_smul _ 5 0 rfl, smul_add]
  · exact S5_smul _ 4 1 rfl
  · exact S5_smul _ 3 2 rfl
  · exact S5_smul _ 2 3 rfl
  · exact S5_smul _ 1 4 rfl

lemma xs5_sum (c : Fin 6 → ℂ) : ∑ w ∈ Finset.univ, xs5 c w = ∑ q, c q • mono 5 q := by
  rw [Fin.sum_univ_five, Fin.sum_univ_six]
  change c 0 • mono 5 0 + c 5 • mono 5 5 + c 4 • mono 5 4 + c 3 • mono 5 3 + c 2 • mono 5 2 + c 1 • mono 5 1 = _
  abel

/-- **An `S5`-invariant subspace contains the components of its elements**: the middle monomials one by one,
`x⁵` and `y⁵` together. -/
lemma ext5 {p : Submodule ℂ (V 5)} (hp : ∀ v ∈ p, (spinH Istar 5).op (s5, 1) v ∈ p) (c : Fin 6 → ℂ)
    (hc : ∑ q, c q • mono 5 q ∈ p) :
    c 0 • mono 5 0 + c 5 • mono 5 5 ∈ p ∧ c 1 • mono 5 1 ∈ p ∧ c 2 • mono 5 2 ∈ p ∧ c 3 • mono 5 3 ∈ p ∧
      c 4 • mono 5 4 ∈ p := by
  have h := LS.extract p ((spinH Istar 5).op (s5, 1)) hp (fun t y => map_sum _ y t) eps_inj Finset.univ (xs5 c)
    (xs5_eigen c) ((xs5_sum c).symm ▸ hc)
  exact ⟨h 0 (Finset.mem_univ _), h 4 (Finset.mem_univ _), h 3 (Finset.mem_univ _), h 2 (Finset.mem_univ _),
    h 1 (Finset.mem_univ _)⟩

/-! ### The nonzero entries -/

lemma a_ne : aT ≠ 0 := aT_ne
lemma b_ne : bT ≠ 0 := bT_ne

lemma f14 : -1 * aT ^ 2 - -4 * bT ^ 2 ≠ 0 := lin_ne (by norm_num) (by norm_num)
lemma f23 : -2 * aT ^ 2 - -3 * bT ^ 2 ≠ 0 := lin_ne (by norm_num) (by norm_num)
lemma f32 : -3 * aT ^ 2 - -2 * bT ^ 2 ≠ 0 := lin_ne (by norm_num) (by norm_num)
lemma f41 : -4 * aT ^ 2 - -1 * bT ^ 2 ≠ 0 := lin_ne (by norm_num) (by norm_num)

lemma ne_of_eq {x y : ℂ} (h : x = y) (hy : y ≠ 0) : x ≠ 0 := h ▸ hy

lemma c11 : colT1 1 ≠ 0 :=
  ne_of_eq (by simp [colT1]; ring) (mul_ne_zero (pow_ne_zero 3 a_ne) f14)
lemma c12 : colT2 1 ≠ 0 :=
  ne_of_eq (by simp [colT2]; ring) (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 a_ne) b_ne) f23)
lemma c13 : colT3 1 ≠ 0 :=
  ne_of_eq (by simp [colT3]; ring) (mul_ne_zero (mul_ne_zero a_ne (pow_ne_zero 2 b_ne)) f32)
lemma c14 : colT4 1 ≠ 0 :=
  ne_of_eq (by simp [colT4]; ring) (mul_ne_zero (pow_ne_zero 3 b_ne) f41)
lemma c21 : colT1 2 ≠ 0 :=
  ne_of_eq (by simp [colT1]; ring) (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 a_ne)) b_ne) f23)
lemma c31 : colT1 3 ≠ 0 :=
  ne_of_eq (by simp [colT1]; ring) (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero a_ne) (pow_ne_zero 2 b_ne)) f32)
lemma c41 : colT1 4 ≠ 0 :=
  ne_of_eq (by simp [colT1]; ring) (mul_ne_zero (pow_ne_zero 3 b_ne) f41)

lemma ab4 : aT ^ 4 * bT ^ 4 ≠ 0 := mul_ne_zero (pow_ne_zero 4 a_ne) (pow_ne_zero 4 b_ne)

/-- The determinant for `x⁵`, `y⁵` from `T x⁴y`, `T x³y²`. -/
lemma dzero : colT1 0 * colT2 5 - colT1 5 * colT2 0 ≠ 0 :=
  ne_of_eq (show _ = aT ^ 4 * bT ^ 4 * (aT ^ 2 + bT ^ 2) by simp [colT1, colT2]; ring)
    (by rw [ab_sum]; exact mul_ne_zero ab4 (by norm_num))

/-- The determinant for `x⁴y`, `x³y²` from `T` of a vector of `⟨x⁵, y⁵⟩`. -/
lemma dmid : colT0 1 * colT5 2 - colT5 1 * colT0 2 ≠ 0 :=
  ne_of_eq (show _ = 50 * (aT ^ 4 * bT ^ 4) * (aT ^ 2 + bT ^ 2) by simp [colT0, colT5]; ring)
    (by rw [ab_sum]; exact mul_ne_zero (mul_ne_zero (by norm_num) ab4) (by norm_num))

/-! ### Irreducibility -/

section Irr

variable {p : Submodule ℂ (V 5)} (hp : ∀ h : Istar, ∀ v ∈ p, (spinH Istar 5).op (h, 1) v ∈ p)
include hp

omit hp in
lemma smul_mem_iff' {c : ℂ} (hc : c ≠ 0) {v : V 5} (h : c • v ∈ p) : v ∈ p := by
  have := p.smul_mem c⁻¹ h
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this

/-- The components of `T v` for `T v = ∑ col i • mono 5 i`. -/
lemma fromT {v : V 5} (hv : v ∈ p) {col : Fin 6 → ℂ} (hT : (spinH Istar 5).op (t2, 1) v = ∑ i, col i • mono 5 i) :
    col 0 • mono 5 0 + col 5 • mono 5 5 ∈ p ∧ col 1 • mono 5 1 ∈ p ∧ col 2 • mono 5 2 ∈ p ∧
      col 3 • mono 5 3 ∈ p ∧ col 4 • mono 5 4 ∈ p :=
  ext5 (hp s5) col (hT ▸ hp t2 v hv)

/-- From a middle monomial to `x⁴y`. -/
lemma m1_of {j : Fin 6} (hj : mono 5 j ∈ p) (h1 : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) : mono 5 1 ∈ p := by
  rcases h1 with rfl | rfl | rfl | rfl
  · exact smul_mem_iff' c11 (fromT hp hj T5_1).2.1
  · exact smul_mem_iff' c12 (fromT hp hj T5_2).2.1
  · exact smul_mem_iff' c13 (fromT hp hj T5_3).2.1
  · exact smul_mem_iff' c14 (fromT hp hj T5_4).2.1

/-- From `x⁴y` to everything. -/
lemma all_of_m1 (h1 : mono 5 1 ∈ p) : ∀ q, mono 5 q ∈ p := by
  have h2 := smul_mem_iff' c21 (fromT hp h1 T5_1).2.2.1
  have h3 := smul_mem_iff' c31 (fromT hp h1 T5_1).2.2.2.1
  have h4 := smul_mem_iff' c41 (fromT hp h1 T5_1).2.2.2.2
  have w1 := (fromT hp h1 T5_1).1
  have w2 := (fromT hp h2 T5_2).1
  have e0 : colT2 5 • (colT1 0 • mono 5 0 + colT1 5 • mono 5 5) - colT1 5 • (colT2 0 • mono 5 0 + colT2 5 • mono 5 5)
      = (colT1 0 * colT2 5 - colT1 5 * colT2 0) • mono 5 0 := by module
  have e5 : colT1 0 • (colT2 0 • mono 5 0 + colT2 5 • mono 5 5) - colT2 0 • (colT1 0 • mono 5 0 + colT1 5 • mono 5 5)
      = (colT1 0 * colT2 5 - colT1 5 * colT2 0) • mono 5 5 := by module
  have h0 := smul_mem_iff' dzero (e0 ▸ p.sub_mem (p.smul_mem _ w1) (p.smul_mem _ w2))
  have h5 := smul_mem_iff' dzero (e5 ▸ p.sub_mem (p.smul_mem _ w2) (p.smul_mem _ w1))
  intro q
  fin_cases q
  exacts [h0, h1, h2, h3, h4, h5]

/-- **Spin `5/2` is irreducible on `I*`**, already for the linear elements. -/
theorem irr_lin5 : p = ⊥ ∨ p = ⊤ := by
  refine or_iff_not_imp_left.mpr fun hbot => ?_
  obtain ⟨v, hv, hv0⟩ := p.ne_bot_iff.mp hbot
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (mono_span 5 v)
  obtain ⟨h0, h1, h2, h3, h4⟩ := ext5 (hp s5) c (hc ▸ hv)
  have hm1 : mono 5 1 ∈ p := by
    by_cases k1 : c 1 = 0
    · by_cases k2 : c 2 = 0
      · by_cases k3 : c 3 = 0
        · by_cases k4 : c 4 = 0
          · -- `v = c₀ x⁵ + c₅ y⁵`
            have hT : (spinH Istar 5).op (t2, 1) (c 0 • mono 5 0 + c 5 • mono 5 5)
                = ∑ i, (c 0 * colT0 i + c 5 * colT5 i) • mono 5 i := by
              rw [map_add, spinH_smul, spinH_smul, T5_0, T5_5, Finset.smul_sum, Finset.smul_sum,
                ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, smul_smul, ← add_smul]
            obtain ⟨-, g1, g2, -, -⟩ := fromT hp h0 hT
            by_cases z1 : c 0 * colT0 1 + c 5 * colT5 1 = 0
            · by_cases z2 : c 0 * colT0 2 + c 5 * colT5 2 = 0
              · exfalso
                have e0 : c 0 = 0 := by
                  have := mul_eq_zero.mp (show (colT0 1 * colT5 2 - colT5 1 * colT0 2) * c 0 = 0 by
                    linear_combination colT5 2 * z1 - colT5 1 * z2)
                  exact this.resolve_left dmid
                have e5 : c 5 = 0 := by
                  have := mul_eq_zero.mp (show (colT0 1 * colT5 2 - colT5 1 * colT0 2) * c 5 = 0 by
                    linear_combination -colT0 2 * z1 + colT0 1 * z2)
                  exact this.resolve_left dmid
                apply hv0
                rw [← hc, Fin.sum_univ_six, e0, e5, k1, k2, k3, k4]
                simp
              · exact m1_of hp (smul_mem_iff' z2 g2) (Or.inr (Or.inl rfl))
            · exact smul_mem_iff' z1 g1
          · exact m1_of hp (smul_mem_iff' k4 h4) (Or.inr (Or.inr (Or.inr rfl)))
        · exact m1_of hp (smul_mem_iff' k3 h3) (Or.inr (Or.inr (Or.inl rfl)))
      · exact m1_of hp (smul_mem_iff' k2 h2) (Or.inr (Or.inl rfl))
    · exact smul_mem_iff' k1 h1
  have hall := all_of_m1 hp hm1
  rw [eq_top_iff]
  refine fun w _ => Submodule.span_le.mpr ?_ (mono_span 5 w)
  rintro _ ⟨j, rfl⟩
  exact hall j

end Irr

/-- `I′`, spin `5/2`. -/
noncomputable abbrev cI' : Cor (antiT (G₀ := Istar)) (V 5) := spinH Istar 5

/-- **Spin `5/2` is irreducible on `I*`.** -/
theorem irr_I5 : Irreducible cI' := ⟨inferInstance, fun _ hp => irr_lin5 fun h => hp (h, 1)⟩

/-- **`D = ℝ` for spin `5/2` on `I*`.** -/
theorem endo_I5 {f : V 5 →ₗ[ℂ] V 5} (hf : Comm cI' cI' f) : ∃ x : ℝ, ∀ v, f v = (x : ℂ) • v :=
  endo_real_of_lin (fun _ hp => irr_lin5 hp) hf

end IStar