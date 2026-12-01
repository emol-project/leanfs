import LeanFS.SpinRestrict

/-!
# The icosahedral double group `I*` and its channels from spins `0, …, 2`

* `ε = e^{2πi/5}` with `ε⁵ = 1`, `1 + ε + ε² + ε³ + ε⁴ = 0`, `conj ε = ε⁴`. Identities in `ℚ(ε)` are closed by
  `linear_combination q * eps_sum`; nonvanishing by a Bézout identity with `1 + ε + ε² + ε³ + ε⁴`.
* `S5`, `T2` : **Klein's generators** (Vorlesungen über das Ikosaeder, 1884): `diag(ε³, ε²)` and
  `(1/√5) (-(ε - ε⁴), ε² - ε³; ε² - ε³, ε - ε⁴)`; with `√5 = ε - ε² - ε³ + ε⁴` the entries are
  `aT = -(ε + 2ε² - 2ε³ - ε⁴)/5`, `bT = (2ε - ε² + ε³ - 2ε⁴)/5`, in `ℚ(ε)`.
* `Istar` : **the icosahedral double group**, the subgroup of SU(2) they generate (order 120, checked in
  `tools/istar_probe.py`). With time reversal the group is `Istar × Z₄`.
* `evI_inj` : `S5` separates the monomials of `V n` for `n ≤ 4` (its eigenvalues `ε^{3n - q}` are distinct).
* `irr_I`, `endo_I` : **the spins `0, 1/2, 1, 3/2, 2` are irreducible on `I*`, with `D = ℝ`**: the channels
  `A`, `E₁′`, `T₁`, `G′`, `H`.
-/

open ComplexConjugate

namespace IStar

open Corep Su2Corep SpinRestrict

/-! ### The fifth roots of unity -/

/-- `ε = e^{2πi/5}`. -/
noncomputable def ε : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)

lemma eps_prim : IsPrimitiveRoot ε 5 := by
  unfold ε
  simpa using Complex.isPrimitiveRoot_exp 5 (by norm_num)

lemma eps5 : ε ^ 5 = 1 := eps_prim.pow_eq_one

lemma eps_ne : ε ≠ 0 := Complex.exp_ne_zero _

lemma eps_sum : 1 + ε + ε ^ 2 + ε ^ 3 + ε ^ 4 = 0 := by
  have h := eps_prim.geom_sum_eq_zero (by norm_num : 1 < 5)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add] at h
  linear_combination h

lemma eps_conj : conj ε = ε ^ 4 := by
  have h1 : conj ε * ε = 1 := by
    rw [ε, ← Complex.exp_conj, ← Complex.exp_add]
    have : conj (2 * Real.pi * Complex.I / 5 : ℂ) + 2 * Real.pi * Complex.I / 5 = 0 := by
      simp [map_div₀, map_ofNat]; ring
    rw [this, Complex.exp_zero]
  have h2 : ε ^ 4 * ε = 1 := by rw [← pow_succ, eps5]
  exact mul_right_cancel₀ eps_ne (h1.trans h2.symm)

/-! ### Klein's generators -/

/-- The `(0, 0)` entry of Klein's `T`, `-(ε - ε⁴)/√5`. -/
noncomputable def aT : ℂ := -(ε + 2 * ε ^ 2 - 2 * ε ^ 3 - ε ^ 4) / 5
/-- The `(1, 0)` entry of Klein's `T`, `(ε² - ε³)/√5`. -/
noncomputable def bT : ℂ := (2 * ε - ε ^ 2 + ε ^ 3 - 2 * ε ^ 4) / 5

lemma aT_conj : conj aT = -(ε ^ 4 + 2 * ε ^ 8 - 2 * ε ^ 12 - ε ^ 16) / 5 := by
  simp only [aT, map_div₀, map_neg, map_add, map_sub, map_mul, map_pow, eps_conj, map_ofNat]
  ring

lemma bT_conj : conj bT = (2 * ε ^ 4 - ε ^ 8 + ε ^ 12 - 2 * ε ^ 16) / 5 := by
  simp only [bT, map_div₀, map_add, map_sub, map_mul, map_pow, eps_conj, map_ofNat]
  ring

lemma T_det : aT * conj aT + bT * conj bT = 1 := by
  rw [aT_conj, bT_conj, aT, bT]
  linear_combination (-1 + ε - 4 / 5 * ε ^ 5 + 4 / 5 * ε ^ 6 - 1 / 5 * ε ^ 8 + 1 / 5 * ε ^ 9 - 3 / 5 * ε ^ 10
    + 2 / 5 * ε ^ 11 + 1 / 5 * ε ^ 12 - 1 / 5 * ε ^ 13 - 1 / 5 * ε ^ 15 + 1 / 5 * ε ^ 16) * eps_sum

lemma aT_ne : aT ≠ 0 := by
  intro h
  have hN : ε + 2 * ε ^ 2 - 2 * ε ^ 3 - ε ^ 4 = 0 := by
    rw [aT] at h
    linear_combination -5 * h
  have : (1 : ℂ) = 0 := by
    linear_combination (-1 / 5 * ε ^ 2 + 1 / 5 * ε ^ 3) * hN + (1 - ε + 1 / 5 * ε ^ 3) * eps_sum
  exact one_ne_zero this

lemma bT_ne : bT ≠ 0 := by
  intro h
  have hN : 2 * ε - ε ^ 2 + ε ^ 3 - 2 * ε ^ 4 = 0 := by
    rw [bT] at h
    linear_combination 5 * h
  have : (1 : ℂ) = 0 := by
    linear_combination (-1 / 5 - 2 / 5 * ε - 1 / 5 * ε ^ 2 - 1 / 5 * ε ^ 3) * hN
      + (1 - 3 / 5 * ε + 1 / 5 * ε ^ 2 - 2 / 5 * ε ^ 3) * eps_sum
  exact one_ne_zero this

lemma eps3_det : ε ^ 3 * conj (ε ^ 3) + 0 * conj 0 = 1 := by
  rw [map_pow, eps_conj, ← pow_mul, ← pow_add, zero_mul, add_zero,
    show 3 + 4 * 3 = 5 * 3 by norm_num, pow_mul, eps5, one_pow]

/-- **Klein's `S`**: the rotation by `4π/5` about the `z` axis, `diag(ε³, ε²)`. -/
noncomputable def S5 : SU2 := mk (ε ^ 3) 0 eps3_det

/-- **Klein's `T`**: a rotation by `π`. -/
noncomputable def T2 : SU2 := mk aT bT T_det

/-- **The icosahedral double group** inside SU(2). -/
noncomputable def Istar : Subgroup SU2 := Subgroup.closure {S5, T2}

noncomputable def s5 : Istar := ⟨S5, Subgroup.subset_closure (by simp)⟩
noncomputable def t2 : Istar := ⟨T2, Subgroup.subset_closure (by simp)⟩

lemma s5_01 : s5.1.1 0 1 = 0 := by simp [s5, S5, mk]
lemma s5_10 : s5.1.1 1 0 = 0 := by simp [s5, S5, mk]
lemma s5_00 : s5.1.1 0 0 = ε ^ 3 := by simp [s5, S5, mk]
lemma s5_11 : s5.1.1 1 1 = ε ^ 12 := by
  simp only [s5, S5, mk, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, map_pow, eps_conj, ← pow_mul]

/-- **`S5` separates the monomials of `V n`, `n ≤ 4`**: `ε^{3(n-q)} ε^{12q}` are distinct for `q = 0, …, n`. -/
lemma evI_inj {n : ℕ} (hn : n ≤ 4) :
    Function.Injective fun q : Fin (n + 1) => (ε ^ 3) ^ (n - q) * (ε ^ 12) ^ (q : ℕ) := by
  have he : ∀ q : Fin (n + 1), ((ε ^ 3) ^ (n - q) * (ε ^ 12) ^ (q : ℕ)) * ε ^ (q : ℕ) = ε ^ (3 * n) := by
    intro q
    have hq : (q : ℕ) ≤ n := Nat.lt_succ_iff.mp q.2
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add,
      show 3 * (n - q) + 12 * q + q = 3 * n + 5 * (2 * q) by omega, pow_add, pow_mul ε 5 (2 * q), eps5, one_pow,
      mul_one]
  intro k l hkl
  simp only at hkl
  have h1 := he k
  rw [hkl, ← he l] at h1
  have hne : (ε ^ 3) ^ (n - l) * (ε ^ 12) ^ (l : ℕ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ eps_ne)) (pow_ne_zero _ (pow_ne_zero _ eps_ne))
  exact Fin.ext (eps_prim.pow_inj (by omega) (by omega) (mul_left_cancel₀ hne h1))

lemma hev {n : ℕ} (hn : n ≤ 4) :
    Function.Injective fun q : Fin (n + 1) => s5.1.1 0 0 ^ (n - q) * s5.1.1 1 1 ^ (q : ℕ) := by
  simpa only [s5_00, s5_11] using evI_inj hn

/-- **Klein's `T` has no zero entry.** -/
lemma t2_ne : ∀ i j, t2.1.1 i j ≠ 0 := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [t2, T2, mk, aT_ne, bT_ne]

/-! ### The channels from spins `0, …, 2` -/

/-- `A`, spin `0`. -/
noncomputable abbrev cA : Cor (antiT (G₀ := Istar)) (V 0) := spinH Istar 0
/-- `E₁′`, spin `1/2`. -/
noncomputable abbrev cE1 : Cor (antiT (G₀ := Istar)) (V 1) := spinH Istar 1
/-- `T₁`, spin `1`. -/
noncomputable abbrev cT1 : Cor (antiT (G₀ := Istar)) (V 2) := spinH Istar 2
/-- `G′`, spin `3/2`. -/
noncomputable abbrev cG' : Cor (antiT (G₀ := Istar)) (V 3) := spinH Istar 3
/-- `H`, spin `2`. -/
noncomputable abbrev cH : Cor (antiT (G₀ := Istar)) (V 4) := spinH Istar 4

/-- **Spin `n/2`, `n ≤ 4`, is irreducible on `I*`.** -/
theorem irr_I {n : ℕ} (hn : n ≤ 4) : Irreducible (spinH Istar n) :=
  irr_spinH s5 t2 s5_01 s5_10 (hev hn) t2_ne

/-- **`D = ℝ` for spin `n/2`, `n ≤ 4`, on `I*`.** -/
theorem endo_I {n : ℕ} (hn : n ≤ 4) {f : V n →ₗ[ℂ] V n} (hf : Comm (spinH Istar n) (spinH Istar n) f) :
    ∃ x : ℝ, ∀ v, f v = (x : ℂ) • v :=
  endo_spinH s5 t2 s5_01 s5_10 (hev hn) t2_ne hf

end IStar
