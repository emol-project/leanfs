import LeanFS.SpinRestrict

/-!
# The octahedral double group `O*` and its channels from spins `0, 1/2, 1, 3/2`

* `C4`, `C3` : the generators of Damhus–Harnung–Schäffer (Theor. Chim. Acta 65, 419 (1984), Fig. 1a): a rotation by
  `π/2` about the `z` axis, `diag(e^{iπ/4}, e^{-iπ/4})` (the inverse of their `C₄^{Z*}`; the same group), and the
  rotation by `2π/3` about `(1, 1, 1)`, `((1-i)/2, -(1+i)/2; (1-i)/2, (1+i)/2)`.
* `Ostar` : **the octahedral double group**, the subgroup of SU(2) they generate (order 48, checked in
  `tools/ostar_probe.py`). With time reversal the group is `Ostar × Z₄`.
* `evO_inj` : `C4` separates the monomials of `V n` for `n ≤ 3` (its eigenvalues are distinct eighth roots of unity).
* `cA1`, `cE1`, `cT1`, `cU` : **the channels `A₁`, `E₁ = Γ₆`, `T₁`, `U = Γ₈`**, the spins `0, 1/2, 1, 3/2` seen by
  `O*`: irreducible (`irr_A1`, …), `D = ℝ` (`endo_A1`, …), `T² = (-1)ⁿ` (`T_sq_O`). The other four channels
  (`A₂`, `E`, `T₂`, `E₂ = Γ₇`) are subspaces of spins `2, 5/2, 3` (to come).
-/

open ComplexConjugate

namespace OStar

open Corep Su2Corep SpinRestrict

/-- The rotation by `π/2` about the `z` axis: `diag(ζ, ζ̄)`, `ζ = e^{iπ/4}`. -/
noncomputable def C4 : SU2 := (tor 3).1

/-- The rotation by `2π/3` about `(1, 1, 1)`. -/
noncomputable def C3 : SU2 := mk ((1 - Complex.I) / 2) ((1 - Complex.I) / 2) (by
  rw [map_div₀, map_sub, map_one, Complex.conj_I, map_ofNat]
  ring_nf
  rw [Complex.I_sq]
  ring)

/-- **The octahedral double group** inside SU(2). -/
noncomputable def Ostar : Subgroup SU2 := Subgroup.closure {C4, C3}

/-- The generators as elements of `O*`. -/
noncomputable def d4 : Ostar := ⟨C4, Subgroup.subset_closure (by simp)⟩
noncomputable def r3 : Ostar := ⟨C3, Subgroup.subset_closure (by simp)⟩

lemma d4_01 : d4.1.1 0 1 = 0 := by simp [d4, C4, tor, mk]
lemma d4_10 : d4.1.1 1 0 = 0 := by simp [d4, C4, tor, mk]
lemma d4_00 : d4.1.1 0 0 = zz 3 := by simp [d4, C4, tor, mk]
lemma d4_11 : d4.1.1 1 1 = conj (zz 3) := by simp [d4, C4, tor, mk]

/-- **`C4` separates the monomials of `V n`, `n ≤ 3`**: `ζⁿ⁻ᵠ ζ̄ᵠ = ζⁿ⁻²ᵠ` are distinct for `q = 0, …, n`. -/
lemma evO_inj {n : ℕ} (hn : n ≤ 3) :
    Function.Injective fun q : Fin (n + 1) => zz 3 ^ (n - q) * conj (zz 3) ^ (q : ℕ) := by
  have hz : zz 3 ≠ 0 := Complex.exp_ne_zero _
  have hz' : conj (zz 3) = (zz 3)⁻¹ := eq_inv_of_mul_eq_one_right (zz_conj 3)
  have hp : IsPrimitiveRoot (zz 3 ^ 2) 4 := by
    have h := Complex.isPrimitiveRoot_exp 4 (by omega)
    have e : zz 3 ^ 2 = Complex.exp (2 * Real.pi * Complex.I / ((4 : ℕ) : ℂ)) := by
      rw [zz, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rwa [e]
  have he : ∀ k : Fin (n + 1), (zz 3 ^ (n - k) * conj (zz 3) ^ (k : ℕ)) * (zz 3 ^ 2) ^ (k : ℕ) = zz 3 ^ n := by
    intro k
    rw [hz', ← pow_mul, inv_pow]
    have : zz 3 ^ n = zz 3 ^ (n - k) * zz 3 ^ (k : ℕ) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [this, two_mul, pow_add]
    field_simp
  intro k l hkl
  have h1 := he k
  simp only at hkl
  rw [hkl, ← he l] at h1
  have hne : zz 3 ^ (n - l) * conj (zz 3) ^ (l : ℕ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hz) (pow_ne_zero _ (by rw [hz']; exact inv_ne_zero hz))
  exact Fin.ext (hp.pow_inj (by omega) (by omega) (mul_left_cancel₀ hne h1))

lemma hev {n : ℕ} (hn : n ≤ 3) :
    Function.Injective fun q : Fin (n + 1) => d4.1.1 0 0 ^ (n - q) * d4.1.1 1 1 ^ (q : ℕ) := by
  simpa only [d4_00, d4_11] using evO_inj hn

lemma one_sub_I : (1 - Complex.I) / 2 ≠ 0 := div_ne_zero (fun h => by
  have := congrArg Complex.im h
  simp at this) two_ne_zero

lemma one_add_I : (1 + Complex.I) / 2 ≠ 0 := div_ne_zero (fun h => by
  have := congrArg Complex.im h
  simp at this) two_ne_zero

/-- **`C3` has no zero entry.** -/
lemma r3_ne : ∀ i j, r3.1.1 i j ≠ 0 := by
  have c : conj ((1 - Complex.I) / 2) = (1 + Complex.I) / 2 := by
    rw [map_div₀, map_sub, map_one, Complex.conj_I, map_ofNat, sub_neg_eq_add]
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [r3, C3, mk, Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, c] <;>
    first | exact one_sub_I | exact one_add_I | exact neg_ne_zero.mpr one_add_I

/-! ### The channels from spins `0, 1/2, 1, 3/2` -/

/-- `A₁`, spin `0`. -/
noncomputable abbrev cA1 : Cor (antiT (G₀ := Ostar)) (V 0) := spinH Ostar 0
/-- `E₁ = Γ₆`, spin `1/2`. -/
noncomputable abbrev cE1 : Cor (antiT (G₀ := Ostar)) (V 1) := spinH Ostar 1
/-- `T₁`, spin `1`. -/
noncomputable abbrev cT1 : Cor (antiT (G₀ := Ostar)) (V 2) := spinH Ostar 2
/-- `U = Γ₈`, spin `3/2`. -/
noncomputable abbrev cU : Cor (antiT (G₀ := Ostar)) (V 3) := spinH Ostar 3

/-- **Spin `n/2`, `n ≤ 3`, is irreducible on `O*`.** -/
theorem irr_O {n : ℕ} (hn : n ≤ 3) : Irreducible (spinH Ostar n) :=
  irr_spinH d4 r3 d4_01 d4_10 (hev hn) r3_ne

/-- **`D = ℝ` for spin `n/2`, `n ≤ 3`, on `O*`.** -/
theorem endo_O {n : ℕ} (hn : n ≤ 3) {f : V n →ₗ[ℂ] V n} (hf : Comm (spinH Ostar n) (spinH Ostar n) f) :
    ∃ x : ℝ, ∀ v, f v = (x : ℂ) • v :=
  endo_spinH d4 r3 d4_01 d4_10 (hev hn) r3_ne hf

theorem irr_A1 : Irreducible cA1 := irr_O (by norm_num)
theorem irr_E1 : Irreducible cE1 := irr_O (by norm_num)
theorem irr_T1 : Irreducible cT1 := irr_O (by norm_num)
theorem irr_U : Irreducible cU := irr_O (by norm_num)

/-- **`T² = (-1)ⁿ`**: `+1` on `A₁`, `T₁`, `-1` on the spinors `E₁`, `U`. -/
theorem T_sq_O (n : ℕ) (v : V n) :
    (spinH Ostar n).op (1, Multiplicative.ofAdd 1) ((spinH Ostar n).op (1, Multiplicative.ofAdd 1) v) =
      (-1 : ℂ) ^ n • v := by
  rw [spinH_T, spinH_T]
  exact T_sq n v

/-- Different spins `n ≠ m` stay inequivalent on `O*` (different dimensions). -/
theorem ineq_O {n m : ℕ} (h : n ≠ m) (f : V n →ₗ[ℂ] V m) : ¬ Function.Bijective f := inequivalent h f

end OStar
