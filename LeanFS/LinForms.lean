import LeanFS.LinSys
import LeanFS.Vacuum
import LeanFS.Csf

/-!
# The invariant forms of a linear molecule, and orthonormal conventions

* `φ₀`, `unit₀`, `unit₁` : the coordinate of `0⁺` and its two properties.
* `B x` : **the invariant form of the channel `x`**: `u w` on `0⁺` and `0⁻` (`B_zp`, `B_zm`), and on `E_m`
  `B(u, w) = (u₀ w₁ + (-1)ᵐ u₁ w₀)/2` (`B_e`): antisymmetric for the spinors (odd `m`), symmetric for even `m`.
* `nuPos` : **the norms `ν` of all couplings are positive**: `1` for the products with `0⁺`, `0⁻`, and `1/2` for
  `E_m ⊗ E_m'`.
* `orthonormal_lin`, `csf_lin` : **orthonormal conventions exist** for every channel and every number of electrons,
  and for the CSFs of two shells, with time reversal.
-/

open ComplexConjugate TensorProduct exteriorPower

namespace LinMol

open Corep Su2Corep

/-- The coordinate of `0⁺`. -/
noncomputable abbrev φ₀ : X sysLin.o →ₗ[ℂ] ℂ := LinearMap.id

theorem unit₀ : sysLin.IsUnit₀ φ₀ := ⟨fun _ _ => rfl, fun _ h => h⟩

lemma coup_b (x y z : Ch) (p : L x y z) (v : X z) : (coup x y).b z p v = bMap x y z v := by
  obtain ⟨i, rfl⟩ := p
  rfl

/-- The coupling of a channel with itself to `0⁺`, with values in `ℂ`. -/
noncomputable def formC (x : Ch) : X x ⊗[ℂ] X x →ₗ[ℂ] ℂ := sysLin.form x

lemma formC_b (x : Ch) (v : ℂ) : formC x (bMap x x .zp v) = v := by
  have h := (coup x x).orth .zp (sysLin.lab0 x) (sysLin.lab0 x) v
  split_ifs at h with hc
  · exact h
  · exact absurd rfl hc

/-- **The invariant form of a channel.** -/
noncomputable abbrev B (x : Ch) : Bil (X x) := sysLin.bil φ₀ x

lemma B_apply (x : Ch) (u w : X x) : B x u w = formC x (u ⊗ₜ w) := rfl

lemma B_zp (u w : ℂ) : B .zp u w = u * w := by
  have e : (u ⊗ₜ[ℂ] w : ℂ ⊗[ℂ] ℂ) = bMap .zp .zp .zp (u * w) := by
    change u ⊗ₜ[ℂ] w = (1 : ℂ) ⊗ₜ[ℂ] (u * w)
    rw [← smul_eq_mul, ← TensorProduct.smul_tmul, smul_eq_mul, mul_one]
  exact (congrArg (formC .zp) e).trans (formC_b .zp (u * w))

lemma B_zm (u w : ℂ) : B .zm u w = u * w := by
  have e : (u ⊗ₜ[ℂ] w : ℂ ⊗[ℂ] ℂ) = bMap .zm .zm .zp (u * w) := by
    change u ⊗ₜ[ℂ] w = (u * w) • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ))
    rw [← smul_tmul_smul, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  exact (congrArg (formC .zm) e).trans (formC_b .zm (u * w))

theorem unit₁ : sysLin.IsUnit₁ φ₀ := fun u w => B_zp u w

lemma vecMap_e0 {M : Type*} [AddCommGroup M] [Module ℂ M] (t₀ t₁ : M) : vecMap t₀ t₁ ![1, 0] = t₀ := by
  simp [vecMap_apply]

lemma vecMap_e1 {M : Type*} [AddCommGroup M] [Module ℂ M] (t₀ t₁ : M) : vecMap t₀ t₁ ![0, 1] = t₁ := by
  simp [vecMap_apply]

/-- The coupling to `0⁺` on the products of the basis vectors of `E_m`, `m = k + 1`. -/
lemma formC_e (k : ℕ) :
    formC (.e k) (![(1 : ℂ), 0] ⊗ₜ[ℂ] ![(0 : ℂ), 1] : (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) = 1 / 2 ∧
    formC (.e k) (![(0 : ℂ), 1] ⊗ₜ[ℂ] ![(1 : ℂ), 0] : (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) = (-1) ^ (k + 1) / 2 ∧
    formC (.e k) (![(1 : ℂ), 0] ⊗ₜ[ℂ] ![(1 : ℂ), 0] : (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) = 0 ∧
    formC (.e k) (![(0 : ℂ), 1] ⊗ₜ[ℂ] ![(0 : ℂ), 1] : (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) = 0 := by
  have hP : formC (.e k) (sP k) = 1 := by
    have h := formC_b (.e k) 1
    rw [show bMap (.e k) (.e k) .zp = bP k by simp [bMap]] at h
    have e : bP k 1 = sP k := by simp [bP]
    rw [← e]
    exact h
  have hM : formC (.e k) (sM k) = 0 := by
    have h := (coup (.e k) (.e k)).cross distinct (x := .zp) (y := .zm) (by simp) (sysLin.lab0 (.e k))
      ⟨⟨.zm, by simp [chans]⟩, rfl⟩ (1 : ℂ)
    rw [coup_b, show bMap (.e k) (.e k) .zm = bM k by simp [bMap]] at h
    have e : bM k 1 = sM k := by simp [bM]
    rw [← e]
    exact h
  have hS : ∀ v : Fin 2 → ℂ, formC (.e k) (bSum v) = 0 := fun v => by
    have h := (coup (.e k) (.e k)).cross distinct (x := .zp) (y := .e (k + k + 1)) (by simp) (sysLin.lab0 (.e k))
      ⟨⟨.e (k + k + 1), by simp [chans]⟩, rfl⟩ v
    rw [coup_b, show bMap (.e k) (.e k) (.e (k + k + 1)) = bSum by simp [bMap]] at h
    exact h
  have h00 := hS ![1, 0]
  have h11 := hS ![0, 1]
  rw [bSum, vecMap_e0] at h00
  rw [bSum, vecMap_e1] at h11
  rw [sP, map_add, map_smul, smul_eq_mul] at hP
  rw [sM, map_smul, map_sub, map_smul, smul_eq_mul, smul_eq_mul] at hM
  have hM' := (mul_eq_zero.mp hM).resolve_left Complex.I_ne_zero
  have hc := neg_one_sq' (k + 1)
  refine ⟨?_, ?_, h00, h11⟩
  · linear_combination (1 / 2 : ℂ) * hP + (1 / 2 : ℂ) * hM'
  · linear_combination ((-1 : ℂ) ^ (k + 1) / 2) * hP - ((-1 : ℂ) ^ (k + 1) / 2) * hM' -
      formC (.e k) (![(0 : ℂ), 1] ⊗ₜ[ℂ] ![(1 : ℂ), 0] : (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) * hc

/-- **The form of `E_m`**, `m = k + 1`, on the basis: `B(e₀, e₁) = 1/2`, `B(e₁, e₀) = (-1)ᵐ/2`, and zero on
`(e₀, e₀)`, `(e₁, e₁)`. -/
theorem B_e (k : ℕ) : B (.e k) ![1, 0] ![0, 1] = 1 / 2 ∧ B (.e k) ![0, 1] ![1, 0] = (-1) ^ (k + 1) / 2 ∧
    B (.e k) ![1, 0] ![1, 0] = 0 ∧ B (.e k) ![0, 1] ![0, 1] = 0 := formC_e k

/-- The forms of the two vectors of projection zero. -/
lemma tForm_sP (k : ℕ) : tForm (B (.e k)) (B (.e k)) (sP k) (sP k) = 1 / 2 := by
  obtain ⟨b01, b10, b00, b11⟩ := B_e k
  simp only [sP, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, tForm_tmul, smul_eq_mul, b01, b10,
    b00, b11]
  linear_combination (1 / 2 : ℂ) * neg_one_sq' (k + 1)

lemma tForm_sM (k : ℕ) : tForm (B (.e k)) (B (.e k)) (sM k) (sM k) = 1 / 2 := by
  obtain ⟨b01, b10, b00, b11⟩ := B_e k
  simp only [sM, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, tForm_tmul, smul_eq_mul, b01, b10,
    b00, b11]
  linear_combination (-((-1 : ℂ) ^ (k + 1) * (-1 : ℂ) ^ (k + 1)) / 2) * Complex.I_mul_I +
    (1 / 2 : ℂ) * neg_one_sq' (k + 1)

lemma pos_one {n : ℝ} (h : (n : ℂ) = 1) : 0 < n := by
  have : n = 1 := by exact_mod_cast h
  rw [this]
  exact one_pos

lemma pos_half {n : ℝ} (h : (n : ℂ) = 1 / 2) : 0 < n := by
  have : n = 1 / 2 := Complex.ofReal_injective (by rw [h]; simp)
  rw [this]
  norm_num

/-- The Gram number of a coupling, by the intertwiner. -/
lemma gram_eq {x y : Ch} {N : ∀ z, Matrix (L x y z) (L x y z) ℝ}
    (hN : sysLin.IsGram φ₀ (tForm (B x) (B y)) (sysLin.coup x y) N) (z : Ch) (p : L x y z) (u w : X z) :
    tForm (B x) (B y) (bMap x y z u) (bMap x y z w) = N z p p * B z u w := by
  have h : tForm (B x) (B y) ((coup x y).b z p u) ((coup x y).b z p w) = N z p p * B z u w := hN.1 z p p u w
  rwa [coup_b, coup_b] at h

/-- **The norms `ν` of the couplings of a linear molecule are positive.** -/
theorem nuPos (x : Ch) : sysLin.NuPos φ₀ x := fun y N hN z p => by
  have key := fun u w => gram_eq hN z p u w
  have hz : z ∈ chans x y := p.2 ▸ p.1.2
  generalize N z p p = n at key ⊢
  clear hN p N
  rcases x with _ | _ | k <;> rcases y with _ | _ | k' <;> rcases z with _ | _ | j <;>
    try (exfalso; simp [chans] at hz; done)
  · have h : tForm (B .zp) (B .zp) ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) = n * B .zp (1 : ℂ) (1 : ℂ) :=
      key 1 1
    rw [tForm_tmul, B_zp] at h
    exact pos_one (by linear_combination -h)
  · have h : tForm (B .zp) (B .zm) ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) = n * B .zm (1 : ℂ) (1 : ℂ) :=
      key 1 1
    rw [tForm_tmul, B_zp, B_zm] at h
    exact pos_one (by linear_combination -h)
  · obtain rfl : j = k' := by simpa [chans] using hz
    have h := key ![1, 0] ![0, 1]
    rw [show bMap .zp (.e j) (.e j) = TensorProduct.mk ℂ ℂ (Fin 2 → ℂ) 1 by simp [bMap]] at h
    change tForm (B .zp) (B (.e j)) ((1 : ℂ) ⊗ₜ[ℂ] ![(1 : ℂ), 0]) ((1 : ℂ) ⊗ₜ[ℂ] ![(0 : ℂ), 1]) = _ at h
    rw [tForm_tmul, B_zp, (B_e j).1] at h
    exact pos_one (by linear_combination -2 * h)
  · have h : tForm (B .zm) (B .zp) ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) = n * B .zm (1 : ℂ) (1 : ℂ) :=
      key 1 1
    rw [tForm_tmul, B_zp, B_zm] at h
    exact pos_one (by linear_combination -h)
  · have h : tForm (B .zm) (B .zm) ((1 : ℂ) • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ))) ((1 : ℂ) • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ))) =
        n * B .zp (1 : ℂ) (1 : ℂ) := key 1 1
    rw [one_smul, tForm_tmul, B_zp, B_zm] at h
    exact pos_one (by linear_combination -h)
  · obtain rfl : j = k' := by simpa [chans] using hz
    have h := key ![1, 0] ![0, 1]
    rw [show bMap .zm (.e j) (.e j) = bMS by simp [bMap], bMS, vecMap_e0, vecMap_e1, tForm_tmul, B_zm, map_smul,
      map_smul, LinearMap.smul_apply, (B_e j).1] at h
    simp only [smul_eq_mul] at h
    exact pos_one (by linear_combination -2 * h - Complex.I_mul_I)
  · obtain rfl : j = k := by simpa [chans] using hz
    have h := key ![1, 0] ![0, 1]
    rw [show bMap (.e j) .zp (.e j) = sw (Fin 2 → ℂ) ℂ ∘ₗ TensorProduct.mk ℂ ℂ (Fin 2 → ℂ) 1 by simp [bMap]] at h
    change tForm (B (.e j)) (B .zp) (![(1 : ℂ), 0] ⊗ₜ[ℂ] (1 : ℂ)) (![(0 : ℂ), 1] ⊗ₜ[ℂ] (1 : ℂ)) = _ at h
    rw [tForm_tmul, B_zp, (B_e j).1] at h
    exact pos_one (by linear_combination -2 * h)
  · obtain rfl : j = k := by simpa [chans] using hz
    have h := key ![1, 0] ![0, 1]
    rw [show bMap (.e j) .zm (.e j) = -(sw (Fin 2 → ℂ) ℂ ∘ₗ bMS) by simp [bMap]] at h
    simp only [LinearMap.neg_apply, map_neg, neg_neg] at h
    rw [LinearMap.comp_apply, LinearMap.comp_apply, bMS, vecMap_e0, vecMap_e1] at h
    change tForm (B (.e j)) (B .zm) ((Complex.I • ![(1 : ℂ), 0]) ⊗ₜ[ℂ] (1 : ℂ))
      (((-Complex.I) • ![(0 : ℂ), 1]) ⊗ₜ[ℂ] (1 : ℂ)) = _ at h
    rw [tForm_tmul, B_zm, map_smul, map_smul, LinearMap.smul_apply, (B_e j).1] at h
    simp only [smul_eq_mul] at h
    exact pos_one (by linear_combination -2 * h - Complex.I_mul_I)
  · have hk : k = k' := by
      by_contra hk
      simp [chans, hk] at hz
    subst hk
    have h : tForm (B (.e k)) (B (.e k)) (sP k) (sP k) = n * B .zp (1 : ℂ) (1 : ℂ) := by
      have h := key 1 1
      rwa [show bMap (.e k) (.e k) .zp = bP k by simp [bMap], show bP k 1 = sP k by simp [bP]] at h
    rw [tForm_sP, B_zp] at h
    exact pos_half (by linear_combination -h)
  · have hk : k = k' := by
      by_contra hk
      simp [chans, hk] at hz
    subst hk
    have h : tForm (B (.e k)) (B (.e k)) (sM k) (sM k) = n * B .zm (1 : ℂ) (1 : ℂ) := by
      have h := key 1 1
      rwa [show bMap (.e k) (.e k) .zm = bM k by simp [bMap], show bM k 1 = sM k by simp [bM]] at h
    rw [tForm_sM, B_zm] at h
    exact pos_half (by linear_combination -h)
  · have hj : j = k + k' + 1 ∨ (k ≠ k' ∧ j = k - k' + (k' - k) - 1) := by
      by_cases hk : k = k'
      · subst hk
        exact Or.inl (by simpa [chans] using hz)
      · have := hz
        simp only [chans, hk, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton, Ch.e.injEq] at this
        exact this.imp id fun q => ⟨hk, q⟩
    rcases hj with rfl | ⟨hk, hj⟩
    · have h := key ![1, 0] ![0, 1]
      rw [show bMap (.e k) (.e k') (.e (k + k' + 1)) = bSum by simp [bMap], bSum, vecMap_e0, vecMap_e1, tForm_tmul,
        (B_e k).1, (B_e k').1, (B_e (k + k' + 1)).1] at h
      exact pos_half (by linear_combination -2 * h)
    · rcases Nat.lt_or_gt_of_ne hk with hlt | hgt
      · obtain rfl : k' = j + k + 1 := by omega
        have e1 : ¬ j = k + (j + k + 1) + 1 := by omega
        have e2 : ¬ j + (j + k + 1) + 1 = k := by omega
        have h := key ![1, 0] ![0, 1]
        set s : ℂ := (((-1 : ℝ) ^ (k + 1) : ℝ) : ℂ) with hs
        have hss : s * s = 1 := by rw [hs]; push_cast; exact neg_one_sq' (k + 1)
        rw [show bMap (.e k) (.e (j + k + 1)) (.e j) = s • (sw (Fin 2 → ℂ) (Fin 2 → ℂ) ∘ₗ bGt k) by
            simp [bMap, e1, e2, hs]] at h
        simp only [LinearMap.smul_apply, map_smul] at h
        rw [LinearMap.comp_apply, LinearMap.comp_apply, bGt, vecMap_e0, vecMap_e1, map_smul] at h
        change s • s • tForm (B (.e k)) (B (.e (j + k + 1))) (![(0 : ℂ), 1] ⊗ₜ[ℂ] ![(1 : ℂ), 0])
          ((-1 : ℂ) ^ (k + 1) • (![(1 : ℂ), 0] ⊗ₜ[ℂ] ![(0 : ℂ), 1])) = _ at h
        rw [map_smul, tForm_tmul, (B_e k).2.1, (B_e (j + k + 1)).1, (B_e j).1, smul_eq_mul, smul_eq_mul,
          smul_eq_mul, ← mul_assoc, hss, one_mul] at h
        exact pos_half (by linear_combination -2 * h + (1 / 2 : ℂ) * neg_one_sq' (k + 1))
      · obtain rfl : k = j + k' + 1 := by omega
        have e1 : ¬ j = j + k' + 1 + k' + 1 := by omega
        have h := key ![1, 0] ![0, 1]
        rw [show bMap (.e (j + k' + 1)) (.e k') (.e j) = bGt k' by simp [bMap, e1], bGt, vecMap_e0, vecMap_e1,
          map_smul, tForm_tmul, (B_e (j + k' + 1)).1, (B_e k').2.1, (B_e j).1, smul_eq_mul] at h
        exact pos_half (by linear_combination -2 * h + (1 / 2 : ℂ) * neg_one_sq' (k' + 1))

/-! ### Orthonormal conventions -/

/-- **Orthonormal conventions** of `n` electrons in the shell of any channel of a linear molecule (at most two
electrons for the spinors `E_ω`), with time reversal. -/
theorem orthonormal_lin (x : Ch) (n : ℕ) :
    type_of% (Sys.exists_orthonormal₀ sysLin unit₀ unit₁ (nuPos x) gradingT n) :=
  Sys.exists_orthonormal₀ sysLin unit₀ unit₁ (nuPos x) gradingT n

/-- **Orthonormal CSFs of two shells of a linear molecule**, with time reversal, for any number of electrons. -/
theorem csf_lin (x y : Ch) (n : ℕ) : ∃ (R : Ch → Type) (_ : ∀ z, Fintype (R z)) (_ : ∀ z, DecidableEq (R z))
    (_ : Fintype (Σ z, R z)) (D : Decomp (extCor gradingT (sumCor (τ x) (τ y)) n) τ R),
      sysLin.IsGram φ₀ (extForm (prodForm (B x) (B y)) n) D fun _ => 1 := by
  choose r₁ c₁ D₁ h₁ using orthonormal_lin x
  choose r₂ c₂ D₂ h₂ using orthonormal_lin y
  obtain ⟨ν, -, D, hD, -⟩ := Sys.exists_csf sysLin unit₀ nuPos h₁ h₂ n
  exact ⟨_, _, _, _, D, hD⟩

end LinMol
