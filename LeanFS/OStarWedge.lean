import LeanFS.OStarHole

/-!
# Two electrons in `U`: `⋀² U = A₁ + E + T₂`

* `preW` : `⋀² U → U ⊗ U`, `u ∧ w ↦ u ⊗ w - w ⊗ u` (the map `split` of `ElectronsExist`), an injective intertwiner.
* `tEc` : `(v, xy(x⁴ - y⁴))₃` maps all of spin `2` into `E` (`tV4_all`); an intertwiner `spin 2 → χ ⊗ E`.
* `aW1`, `aWE`, `aWT` : the maps `⋀² U → A₁, E, T₂`: the antisymmetric transvectants `(u, w)₃` and `(u, w)₁`, the
  latter followed by `spin 2 → E` and `spin 2 → T₂`.
* `DW2` : **the couplings of `⋀² U`: `A₁ + E + T₂`**, each once (`decompOfA`).
-/

open MvPolynomial ComplexConjugate TensorProduct exteriorPower

namespace OStar

open Corep Su2Corep SpinRestrict Trv

/-! ### `⋀² U → U ⊗ U` -/

/-- `u ∧ w ↦ u ⊗ w - w ⊗ u`. -/
noncomputable def preW : ⋀[ℂ]^2 (V 3) →ₗ[ℂ] V 3 ⊗[ℂ] V 3 :=
  (oneEquiv ℂ (V 3)).toLinearMap.lTensor (V 3) ∘ₗ split (V 3) 1

lemma comm_preW : Comm (extCor gradingT (τO .u) 2) ((τO .u).tprod (τO .u)) preW :=
  Comm.comp (comm_lTensor (τO .u) (comm_one gradingT (τO .u))) (comm_split 1)

lemma preW_det (u w : V 3) : preW (ιMulti ℂ 2 ![u, w]) = u ⊗ₜ w - w ⊗ₜ u := by
  rw [preW, LinearMap.comp_apply, split_det, Fin.sum_univ_two]
  simp [oneEquiv_ιMulti, Fin.removeNth, sub_eq_add_neg]

/-! ### Spin `2` into `E` -/

lemma tV4_mono (k : Fin 5) : tV4 (mono 4 k) ∈ pE := by
  have e : ∀ c : ℂ, ∀ q : V 4, q ∈ pE → ∀ p : V 4, p.1 = c • q.1 → p ∈ pE := fun c q hq p hp => by
    rw [show p = c • q from Subtype.ext hp]
    exact pE.smul_mem c hq
  fin_cases k
  · refine e (-1440) e2 e2_mem _ ?_
    change trv 3 pA2 (X 0 ^ (4 - 0) * X 1 ^ 0) = (-1440 : ℂ) • q2
    simp only [trv_succ, trv_zero]
    simp [pA2, q2, pderiv_X, smul_eq_C_mul, map_ofNat]
    ring
  · refine e 0 e2 e2_mem _ ?_
    change trv 3 pA2 (X 0 ^ (4 - 1) * X 1 ^ 1) = (0 : ℂ) • q2
    simp only [trv_succ, trv_zero]
    simp [pA2, pderiv_X]
    ring
  · refine e 240 e1 e1_mem _ ?_
    change trv 3 pA2 (X 0 ^ (4 - 2) * X 1 ^ 2) = (240 : ℂ) • q1
    simp only [trv_succ, trv_zero]
    simp [pA2, q1, pderiv_X, smul_eq_C_mul, map_ofNat]
    ring
  · refine e 0 e2 e2_mem _ ?_
    change trv 3 pA2 (X 0 ^ (4 - 3) * X 1 ^ 3) = (0 : ℂ) • q2
    simp only [trv_succ, trv_zero]
    simp [pA2, pderiv_X]
    ring
  · refine e (-1440) e2 e2_mem _ ?_
    change trv 3 pA2 (X 0 ^ (4 - 4) * X 1 ^ 4) = (-1440 : ℂ) • q2
    simp only [trv_succ, trv_zero]
    simp [pA2, q2, pderiv_X, smul_eq_C_mul, map_ofNat]
    ring

/-- **`(v, xy(x⁴ - y⁴))₃` maps all of spin `2` into `E`** (it kills `T₂`). -/
lemma tV4_all (v : V 4) : tV4 v ∈ pE := by
  have hs : Set.range (mono 4) ⊆ (pE.comap tV4 : Set (V 4)) := by
    rintro _ ⟨k, rfl⟩
    exact tV4_mono k
  exact Submodule.span_le.mpr hs (mono_span 4 v)

/-- `spin 2 → χ ⊗ E`. -/
noncomputable def tEc : V 4 →ₗ[ℂ] pE := tV4.codRestrict pE tV4_all

/-- From an intertwiner `χ ⊗ ρ → σ` to one `ρ → χ ⊗ σ`. -/
lemma comm_untwist {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    {ρ : Cor (antiT (G₀ := Ostar)) E} {σ : Cor (antiT (G₀ := Ostar)) F} {f : E →ₗ[ℂ] F}
    (h : Comm (ρ.twist chiT) σ f) : Comm ρ (σ.twist chiT) f := by
  have h' := Comm.comp ((comm_twist chiT).mpr h) (comm_tw_tw' ρ)
  rwa [LinearMap.comp_id] at h'

lemma comm_tEc : Comm (spinH Ostar 4) (cE.twist chiT) tEc := fun g v => Subtype.ext (by
  have h := comm_untwist (comm_trv chi 3 pA2_hom chi_spec T_A2 4 4 rfl) g v
  rw [twist_op] at h ⊢
  exact h)

/-! ### The maps onto the channels -/

/-- `⋀² U → A₁`: `u ∧ w ↦ (u, w)₃ - (w, u)₃`. -/
noncomputable def aW1 : ⋀[ℂ]^2 (V 3) →ₗ[ℂ] V 0 := trvB 3 3 3 0 rfl ∘ₗ preW
/-- `⋀² U → E`. -/
noncomputable def aWE : ⋀[ℂ]^2 (V 3) →ₗ[ℂ] pE := psiE.toLinearMap ∘ₗ tEc ∘ₗ trvB 1 3 3 4 rfl ∘ₗ preW
/-- `⋀² U → T₂`. -/
noncomputable def aWT : ⋀[ℂ]^2 (V 3) →ₗ[ℂ] V 2 := trvV 4 pA2_hom 4 2 rfl ∘ₗ trvB 1 3 3 4 rfl ∘ₗ preW

lemma comm_aW1 : Comm (extCor gradingT (τO .u) 2) cA1 aW1 := Comm.comp (comm_trvB 3 3 3 0 rfl) comm_preW
lemma comm_aWE : Comm (extCor gradingT (τO .u) 2) cE aWE :=
  Comm.comp comm_tE (Comm.comp comm_tEc (Comm.comp (comm_trvB 1 3 3 4 rfl) comm_preW))
lemma comm_aWT : Comm (extCor gradingT (τO .u) 2) cT2 aWT :=
  Comm.comp (comm_untwist (comm_trv chi 4 pA2_hom chi_spec T_A2 4 2 rfl))
    (Comm.comp (comm_trvB 1 3 3 4 rfl) comm_preW)

lemma preW_val {N r : ℕ} {hN : 3 + 3 - 2 * r = N} (u w : V 3) :
    (trvB r 3 3 N hN (preW (ιMulti ℂ 2 ![u, w]))).1 = trv r w.1 u.1 - trv r u.1 w.1 := by
  rw [preW_det, map_sub, Submodule.coe_sub, trvB_tmul, trvB_tmul]

lemma aW1_ne : aW1 ≠ 0 := fun h => by
  have := congrArg Subtype.val (LinearMap.congr_fun h (ιMulti ℂ 2 ![mono 3 0, mono 3 3]))
  rw [aW1, LinearMap.comp_apply, preW_val, LinearMap.zero_apply, ZeroMemClass.coe_zero] at this
  change trv 3 (X 0 ^ (3 - 3) * X 1 ^ 3) (X 0 ^ (3 - 0) * X 1 ^ 0) -
    trv 3 (X 0 ^ (3 - 0) * X 1 ^ 0) (X 0 ^ (3 - 3) * X 1 ^ 3) = 0 at this
  have h1 := congrArg (eval ![1, 1]) this
  simp only [trv_succ, trv_zero] at h1
  norm_num [pderiv_X] at h1

lemma aWT_ne : aWT ≠ 0 := fun h => by
  have := congrArg Subtype.val (LinearMap.congr_fun h (ιMulti ℂ 2 ![mono 3 0, mono 3 1]))
  rw [aWT, LinearMap.comp_apply, LinearMap.comp_apply, trvV_val, preW_val, LinearMap.zero_apply,
    ZeroMemClass.coe_zero] at this
  change trv 4 pA2 (trv 1 (X 0 ^ (3 - 1) * X 1 ^ 1) (X 0 ^ (3 - 0) * X 1 ^ 0) -
    trv 1 (X 0 ^ (3 - 0) * X 1 ^ 0) (X 0 ^ (3 - 1) * X 1 ^ 1)) = 0 at this
  have h1 := congrArg (eval ![1, 1]) this
  simp only [trv_succ, trv_zero] at h1
  norm_num [pA2, pderiv_X] at h1

lemma aWE_ne : aWE ≠ 0 := fun h => by
  have h0 := LinearMap.congr_fun h (ιMulti ℂ 2 ![mono 3 0, mono 3 1])
  rw [aWE, LinearMap.comp_apply, LinearMap.zero_apply, LinearEquiv.coe_coe,
    LinearEquiv.map_eq_zero_iff] at h0
  have := congrArg Subtype.val (congrArg Subtype.val h0)
  rw [ZeroMemClass.coe_zero, ZeroMemClass.coe_zero] at this
  change trv 3 pA2 (trvB 1 3 3 4 rfl (preW (ιMulti ℂ 2 ![mono 3 0, mono 3 1]))).1 = 0 at this
  rw [preW_val] at this
  change trv 3 pA2 (trv 1 (X 0 ^ (3 - 1) * X 1 ^ 1) (X 0 ^ (3 - 0) * X 1 ^ 0) -
    trv 1 (X 0 ^ (3 - 0) * X 1 ^ 0) (X 0 ^ (3 - 1) * X 1 ^ 1)) = 0 at this
  have h1 := congrArg (eval ![1, 1]) this
  simp only [trv_succ, trv_zero] at h1
  norm_num [pA2, pderiv_X] at h1

/-- The channels of `⋀² U`. -/
def cW2 : Fin 3 → Ch := ![.a1, .e, .t2]

/-- **`⋀² U = A₁ + E + T₂`**: complete couplings with these channels, each once. -/
noncomputable def DW2 : Decomp (extCor gradingT (τO .u) 2) τO (fun x => {i : Fin 3 // cW2 i = x}) :=
  decompOfA distinct (by decide) (Fin.cases aW1 (Fin.cases aWE (Fin.cases aWT finZeroElim)))
    (Fin.cases comm_aW1 (Fin.cases comm_aWE (Fin.cases comm_aWT finZeroElim)))
    (Fin.cases aW1_ne (Fin.cases aWE_ne (Fin.cases aWT_ne finZeroElim)))
    (by
      rw [Fin.sum_univ_three, finrank_XO, finrank_XO, finrank_XO, exteriorPower.finrank_eq, finrank_V]
      rfl)

/-- **In every convention of `⋀² U`, `A₁`, `E`, `T₂` occur once and nothing else occurs.** -/
theorem wedge2_count {R : Ch → Type*} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]
    (D : Decomp (extCor gradingT (τO .u) 2) τO R) (x : Ch) :
    Fintype.card (R x) = Fintype.card {i : Fin 3 // cW2 i = x} := by
  have h := (hom_finrank D distinct x).symm.trans (hom_finrank DW2 distinct x)
  have hd : 0 < Module.finrank ℝ (endo (τO x)) := by
    rcases endo_finrank (distinct.1 x) with e | e | e <;> rw [e] <;> norm_num
  exact Nat.eq_of_mul_eq_mul_right hd h

/-! ### Three electrons: `⋀³ U = U` -/

lemma preW_det' (f : Fin 2 → V 3) : preW (ιMulti ℂ 2 f) = f 0 ⊗ₜ f 1 - f 1 ⊗ₜ f 0 := by
  have : f = ![f 0, f 1] := by
    funext i
    fin_cases i <;> rfl
  rw [this, preW_det]
  rfl

/-- `⋀³ U → U`: `u ∧ v ∧ w ↦ u (v, w)₃ - v (u, w)₃ + w (u, v)₃` (up to the factor of `aW1`). -/
noncomputable def aW3 : ⋀[ℂ]^3 (V 3) →ₗ[ℂ] V 3 := trvB 0 3 0 3 rfl ∘ₗ aW1.lTensor (V 3) ∘ₗ split (V 3) 2

lemma comm_aW3 : Comm (extCor gradingT (τO .u) 3) cU aW3 :=
  Comm.comp (comm_trvB 0 3 0 3 rfl) (Comm.comp (comm_lTensor (τO .u) comm_aW1) (comm_split 2))

lemma aW1_val (u w : V 3) : (aW1 (ιMulti ℂ 2 ![u, w])).1 = trv 3 w.1 u.1 - trv 3 u.1 w.1 := by
  rw [aW1, LinearMap.comp_apply, preW_val]

lemma aW3_val (a b c : V 3) : (aW3 (ιMulti ℂ 3 ![a, b, c])).1 =
    (aW1 (ιMulti ℂ 2 ![b, c])).1 * a.1 - (aW1 (ιMulti ℂ 2 ![a, c])).1 * b.1 +
      (aW1 (ιMulti ℂ 2 ![a, b])).1 * c.1 := by
  have r0 : Fin.removeNth 0 ![a, b, c] = ![b, c] := by
    funext i
    fin_cases i <;> rfl
  have r1 : Fin.removeNth 1 ![a, b, c] = ![a, c] := by
    funext i
    fin_cases i <;> rfl
  have r2 : Fin.removeNth 2 ![a, b, c] = ![a, b] := by
    funext i
    fin_cases i <;> rfl
  rw [aW3, LinearMap.comp_apply, LinearMap.comp_apply, split_det, Fin.sum_univ_three, r0, r1, r2]
  simp only [map_add, map_zsmul, LinearMap.lTensor_tmul, Submodule.coe_add, Submodule.coe_smul_of_tower,
    trvB_tmul, trv_zero]
  simp [sub_eq_add_neg]

lemma aW3_ne : aW3 ≠ 0 := fun h => by
  have := congrArg Subtype.val (LinearMap.congr_fun h (ιMulti ℂ 3 ![mono 3 0, mono 3 1, mono 3 2]))
  rw [aW3_val, aW1_val, aW1_val, aW1_val, LinearMap.zero_apply, ZeroMemClass.coe_zero] at this
  change (trv 3 (X 0 ^ (3 - 2) * X 1 ^ 2) (X 0 ^ (3 - 1) * X 1 ^ 1) -
      trv 3 (X 0 ^ (3 - 1) * X 1 ^ 1) (X 0 ^ (3 - 2) * X 1 ^ 2)) * (X 0 ^ (3 - 0) * X 1 ^ 0) -
    (trv 3 (X 0 ^ (3 - 2) * X 1 ^ 2) (X 0 ^ (3 - 0) * X 1 ^ 0) -
      trv 3 (X 0 ^ (3 - 0) * X 1 ^ 0) (X 0 ^ (3 - 2) * X 1 ^ 2)) * (X 0 ^ (3 - 1) * X 1 ^ 1) +
    (trv 3 (X 0 ^ (3 - 1) * X 1 ^ 1) (X 0 ^ (3 - 0) * X 1 ^ 0) -
      trv 3 (X 0 ^ (3 - 0) * X 1 ^ 0) (X 0 ^ (3 - 1) * X 1 ^ 1)) * (X 0 ^ (3 - 2) * X 1 ^ 2) = 0 at this
  have h1 := congrArg (eval ![1, 0]) this
  simp only [trv_succ, trv_zero] at h1
  norm_num [pderiv_X] at h1

/-- The channel of `⋀³ U`. -/
def cW3 : Fin 1 → Ch := ![.u]

/-- **`⋀³ U = U`.** -/
noncomputable def DW3 : Decomp (extCor gradingT (τO .u) 3) τO (fun x => {i : Fin 1 // cW3 i = x}) :=
  decompOfA distinct (by decide) (Fin.cases aW3 finZeroElim) (Fin.cases comm_aW3 finZeroElim)
    (Fin.cases aW3_ne finZeroElim) (by
      rw [Fin.sum_univ_one, finrank_XO, exteriorPower.finrank_eq, finrank_V]
      rfl)

/-- **In every convention of `⋀³ U`, `U` occurs once and nothing else occurs.** -/
theorem wedge3_count {R : Ch → Type*} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]
    (D : Decomp (extCor gradingT (τO .u) 3) τO R) (x : Ch) :
    Fintype.card (R x) = Fintype.card {i : Fin 1 // cW3 i = x} := by
  have h := (hom_finrank D distinct x).symm.trans (hom_finrank DW3 distinct x)
  have hd : 0 < Module.finrank ℝ (endo (τO x)) := by
    rcases endo_finrank (distinct.1 x) with e | e | e <;> rw [e] <;> norm_num
  exact Nat.eq_of_mul_eq_mul_right hd h

/-- The numbers: `A₁`, `E`, `T₂` once, the other five channels not at all. -/
theorem wedge2_card (x : Ch) :
    Fintype.card {i : Fin 3 // cW2 i = x} = if x = .a1 ∨ x = .e ∨ x = .t2 then 1 else 0 := by
  cases x <;> decide

end OStar
