import LeanFS.LinIrreducible

/-!
# The couplings of the channels of a linear molecule

The intertwiners `X z → X x ⊗ X y` of the products of two channels, in the basis `e₀ = (1, 0)` (projection `+m/2`),
`e₁ = (0, 1)` (projection `-m/2`) of `E_m`:
* `bSum` : `E_(m+m') → E_m ⊗ E_m'`, `e₀ ↦ e₀ ⊗ e₀`, `e₁ ↦ e₁ ⊗ e₁`.
* `bGt` : `E_(m-m') → E_m ⊗ E_m'` for `m > m'`, `e₀ ↦ e₀ ⊗ e₁`, `e₁ ↦ (-1)^m' e₁ ⊗ e₀`.
* `bP`, `bM` : `0⁺, 0⁻ → E_m ⊗ E_m`, `e₀ ⊗ e₁ ± (-1)^m e₁ ⊗ e₀` (with a factor `i` for `0⁻`, so that `T` is the
  complex conjugation).
* `bMS` : `E_m → 0⁻ ⊗ E_m`, `v ↦ 1 ⊗ (i v₀, -i v₁)`; `bMM` : `0⁺ → 0⁻ ⊗ 0⁻`.
Each of them commutes with the group and with time reversal (`comm_bSum`, …) and is not zero. Intertwining for
`G₀ × Z₄` is checked on `G₀` and on `T` (`comm_of_gen`).
-/

open ComplexConjugate TensorProduct

namespace Corep

variable {G₀ : Type*} [Group G₀] {E W : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup W] [Module ℂ W]

/-- **Intertwining for `G₀ × Z₄` may be checked on `G₀` and on `T`.** -/
lemma comm_of_gen {ρ : Cor (antiT (G₀ := G₀)) E} {σ : Cor (antiT (G₀ := G₀)) W} {f : E →ₗ[ℂ] W}
    (hl : ∀ (h : G₀) v, f (ρ.op (h, 1) v) = σ.op (h, 1) (f v))
    (hT : ∀ v, f (ρ.op (1, Multiplicative.ofAdd 1) v) = σ.op (1, Multiplicative.ofAdd 1) (f v)) : Comm ρ σ f := by
  have hpow : ∀ (n : ℕ) v, f (ρ.op (((1 : G₀), Multiplicative.ofAdd (1 : ZMod 4)) ^ n) v) =
      σ.op (((1 : G₀), Multiplicative.ofAdd (1 : ZMod 4)) ^ n) (f v) := fun n => by
    induction n with
    | zero => intro v; rw [pow_zero, map_one, map_one]; rfl
    | succ n ih =>
      intro v
      rw [pow_succ, map_mul, map_mul]
      change f (ρ.op _ (ρ.op _ v)) = σ.op _ (σ.op _ (f v))
      rw [ih, hT]
  have key : ∀ a : ZMod 4, (Multiplicative.ofAdd (1 : ZMod 4)) ^ a.val = Multiplicative.ofAdd a := by decide
  rintro ⟨h, s⟩ v
  have hg : ((h, s) : G₀ × Multiplicative (ZMod 4)) =
      (h, 1) * ((1 : G₀), Multiplicative.ofAdd (1 : ZMod 4)) ^ (Multiplicative.toAdd s).val :=
    Prod.ext (by simp) (by simp [key])
  rw [hg, map_mul, map_mul]
  change f (ρ.op _ (ρ.op _ v)) = σ.op _ (σ.op _ (f v))
  rw [hl, hpow]

/-- The swap of the two factors is an intertwiner. -/
lemma comm_tcomm {G : Type*} [Group G] {anti : G → Bool} (ρ : Cor anti E) (σ : Cor anti W) :
    Comm (ρ.tprod σ) (σ.tprod ρ) (TensorProduct.comm ℂ E W).toLinearMap :=
  comm_of_tmul fun g v w => by simp only [LinearEquiv.coe_coe, TensorProduct.comm_tmul, tprod_tmul]

/-- `v ↦ 1 ⊗ v` is an intertwiner to the product with the trivial channel. -/
lemma comm_mk_one {G : Type*} [Group G] {anti : G → Bool} (hg : IsGrading anti) (σ : Cor anti W) :
    Comm σ ((triv hg).tprod σ) (TensorProduct.mk ℂ ℂ W 1) := fun g v => by
  change (1 : ℂ) ⊗ₜ σ.op g v = ((triv hg).tprod σ).op g (1 ⊗ₜ v)
  rw [tprod_tmul]
  congr 1
  exact (map_one (cj (anti g))).symm

end Corep

namespace LinMol

open Corep Su2Corep

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- The linear map `v ↦ v₀ t₀ + v₁ t₁`. -/
noncomputable def vecMap (t₀ t₁ : M) : (Fin 2 → ℂ) →ₗ[ℂ] M :=
  (LinearMap.proj 0).smulRight t₀ + (LinearMap.proj 1).smulRight t₁

lemma vecMap_apply (t₀ t₁ : M) (v : Fin 2 → ℂ) : vecMap t₀ t₁ v = v 0 • t₀ + v 1 • t₁ := rfl

lemma vecMap_ne {t₀ t₁ : M} (h : t₀ ≠ 0) : vecMap t₀ t₁ ≠ 0 := fun h0 => h (by
  have := LinearMap.congr_fun h0 ![1, 0]
  simpa [vecMap_apply] using this)

lemma span_ne {t : M} (h : t ≠ 0) : LinearMap.toSpanSingleton ℂ M t ≠ 0 := fun h0 => h (by
  have := LinearMap.congr_fun h0 1
  simpa using this)

/-- The value `φ x · ψ y` on `x ⊗ y`. -/
noncomputable def ev₂ {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F] (φ : E →ₗ[ℂ] ℂ)
    (ψ : F →ₗ[ℂ] ℂ) : E ⊗[ℂ] F →ₗ[ℂ] ℂ := TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂ φ ψ)

lemma ev₂_tmul {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F] (φ : E →ₗ[ℂ] ℂ)
    (ψ : F →ₗ[ℂ] ℂ) (x : E) (y : F) : ev₂ φ ψ (x ⊗ₜ y) = φ x * ψ y := rfl

/-! ### The group on the basis of `E_m` -/

lemma axial_det (h : axial) : h.1.1 0 0 * h.1.1 1 1 - h.1.1 0 1 * h.1.1 1 0 = 1 := by
  have := (Matrix.mem_specialUnitaryGroup_iff.mp h.1.2).2
  rwa [Matrix.det_fin_two] at this

lemma rho_cases (k : ℕ) (h : axial) (v : Fin 2 → ℂ) :
    (h.1.1 0 1 = 0 ∧ h.1.1 1 0 = 0 ∧ h.1.1 0 0 * h.1.1 1 1 = 1 ∧
      rho k h v = ![h.1.1 0 0 ^ (k + 1) * v 0, h.1.1 1 1 ^ (k + 1) * v 1]) ∨
    (h.1.1 0 0 = 0 ∧ h.1.1 1 1 = 0 ∧ h.1.1 0 1 * h.1.1 1 0 = -1 ∧
      rho k h v = ![h.1.1 0 1 ^ (k + 1) * v 1, h.1.1 1 0 ^ (k + 1) * v 0]) := by
  have hd := axial_det h
  rcases axial_cases h with ⟨a, b⟩ | ⟨a, b⟩
  · refine Or.inl ⟨a, b, by rw [a, zero_mul, sub_zero] at hd; exact hd, ?_⟩
    funext i
    fin_cases i <;> simp [rho, lin, pw, Matrix.mulVec, dotProduct, Fin.sum_univ_two, a, b]
  · refine Or.inr ⟨a, b, by rw [a, zero_mul, zero_sub] at hd; exact neg_eq_iff_eq_neg.mp hd, ?_⟩
    funext i
    fin_cases i <;> simp [rho, lin, pw, Matrix.mulVec, dotProduct, Fin.sum_univ_two, a, b]

/-- On `(h, 1)` the scalars come out unchanged. -/
lemma op_lin_smul {ω : Cor (antiT (G₀ := axial)) M} (h : axial) (c : ℂ) (t : M) :
    ω.op (h, 1) (c • t) = c • ω.op (h, 1) t := by
  rw [ω.semilinear]
  rfl

lemma op_tr_smul {ω : Cor (antiT (G₀ := axial)) M} (c : ℂ) (t : M) : ω.op tr (c • t) = conj c • ω.op tr t := by
  rw [ω.semilinear]
  rfl

lemma zp_lin (h : axial) (z : ℂ) : (τ .zp).op (h, 1) z = z := by
  rw [op_zp, cj_eq]
  rfl

lemma zp_T (z : ℂ) : (τ .zp).op tr z = conj z := by
  rw [op_zp, cj_eq]
  rfl

/-- **Intertwiners from `E_m`**, `m = j + 1`: the conditions on the images `t₀`, `t₁` of the two basis vectors. -/
lemma comm_vecMap {ω : Cor (antiT (G₀ := axial)) M} (j : ℕ) (t₀ t₁ : M)
    (hd : ∀ h : axial, h.1.1 0 1 = 0 → h.1.1 1 0 = 0 → h.1.1 0 0 * h.1.1 1 1 = 1 →
      ω.op (h, 1) t₀ = h.1.1 0 0 ^ (j + 1) • t₀ ∧ ω.op (h, 1) t₁ = h.1.1 1 1 ^ (j + 1) • t₁)
    (ha : ∀ h : axial, h.1.1 0 0 = 0 → h.1.1 1 1 = 0 → h.1.1 0 1 * h.1.1 1 0 = -1 →
      ω.op (h, 1) t₀ = h.1.1 1 0 ^ (j + 1) • t₁ ∧ ω.op (h, 1) t₁ = h.1.1 0 1 ^ (j + 1) • t₀)
    (hT : ω.op tr t₀ = t₁ ∧ ω.op tr t₁ = (-1 : ℂ) ^ (j + 1) • t₀) : Comm (τ (.e j)) ω (vecMap t₀ t₁) := by
  refine comm_of_gen (fun h v => ?_) (fun v => ?_)
  · rw [cE_lin, vecMap_apply t₀ t₁ v, map_add, op_lin_smul, op_lin_smul]
    rcases rho_cases j h v with ⟨a, b, c, e⟩ | ⟨a, b, c, e⟩
    · obtain ⟨e0, e1⟩ := hd h a b c
      rw [e, e0, e1, vecMap_apply]
      simp [smul_smul, mul_comm]
    · obtain ⟨e0, e1⟩ := ha h a b c
      rw [e, e0, e1, vecMap_apply]
      simp [smul_smul, mul_comm, add_comm]
  · rw [op_T, vecMap_apply t₀ t₁ v, map_add, op_tr_smul, op_tr_smul, hT.1, hT.2, vecMap_apply]
    simp [smul_smul, mul_comm, add_comm]

lemma cM_lin (h : axial) (z : ℂ) : (τ .zm).op (h, 1) z = eps h.1.1 * z := by
  change (rhoM h * Complex.conjAe.toLinearMap ^ (0 : ZMod 4).val) z = _
  rw [ZMod.val_zero, pow_zero, mul_one]
  rfl

/-- **Intertwiners from `0⁺`**: an invariant vector. -/
lemma comm_span_zp {ω : Cor (antiT (G₀ := axial)) M} (t : M) (hl : ∀ h : axial, ω.op (h, 1) t = t)
    (hT : ω.op tr t = t) : Comm (τ .zp) ω (LinearMap.toSpanSingleton ℂ M t) := by
  refine comm_of_gen (fun h z => ?_) (fun z => ?_)
  · rw [zp_lin, LinearMap.toSpanSingleton_apply, op_lin_smul, hl]
  · rw [zp_T, LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply, op_tr_smul, hT]

/-- **Intertwiners from `0⁻`**: a vector that changes sign with `eps`. -/
lemma comm_span_zm {ω : Cor (antiT (G₀ := axial)) M} (t : M) (hl : ∀ h : axial, ω.op (h, 1) t = eps h.1.1 • t)
    (hT : ω.op tr t = t) : Comm (τ .zm) ω (LinearMap.toSpanSingleton ℂ M t) := by
  refine comm_of_gen (fun h z => ?_) (fun z => ?_)
  · rw [cM_lin, LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply, op_lin_smul, hl, smul_smul,
      mul_comm]
  · rw [op_zm_T, LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply, op_tr_smul, hT]

/-! ### The basis vectors of `E_m` under the group -/

lemma opE_diag (k : ℕ) (h : axial) (a : h.1.1 0 1 = 0) (b : h.1.1 1 0 = 0) :
    (τ (.e k)).op (h, 1) ![1, 0] = h.1.1 0 0 ^ (k + 1) • ![(1 : ℂ), 0] ∧
      (τ (.e k)).op (h, 1) ![0, 1] = h.1.1 1 1 ^ (k + 1) • ![(0 : ℂ), 1] := by
  constructor <;>
  · rw [cE_lin]
    funext i
    fin_cases i <;> simp [rho, lin, pw, Matrix.mulVec, dotProduct, Fin.sum_univ_two, a, b]

lemma opE_anti (k : ℕ) (h : axial) (a : h.1.1 0 0 = 0) (b : h.1.1 1 1 = 0) :
    (τ (.e k)).op (h, 1) ![1, 0] = h.1.1 1 0 ^ (k + 1) • ![(0 : ℂ), 1] ∧
      (τ (.e k)).op (h, 1) ![0, 1] = h.1.1 0 1 ^ (k + 1) • ![(1 : ℂ), 0] := by
  constructor <;>
  · rw [cE_lin]
    funext i
    fin_cases i <;> simp [rho, lin, pw, Matrix.mulVec, dotProduct, Fin.sum_univ_two, a, b]

lemma opE_T (k : ℕ) : (τ (.e k)).op tr ![1, 0] = ![(0 : ℂ), 1] ∧
    (τ (.e k)).op tr ![0, 1] = (-1 : ℂ) ^ (k + 1) • ![(1 : ℂ), 0] := by
  constructor <;>
  · rw [op_T]
    funext i
    fin_cases i <;> simp

lemma pow_split {a d : ℂ} (h : a * d = 1) (n m : ℕ) : a ^ (n + m) * d ^ m = a ^ n := by
  rw [pow_add, mul_assoc, ← mul_pow, h, one_pow, mul_one]

lemma pow_split' {b c : ℂ} (h : b * c = -1) (n m : ℕ) : b ^ (n + m) * c ^ m = b ^ n * (-1) ^ m := by
  rw [pow_add, mul_assoc, ← mul_pow, h]

lemma neg_one_sq' (m : ℕ) : ((-1 : ℂ)) ^ m * (-1) ^ m = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

/-! ### `E_m ⊗ E_m'` -/

/-- `E_(m+m') → E_m ⊗ E_m'`. -/
noncomputable def bSum : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ) :=
  vecMap (![1, 0] ⊗ₜ ![1, 0]) (![0, 1] ⊗ₜ ![0, 1])

theorem comm_bSum (k k' : ℕ) : Comm (τ (.e (k + k' + 1))) ((τ (.e k)).tprod (τ (.e k'))) bSum := by
  have hx : k + k' + 1 + 1 = k + 1 + (k' + 1) := by omega
  refine comm_vecMap _ _ _ (fun h a b _ => ?_) (fun h a b _ => ?_) ?_
  · obtain ⟨p0, p1⟩ := opE_diag k h a b
    obtain ⟨q0, q1⟩ := opE_diag k' h a b
    constructor <;> rw [tprod_tmul]
    · rw [p0, q0, smul_tmul_smul, ← pow_add, hx]
    · rw [p1, q1, smul_tmul_smul, ← pow_add, hx]
  · obtain ⟨p0, p1⟩ := opE_anti k h a b
    obtain ⟨q0, q1⟩ := opE_anti k' h a b
    constructor <;> rw [tprod_tmul]
    · rw [p0, q0, smul_tmul_smul, ← pow_add, hx]
    · rw [p1, q1, smul_tmul_smul, ← pow_add, hx]
  · obtain ⟨p0, p1⟩ := opE_T k
    obtain ⟨q0, q1⟩ := opE_T k'
    constructor <;> rw [tprod_tmul]
    · rw [p0, q0]
    · rw [p1, q1, smul_tmul_smul, ← pow_add, hx]

lemma tmul01_ne : (![(1 : ℂ), 0] ⊗ₜ[ℂ] ![(0 : ℂ), 1]) ≠ 0 := fun h => by
  have := congrArg (ev₂ (LinearMap.proj 0) (LinearMap.proj 1)) h
  simp [ev₂_tmul] at this

lemma bSum_ne : bSum ≠ 0 := vecMap_ne fun h => by
  have := congrArg (ev₂ (LinearMap.proj 0) (LinearMap.proj 0)) h
  simp [ev₂_tmul] at this

/-- `E_(m-m') → E_m ⊗ E_m'` for `m > m'`, `m' = k' + 1`. -/
noncomputable def bGt (k' : ℕ) : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ) :=
  vecMap (![1, 0] ⊗ₜ ![0, 1]) ((-1 : ℂ) ^ (k' + 1) • (![0, 1] ⊗ₜ ![1, 0]))

lemma bGt_ne (k' : ℕ) : bGt k' ≠ 0 := vecMap_ne tmul01_ne

theorem comm_bGt (j k' : ℕ) : Comm (τ (.e j)) ((τ (.e (j + k' + 1))).tprod (τ (.e k'))) (bGt k') := by
  have hx : j + k' + 1 + 1 = j + 1 + (k' + 1) := by omega
  refine comm_vecMap _ _ _ (fun h a b c => ?_) (fun h a b c => ?_) ?_
  · obtain ⟨p0, p1⟩ := opE_diag (j + k' + 1) h a b
    obtain ⟨q0, q1⟩ := opE_diag k' h a b
    constructor
    · rw [tprod_tmul, p0, q1, smul_tmul_smul, hx, pow_split c]
    · rw [op_lin_smul, tprod_tmul, p1, q0, smul_tmul_smul, hx, pow_split (by rw [mul_comm]; exact c), smul_comm]
  · obtain ⟨p0, p1⟩ := opE_anti (j + k' + 1) h a b
    obtain ⟨q0, q1⟩ := opE_anti k' h a b
    constructor
    · rw [tprod_tmul, p0, q1, smul_tmul_smul, hx, pow_split' (by rw [mul_comm]; exact c), smul_smul]
    · rw [op_lin_smul, tprod_tmul, p1, q0, smul_tmul_smul, hx, pow_split' c, smul_smul, mul_comm, mul_assoc,
        neg_one_sq', mul_one]
  · obtain ⟨p0, p1⟩ := opE_T (j + k' + 1)
    obtain ⟨q0, q1⟩ := opE_T k'
    have hs : conj ((-1 : ℂ) ^ (k' + 1)) * (-1) ^ (j + k' + 1 + 1) = (-1) ^ (j + 1) := by
      rw [map_pow, map_neg, map_one, hx, pow_add (-1 : ℂ) (j + 1) (k' + 1), mul_comm, mul_assoc, neg_one_sq',
        mul_one]
    constructor
    · rw [tprod_tmul, p0, q1, tmul_smul]
    · rw [op_tr_smul, tprod_tmul, p1, q0, ← smul_tmul', smul_smul, hs]

/-- The two vectors of projection zero in `E_m ⊗ E_m`, `m = k + 1`. -/
noncomputable def sP (k : ℕ) : (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ) :=
  ![1, 0] ⊗ₜ ![0, 1] + (-1 : ℂ) ^ (k + 1) • (![0, 1] ⊗ₜ ![1, 0])

noncomputable def sM (k : ℕ) : (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ) :=
  Complex.I • (![1, 0] ⊗ₜ ![0, 1] - (-1 : ℂ) ^ (k + 1) • (![0, 1] ⊗ₜ ![1, 0]))

/-- `0⁺ → E_m ⊗ E_m` and `0⁻ → E_m ⊗ E_m`. -/
noncomputable def bP (k : ℕ) : ℂ →ₗ[ℂ] (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ) := LinearMap.toSpanSingleton ℂ _ (sP k)

noncomputable def bM (k : ℕ) : ℂ →ₗ[ℂ] (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ) := LinearMap.toSpanSingleton ℂ _ (sM k)

lemma bP_ne (k : ℕ) : bP k ≠ 0 := span_ne fun h => by
  have := congrArg (ev₂ (LinearMap.proj 0) (LinearMap.proj 1)) h
  simp [sP, ev₂_tmul] at this

lemma bM_ne (k : ℕ) : bM k ≠ 0 := span_ne fun h => by
  have := congrArg (ev₂ (LinearMap.proj 0) (LinearMap.proj 1)) h
  simp [sM, ev₂_tmul] at this

/-- The two products of basis vectors of projection zero under the group. -/
lemma zero_weight (k : ℕ) (h : axial) :
    (((τ (.e k)).tprod (τ (.e k))).op (h, 1) (![1, 0] ⊗ₜ ![0, 1]) = ![(1 : ℂ), 0] ⊗ₜ ![(0 : ℂ), 1] ∧
      ((τ (.e k)).tprod (τ (.e k))).op (h, 1) (![0, 1] ⊗ₜ ![1, 0]) = ![(0 : ℂ), 1] ⊗ₜ ![(1 : ℂ), 0] ∧
        eps h.1.1 = 1) ∨
    (((τ (.e k)).tprod (τ (.e k))).op (h, 1) (![1, 0] ⊗ₜ ![0, 1]) =
        (-1 : ℂ) ^ (k + 1) • (![(0 : ℂ), 1] ⊗ₜ ![(1 : ℂ), 0]) ∧
      ((τ (.e k)).tprod (τ (.e k))).op (h, 1) (![0, 1] ⊗ₜ ![1, 0]) =
        (-1 : ℂ) ^ (k + 1) • (![(1 : ℂ), 0] ⊗ₜ ![(0 : ℂ), 1]) ∧ eps h.1.1 = -1) := by
  rcases rho_cases k h 0 with ⟨a, b, c, -⟩ | ⟨a, b, c, -⟩
  · obtain ⟨p0, p1⟩ := opE_diag k h a b
    refine Or.inl ⟨?_, ?_, by simp [eps, a, c]⟩
    · rw [tprod_tmul, p0, p1, smul_tmul_smul, ← mul_pow, c, one_pow, one_smul]
    · rw [tprod_tmul, p0, p1, smul_tmul_smul, ← mul_pow, mul_comm, c, one_pow, one_smul]
  · obtain ⟨p0, p1⟩ := opE_anti k h a b
    refine Or.inr ⟨?_, ?_, by simp [eps, a, c]⟩
    · rw [tprod_tmul, p0, p1, smul_tmul_smul, ← mul_pow, mul_comm, c]
    · rw [tprod_tmul, p0, p1, smul_tmul_smul, ← mul_pow, c]

lemma zero_weight_T (k : ℕ) :
    ((τ (.e k)).tprod (τ (.e k))).op tr (![1, 0] ⊗ₜ ![0, 1]) = (-1 : ℂ) ^ (k + 1) • (![(0 : ℂ), 1] ⊗ₜ ![(1 : ℂ), 0]) ∧
    ((τ (.e k)).tprod (τ (.e k))).op tr (![0, 1] ⊗ₜ ![1, 0]) =
      (-1 : ℂ) ^ (k + 1) • (![(1 : ℂ), 0] ⊗ₜ ![(0 : ℂ), 1]) := by
  obtain ⟨p0, p1⟩ := opE_T k
  constructor
  · rw [tprod_tmul, p0, p1, tmul_smul]
  · rw [tprod_tmul, p0, p1, smul_tmul']

theorem comm_bP (k : ℕ) : Comm (τ .zp) ((τ (.e k)).tprod (τ (.e k))) (bP k) := by
  refine comm_span_zp _ (fun h => ?_) ?_
  · rcases zero_weight k h with ⟨u, w, -⟩ | ⟨u, w, -⟩
    · rw [sP, map_add, op_lin_smul, u, w]
    · rw [sP, map_add, op_lin_smul, u, w, smul_smul, neg_one_sq', one_smul, add_comm]
  · obtain ⟨u, w⟩ := zero_weight_T k
    rw [sP, map_add, op_tr_smul, u, w, smul_smul, map_pow, map_neg, map_one, neg_one_sq', one_smul, add_comm]

theorem comm_bM (k : ℕ) : Comm (τ .zm) ((τ (.e k)).tprod (τ (.e k))) (bM k) := by
  refine comm_span_zm _ (fun h => ?_) ?_
  · rcases zero_weight k h with ⟨u, w, c⟩ | ⟨u, w, c⟩
    · rw [sM, op_lin_smul, map_sub, op_lin_smul, u, w, c, one_smul]
    · rw [sM, op_lin_smul, map_sub, op_lin_smul, u, w, c, smul_smul, neg_one_sq', one_smul, neg_one_smul,
        ← smul_neg, neg_sub]
  · obtain ⟨u, w⟩ := zero_weight_T k
    rw [sM, op_tr_smul, map_sub, op_tr_smul, u, w, smul_smul, map_pow, map_neg, map_one, neg_one_sq', one_smul,
      Complex.conj_I, neg_smul, ← smul_neg, neg_sub]

/-! ### Products with `0⁻` -/

/-- `E_m → 0⁻ ⊗ E_m`. -/
noncomputable def bMS : (Fin 2 → ℂ) →ₗ[ℂ] ℂ ⊗[ℂ] (Fin 2 → ℂ) :=
  vecMap ((1 : ℂ) ⊗ₜ (Complex.I • ![1, 0])) ((1 : ℂ) ⊗ₜ ((-Complex.I) • ![0, 1]))

lemma bMS_ne : bMS ≠ 0 := vecMap_ne fun h => by
  have := congrArg (ev₂ LinearMap.id (LinearMap.proj 0)) h
  simp [ev₂_tmul] at this

theorem comm_bMS (k : ℕ) : Comm (τ (.e k)) ((τ .zm).tprod (τ (.e k))) bMS := by
  refine comm_vecMap _ _ _ (fun h a b c => ?_) (fun h a b c => ?_) ?_
  · obtain ⟨p0, p1⟩ := opE_diag k h a b
    have he : eps h.1.1 = 1 := by simp [eps, a, c]
    constructor
    · rw [tprod_tmul, cM_lin, he, mul_one, op_lin_smul, p0, smul_comm, tmul_smul]
    · rw [tprod_tmul, cM_lin, he, mul_one, op_lin_smul, p1, smul_comm, tmul_smul]
  · obtain ⟨p0, p1⟩ := opE_anti k h a b
    have he : eps h.1.1 = -1 := by simp [eps, a, c]
    constructor
    · rw [tprod_tmul, cM_lin, he, op_lin_smul, p0, smul_comm, tmul_smul, neg_one_mul, neg_tmul,
        ← tmul_neg, ← neg_smul]
    · rw [tprod_tmul, cM_lin, he, op_lin_smul, p1, smul_comm, tmul_smul, neg_one_mul, neg_tmul,
        ← tmul_neg, ← neg_smul, neg_neg]
  · obtain ⟨p0, p1⟩ := opE_T k
    constructor
    · rw [tprod_tmul, op_zm_T, op_tr_smul, p0, map_one, Complex.conj_I]
    · rw [tprod_tmul, op_zm_T, op_tr_smul, p1, map_one, map_neg, Complex.conj_I, neg_neg, smul_comm, tmul_smul]

/-- `0⁺ → 0⁻ ⊗ 0⁻`. -/
noncomputable def bMM : ℂ →ₗ[ℂ] ℂ ⊗[ℂ] ℂ := LinearMap.toSpanSingleton ℂ _ ((1 : ℂ) ⊗ₜ (1 : ℂ))

lemma bMM_ne : bMM ≠ 0 := span_ne fun h => by
  have := congrArg (ev₂ LinearMap.id LinearMap.id) h
  simp [ev₂_tmul] at this

lemma eps_sq (h : axial) : eps h.1.1 * eps h.1.1 = 1 := by
  rcases rho_cases 0 h 0 with ⟨a, -, c, -⟩ | ⟨a, -, c, -⟩ <;> simp [eps, a, c]

theorem comm_bMM : Comm (τ .zp) ((τ .zm).tprod (τ .zm)) bMM := by
  refine comm_span_zp _ (fun h => ?_) ?_
  · have e : (eps h.1.1) ⊗ₜ[ℂ] (eps h.1.1) = (eps h.1.1 * eps h.1.1) • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) := by
      rw [← smul_tmul_smul, smul_eq_mul, mul_one]
    rw [tprod_tmul, cM_lin, mul_one, e, eps_sq, one_smul]
  · rw [tprod_tmul, op_zm_T, map_one]

end LinMol
