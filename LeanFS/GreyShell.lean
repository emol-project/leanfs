import LeanFS.GreyKramers

/-!
# Example: the Kramers shell and its quaternion hole matrices

* `Decomp.ofIso` : the convention of a space isomorphic to one channel, given by one isomorphism.
* `hole_gauge` : **change of conventions** (general): if `b'_r = b_r ∘ q` and `b'_s = b_s ∘ q'` with `q, q'` in
  the division algebras, the hole matrix becomes `P' = q† P q'`.
For the grey group with the Kramers shell `e = k`, `N = 2` (`Corep.Grey`):
* `D0`, `D1`, `D2` : conventions `⋀⁰ ≅ o`, `⋀¹ ≅ k`, `⋀² ≅ o`; `θ : ⋀² → ℂ` is the determinant (`comm_θ`).
* `hole_one` : with these, `P = 1 ∈ ℍ` for `⋀¹ ⊗ ⋀¹`; `hole_zero_two` : `P₀ = 1` for `⋀⁰ ⊗ ⋀²`.
* `hole_conj`, `hole_quat` : with `⋀¹ ≅ k` changed by a quaternion `q = a + b j`, `P = q† q = |q|²`, so the hole
  matrix is unchanged exactly by the unit quaternions.
-/

open TensorProduct ComplexConjugate exteriorPower
open Su2Corep (pair pair_coe)

namespace Corep

section OfIso

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} [DecidableEq C] {X : C → Type*}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {ω : Cor anti V}

/-- The convention of a space isomorphic to one channel: the single coupling `b`. -/
noncomputable def Decomp.ofIso (J : C) (b : X J →ₗ[ℂ] V) (hb : Comm (τ J) ω b)
    (hbij : Function.Bijective b) : Decomp ω τ (fun x => {_i : Fin 1 // J = x}) :=
  (Decomp.self τ J).pull (LinearEquiv.ofBijective b hbij).symm
    (Comm.symm (f := LinearEquiv.ofBijective b hbij) hb)

lemma Decomp.ofIso_b (J : C) (b : X J →ₗ[ℂ] V) (hb : Comm (τ J) ω b) (hbij : Function.Bijective b)
    (u : X J) : (Decomp.ofIso J b hb hbij).b J ⟨0, rfl⟩ u = b u := rfl

end OfIso

section Gauge

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} [DecidableEq C] {X : C → Type*}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] [∀ x, FiniteDimensional ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] {ω : Cor anti W}
variable (F : Forms τ ω) (hτ : Distinct τ) (hW : Module.finrank ℂ W = 1)
variable {hg : IsGrading anti} {e : C} {N : ℕ} {θ : ⋀[ℂ]^N (X e) →ₗ[ℂ] W}
  (hθ : Comm (extCor hg (τ e) N) ω θ)
variable {R₀ R₁ R₂ R₃ : C → Type*}
variable [∀ x, Fintype (R₀ x)] [∀ x, DecidableEq (R₀ x)] [Fintype (Σ x, R₀ x)]
variable [∀ x, Fintype (R₁ x)] [∀ x, DecidableEq (R₁ x)] [Fintype (Σ x, R₁ x)]
variable [∀ x, Fintype (R₂ x)] [∀ x, DecidableEq (R₂ x)] [Fintype (Σ x, R₂ x)]
variable [∀ x, Fintype (R₃ x)] [∀ x, DecidableEq (R₃ x)] [Fintype (Σ x, R₃ x)]

omit [DecidableEq C] in
/-- **Change of conventions**: `b'_r = b_r ∘ q`, `b'_s = b_s ∘ q'` give `P' = q† P q'`. -/
theorem hole_gauge {a b : ℕ} (h : a + b = N) (D : Decomp (extCor hg (τ e) a) τ R₀)
    (D' : Decomp (extCor hg (τ e) b) τ R₂) (D₁ : Decomp (extCor hg (τ e) a) τ R₁)
    (D₃ : Decomp (extCor hg (τ e) b) τ R₃) (J : C) (r : R₀ J) (s : R₂ (F.dual J)) (r' : R₁ J)
    (s' : R₃ (F.dual J)) (q : endo (τ J)) (q' : endo (τ (F.dual J)))
    (hq : ∀ u, D₁.b J r' u = D.b J r ((q : X J →ₗ[ℂ] X J) u))
    (hq' : ∀ w, D₃.b (F.dual J) s' w = D'.b (F.dual J) s ((q' : X (F.dual J) →ₗ[ℂ] X (F.dual J)) w)) :
    hole F hτ hW hθ h D₁ D₃ J r' s'
      = adj (F.comm J) (hτ.1 J) (hτ.1 _) (F.ne J) hW q * hole F hτ hW hθ h D D' J r s * q' :=
  Subtype.ext <| factor_unique (F.comm J) (hτ.1 _) (F.ne J) fun u w => by
    rw [hole_spec, hq, hq', ← hole_spec F hτ hW hθ h D D' J r s]
    change _ = F.f J (u ⊗ₜ (adj (F.comm J) (hτ.1 J) (hτ.1 _) (F.ne J) hW q : X (F.dual J) →ₗ[ℂ] X (F.dual J))
      ((hole F hτ hW hθ h D D' J r s : X (F.dual J) →ₗ[ℂ] X (F.dual J))
        ((q' : X (F.dual J) →ₗ[ℂ] X (F.dual J)) w)))
    rw [adj_spec]

end Gauge

namespace Grey

/-! ### The shell `k⁰, k¹, k²` -/

/-- The determinant `u₁ w₂ - u₂ w₁` as an alternating map. -/
noncomputable def detA : X .k [⋀^Fin 2]→ₗ[ℂ] ℂ :=
  Matrix.detRowAlternating.compLinearMap (LinearEquiv.finTwoArrow ℂ ℂ).symm.toLinearMap

lemma detA_apply (v : Fin 2 → X .k) : detA v = (v 0).1 * (v 1).2 - (v 0).2 * (v 1).1 := by
  exact (Matrix.det_fin_two (fun i => (LinearEquiv.finTwoArrow ℂ ℂ).symm (v i))).trans (by simp)

/-- `θ : ⋀² ℂ² → ℂ`, the determinant. -/
noncomputable def θ : ⋀[ℂ]^2 (X .k) →ₗ[ℂ] ℂ := alternatingMapLinearEquiv detA

lemma θ_det (v : Fin 2 → X .k) : θ (ιMulti ℂ 2 v) = (v 0).1 * (v 1).2 - (v 0).2 * (v 1).1 := by
  rw [θ, alternatingMapLinearEquiv_apply_ιMulti, detA_apply]

lemma triv_g1 (z : ℂ) : (triv grading).op g1 z = conj z := τo_g1 z

theorem comm_θ : Comm (extCor grading (τ .k) 2) (triv grading) θ :=
  comm_gen fun w => det_induction
    (P := fun w => θ ((extCor grading (τ .k) 2).op g1 w) = (triv grading).op g1 (θ w))
    (fun v => by
      rw [ext_det, θ_det, θ_det, triv_g1, τk_g1, τk_g1]
      simp [Corep.T]; ring)
    (fun x y hx hy => by simp only [map_add, hx, hy])
    (fun c x hx => by rw [op_cj, map_smul, hx, map_smul, op_cj]) w

/-- `⋀⁰ ≅ o`. -/
noncomputable def b0 : X .o →ₗ[ℂ] ⋀[ℂ]^0 (X .k) := (zeroEquiv ℂ (X .k)).symm.toLinearMap

/-- `⋀¹ ≅ k`. -/
noncomputable def b1 : X .k →ₗ[ℂ] ⋀[ℂ]^1 (X .k) := (oneEquiv ℂ (X .k)).symm.toLinearMap

/-- `e₁ ∧ e₂`. -/
noncomputable def e12 : ⋀[ℂ]^2 (X .k) := ιMulti ℂ 2 ![((1 : ℂ), (0 : ℂ)), ((0 : ℂ), (1 : ℂ))]

/-- `⋀² ≅ o`. -/
noncomputable def b2 : X .o →ₗ[ℂ] ⋀[ℂ]^2 (X .k) := LinearMap.toSpanSingleton ℂ _ e12

lemma θ_e12 : θ e12 = 1 := by rw [e12, θ_det]; simp

lemma θ_b2 (c : ℂ) : θ (b2 c) = c := by
  change θ (c • e12) = c
  rw [map_smul, θ_e12, smul_eq_mul, mul_one]

lemma comm_b0 : Comm (τ .o) (extCor grading (τ .k) 0) b0 := comm_gen fun c => by
  simp only [b0, LinearEquiv.coe_coe, zeroEquiv_symm_apply]
  rw [τo_g1, op_cj, ext_det, anti_g1, cj_eq, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
  congr 1

lemma comm_b1 : Comm (τ .k) (extCor grading (τ .k) 1) b1 := comm_gen fun v => by
  simp only [b1, LinearEquiv.coe_coe, oneEquiv_symm_apply]
  rw [ext_det]

lemma comm_b2 : Comm (τ .o) (extCor grading (τ .k) 2) b2 := comm_gen fun c => by
  have hi : Function.Injective θ := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr fun z => ⟨b2 z, θ_b2 z⟩
    rw [finrank_eq, Module.finrank_self]
    change (Module.finrank ℂ (ℂ × ℂ)).choose 2 = 1
    rw [Module.finrank_prod, Module.finrank_self]; rfl
  apply hi
  rw [θ_b2, comm_θ, θ_b2, τo_g1, triv_g1]

lemma b2_bij : Function.Bijective b2 := by
  refine ⟨fun x y h => by rw [← θ_b2 x, h, θ_b2], ?_⟩
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp fun x y h => by
    rw [← θ_b2 x, h, θ_b2]
  rw [finrank_eq, Module.finrank_self]
  change 1 = (Module.finrank ℂ (ℂ × ℂ)).choose 2
  rw [Module.finrank_prod, Module.finrank_self]; rfl

/-- The conventions `⋀⁰ ≅ o`, `⋀¹ ≅ k`, `⋀² ≅ o`. -/
noncomputable def D0 : Decomp (extCor grading (τ .k) 0) τ (fun x => {_i : Fin 1 // Ch.o = x}) :=
  Decomp.ofIso Ch.o b0 comm_b0 (zeroEquiv ℂ (X .k)).symm.bijective

noncomputable def D1 : Decomp (extCor grading (τ .k) 1) τ (fun x => {_i : Fin 1 // Ch.k = x}) :=
  Decomp.ofIso Ch.k b1 comm_b1 (oneEquiv ℂ (X .k)).symm.bijective

noncomputable def D2 : Decomp (extCor grading (τ .k) 2) τ (fun x => {_i : Fin 1 // Ch.o = x}) :=
  Decomp.ofIso Ch.o b2 comm_b2 b2_bij

lemma endo_bij {q : endo (τ .k)} (hq : q ≠ 0) : Function.Bijective (q : X .k →ₗ[ℂ] X .k) :=
  (schur irr_k irr_k _ q.2).resolve_left fun h => hq (Subtype.ext h)

/-- `⋀¹ ≅ k` changed by a quaternion `q ≠ 0`: `b' = b ∘ q`. -/
noncomputable def D1q (q : endo (τ .k)) (hq : q ≠ 0) :
    Decomp (extCor grading (τ .k) 1) τ (fun x => {_i : Fin 1 // Ch.k = x}) :=
  Decomp.ofIso Ch.k (b1 ∘ₗ (q : X .k →ₗ[ℂ] X .k))
    (Comm.comp comm_b1 (show Comm (τ .k) (τ .k) (q : X .k →ₗ[ℂ] X .k) from q.2))
    ((oneEquiv ℂ (X .k)).symm.bijective.comp (endo_bij hq))

/-! ### Hole matrices -/

lemma pair11 (u w : X .k) : pair (show 1 + 1 = 2 from rfl) (b1 u) (b1 w) = ιMulti ℂ 2 ![u, w] := by
  apply Subtype.ext
  simp [pair_coe, b1, oneEquiv_symm_apply, ExteriorAlgebra.ιMulti_succ_apply]

lemma pair02 (c c' : ℂ) : pair (show 0 + 2 = 2 from rfl) (b0 c) (b2 c') = (c * c') • e12 := by
  apply Subtype.ext
  simp [pair_coe, b0, b2, zeroEquiv_symm_apply, mul_smul, smul_comm c]

/-- **`P = 1` for `⋀¹ ⊗ ⋀¹`**: `θ (u ∧ w) = f_k (u ⊗ w)`. -/
theorem hole_one : hole forms distinct finrank_W comm_θ (show 1 + 1 = 2 from rfl) D1 D1 .k ⟨0, rfl⟩ ⟨0, rfl⟩
    = 1 :=
  Subtype.ext <| factor_unique (forms.comm .k) (distinct.1 _) (forms.ne .k) fun u (w : X Ch.k) => by
    refine (hole_spec forms distinct finrank_W comm_θ _ D1 D1 Ch.k ⟨0, rfl⟩ ⟨0, rfl⟩ u w).trans ?_
    change θ (pair _ (b1 u) (b1 w)) = fo .k (u ⊗ₜ w)
    rw [pair11, θ_det, fk_tmul]
    simp

/-- **`P₀ = 1` for `⋀⁰ ⊗ ⋀²`**: `θ (c ∧ c' e₁∧e₂) = c c'`. -/
theorem hole_zero_two : hole forms distinct finrank_W comm_θ (show 0 + 2 = 2 from rfl) D0 D2 .o ⟨0, rfl⟩
    ⟨0, rfl⟩ = 1 :=
  Subtype.ext <| factor_unique (forms.comm .o) (distinct.1 _) (forms.ne .o) fun (u : ℂ) (w : ℂ) => by
    refine (hole_spec forms distinct finrank_W comm_θ _ D0 D2 Ch.o ⟨0, rfl⟩ ⟨0, rfl⟩ u w).trans ?_
    change θ (pair _ (b0 u) (b2 w)) = u * w
    rw [pair02, map_smul, θ_e12, smul_eq_mul, mul_one]

/-- **A quaternion change of `⋀¹`**: `P = q† q`. -/
theorem hole_conj (q : endo (τ .k)) (hq : q ≠ 0) :
    hole forms distinct finrank_W comm_θ (show 1 + 1 = 2 from rfl) (D1q q hq) (D1q q hq) .k ⟨0, rfl⟩ ⟨0, rfl⟩
      = adj (forms.comm .k) (distinct.1 .k) (distinct.1 _) (forms.ne .k) finrank_W q *
          (show endo (τ (forms.dual Ch.k)) from q) := by
  rw [hole_gauge forms distinct finrank_W comm_θ _ D1 D1 (D1q q hq) (D1q q hq) .k ⟨0, rfl⟩ ⟨0, rfl⟩ ⟨0, rfl⟩
    ⟨0, rfl⟩ q q (fun _ => rfl) (fun _ => rfl), hole_one, mul_one]

/-- **The value**: for `q = a + b j`, `P = (|a|² + |b|²) · 1`; unchanged exactly when `q` is a unit quaternion. -/
theorem hole_quat (a b : ℂ) (hq : quat a b ≠ 0) :
    ((hole forms distinct finrank_W comm_θ (show 1 + 1 = 2 from rfl) (D1q (quat a b) hq) (D1q (quat a b) hq) .k
      ⟨0, rfl⟩ ⟨0, rfl⟩ : endo (τ (forms.dual Ch.k))) : X (forms.dual Ch.k) →ₗ[ℂ] X (forms.dual Ch.k))
      = ((Complex.normSq a + Complex.normSq b : ℝ) : ℂ) • LinearMap.id := by
  rw [hole_conj]
  refine LinearMap.ext fun (w : ℂ × ℂ) => ?_
  change (adj (comm_fo .k) irr_k irr_k (fo_ne .k) finrank_W (quat a b) : X .k →ₗ[ℂ] X .k)
    ((quat a b : X .k →ₗ[ℂ] X .k) w) = ((Complex.normSq a + Complex.normSq b : ℝ) : ℂ) • w
  rw [adj_k]
  simp only [adjugate, quat, matL, Corep.mat, LinearMap.coe_mk, AddHom.coe_mk]
  ext <;> simp [Complex.ext_iff, Complex.normSq_apply] <;> constructor <;> ring

end Grey

end Corep
