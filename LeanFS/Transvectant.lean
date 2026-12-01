import LeanFS.OStarTwist
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Transvectants: covariant maps `V m → V N` from a fixed polynomial

Two copies `x₁, y₁` (copy `0`) and `x₂, y₂` (copy `1`) of the variables (`Q`), and the Ω process
`Ω = ∂x₁ ∂y₂ - ∂y₁ ∂x₂` (`om`).
* `pderiv_aeval` : the chain rule for a substitution.
* `om_SQ` : **`Ω ∘ S_M = det M · S_M ∘ Ω`** for the substitution `S_M` of both copies.
* `trv r f v = Δ Ωʳ (f(x₂, y₂) v(x₁, y₁))` (`Δ` : `x₂ = x₁`, `y₂ = y₁`), the `r`-th transvectant:
  `trv_sub : trv r (M f) (M v) = (det M)ʳ M (trv r f v)`, `trv_T` (for `T f = f`), homogeneous of degree
  `d + m - 2r` (`trv_hom`); `om_prod` : `Ω (f(x₂, y₂) v(x₁, y₁)) = f_y v_x - f_x v_y` (for computing).
* `trvV`, `comm_trv`, `comm_trv₀` : **if `f` is semi-invariant under a subgroup `H` of SU(2) with a real character
  `χ` and `T f = f`, then `v ↦ trv r f v` is an intertwiner `χ ⊗ spin m → spin N` of `H × Z₄`** (`spin m → spin N`
  for invariant `f`).
-/

open MvPolynomial ComplexConjugate TensorProduct

namespace Trv

open Corep Su2Corep SpinRestrict

/-- Polynomials in two copies of the variables. -/
abbrev Q := MvPolynomial (Fin 2 × Fin 2) ℂ

/-- The polynomial in the copy `a` of the variables. -/
noncomputable def ι (a : Fin 2) : P →ₐ[ℂ] Q := rename fun i => (a, i)
/-- The diagonal `x₂ = x₁`, `y₂ = y₁`. -/
noncomputable def dg : Q →ₐ[ℂ] P := aeval fun v => X v.2
/-- The substitution of both copies. -/
noncomputable def SQ (M : Matrix (Fin 2) (Fin 2) ℂ) : Q →ₐ[ℂ] Q := aeval fun v => ∑ j, C (M j v.2) * X (v.1, j)
/-- Complex conjugation of the coefficients. -/
noncomputable def kQ : Q →+* Q := MvPolynomial.map (starRingEnd ℂ)
/-- **The Ω process** `∂x₁ ∂y₂ - ∂y₁ ∂x₂`. -/
noncomputable def om : Q →ₗ[ℂ] Q :=
  (pderiv (0, 0)).toLinearMap ∘ₗ (pderiv (1, 1)).toLinearMap -
    (pderiv (0, 1)).toLinearMap ∘ₗ (pderiv (1, 0)).toLinearMap

lemma om_apply (q : Q) : om q = pderiv (0, 0) (pderiv (1, 1) q) - pderiv (0, 1) (pderiv (1, 0) q) := rfl

/-- **The chain rule** for a substitution. -/
lemma pderiv_aeval {σ : Type*} [Fintype σ] [DecidableEq σ] (F : σ → MvPolynomial σ ℂ) (k : σ)
    (q : MvPolynomial σ ℂ) : pderiv k (aeval F q) = ∑ v, pderiv k (F v) * aeval F (pderiv v q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p n hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, map_add, mul_add, Finset.sum_add_distrib,
      pderiv_X, Pi.single_apply]
    simp [Finset.mul_sum, mul_comm, mul_left_comm]

lemma pderiv_SQ (M : Matrix (Fin 2) (Fin 2) ℂ) (a k : Fin 2) (q : Q) :
    pderiv (a, k) (SQ M q) = ∑ i, C (M k i) * SQ M (pderiv (a, i) q) := by
  rw [SQ, pderiv_aeval, Fintype.sum_prod_type]
  fin_cases a <;> fin_cases k <;>
    simp [pderiv_X, Pi.single_apply, Fin.sum_univ_two]

/-- **`Ω ∘ S_M = det M · S_M ∘ Ω`.** -/
theorem om_SQ (M : Matrix (Fin 2) (Fin 2) ℂ) (q : Q) :
    om (SQ M q) = (M 0 0 * M 1 1 - M 0 1 * M 1 0) • SQ M (om q) := by
  simp only [om_apply, pderiv_SQ, map_add, Fin.sum_univ_two, pderiv_C_mul, map_sub, smul_eq_C_mul, map_mul]
  ring

theorem om_pow_SQ (M : Matrix (Fin 2) (Fin 2) ℂ) (r : ℕ) (q : Q) :
    (om ^ r) (SQ M q) = (M 0 0 * M 1 1 - M 0 1 * M 1 0) ^ r • SQ M ((om ^ r) q) := by
  induction r generalizing q with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, mul_apply_eq_comp, om_SQ, map_smul, ih, smul_smul, pow_succ', mul_apply_eq_comp]

lemma om_kQ (q : Q) : om (kQ q) = kQ (om q) := by
  simp only [om_apply, kQ, pderiv_map, map_sub]

lemma om_pow_kQ (r : ℕ) (q : Q) : (om ^ r) (kQ q) = kQ ((om ^ r) q) := by
  induction r generalizing q with
  | zero => rfl
  | succ r ih => rw [pow_succ, mul_apply_eq_comp, om_kQ, ih, mul_apply_eq_comp]

lemma dg_kQ (q : Q) : dg (kQ q) = kap (dg q) := by
  have h : (dg : Q →+* P).comp kQ = kap.comp (dg : Q →+* P) :=
    MvPolynomial.ringHom_ext (fun c => by simp [kQ, kap, dg]) (fun v => by simp [kQ, kap, dg])
  exact RingHom.congr_fun h q

lemma kQ_ι (a : Fin 2) (p : P) : kQ (ι a p) = ι a (kap p) := by
  have h : kQ.comp (ι a : P →+* Q) = (ι a : P →+* Q).comp kap :=
    MvPolynomial.ringHom_ext (fun c => by simp [kQ, kap, ι]) (fun v => by simp [kQ, kap, ι])
  exact RingHom.congr_fun h p

lemma SQ_ι (M : Matrix (Fin 2) (Fin 2) ℂ) (a : Fin 2) (p : P) : SQ M (ι a p) = ι a (sub M p) := by
  have h : (SQ M : Q →+* Q).comp (ι a : P →+* Q) = (ι a : P →+* Q).comp (sub M) :=
    MvPolynomial.ringHom_ext (fun c => by simp [SQ, ι, sub_C]) (fun v => by simp [SQ, ι, sub_X])
  exact RingHom.congr_fun h p

lemma dg_SQ (M : Matrix (Fin 2) (Fin 2) ℂ) (q : Q) : dg (SQ M q) = sub M (dg q) := by
  have h : (dg : Q →+* P).comp (SQ M : Q →+* Q) = (sub M).comp (dg : Q →+* P) :=
    MvPolynomial.ringHom_ext (fun c => by simp [SQ, dg, sub_C]) (fun v => by simp [SQ, dg, sub_X])
  exact RingHom.congr_fun h q

lemma dg_ι (a : Fin 2) (p : P) : dg (ι a p) = p := by
  have h : (dg : Q →+* P).comp (ι a : P →+* Q) = RingHom.id P :=
    MvPolynomial.ringHom_ext (fun c => by simp [dg, ι]) (fun v => by simp [dg, ι])
  exact RingHom.congr_fun h p

lemma pderiv_ι (a i : Fin 2) (p : P) : pderiv (a, i) (ι a p) = ι a (pderiv i p) :=
  pderiv_rename (fun _ _ h => (Prod.ext_iff.mp h).2) i p

lemma pderiv_ι' {a b : Fin 2} (h : b ≠ a) (i : Fin 2) (p : P) : pderiv (b, i) (ι a p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [ι]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p n hp =>
    rw [map_mul, Derivation.leibniz, hp, smul_zero, add_zero, ι, rename_X, pderiv_X_of_ne, smul_zero]
    exact fun e => h (Prod.ext_iff.mp e).1.symm

/-- **`Ω (f(x₂, y₂) v(x₁, y₁)) = f_y v_x - f_x v_y`.** -/
lemma om_prod (u w : P) :
    om (ι 1 u * ι 0 w) = ι 1 (pderiv 1 u) * ι 0 (pderiv 0 w) - ι 1 (pderiv 0 u) * ι 0 (pderiv 1 w) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [om_apply, Derivation.leibniz, smul_eq_mul, pderiv_ι, pderiv_ι' h10, pderiv_ι' h10.symm,
    mul_zero, zero_add]

lemma om_hom {q : Q} {n : ℕ} (h : q.IsHomogeneous n) : (om q).IsHomogeneous (n - 2) := by
  rw [om_apply, show n - 2 = n - 1 - 1 by omega]
  exact h.pderiv.pderiv.sub h.pderiv.pderiv

/-! ### The transvectant -/

/-- **The `r`-th transvectant** `Δ Ωʳ (f(x₂, y₂) v(x₁, y₁))`. -/
noncomputable def trv (r : ℕ) (f v : P) : P := dg ((om ^ r) (ι 1 f * ι 0 v))

lemma trv_zero (f v : P) : trv 0 f v = f * v := by simp [trv, dg_ι]

/-- **The recursion** `trv (r+1) f v = trv r f_y v_x - trv r f_x v_y`. -/
lemma trv_succ (r : ℕ) (f v : P) :
    trv (r + 1) f v = trv r (pderiv 1 f) (pderiv 0 v) - trv r (pderiv 0 f) (pderiv 1 v) := by
  simp only [trv, pow_succ, mul_apply_eq_comp, om_prod, map_sub]

/-- **The transvectant is symmetric or antisymmetric**: `trv r f v = (-1)ʳ trv r v f`. -/
lemma trv_swap (r : ℕ) (f v : P) : trv r f v = (-1 : ℂ) ^ r • trv r v f := by
  induction r generalizing f v with
  | zero => rw [trv_zero, trv_zero, pow_zero, one_smul, mul_comm]
  | succ r ih =>
    rw [trv_succ, trv_succ, ih (pderiv 1 f), ih (pderiv 0 f), pow_succ]
    module

lemma trv_add (r : ℕ) (f v w : P) : trv r f (v + w) = trv r f v + trv r f w := by
  simp only [trv, map_add, mul_add]

lemma trv_smul (r : ℕ) (f : P) (c : ℂ) (v : P) : trv r f (c • v) = c • trv r f v := by
  simp only [trv, map_smul, mul_smul_comm]

lemma trv_smul_f (r : ℕ) (f : P) (c : ℂ) (v : P) : trv r (c • f) v = c • trv r f v := by
  simp only [trv, map_smul, smul_mul_assoc]

/-- **Covariance**: `trv r (M f) (M v) = (det M)ʳ M (trv r f v)`. -/
theorem trv_sub (M : Matrix (Fin 2) (Fin 2) ℂ) (r : ℕ) (f v : P) :
    trv r (sub M f) (sub M v) = (M 0 0 * M 1 1 - M 0 1 * M 1 0) ^ r • sub M (trv r f v) := by
  rw [trv, ← SQ_ι, ← SQ_ι, ← map_mul, om_pow_SQ, map_smul, dg_SQ]
  rfl

lemma trv_kap (r : ℕ) (f v : P) : trv r (kap f) (kap v) = kap (trv r f v) := by
  rw [trv, ← kQ_ι, ← kQ_ι, ← map_mul, om_pow_kQ, dg_kQ]
  rfl

/-- **Time reversal**, for `T f = f`. -/
theorem trv_T (r : ℕ) {f : P} (hf : Su2Corep.T f = f) (v : P) : trv r f (Su2Corep.T v) = Su2Corep.T (trv r f v) := by
  have e : ∀ p, Su2Corep.T p = sub eps (kap p) := fun _ => rfl
  conv_lhs => rw [← hf]
  rw [e, e, trv_sub, trv_kap, e]
  simp [eps]

/-- **The transvectant is homogeneous** of degree `d + m - 2r`. -/
theorem trv_hom (r : ℕ) {f v : P} {d m : ℕ} (hf : f.IsHomogeneous d) (hv : v.IsHomogeneous m) :
    (trv r f v).IsHomogeneous (d + m - 2 * r) := by
  have h0 : (ι 1 f * ι 0 v).IsHomogeneous (d + m) :=
    (hf.rename_isHomogeneous).mul hv.rename_isHomogeneous
  have hr : ∀ k, ((om ^ k) (ι 1 f * ι 0 v)).IsHomogeneous (d + m - 2 * k) := fun k => by
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, show d + m - 2 * (k + 1) = d + m - 2 * k - 2 by omega]
      exact om_hom ih
  have hF : ∀ v : Fin 2 × Fin 2, ((fun v => X v.2 : Fin 2 × Fin 2 → P) v).IsHomogeneous 1 :=
    fun v => isHomogeneous_X ℂ v.2
  have h := (hr r).aeval _ hF
  rwa [one_mul] at h

lemma trv_add_f (r : ℕ) (f g v : P) : trv r (f + g) v = trv r f v + trv r g v := by
  simp only [trv, map_add, add_mul]

lemma trv_T' (r : ℕ) (f v : P) : trv r (Su2Corep.T f) (Su2Corep.T v) = Su2Corep.T (trv r f v) := by
  have e : ∀ p, Su2Corep.T p = sub eps (kap p) := fun _ => rfl
  rw [e, e, trv_sub, trv_kap, e]
  simp [eps]

lemma trv_act (r : ℕ) (g : Gr) (f v : P) : trv r (act g f) (act g v) = act g (trv r f v) := by
  have hT : ∀ k p q, trv r ((Su2Corep.T ^ k : P →+* P) p) ((Su2Corep.T ^ k : P →+* P) q) =
      (Su2Corep.T ^ k : P →+* P) (trv r p q) := fun k => by
    induction k with
    | zero => intro p q; rfl
    | succ k ih =>
      intro p q
      rw [pow_succ', RingHom.mul_def, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, trv_T', ih]
  rw [act_eq, act_eq, act_eq, trv_sub, hT]
  have := (Matrix.mem_specialUnitaryGroup_iff.mp g.1.2).2
  rw [Matrix.det_fin_two] at this
  rw [this, one_pow, one_smul]

/-- **The transvectant as a bilinear map** `V m ⊗ V d → V N`, `u ⊗ w ↦ trv r w u`. -/
noncomputable def trvB (r m d N : ℕ) (hN : d + m - 2 * r = N) : V m ⊗[ℂ] V d →ₗ[ℂ] V N :=
  TensorProduct.lift (LinearMap.mk₂ ℂ (fun u w => ⟨trv r w.1 u.1, hN ▸ trv_hom r w.2 u.2⟩)
    (fun u u' w => Subtype.ext (trv_add r w.1 u.1 u'.1)) (fun c u w => Subtype.ext (trv_smul r w.1 c u.1))
    (fun u w w' => Subtype.ext (trv_add_f r w.1 w'.1 u.1)) (fun c u w => Subtype.ext (trv_smul_f r w.1 c u.1)))

lemma trvB_tmul (r m d N : ℕ) (hN : d + m - 2 * r = N) (u : V m) (w : V d) :
    (trvB r m d N hN (u ⊗ₜ w)).1 = trv r w.1 u.1 := rfl

/-- **The bilinear transvectant is an intertwiner** `spin m ⊗ spin d → spin N` of `H × Z₄`. -/
theorem comm_trvB {H : Subgroup SU2} (r m d N : ℕ) (hN : d + m - 2 * r = N) :
    Comm ((spinH H m).tprod (spinH H d)) (spinH H N) (trvB r m d N hN) :=
  comm_of_tmul fun g u w => Subtype.ext (by
    rw [trvB_tmul]
    exact trv_act r (inclH H g) w.1 u.1)

lemma su2_det (g : SU2) : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
  have := (Matrix.mem_specialUnitaryGroup_iff.mp g.2).2
  rwa [Matrix.det_fin_two] at this

/-- For `M f = c f`: `trv r f (M v) = c⁻¹ M (trv r f v)`. -/
lemma trv_semi (g : SU2) (r : ℕ) {f : P} {c : ℂ} (hc : c ≠ 0) (hf : sub g.1 f = c • f) (v : P) :
    trv r f (sub g.1 v) = c⁻¹ • sub g.1 (trv r f v) := by
  have h := trv_sub g.1 r f v
  rw [hf, trv_smul_f, su2_det, one_pow, one_smul] at h
  rw [← h, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- **The transvectant as a linear map `V m → V N`.** -/
noncomputable def trvV (r : ℕ) {f : P} {d : ℕ} (hf : f.IsHomogeneous d) (m N : ℕ) (hN : d + m - 2 * r = N) :
    V m →ₗ[ℂ] V N where
  toFun v := ⟨trv r f v.1, hN ▸ trv_hom r hf v.2⟩
  map_add' v w := Subtype.ext (trv_add r f v.1 w.1)
  map_smul' c v := Subtype.ext (trv_smul r f c v.1)

lemma trvV_val (r : ℕ) {f : P} {d : ℕ} (hf : f.IsHomogeneous d) (m N : ℕ) (hN : d + m - 2 * r = N) (v : V m) :
    (trvV r hf m N hN v).1 = trv r f v.1 := rfl

variable {H : Subgroup SU2}

/-- **A transvectant with a semi-invariant `f` is an intertwiner `χ ⊗ spin m → spin N`.** -/
theorem comm_trv (χ : H →* ℝ) (r : ℕ) {f : P} {d : ℕ} (hf : f.IsHomogeneous d)
    (hχ : ∀ h : H, sub h.1.1 f = (χ h : ℂ) • f) (hT : Su2Corep.T f = f) (m N : ℕ) (hN : d + m - 2 * r = N) :
    Comm ((spinH H m).twist (χ.comp (MonoidHom.fst _ _))) (spinH H N) (trvV r hf m N hN) := by
  refine comm_of_gen (fun h v => Subtype.ext ?_) (fun v => Subtype.ext ?_)
  · rw [twist_op, map_smul, Submodule.coe_smul, trvV_val, spinH_lin, spinH_lin, trvV_val,
      trv_semi h.1 r (chi_ne χ h) (hχ h), smul_smul]
    change ((χ h : ℂ) * (χ h : ℂ)⁻¹) • _ = _
    rw [mul_inv_cancel₀ (chi_ne χ h), one_smul]
  · rw [twist_op, map_smul, Submodule.coe_smul, trvV_val, spinH_T, spinH_T, spin_op, spin_op, act_tr, act_tr,
      trvV_val, trv_T r hT]
    simp

/-- **A transvectant with an invariant `f` is an intertwiner `spin m → spin N`.** -/
theorem comm_trv₀ (r : ℕ) {f : P} {d : ℕ} (hf : f.IsHomogeneous d) (hχ : ∀ h : H, sub h.1.1 f = f)
    (hT : Su2Corep.T f = f) (m N : ℕ) (hN : d + m - 2 * r = N) :
    Comm (spinH H m) (spinH H N) (trvV r hf m N hN) := by
  refine comm_of_gen (fun h v => Subtype.ext ?_) (fun v => Subtype.ext ?_)
  · have := trv_semi h.1 r one_ne_zero (by rw [one_smul]; exact hχ h) v.1
    rw [inv_one, one_smul] at this
    rw [trvV_val, spinH_lin, spinH_lin, trvV_val, this]
  · rw [trvV_val, spinH_T, spinH_T, spin_op, spin_op, act_tr, act_tr, trvV_val, trv_T r hT]

end Trv
