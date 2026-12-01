import LeanFS.NuLS

/-!
# The wedge product against the form: holes keep the form

`T : ⋀ˡ → ⋀ᵏ` with `Bₖ(x, T y) = θ(x ∧ y)` (`IsStar`, `exists_star`), `k + l = N = dim E`, `β(y, x) = ε β(x, y)`.
* `con_create` : `ι_w (v ∧ x) + v ∧ ι_w x = β(w, v) x`.
* `star_create`, `star_con` : `T (v ∧ y) = (-1)ᵏ ι_v T y`, `T (ι_v z) = ε (-1)ᵏ v ∧ T z`.
* `pair_orth` : in orthonormal conventions the matrix of holes is orthogonal, up to one constant for all `k` and `J`.
* `star_form` : **`Bₖ(T y, T y') = λ Bₗ(y, y')`, with one `λ` for all `k`.**
-/

open TensorProduct exteriorPower Corep
open Su2Corep (pair create_hole)

namespace Corep

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- The contraction with `β(v, ·)`. -/
noncomputable def con (β : Bil E) (v : E) (n : ℕ) : ⋀[ℂ]^(n + 1) E →ₗ[ℂ] ⋀[ℂ]^n E :=
  (TensorProduct.lid ℂ _).toLinearMap ∘ₗ (β v).rTensor _ ∘ₗ split E n

lemma con_adjoint (β : Bil E) (v : E) (n : ℕ) (x : ⋀[ℂ]^n E) (y : ⋀[ℂ]^(n + 1) E) :
    extForm β (n + 1) (create E n (v ⊗ₜ x)) y = extForm β n x (con β v n y) := by
  rw [create_adjoint]
  change _ = extForm β n x (TensorProduct.lid ℂ _ ((β v).rTensor _ (split E n y)))
  generalize split E n y = t
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul u z => rw [tForm_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul, smul_eq_mul]

lemma con_det (β : Bil E) (w : E) (n : ℕ) (a : Fin (n + 1) → E) : con β w n (ιMulti ℂ (n + 1) a)
    = ∑ i : Fin (n + 1), ((-1) ^ (i : ℕ) * β w (a i)) • ιMulti ℂ n fun j => a (i.succAbove j) := by
  change TensorProduct.lid ℂ _ ((β w).rTensor _ (split E n _)) = _
  rw [split_det, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, map_zsmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, ← Int.cast_smul_eq_zsmul ℂ, smul_smul]
  push_cast; rfl

/-- The contraction of a product. -/
theorem con_create (β : Bil E) (v w : E) (n : ℕ) (x : ⋀[ℂ]^(n + 1) E) :
    con β w (n + 1) (create E (n + 1) (v ⊗ₜ x)) + create E n (v ⊗ₜ con β w n x) = β w v • x := by
  refine det_induction (P := fun x => con β w (n + 1) (create E (n + 1) (v ⊗ₜ x)) + create E n (v ⊗ₜ con β w n x)
    = β w v • x) (fun a => ?_) (fun x y hx hy => ?_) (fun c x hx => ?_) x
  · rw [create_det, con_det, con_det, Fin.sum_univ_succ, TensorProduct.tmul_sum, map_sum, add_assoc,
      ← Finset.sum_add_distrib, Finset.sum_eq_zero, add_zero]
    · simp
    · intro i _
      rw [TensorProduct.tmul_smul, map_smul, create_det, Fin.val_succ, Matrix.cons_val_succ]
      have e : (fun j => (Matrix.vecCons v a) (i.succ.succAbove j)) = Matrix.vecCons v fun j => a (i.succAbove j) := by
        funext j
        refine Fin.cases ?_ (fun j => ?_) j <;> simp
      rw [e, ← add_smul, pow_succ]
      ring_nf; simp
  · rw [TensorProduct.tmul_add, map_add, map_add, map_add, TensorProduct.tmul_add, map_add, smul_add, ← hx, ← hy]
    abel
  · rw [TensorProduct.tmul_smul, map_smul, map_smul, map_smul, TensorProduct.tmul_smul, map_smul, ← smul_add, hx,
      smul_comm]

lemma con_create_zero (β : Bil E) (v w : E) (x : ⋀[ℂ]^0 E) :
    con β w 0 (create E 0 (v ⊗ₜ x)) = β w v • x := by
  refine det_induction (P := fun x => con β w 0 (create E 0 (v ⊗ₜ x)) = β w v • x) (fun a => ?_)
    (fun x y hx hy => ?_) (fun c x hx => ?_) x
  · rw [create_det, con_det, Fin.sum_univ_one]
    simp [Subsingleton.elim _ a]
  · rw [TensorProduct.tmul_add, map_add, map_add, smul_add, hx, hy]
  · rw [TensorProduct.tmul_smul, map_smul, map_smul, hx, smul_comm]

variable [FiniteDimensional ℂ E] {N : ℕ} {β : Bil E} {θ : ⋀[ℂ]^N E →ₗ[ℂ] ℂ}

/-- `T` carries the form to the wedge product. -/
def IsStar (β : Bil E) (θ : ⋀[ℂ]^N E →ₗ[ℂ] ℂ) {k l : ℕ} (h : k + l = N) (T : ⋀[ℂ]^l E →ₗ[ℂ] ⋀[ℂ]^k E) : Prop :=
  ∀ x y, extForm β k x (T y) = θ (pair h x y)

lemma ext_eq (hn : Nondeg β) {n : ℕ} {x y : ⋀[ℂ]^n E} (h : ∀ u, extForm β n u x = extForm β n u y) : x = y :=
  inj_of (ext_nondeg hn n) (LinearMap.ext h)

lemma exists_star (hn : Nondeg β) (θ : ⋀[ℂ]^N E →ₗ[ℂ] ℂ) {k l : ℕ} (h : k + l = N) : ∃ T, IsStar β θ h T := by
  let e := LinearEquiv.ofInjectiveOfFinrankEq (extForm β k).flip (inj_of (ext_nondeg hn k))
    Subspace.dual_finrank_eq.symm
  exact ⟨e.symm.toLinearMap ∘ₗ ((pair h).compr₂ θ).flip, fun x y =>
    LinearMap.congr_fun (e.apply_symm_apply (((pair h).compr₂ θ).flip y)) x⟩

variable {k l : ℕ}

theorem star_create (hn : Nondeg β) (h : k + 1 + l = N) (h' : k + (l + 1) = N) {T T₀} (hT : IsStar β θ h T)
    (hT₀ : IsStar β θ h' T₀) (v : E) (y : ⋀[ℂ]^l E) :
    T₀ (create E l (v ⊗ₜ y)) = (-1 : ℂ) ^ k • con β v k (T y) := ext_eq hn fun x => by
  have hs : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  rw [hT₀, map_smul, ← con_adjoint, hT, create_hole h h', map_smul, smul_smul, hs, one_smul]

lemma con_ext (hn : Nondeg β) {n : ℕ} {x y : ⋀[ℂ]^(n + 1) E} (h : ∀ w, con β w n x = con β w n y) : x = y :=
  ext_eq hn fun u => by
    refine det_induction (P := fun u => extForm β (n + 1) u x = extForm β (n + 1) u y) (fun a => ?_)
      (fun _ _ h1 h2 => by rw [map_add, LinearMap.add_apply, h1, h2, LinearMap.add_apply])
      (fun c _ h1 => by rw [map_smul, LinearMap.smul_apply, h1, LinearMap.smul_apply]) u
    have e := create_det (E := E) n (a 0) (Matrix.vecTail a)
    rw [show Matrix.vecCons (a 0) (Matrix.vecTail a) = a from Matrix.cons_head_tail a] at e
    rw [← e, con_adjoint, con_adjoint, h]

variable {ε : ℂ}

theorem star_con (hn : Nondeg β) (hε : ∀ u w, β w u = ε * β u w) (he : ε * ε = 1) (hN : Module.finrank ℂ E = N)
    (v : E) : ∀ (k l : ℕ) (h : k + 1 + l = N) (h' : k + (l + 1) = N) (T) (T₀), IsStar β θ h T → IsStar β θ h' T₀ →
      ∀ z, T (con β v l z) = (ε * (-1 : ℂ) ^ k) • create E k (v ⊗ₜ T₀ z) := fun k => by
  induction k with
  | zero =>
    intro l h h' T T₀ hT hT₀ z
    refine con_ext hn fun w => ?_
    have h0 : create E (l + 1) (w ⊗ₜ z) = 0 := by
      have : Subsingleton (⋀[ℂ]^(l + 1 + 1) E) := Module.finrank_zero_iff.mp (by
        rw [exteriorPower.finrank_eq, hN, Nat.choose_eq_zero_of_lt (by omega)])
      exact Subsingleton.elim _ _
    have e := con_create β w v l z
    rw [h0, map_zero, zero_add] at e
    have e2 := star_create hn h h' hT hT₀ w (con β v l z)
    rw [e, map_smul, hε w v] at e2
    rw [map_smul, con_create_zero, smul_smul]
    simpa using e2.symm.trans (by rw [hε v w, ← mul_assoc, he, one_mul])
  | succ k ih =>
    intro l h h' T T₀ hT hT₀ z
    refine con_ext hn fun w => ?_
    obtain ⟨T', hT'⟩ := exists_star hn θ (show k + (l + 1 + 1) = N by omega)
    have hs : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
    have e2 := star_create hn h h' hT hT₀ w (con β v l z)
    have e3 := congrArg T₀ (con_create β w v l z)
    have e4 := ih (l + 1) h' _ T₀ T' hT₀ hT' (create E (l + 1) (w ⊗ₜ z))
    have e5 := star_create hn h' (by omega) hT₀ hT' w z
    have e6 := con_create β v w k (T₀ z)
    rw [map_add, e4, e2, e5, map_smul, TensorProduct.tmul_smul, map_smul, smul_smul, mul_assoc, hs, mul_one,
      hε w v] at e3
    have e7 := congrArg (fun y => (-1 : ℂ) ^ (k + 1) • y) (eq_sub_of_add_eq' e3)
    simp only [smul_smul, pow_succ, show ((-1 : ℂ) ^ k * -1) * ((-1) ^ k * -1) = 1 by linear_combination hs,
      one_smul] at e7
    rw [map_smul, eq_sub_of_add_eq e6, e7, pow_succ]
    module

/-- **Holes keep the form**, with one factor `λ` for all `k`. -/
theorem star_form (hn : Nondeg β) (hε : ∀ u w, β w u = ε * β u w) (he : ε * ε = 1) (hN : Module.finrank ℂ E = N) :
    ∃ lam : ℂ, ∀ (l k : ℕ) (h : k + l = N) (T), IsStar β θ h T →
      ∀ y z, extForm β k (T y) (T z) = lam * extForm β l y z := by
  obtain ⟨S, hS⟩ := exists_star hn θ (Nat.add_zero N)
  refine ⟨extForm β N (S (ιMulti ℂ 0 0)) (S (ιMulti ℂ 0 0)), fun l => ?_⟩
  induction l with
  | zero =>
    intro k h T hT y z
    obtain rfl : k = N := h
    obtain rfl : T = S := LinearMap.ext fun y => ext_eq hn fun x => (hT x y).trans (hS x y).symm
    have h1 : ∀ y : ⋀[ℂ]^0 E, ∃ c : ℂ, y = c • ιMulti ℂ 0 0 := det_induction (fun v => ⟨1, by
      rw [one_smul, Subsingleton.elim v 0]⟩) (fun _ _ ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by rw [ha, hb, add_smul]⟩)
        (fun c _ ⟨a, ha⟩ => ⟨c * a, by rw [ha, mul_smul]⟩)
    obtain ⟨c, rfl⟩ := h1 y
    obtain ⟨d, rfl⟩ := h1 z
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, extForm_det β 0, Matrix.det_fin_zero]
    ring
  | succ l ih =>
    intro k h T hT y z
    obtain ⟨T', hT'⟩ := exists_star hn θ (show k + 1 + l = N by omega)
    have hs : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
    refine det_induction (P := fun y => extForm β k (T y) (T z) = _ * extForm β (l + 1) y z) (fun a => ?_)
      (fun x y hx hy => by simp only [map_add, LinearMap.add_apply, hx, hy, mul_add])
      (fun c x hx => by simp only [map_smul, LinearMap.smul_apply, hx, smul_eq_mul]; ring) y
    have e := create_det (E := E) l (a 0) (Matrix.vecTail a)
    rw [show Matrix.vecCons (a 0) (Matrix.vecTail a) = a from Matrix.cons_head_tail a] at e
    have hp : (ε ^ k) * ε ^ k = 1 := by rw [← mul_pow, he, one_pow]
    rw [← e, star_create hn (by omega) h hT' hT, con_adjoint, ← ih _ _ T' hT',
      star_con hn hε he hN _ _ _ _ h T' T hT' hT, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
      ext_symm hε k (T z), ext_symm hε (k + 1) (create E k _), con_adjoint, pow_succ]
    linear_combination (-(-1) ^ k * extForm β k (T z) (con β (a 0) k (T' (ιMulti ℂ l (Matrix.vecTail a))))) * ε ^ k * he

end Corep

namespace Sys

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} [DecidableEq C] {X : C → Type*}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {L : C → C → C → Type*} [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)]
variable [∀ x y, Fintype (Σ z, L x y z)] (S : Sys τ L)

/-- **Orthonormal conventions: `Pᵀ P = λ`**, with one `λ` for all `k` and `J`. -/
theorem pair_orth {φ : X S.o →ₗ[ℂ] ℂ} (hφ : S.IsUnit₀ φ) {hg : IsGrading anti} {e : C} {N : ℕ} {ε : ℂ}
    (hε : ∀ u w, S.bil φ e w u = ε * S.bil φ e u w) (he : ε * ε = 1) (hN : Module.finrank ℂ (X e) = N)
    (θ : ⋀[ℂ]^N (X e) →ₗ[ℂ] X S.o) : ∃ lam : ℝ, ∀ (k l : ℕ) (h : k + l = N) (R R' : C → Type)
      [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)] [∀ x, Fintype (R' x)] [∀ x, DecidableEq (R' x)]
      [Fintype (Σ x, R' x)] (D : Decomp (extCor hg (τ e) k) τ R) (D' : Decomp (extCor hg (τ e) l) τ R')
      (P : ∀ J, Matrix (R J) (R' J) ℝ), S.IsGram φ (extForm (S.bil φ e) k) D (fun _ => 1) →
      S.IsGram φ (extForm (S.bil φ e) l) D' (fun _ => 1) → S.IsPair θ h D D' P →
      ∀ J, (P J).transpose * P J = lam • (1 : Matrix (R' J) (R' J) ℝ) := by
  have := S.fin e
  have hn := S.bil_nondeg hφ e
  obtain ⟨lam, hl⟩ := star_form (θ := φ ∘ₗ θ) hn hε he hN
  refine ⟨lam.re, fun k l h R R' _ _ _ _ _ _ D D' P hD hD' hP J => ?_⟩
  obtain ⟨T, hT⟩ := exists_star hn (φ ∘ₗ θ) h
  have ha : ∀ t s u, D.a J t (T (D'.b J s u)) = (P J t s : ℂ) • u := fun t s u =>
    inj_of (S.bil_nondeg hφ J) (LinearMap.ext fun x => by
      have e1 := S.gram_right hD J t x (T (D'.b J s u))
      rw [hT, LinearMap.comp_apply, hP.1, map_smul, Finset.sum_eq_single t
        (fun q _ hq => by rw [Matrix.one_apply_ne hq.symm]; simp) (by simp)] at e1
      simpa [Sys.bil] using e1.symm)
  obtain ⟨u, w, hne⟩ : ∃ u w, S.bil φ J u w ≠ 0 := by
    by_contra! h; exact S.form_ne J fun z w => hφ.2 _ (h z w)
  ext s r
  have e2 := hl l k h T hT (D'.b J s u) (D'.b J r w)
  rw [hT, LinearMap.comp_apply, S.pair_left_expand h D D' hP, hD'.1, map_sum] at e2
  simp only [ha, ← TensorProduct.smul_tmul', map_smul, smul_eq_mul, ← mul_assoc] at e2
  have e3 := congrArg Complex.re (mul_right_cancel₀ hne ((Finset.sum_mul _ _ _).trans e2))
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  simpa [mul_comm] using e3

end Sys
