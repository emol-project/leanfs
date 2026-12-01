import LeanFS.HoleNorm
import Mathlib.Analysis.Matrix.Order

/-!
# Orthonormal conventions exist

* `Decomp.gauge` : a convention changed by real invertible matrices; `IsGram.gauge` : its Gram matrix is `Uᵀ M U`.
* `gram_step` : if `k` electrons have an orthonormal convention and the numbers `ν` are positive, the Gram matrix of
  `k + 1` electrons is positive, i.e. `Uᵀ M U = 1` for a real invertible `U`.
* `exists_orthonormal` : orthonormal conventions exist for every number `n ≥ 1` of electrons. For SU(2) and `LS`:
  `orthonormal_SU2`, `orthonormal_LS`.
-/

open TensorProduct exteriorPower Corep

namespace Corep

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} {X : C → Type*}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {W : Type*} [AddCommGroup W] [Module ℂ W] {ω : Cor anti W}
variable {R : C → Type*} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]

lemma comm_real_sum {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F] {ρ : Cor anti E}
    {σ : Cor anti F} {A : Type*} [Fintype A] (f : A → E →ₗ[ℂ] F) (hf : ∀ i, Comm ρ σ (f i)) (r : A → ℝ) :
    Comm ρ σ (∑ i, (r i : ℂ) • f i) := fun g v => by
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, op_cj, hf _ g v, cj_real]

omit [∀ x, DecidableEq (R x)] in
lemma sum_swap {W' : Type*} [AddCommMonoid W'] (f : ∀ x, R x → R x → W') :
    ∑ i : Σ x, R x, ∑ r, f i.1 i.2 r = ∑ i : Σ x, R x, ∑ r, f i.1 r i.2 := by
  rw [← Fintype.sum_sigma', ← Fintype.sum_sigma']
  exact Fintype.sum_equiv ⟨fun i => ⟨⟨i.1.1, i.2⟩, i.1.2⟩, fun i => ⟨⟨i.1.1, i.2⟩, i.1.2⟩, fun _ => rfl, fun _ => rfl⟩
    _ _ fun _ => rfl

/-- **A convention changed by real matrices.** -/
noncomputable def Decomp.gauge (D : Decomp ω τ R) (U V : ∀ J, Matrix (R J) (R J) ℝ) (hUV : ∀ J, U J * V J = 1) :
    Decomp ω τ R where
  a J s := ∑ r, (V J s r : ℂ) • D.a J r
  b J s := ∑ r, (U J r s : ℂ) • D.b J r
  ha J s := comm_real_sum _ (D.ha J) _
  hb J s := comm_real_sum _ (D.hb J) _
  complete w := by
    have h : ∀ (J) (s : R J), (∑ r, (U J r s : ℂ) • D.b J r) ((∑ r, (V J s r : ℂ) • D.a J r) w)
        = ∑ t, ∑ r, ((U J r s * V J s t : ℝ) : ℂ) • D.b J r (D.a J t w) := fun J s => by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, Finset.smul_sum, smul_smul,
        Complex.ofReal_mul]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
    simp only [h]
    rw [sum_swap fun J s t => ∑ r, ((U J r s * V J s t : ℝ) : ℂ) • D.b J r (D.a J t w)]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans (D.complete w)
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, ← Complex.ofReal_sum, ← Matrix.mul_apply, hUV]
    simp [Matrix.one_apply]
  orth J s t v := by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, D.orth, smul_ite, smul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, smul_smul, ← Complex.ofReal_mul,
      ← Finset.sum_smul, ← Complex.ofReal_sum]
    simp only [mul_comm (U J _ t), ← Matrix.mul_apply, mul_eq_one_comm.mp (hUV J)]
    by_cases hs : s = t
    · subst hs; simp
    · simp [hs]

end Corep

open Corep

namespace Sys

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} [DecidableEq C] {X : C → Type*}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {L : C → C → C → Type*} [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)]
variable [∀ x y, Fintype (Σ z, L x y z)] (S : Sys τ L) {φ : X S.o →ₗ[ℂ] ℂ}
variable {W : Type*} [AddCommGroup W] [Module ℂ W] {ω : Cor anti W} {γ : Bil W}
variable {R : C → Type*} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]

theorem IsGram.gauge {D : Decomp ω τ R} {M : ∀ J, Matrix (R J) (R J) ℝ} (h : S.IsGram φ γ D M)
    (U V : ∀ J, Matrix (R J) (R J) ℝ) (hUV : ∀ J, U J * V J = 1) (hM : ∀ J, (U J).transpose * M J * U J = 1) :
    S.IsGram φ γ (D.gauge U V hUV) fun _ => 1 := by
  refine ⟨fun J r s u w => ?_, fun J J' hJ r s u w => ?_⟩
  · change _ = (((1 : Matrix (R J) (R J) ℝ) r s : ℝ) : ℂ) * _
    rw [← hM J, Matrix.mul_apply]
    simp only [Decomp.gauge, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, h.1, Matrix.mul_apply,
      Matrix.transpose_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul, Complex.ofReal_sum, Complex.ofReal_mul]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun t _ => by ring
  · simp only [Decomp.gauge, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, h.2 J J' hJ, smul_zero,
      Finset.sum_const_zero]

open scoped MatrixOrder in
/-- A matrix inverse to a sum of squares is a sum of squares. -/
lemma exists_root {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] (F : Matrix A B ℝ) (M : Matrix A A ℝ)
    {n : ℝ} (hn : 0 < n) (h : F * F.transpose * M = n • 1) :
    ∃ U V : Matrix A A ℝ, U * V = 1 ∧ U.transpose * M * U = 1 := by
  obtain ⟨Y, hY⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (Matrix.posSemidef_self_mul_conjTranspose F).nonneg
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] at hY
  have hr : (√n)⁻¹ * (√n)⁻¹ * n = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt hn.le, inv_mul_cancel₀ hn.ne']
  have e : ((√n)⁻¹ • Y.transpose) * ((√n)⁻¹ • (Y * M)) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, ← hY, h, smul_smul, smul_smul, hr, one_smul]
  refine ⟨_, _, e, ?_⟩
  rw [Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.smul_mul]
  exact mul_eq_one_comm.mp e

variable {hg : IsGrading anti} {e : C} {k : ℕ}

/-- The numbers `ν` of the couplings with `e` are positive. -/
def NuPos (φ : X S.o →ₗ[ℂ] ℂ) (e : C) : Prop := ∀ J₀ N, S.IsGram φ (tForm (S.bil φ e) (S.bil φ J₀)) (S.coup e J₀) N →
  ∀ J p, 0 < N J p p

/-- **One more electron.** -/
theorem gram_step {R' : C → Type*} [∀ x, Fintype (R' x)] [∀ x, DecidableEq (R' x)] [Fintype (Σ x, R' x)]
    (hφ : S.IsUnit₀ φ) (hp : S.NuPos φ e) {D₀ : Decomp (extCor hg (τ e) k) τ R}
    {D₁ : Decomp (extCor hg (τ e) (k + 1)) τ R'} (h₀ : S.IsGram φ (extForm (S.bil φ e) k) D₀ fun _ => 1)
    {M : ∀ J, Matrix (R' J) (R' J) ℝ} (hM : S.IsGram φ (extForm (S.bil φ e) (k + 1)) D₁ M) (J : C) :
    ∃ U V : Matrix (R' J) (R' J) ℝ, U * V = 1 ∧ U.transpose * M J * U = 1 := by
  choose N hN using fun J₀ => S.exists_gram hφ (tForm_inv (S.bil_inv hφ e) (S.bil_inv hφ J₀)) (S.coup e J₀)
  choose c hc using fun J₀ (p : L e J₀ J) => S.exists_cfp D₀ D₁ J₀ J p
  refine exists_root (Matrix.of fun t (i : Σ i : Σ x, R x, L e i.1 J) => √(N i.1.1 J i.2 i.2)⁻¹ * c i.1.1 i.2 t i.1.2)
    (M J) (n := (k : ℝ) + 1) (by positivity) ?_
  ext t s
  have h := S.cfp_normalized h₀ hM hN hφ (Q₀ := fun _ => 1) (fun _ => Matrix.one_mul _) hc t s
  rw [Matrix.smul_apply, Matrix.one_apply, smul_ite, smul_eq_mul, mul_one, smul_zero, ← h, Matrix.mul_assoc,
    Matrix.mul_apply, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.one_mul, Matrix.mul_apply, Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hs := Real.mul_self_sqrt (inv_pos.mpr (hp i.1 _ (hN i.1) J p)).le
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  linear_combination (c i.1 p t i.2 * c i.1 p q i.2 * M J q s) * hs

/-- **Orthonormal conventions exist**, for every number of electrons `n ≥ 1`. -/
theorem exists_orthonormal (hφ : S.IsUnit₀ φ) (hp : S.NuPos φ e) (hg : IsGrading anti) (n : ℕ) :
    ∃ (m : ℕ) (cls : Fin m → C) (D : Decomp (extCor hg (τ e) (n + 1)) τ fun x => {i : Fin m // cls i = x}),
      S.IsGram φ (extForm (S.bil φ e) (n + 1)) D fun _ => 1 := by
  have hf := S.fin
  induction n with
  | zero =>
    let self : Decomp (τ e) τ (fun x => {_i : Fin 1 // e = x}) :=
      decompOf (c := fun _ : Fin 1 => e) (fun _ _ _ => Subsingleton.elim _ _) (fun _ => LinearMap.id)
          (fun _ => Comm.id) (by
        constructor
        · intro f g h
          rw [total_apply, total_apply] at h
          exact funext fun i => by simpa [Subsingleton.elim i 0] using h
        · exact fun v => ⟨fun _ => v, by rw [total_apply]; simp⟩)
    refine ⟨1, fun _ => e, self.pull (oneEquiv ℂ (X e)) (comm_one hg (τ e)), ?_, ?_⟩
    · rintro _ ⟨r, rfl⟩ ⟨s, -⟩ u w
      obtain rfl := Subsingleton.elim r s
      have hs : ∀ u, (oneEquiv ℂ (X e)).symm u = ιMulti ℂ 1 fun _ => u := fun u => by
        rw [LinearEquiv.symm_apply_eq, oneEquiv_ιMulti]
      change extForm _ 1 ((oneEquiv ℂ (X e)).symm u) ((oneEquiv ℂ (X e)).symm w) = _
      rw [hs, hs, extForm_det, Matrix.det_fin_one]
      simp
    · rintro _ _ hJ ⟨r, rfl⟩ ⟨s, rfl⟩
      exact absurd rfl hJ
  | succ n ih =>
    obtain ⟨m₀, cls₀, D₀, h₀⟩ := ih
    obtain ⟨m, cls, ⟨D⟩⟩ := S.exists_shell hg e (n + 1)
    obtain ⟨M, hM⟩ := S.exists_gram hφ (ext_inv (S.bil_inv hφ e) (n + 2)) D
    choose U V hUV hU using S.gram_step hφ hp h₀ hM
    exact ⟨m, cls, _, IsGram.gauge S hM U V hUV hU⟩

end Sys

theorem Su2Corep.nuPos (m : ℕ) : sysSU2.NuPos (co 0) m := fun _ _ hN _ p => nu_SU2 hN p ▸ nuJ_pos p

theorem LS.nuPos (x : ℕ × ℕ) : sysLS.NuPos co₂ x := fun _ _ hN _ p => nu_LS hN p ▸ nuLS_pos p

theorem Su2Corep.orthonormal_SU2 (m n : ℕ) : type_of% (Sys.exists_orthonormal sysSU2 unit_SU2 (nuPos m) grading n) :=
  Sys.exists_orthonormal sysSU2 unit_SU2 (nuPos m) grading n

theorem LS.orthonormal_LS (x : ℕ × ℕ) (n : ℕ) : type_of% (Sys.exists_orthonormal sysLS unit_LS (nuPos x) grading n) :=
  Sys.exists_orthonormal sysLS unit_LS (nuPos x) grading n

/-- **There are orthonormal conventions** of `d³`, `d⁴`, `d⁶`, `d⁷`, as used in `d4_d6_normalized`. -/
theorem LS.exists_d (n : ℕ) : ∃ (m : ℕ) (cls : Fin m → ℕ × ℕ)
    (D : Decomp (shell 2 (n + 1)) terms fun x => {i : Fin m // cls i = x}), IsON D := orthonormal_LS (4, 1) n
