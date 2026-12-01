import LeanFS.HoleJ

/-!
# No electrons, and the shells `lⁿ`

* `exists_orthonormal₀` : orthonormal conventions exist for every number of electrons, zero included.
* `ln_normalized` : fractional parentage of holes, normalized, for every shell `lⁿ`.
-/

open TensorProduct exteriorPower Corep

/-- A channel itself. -/
noncomputable def Corep.Decomp.self {G : Type*} [Group G] {anti : G → Bool} {C : Type*} [DecidableEq C] {X : C → Type*}
    [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] (τ : ∀ x, Cor anti (X x)) (e : C) :
    Decomp (τ e) τ (fun x => {_i : Fin 1 // e = x}) :=
  decompOf (c := fun _ : Fin 1 => e) (fun _ _ _ => Subsingleton.elim _ _) (fun _ => LinearMap.id) (fun _ => Comm.id) (by
    constructor
    · intro f g h
      rw [total_apply, total_apply] at h
      exact funext fun i => by simpa [Subsingleton.elim i 0] using h
    · exact fun v => ⟨fun _ => v, by rw [total_apply]; simp⟩)

namespace Sys

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} [DecidableEq C] {X : C → Type*}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {L : C → C → C → Type*} [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)]
variable [∀ x y, Fintype (Σ z, L x y z)] (S : Sys τ L) {φ : X S.o →ₗ[ℂ] ℂ}

/-- The form of the trivial channel is a product. -/
def IsUnit₁ (φ : X S.o →ₗ[ℂ] ℂ) : Prop := ∀ u w, S.bil φ S.o u w = φ u * φ w

lemma vac_span {E : Type*} [AddCommGroup E] [Module ℂ E] (w : ⋀[ℂ]^0 E) : ∃ c : ℂ, w = c • ιMulti ℂ 0 0 :=
  det_induction (P := fun w => ∃ c : ℂ, w = c • ιMulti ℂ 0 0) (fun v => ⟨1, by rw [one_smul, Subsingleton.elim v 0]⟩)
    (fun _ _ ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by rw [ha, hb, add_smul]⟩) (fun c _ ⟨a, ha⟩ => ⟨c * a, by rw [ha, mul_smul]⟩) w

/-- **No electrons**: an orthonormal convention. -/
theorem exists_vacuum (hφ : S.IsUnit₀ φ) (h₁ : S.IsUnit₁ φ) (hg : IsGrading anti) (e : C) :
    ∃ D : Decomp (extCor hg (τ e) 0) τ fun x => {_i : Fin 1 // S.o = x},
      S.IsGram φ (extForm (S.bil φ e) 0) D fun _ => 1 := by
  let f : X S.o →ₗ[ℂ] ⋀[ℂ]^0 (X e) := φ.smulRight (ιMulti ℂ 0 0)
  have hn : (ιMulti ℂ 0 0 : ⋀[ℂ]^0 (X e)) ≠ 0 := fun h => by
    have := extForm_det (S.bil φ e) 0 0 0
    rw [h, map_zero, Matrix.det_fin_zero] at this
    exact zero_ne_one this
  have hf : Function.Bijective f := by
    refine ⟨(injective_iff_map_eq_zero f).mpr fun v hv => hφ.2 v ((smul_eq_zero.mp hv).resolve_right hn), fun w => ?_⟩
    obtain ⟨c, rfl⟩ := vac_span w
    obtain ⟨v, hv⟩ := S.exists_v S.o
    refine ⟨(c / φ v) • v, ?_⟩
    rw [LinearMap.smulRight_apply, map_smul, smul_eq_mul, div_mul_cancel₀ _ fun h => hv (hφ.2 v h)]
  have hc : Comm (τ S.o) (extCor hg (τ e) 0) f := fun g v => by
    rw [LinearMap.smulRight_apply, LinearMap.smulRight_apply, op_cj, ext_det, hφ.1]
    congr 2
    exact Subsingleton.elim _ _
  let E := LinearEquiv.ofBijective f hf
  refine ⟨(Decomp.self τ S.o).pull E.symm (Comm.symm (f := E) (show Comm _ _ E.toLinearMap from hc)), ?_, ?_⟩
  · rintro _ ⟨r, rfl⟩ ⟨s, -⟩ u w
    obtain rfl := Subsingleton.elim r s
    change extForm _ 0 (f u) (f w) = _
    rw [LinearMap.smulRight_apply, LinearMap.smulRight_apply, map_smul, map_smul, LinearMap.smul_apply, extForm_det,
      Matrix.det_fin_zero, h₁]
    simp
    ring
  · rintro _ _ hJ ⟨r, rfl⟩ ⟨s, rfl⟩
    exact absurd rfl hJ

theorem exists_orthonormal₀ {e : C} (hφ : S.IsUnit₀ φ) (h₁ : S.IsUnit₁ φ) (hp : S.NuPos φ e) (hg : IsGrading anti)
    (n : ℕ) : ∃ (m : ℕ) (cls : Fin m → C) (D : Decomp (extCor hg (τ e) n) τ fun x => {i : Fin m // cls i = x}),
      S.IsGram φ (extForm (S.bil φ e) n) D fun _ => 1 := by
  cases n with
  | zero => exact ⟨1, fun _ => S.o, S.exists_vacuum hφ h₁ hg e⟩
  | succ n => exact S.exists_orthonormal hφ hp hg n

end Sys

namespace Su2Corep

lemma bil_zero (u w : V 0) : bl 0 u w = co 0 u * co 0 w := by
  have hs : ∀ u : V 0, ∃ c : ℂ, u = c • mono 0 0 := fun u => by
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (mono_span 0 u)
    exact ⟨a 0, Fin.sum_univ_one _⟩
  obtain ⟨a, rfl⟩ := hs u
  obtain ⟨b, rfl⟩ := hs w
  have h := bil_mono (J := 0) 0 0
  simp only [map_smul, LinearMap.smul_apply, h, co_mono, smul_eq_mul]
  simp
  ring

theorem unit₁ : sysSU2.IsUnit₁ (co 0) := bil_zero

/-- **Orthonormal conventions of `jᵏ` for all `k` at once**, `j = m/2`: a family as the theorems on two shells
assume it (`hE`, `hF` of `coulomb_two_shell_explicit`), so that their hypotheses can be satisfied. -/
theorem orthonormal_family (m : ℕ) : ∃ (r : ℕ → ℕ) (cls : ∀ k, Fin (r k) → ℕ)
    (D : ∀ k, Decomp (extCor grading (spin m) k) spin fun x => {i : Fin (r k) // cls k i = x}),
    ∀ k, sysSU2.IsGram (co 0) (extForm (bl m) k) (D k) fun _ => 1 := by
  choose r cls D h using Sys.exists_orthonormal₀ sysSU2 unit_SU2 unit₁ (nuPos m) grading
  exact ⟨r, cls, D, h⟩

end Su2Corep

namespace LS

open Su2Corep (V bl co)

theorem unit₁ : sysLS.IsUnit₁ co₂ := fun u w => by
  refine TensorProduct.inductionOn (motive := fun u : V 0 ⊗[ℂ] V 0 => sysLS.bil co₂ (0, 0) u w = co₂ u * co₂ w) u ?_ ?_
  · intro u v
    refine TensorProduct.inductionOn (motive := fun w : V 0 ⊗[ℂ] V 0 => sysLS.bil co₂ (0, 0) (tv (0, 0) u v) w
      = co₂ (tv (0, 0) u v) * co₂ w) w ?_ ?_
    · intro u' v'
      refine (bil_tv (0, 0) u u' v v').trans ?_
      have h := congrArg₂ (· * ·) (Su2Corep.unit₁ u u') (Su2Corep.unit₁ v v')
      exact h.trans (mul_mul_mul_comm _ _ _ _)
    · intro a b ha hb
      exact (map_add _ a b).trans ((congrArg₂ (· + ·) ha hb).trans ((mul_add _ _ _).symm.trans
        (congrArg _ (map_add co₂ a b).symm)))
  · intro a b ha hb
    exact (LinearMap.congr_fun (map_add (sysLS.bil co₂ (0, 0)) a b) w).trans ((congrArg₂ (· + ·) ha hb).trans
      ((add_mul _ _ _).symm.trans (congrArg (· * _) (map_add co₂ a b).symm)))

theorem kap_nuLS {e x₀ x : ℕ × ℕ} (p : LabLS e x₀ x) (q : LabLS e x x₀) :
    kapLS p q ^ 2 * nuLS p * wt x₀ = nuLS q * wt x := by
  simp only [kapLS, nuLS, wt]
  linear_combination (Su2Corep.kapJ p.2 q.2 ^ 2 * Su2Corep.nuJ p.2 * (x₀.2 + 1)) * Su2Corep.kap_nu p.1 q.1
    + (Su2Corep.nuJ q.1 * (x.1 + 1)) * Su2Corep.kap_nu p.2 q.2

/-- **`lᵏ → lᵏ⁺¹` against `lˡ' → lˡ'⁺¹`, normalized**, in any orthonormal conventions. -/
theorem ln_normalized {a k l : ℕ} (h : k + 1 + l = 4 * a + 2) {R R' U U' : ℕ × ℕ → Type}
    [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]
    [∀ x, Fintype (R' x)] [∀ x, DecidableEq (R' x)] [Fintype (Σ x, R' x)]
    [∀ x, Fintype (U x)] [∀ x, DecidableEq (U x)] [Fintype (Σ x, U x)]
    [∀ x, Fintype (U' x)] [∀ x, DecidableEq (U' x)] [Fintype (Σ x, U' x)]
    {D₀ : Decomp (shell a k) terms R} {D : Decomp (shell a (k + 1)) terms R'}
    {D' : Decomp (shell a l) terms U} {D₀' : Decomp (shell a (l + 1)) terms U'}
    (g₀ : sysLS.IsGram co₂ (extForm (blLS (2 * a, 1)) k) D₀ fun _ => 1)
    (g : sysLS.IsGram co₂ (extForm (blLS (2 * a, 1)) (k + 1)) D fun _ => 1)
    (g' : sysLS.IsGram co₂ (extForm (blLS (2 * a, 1)) l) D' fun _ => 1)
    (g₀' : sysLS.IsGram co₂ (extForm (blLS (2 * a, 1)) (l + 1)) D₀' fun _ => 1) :
    ∃ (θ : _) (lam : ℝ) (P :∀ x, Matrix (R' x) (U x) ℝ) (P₀ : ∀ x, Matrix (R x) (U' x) ℝ),
      Comm (shell a (4 * a + 2)) (terms sysLS.o) θ ∧ Function.Injective θ ∧
      sysLS.IsPair θ h D D' P ∧ sysLS.IsPair θ (show k + (l + 1) = 4 * a + 2 by omega) D₀ D₀' P₀ ∧
      (∀ x, ((√lam)⁻¹ • P x).transpose * ((√lam)⁻¹ • P x) = 1) ∧
      (∀ x, ((√lam)⁻¹ • P₀ x).transpose * ((√lam)⁻¹ • P₀ x) = 1) ∧
      ∀ (x₀ x : ℕ × ℕ) (p : LabLS (2 * a, 1) x₀ x) (q : LabLS (2 * a, 1) x x₀) c c', sysLS.IsCfp D₀ D x₀ x p c →
        sysLS.IsCfp D' D₀' x x₀ q c' →
          √((k + 1) * wt x) • (((√(nuLS p * (k + 1)))⁻¹ • c).transpose * ((√lam)⁻¹ • P x))
          = ((-1) ^ k * SignType.sign (kapLS p q) * √((l + 1) * wt x₀)) •
            (((√lam)⁻¹ • P₀ x₀) * ((√(nuLS q * (l + 1)))⁻¹ • c')) := by
  obtain ⟨θ, lam, P, P₀, hθ, hi, hP, hP₀, o, o₀, hr⟩ :=
    sysLS.hole_normalized unit_LS (finrank_shell a) (closed a) h (by omega) g₀ g g' g₀'
  have hw : ∀ x, 0 < wt x := fun x => by unfold wt; positivity
  exact ⟨θ, lam, P, P₀, hθ, hi, hP, hP₀, o, o₀, fun x₀ x p q c c' hc hc' => hr x₀ x p q c c' _ _ _ _ _ hc hc'
    (recouple_kapLS p q) (nuLS_pos p) (nuLS_pos q) (hw x) (hw x₀) (kap_nuLS p q)⟩

end LS
