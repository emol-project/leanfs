import LeanFS.KappaLS
import Mathlib.LinearAlgebra.ExteriorPower.Pairing
import Mathlib.RingTheory.Flat.Basic

/-!
# The invariant bilinear form of `n` electrons

For a bilinear form `β` of the orbitals:
* `extForm` : `Bₙ(v₁ ∧ …, w₁ ∧ …) = det β(vᵢ, wⱼ)`; `ext_inv` : invariant if `β` is (with time reversal).
* `create_adjoint` : `create` and `split` are adjoint to each other.
* `ext_symm`, `ext_nondeg` : `Bₙ(y, x) = εⁿ Bₙ(x, y)`; `Bₙ` is nondegenerate if `β` is.
* `Sys.bil` : the form of a channel, invariant, nondegenerate. `unit_SU2`, `unit_LS`.
-/

open TensorProduct exteriorPower

namespace Corep

variable {G : Type*} [Group G] {anti : G → Bool}
variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

/-- A bilinear form. -/
abbrev Bil (E : Type*) [AddCommGroup E] [Module ℂ E] := E →ₗ[ℂ] E →ₗ[ℂ] ℂ

/-- Invariance; antilinear elements conjugate. -/
def Inv (ρ : Cor anti E) (β : Bil E) : Prop := ∀ g u w, β (ρ.op g u) (ρ.op g w) = cj (anti g) (β u w)

/-- Nondegenerate. -/
def Nondeg (β : Bil E) : Prop := ∀ w, (∀ u, β u w = 0) → w = 0

/-- **The form of `n` electrons.** -/
noncomputable def extForm (β : Bil E) (n : ℕ) : Bil (⋀[ℂ]^n E) := pairingDual ℂ E n ∘ₗ exteriorPower.map n β

/-- The form of a product. -/
noncomputable def tForm (β : Bil E) (γ : Bil F) : Bil (E ⊗[ℂ] F) :=
  TensorProduct.dualDistrib ℂ E F ∘ₗ TensorProduct.map β γ

lemma tForm_tmul (β : Bil E) (γ : Bil F) (u u' : E) (v v' : F) :
    tForm β γ (u ⊗ₜ v) (u' ⊗ₜ v') = β u u' * γ v v' := rfl

lemma extForm_det (β : Bil E) (n : ℕ) (v w : Fin n → E) :
    extForm β n (ιMulti ℂ n v) (ιMulti ℂ n w) = (Matrix.of fun i j => β (v i) (w j)).det := by
  rw [extForm, LinearMap.comp_apply, exteriorPower.map_apply_ιMulti, pairingDual_ιMulti_ιMulti, ← Matrix.det_transpose]
  rfl

/-- Two additive properties of pairs of determinants. -/
lemma det_induction₂ {n m : ℕ} {P : ⋀[ℂ]^n E → ⋀[ℂ]^m E → Prop} (hd : ∀ v w, P (ιMulti ℂ n v) (ιMulti ℂ m w))
    (ha : ∀ x y z, P x z → P y z → P (x + y) z) (hs : ∀ (c : ℂ) x z, P x z → P (c • x) z)
    (ha' : ∀ x y z, P x y → P x z → P x (y + z)) (hs' : ∀ (c : ℂ) x z, P x z → P x (c • z)) (x : ⋀[ℂ]^n E)
    (y : ⋀[ℂ]^m E) : P x y :=
  det_induction (P := fun x => P x y) (fun v => det_induction (P := P (ιMulti ℂ n v)) (hd v) (ha' _)
      (fun c => hs' c _) y)
    (fun a b => ha a b y) (fun c a => hs c a y) x

theorem ext_inv {hg : IsGrading anti} {ρ : Cor anti E} {β : Bil E} (h : Inv ρ β) (n : ℕ) :
    Inv (extCor hg ρ n) (extForm β n) := fun g => det_induction₂ (fun v w => by
      rw [ext_det, ext_det, extForm_det, extForm_det, RingHom.map_det]
      congr 1; ext i j; exact h g _ _)
    (fun x y z hx hy => by simp only [map_add, LinearMap.add_apply, hx, hy])
    (fun c x z hx => by simp only [op_cj, map_smul, LinearMap.smul_apply, hx, smul_eq_mul, map_mul])
    (fun x y z hx hy => by simp only [map_add, hx, hy])
    (fun c x z hx => by simp only [op_cj, map_smul, hx, smul_eq_mul, map_mul])

theorem tForm_inv {ρ : Cor anti E} {σ : Cor anti F} {β : Bil E} {γ : Bil F} (h : Inv ρ β) (h' : Inv σ γ) :
    Inv (ρ.tprod σ) (tForm β γ) := fun g x y => by
  induction x using TensorProduct.inductionOn with
  | add x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz]
  | tmul u v =>
    induction y using TensorProduct.inductionOn with
    | add x z hx hz => simp only [map_add, hx, hz]
    | tmul u' v' => rw [tprod_tmul, tprod_tmul, tForm_tmul, tForm_tmul, h, h', map_mul]

/-- **`create` and `split` are adjoint.** -/
theorem create_adjoint (β : Bil E) (n : ℕ) (t : E ⊗[ℂ] ⋀[ℂ]^n E) (y : ⋀[ℂ]^(n + 1) E) :
    extForm β (n + 1) (create E n t) y = tForm β (extForm β n) t (split E n y) := by
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  | tmul u x =>
    refine LinearMap.congr_fun₂ (f := (extForm β (n + 1)) ∘ₗ TensorProduct.curry (create E n) u)
      (g := (tForm β (extForm β n) ∘ₗ TensorProduct.mk ℂ E _ u).compl₂ (split E n)) (det_ext₂ fun v w => ?_) x y
    change extForm β (n + 1) (create E n (u ⊗ₜ _)) _ = tForm β (extForm β n) (u ⊗ₜ _) (split E n _)
    rw [create_det, extForm_det, Matrix.det_succ_row_zero, split_det, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, tForm_tmul, extForm_det, zsmul_eq_mul, mul_assoc]
    push_cast
    rfl

theorem ext_symm {β : Bil E} {ε : ℂ} (h : ∀ u w, β w u = ε * β u w) (n : ℕ) (x y : ⋀[ℂ]^n E) :
    extForm β n y x = ε ^ n * extForm β n x y := by
  suffices e : (extForm β n).flip = ε ^ n • extForm β n by simpa using LinearMap.congr_fun₂ e x y
  refine det_ext₂ fun v w => ?_
  rw [LinearMap.flip_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul]
  have hd := Matrix.det_smul (Matrix.of fun i j => β (v i) (w j)) ε
  rw [Fintype.card_fin] at hd
  rw [extForm_det, extForm_det, ← hd, ← Matrix.det_transpose]
  congr 1; ext i j
  exact h _ _

lemma inj_of {β : Bil E} (h : Nondeg β) : Function.Injective β.flip :=
  (injective_iff_map_eq_zero _).mpr fun w hw => h w fun u => LinearMap.congr_fun hw u

lemma tForm_nondeg [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] {β : Bil E} {γ : Bil F} (h : Nondeg β)
    (h' : Nondeg γ) : Nondeg (tForm β γ) := fun s hs => by
  have hi := (TensorProduct.dualDistribEquiv ℂ E F).injective.comp
    (TensorProduct.map_injective_of_flat_flat β.flip γ.flip (inj_of h) (inj_of h'))
  refine hi (Eq.trans (TensorProduct.ext' fun u v => ?_) (map_zero
    ((TensorProduct.dualDistribEquiv ℂ E F).toLinearMap ∘ₗ TensorProduct.map β.flip γ.flip)).symm)
  refine Eq.trans ?_ (hs (u ⊗ₜ v))
  clear hs
  induction s using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, Function.comp_apply] at hs ht ⊢; rw [hs, ht]
  | tmul u' v' => exact mul_comm _ _

theorem ext_nondeg [FiniteDimensional ℂ E] {β : Bil E} (h : Nondeg β) (n : ℕ) : Nondeg (extForm β n) := by
  induction n with
  | zero =>
    intro w hw
    obtain ⟨c, rfl⟩ : ∃ c : ℂ, w = c • ιMulti ℂ 0 (0 : Fin 0 → E) :=
      det_induction (P := fun w => ∃ c : ℂ, w = c • ιMulti ℂ 0 (0 : Fin 0 → E))
        (fun v => ⟨1, by rw [one_smul, Subsingleton.elim v 0]⟩)
        (fun _ _ ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by rw [ha, hb, add_smul]⟩)
        (fun c _ ⟨a, ha⟩ => ⟨c * a, by rw [ha, mul_smul]⟩) w
    have := hw (ιMulti ℂ 0 0)
    rw [map_smul, extForm_det, Matrix.det_fin_zero, smul_eq_mul, mul_one] at this
    rw [this, zero_smul]
  | succ n ih =>
    intro w hw
    refine split_injective n ((tForm_nondeg h ih _ fun t => ?_).trans (map_zero _).symm)
    rw [← create_adjoint, hw]

end Corep

open Corep

namespace Sys

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} [DecidableEq C] {X : C → Type*}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {L : C → C → C → Type*} [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)]
variable [∀ x y, Fintype (Σ z, L x y z)] (S : Sys τ L)

/-- A coordinate of the trivial channel. -/
def IsUnit₀ (φ : X S.o →ₗ[ℂ] ℂ) : Prop := (∀ g v, φ ((τ S.o).op g v) = cj (anti g) (φ v)) ∧ ∀ v, φ v = 0 → v = 0

/-- The form of a channel, with values in `ℂ`. -/
noncomputable def bil (φ : X S.o →ₗ[ℂ] ℂ) (J : C) : Bil (X J) := TensorProduct.curry (φ ∘ₗ S.form J)

variable {φ : X S.o →ₗ[ℂ] ℂ} (hφ : S.IsUnit₀ φ)
include hφ

theorem bil_inv (J : C) : Inv (τ J) (S.bil φ J) := fun g u w => by
  change φ (S.form J (_ ⊗ₜ _)) = cj (anti g) (φ (S.form J (u ⊗ₜ w)))
  rw [← tprod_tmul, ← hφ.1]
  exact congrArg φ ((S.coup J J).ha S.o (S.lab0 J) g (u ⊗ₜ w))

theorem bil_nondeg (J : C) : Nondeg (S.bil φ J) := by
  let K : Submodule ℂ (X J) := LinearMap.ker (S.bil φ J).flip
  have hK : ∀ w, w ∈ K ↔ ∀ u, S.bil φ J u w = 0 := fun w =>
    LinearMap.mem_ker.trans LinearMap.ext_iff
  rcases (S.distinct.1 J).2 K (fun g w hw => (hK _).mpr fun u => by
    have h := S.bil_inv hφ J g ((τ J).op g⁻¹ u) w
    rw [(hK w).mp hw, map_zero, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one] at h
    exact h) with h | h
  · exact fun w hw => (Submodule.mem_bot ℂ).mp (h ▸ (hK w).mpr hw)
  · exact absurd (fun z w => hφ.2 _ ((hK w).mp (h ▸ Submodule.mem_top) z)) (S.form_ne J)

end Sys

namespace Su2Corep

lemma co_spin (g : Gr) (v : V 0) : co 0 ((spin 0).op g v) = cj (anti g) (co 0 v) := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (mono_span 0 v)
  have h : (spin 0).op g (mono 0 0) = mono 0 0 := Subtype.ext (by
    rw [spin_op]; simp [mono])
  rw [Fin.sum_univ_one, op_cj, map_smul, map_smul]
  change cj (anti g) (c 0) • co 0 ((spin 0).op g (mono 0 0)) = _
  rw [h]; simp [co_mono]

lemma co_inj (v : V 0) (h : co 0 v = 0) : v = 0 := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (mono_span 0 v)
  rw [Fin.sum_univ_one] at h ⊢
  have : c 0 = 0 := by simpa [co_mono] using h
  rw [this, zero_smul]

theorem unit_SU2 : sysSU2.IsUnit₀ (co 0 : V 0 →ₗ[ℂ] ℂ) := ⟨co_spin, co_inj⟩

end Su2Corep

namespace LS

open Su2Corep (V co co_spin co_inj)

/-- The coordinate of the trivial term. -/
noncomputable def co₂ : T (0, 0) →ₗ[ℂ] ℂ :=
  LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map (co 0 : V 0 →ₗ[ℂ] ℂ) (co 0 : V 0 →ₗ[ℂ] ℂ)

theorem unit_LS : sysLS.IsUnit₀ co₂ := by
  refine ⟨fun g v => ?_, fun v h => ?_⟩
  · refine TensorProduct.inductionOn (motive := fun v => co₂ ((term 0 0).op g v) = cj (anti g) (co₂ v)) v ?_ ?_
    · exact fun u w => (congrArg co₂ (tprod_tmul (orb 0) (spn 0) g u w)).trans
        ((congrArg₂ (· * ·) (co_spin (πL g) u) (co_spin (πS g) w)).trans (map_mul (cj (anti g)) _ _).symm)
    · exact fun x y hx hy => ((congrArg co₂ (map_add ((term 0 0).op g) x y)).trans (map_add co₂ _ _)).trans
        ((congrArg₂ (· + ·) hx hy).trans ((map_add (cj (anti g)) _ _).symm.trans
          (congrArg (cj (anti g)) (map_add co₂ x y).symm)))
  · have hi := TensorProduct.map_injective_of_flat_flat (co 0 : V 0 →ₗ[ℂ] ℂ) (co 0 : V 0 →ₗ[ℂ] ℂ)
      ((injective_iff_map_eq_zero _).mpr co_inj) ((injective_iff_map_eq_zero _).mpr co_inj)
    exact hi ((TensorProduct.lid ℂ ℂ).injective (h.trans (map_zero co₂).symm))

end LS
