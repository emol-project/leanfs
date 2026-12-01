import LeanFS.Kappa

/-!
# The recoupling number `κ` of `LS` terms

* `kappaLS` : `κ` of two terms is the product of the numbers of `L` and of `S`.
* `d4_d6_explicit` : `d³ → d⁴` against `d⁶ → d⁷` with the value of `κ`.
-/

open TensorProduct exteriorPower Corep

namespace Sys

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} [DecidableEq C] {X : C → Type*}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {L : C → C → C → Type*} [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)]
variable [∀ x y, Fintype (Σ z, L x y z)] (S : Sys τ L)

/-- Three vectors whose coupling to zero does not vanish. -/
lemma exists_triple {e J₀ J : C} (p : L e J₀ J) :
    ∃ v u w, S.form J ((S.coup e J₀).a J p (v ⊗ₜ u) ⊗ₜ w) ≠ 0 := by
  by_contra! h
  refine S.form_ne J fun z w => ?_
  obtain ⟨t, rfl⟩ := a_surj (S.coup e J₀) J p z
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, TensorProduct.add_tmul, map_add, hx, hy, add_zero]
  | tmul v u => exact h v u w

end Sys

namespace Su2Corep

/-- The value of `κ` for spins. -/
noncomputable def kapJ {m J₀ J : ℕ} (p : Lab m J₀ J) (q : Lab m J J₀) : ℝ :=
  (-1) ^ (J + J₀ + q.1) * (J₀.factorial * (q.1 : ℕ).factorial) / (J.factorial * (p.1 : ℕ).factorial)

/-- The two ways to couple three spins to zero, with the value of `κ`. -/
theorem recouple_kap {m J₀ J : ℕ} (p : Lab m J₀ J) (q : Lab m J J₀) (v : V m) (u : V J₀) (w : V J) :
    form J ((coup m J₀).a J p (v ⊗ₜ u) ⊗ₜ w)
      = (kapJ p q : ℂ) • form J₀ (u ⊗ₜ (coup m J).a J₀ q (v ⊗ₜ w)) := by
  obtain ⟨κ, -, h⟩ := sysSU2.recouple p q
  exact (show kapJ p q = κ from (kappa p q h).symm) ▸ h v u w

end Su2Corep

namespace LS

open Su2Corep (V kapJ coup form recouple_kap sysSU2)

lemma tv_smul (x : ℕ × ℕ) (a b : ℂ) (u : V x.1) (v : V x.2) :
    tv x (a • u) (b • v) = (a * b) • tv x u v := TensorProduct.smul_tmul_smul a b u v
lemma tv_ne (x : ℕ × ℕ) {u : V x.1} {v : V x.2} (hu : u ≠ 0) (hv : v ≠ 0) : tv x u v ≠ 0 := fun h => by
  obtain ⟨φ, hφ⟩ := not_forall.mp (mt (Module.forall_dual_apply_eq_zero_iff ℂ u).mp hu)
  obtain ⟨ψ, hψ⟩ := not_forall.mp (mt (Module.forall_dual_apply_eq_zero_iff ℂ v).mp hv)
  exact mul_ne_zero hφ hψ ((congrArg (LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map φ ψ) h).trans (map_zero _))

/-- The value of `κ` for terms. -/
noncomputable def kapLS {e x₀ x : ℕ × ℕ} (p : LabLS e x₀ x) (q : LabLS e x x₀) : ℝ :=
  kapJ p.1 q.1 * kapJ p.2 q.2

/-- **`κ` of terms is the product of the numbers of `L` and of `S`.** -/
theorem kappaLS {e x₀ x : ℕ × ℕ} (p : LabLS e x₀ x) (q : LabLS e x x₀) {κ : ℝ}
    (hκ : ∀ v u w, sysLS.form x ((sysLS.coup e x₀).a x p (v ⊗ₜ u) ⊗ₜ w)
      = (κ : ℂ) • sysLS.form x₀ (u ⊗ₜ (sysLS.coup e x).a x₀ q (v ⊗ₜ w))) : κ = kapLS p q := by
  obtain ⟨v, u, w, h⟩ := sysSU2.exists_triple p.1
  obtain ⟨v', u', w', h'⟩ := sysSU2.exists_triple p.2
  have h1 := recouple_kap p.1 q.1 v u w
  have h2 := recouple_kap p.2 q.2 v' u' w'
  have hf := h1 ▸ (show form x.1 ((coup e.1 x₀.1).a x.1 p.1 (v ⊗ₜ u) ⊗ₜ w) ≠ 0 from h)
  have hf' := h2 ▸ (show form x.2 ((coup e.2 x₀.2).a x.2 p.2 (v' ⊗ₜ u') ⊗ₜ w') ≠ 0 from h')
  have hL : sysLS.form x ((sysLS.coup e x₀).a x p (tv e v v' ⊗ₜ tv x₀ u u') ⊗ₜ tv x w w')
      = tv (0, 0) (form x.1 ((coup e.1 x₀.1).a x.1 p.1 (v ⊗ₜ u) ⊗ₜ w))
        (form x.2 ((coup e.2 x₀.2).a x.2 p.2 (v' ⊗ₜ u') ⊗ₜ w')) := rfl
  have hR : sysLS.form x₀ (tv x₀ u u' ⊗ₜ (sysLS.coup e x).a x₀ q (tv e v v' ⊗ₜ tv x w w'))
      = tv (0, 0) (form x₀.1 (u ⊗ₜ (coup e.1 x.1).a x₀.1 q.1 (v ⊗ₜ w)))
        (form x₀.2 (u' ⊗ₜ (coup e.2 x.2).a x₀.2 q.2 (v' ⊗ₜ w'))) := rfl
  have key := hκ (tv e v v') (tv x₀ u u') (tv x w w')
  rw [hL, hR, h1, h2, tv_smul] at key
  exact_mod_cast (smul_left_injective ℂ
    (tv_ne (0, 0) (right_ne_zero_of_smul hf) (right_ne_zero_of_smul hf')) key).symm

/-- The two ways to couple three terms to zero, with the value of `κ`. -/
theorem recouple_kapLS {e x₀ x : ℕ × ℕ} (p : LabLS e x₀ x) (q : LabLS e x x₀) : ∀ v u w,
    sysLS.form x ((sysLS.coup e x₀).a x p (v ⊗ₜ u) ⊗ₜ w)
      = (kapLS p q : ℂ) • sysLS.form x₀ (u ⊗ₜ (sysLS.coup e x).a x₀ q (v ⊗ₜ w)) := by
  obtain ⟨κ, -, h⟩ := sysLS.recouple p q
  rwa [kappaLS p q h] at h

variable {R R' U U' : ℕ × ℕ → Type*} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]
variable [∀ x, Fintype (R' x)] [∀ x, DecidableEq (R' x)] [Fintype (Σ x, R' x)]
variable [∀ x, Fintype (U x)] [∀ x, DecidableEq (U x)] [Fintype (Σ x, U x)]
variable [∀ x, Fintype (U' x)] [∀ x, DecidableEq (U' x)] [Fintype (Σ x, U' x)]

/-- **`d³ → d⁴` against `d⁶ → d⁷`, with the value of `κ`**, in any convention of the states. -/
theorem d4_d6_explicit (D₃ : Decomp (shell 2 3) terms R) (D₄ : Decomp (shell 2 4) terms R')
    (D₆ : Decomp (shell 2 6) terms U) (D₇ : Decomp (shell 2 7) terms U') :
    ∃ (P : ∀ x, Matrix (R' x) (U x) ℝ) (P₀ : ∀ x, Matrix (R x) (U' x) ℝ),
      (∀ x, ∃ Q : Matrix (U x) (R' x) ℝ, P x * Q = 1 ∧ Q * P x = 1) ∧
          (∀ x, ∃ Q : Matrix (U' x) (R x) ℝ, P₀ x * Q = 1 ∧ Q * P₀ x = 1) ∧
      ∀ (x₀ x : ℕ × ℕ) (p : LabLS (4, 1) x₀ x) (q : LabLS (4, 1) x x₀) c c',
        sysLS.IsCfp D₃ D₄ x₀ x p c → sysLS.IsCfp D₆ D₇ x x₀ q c' →
          kapLS p q • (c.transpose * P x) = -(P₀ x₀ * c') := by
  obtain ⟨θ, hθ, hi⟩ := sysLS.exists_top grading (finrank_shell 2) (closed 2)
  obtain ⟨P, hP⟩ := sysLS.pairMat hθ (show 4 + 6 = 4 * 2 + 2 by norm_num) D₄ D₆
  obtain ⟨P₀, hP₀⟩ := sysLS.pairMat hθ (show 3 + 7 = 4 * 2 + 2 by norm_num) D₃ D₇
  refine ⟨P, P₀, sysLS.pairMat_invertible (finrank_shell 2) hi _ D₄ D₆ hP,
    sysLS.pairMat_invertible (finrank_shell 2) hi _ D₃ D₇ hP₀, fun x₀ x p q c c' hc hc' => ?_⟩
  have := sysLS.cfp_hole (k := 3) (l := 6) (by norm_num) (by norm_num) D₃ D₄ D₆ D₇ hP hP₀ p q hc hc'
      (recouple_kapLS p q)
  rwa [show (-1 : ℝ) ^ 3 = -1 by norm_num, neg_one_smul] at this

end LS
