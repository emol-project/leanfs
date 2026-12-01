import LeanFS.SixJClosed
import LeanFS.WValue

/-!
# `W` is a 6j symbol

* `Sys.recW_recL` : for any multiplicity-free system with invariant forms (any group, with time reversal), `W` is
  `X_L` up to the Gram numbers `N` of the four couplings (the norms in the invariant forms `Sys.bil`):
  `W N(e₁,z₁;z) N(e₂,z₀;z₁) = X_L N(e₁,e₂;π) N(π,z₀;z)`. It is the adjoint of `X_L`.
* `wVal_eq` : for spins, with `N = ν` (`nu_SU2`).
* `wVal_sixj` : `W = (-1)^((e₁+e₂+z₀+z)/2) √((π+1)(z₁+1)) {e₁ e₂ π; z₀ z z₁} μ(e₁,e₂;π) μ(π,z₀;z) / (μ(e₁,z₁;z)
  μ(e₂,z₀;z₁))`,
  the formula checked numerically in `check_6j.py`.
-/

open TensorProduct exteriorPower Corep

namespace Sys

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} [DecidableEq C] {X : C → Type*}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {L : C → C → C → Type*} [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)]
variable [∀ x y, Fintype (Σ z, L x y z)] (S : Sys τ L) {φ : X S.o →ₗ[ℂ] ℂ}
variable {N : ∀ x y z, Matrix (L x y z) (L x y z) ℝ}

include S in
lemma sum_uniq {x y z : C} (r : L x y z) (f : L x y z → ℂ) : ∑ t, f t = f r :=
  Fintype.sum_eq_single r fun t h => absurd (S.uniq t r) h

/-- `a ⊗ 1` on the right factor, against the form: `γ((1 ⊗ a) Z, R) N = γ(Z, (1 ⊗ b) R)`. -/
lemma adj_lTensor (hN : ∀ x y, S.IsGram φ (tForm (S.bil φ x) (S.bil φ y)) (S.coup x y) (N x y)) {e y z w : C}
    (r : L y z w) (Z : X e ⊗[ℂ] (X y ⊗[ℂ] X z)) (R : X e ⊗[ℂ] X w) :
    tForm (S.bil φ e) (S.bil φ w) (((S.coup y z).a w r).lTensor _ Z) R * N y z w r r =
      tForm (S.bil φ e) (tForm (S.bil φ y) (S.bil φ z)) Z (((S.coup y z).b w r).lTensor _ R) := by
  induction Z using TensorProduct.inductionOn with
  | add Z Z' h h' => simp only [map_add, LinearMap.add_apply, add_mul, h, h']
  | tmul u s =>
    induction R using TensorProduct.inductionOn with
    | add R R' h h' => simp only [map_add, add_mul, h, h']
    | tmul u' t =>
      rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, tForm_tmul, tForm_tmul, gram_left S (hN y z) w r s t,
        S.sum_uniq r]
      ring

/-- `b ⊗ 1` on the left factor: `γ((b ⊗ 1) X, Y) = N γ(X, (a ⊗ 1) Y)`. -/
lemma adj_rTensor (hN : ∀ x y, S.IsGram φ (tForm (S.bil φ x) (S.bil φ y)) (S.coup x y) (N x y)) {x y z w : C}
    (r : L x y w) (A : X w ⊗[ℂ] X z) (B : (X x ⊗[ℂ] X y) ⊗[ℂ] X z) :
    tForm (tForm (S.bil φ x) (S.bil φ y)) (S.bil φ z) (((S.coup x y).b w r).rTensor _ A) B =
      N x y w r r * tForm (S.bil φ w) (S.bil φ z) A (((S.coup x y).a w r).rTensor _ B) := by
  induction A using TensorProduct.inductionOn with
  | add A A' h h' => simp only [map_add, LinearMap.add_apply, mul_add, h, h']
  | tmul u s =>
    induction B using TensorProduct.inductionOn with
    | add B B' h h' => simp only [map_add, mul_add, h, h']
    | tmul v t =>
      rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, tForm_tmul, tForm_tmul, gram_right S (hN x y) w r u v,
        S.sum_uniq r]
      ring

omit [DecidableEq C] [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)] [∀ x y, Fintype (Σ z, L x y z)] in
/-- The forms of three factors agree under `assoc`. -/
lemma tForm_assoc {a b c : C} (β : ∀ x, Bil (X x)) (A A' : (X a ⊗[ℂ] X b) ⊗[ℂ] X c) :
    tForm (β a) (tForm (β b) (β c)) (TensorProduct.assoc ℂ _ _ _ A) (TensorProduct.assoc ℂ _ _ _ A') =
      tForm (tForm (β a) (β b)) (β c) A A' := by
  induction A using TensorProduct.inductionOn with
  | add A₁ A₂ h h' => simp only [map_add, LinearMap.add_apply, h, h']
  | tmul uv s =>
    induction uv using TensorProduct.inductionOn with
    | add A₁ A₂ h h' => simp only [TensorProduct.add_tmul, map_add, LinearMap.add_apply, h, h']
    | tmul u v =>
      induction A' using TensorProduct.inductionOn with
      | add A₁ A₂ h h' => simp only [map_add, h, h']
      | tmul uv' s' =>
        induction uv' using TensorProduct.inductionOn with
        | add A₁ A₂ h h' => simp only [TensorProduct.add_tmul, map_add, h, h']
        | tmul u' v' =>
          simp only [TensorProduct.assoc_tmul, tForm_tmul]
          ring

/-- **`W` is the adjoint of `X_L`**: `W N(e₁,z₁;z) N(e₂,z₀;z₁) = X_L N(e₁,e₂;π) N(π,z₀;z)`, with `N` the Gram numbers
of the couplings in the invariant forms. Any group, with time reversal. -/
theorem recW_recL (hφ : S.IsUnit₀ φ) (hN : ∀ x y, S.IsGram φ (tForm (S.bil φ x) (S.bil φ y)) (S.coup x y) (N x y))
    {e₁ e₂ π z₀ z₁ z : C} {l : L e₁ e₂ π} {p' : L e₂ z₀ z₁} {p : L e₁ z₁ z} {q : L π z₀ z} {w κ : ℝ}
    (hW : S.IsRecW l p' p q w) (hL : S.IsRecL l q p' p κ) :
    w * (N e₁ z₁ z p p * N e₂ z₀ z₁ p' p') = κ * (N e₁ e₂ π l l * N π z₀ z q q) := by
  obtain ⟨u, v, hne⟩ : ∃ u v, S.bil φ z u v ≠ 0 := by
    by_contra! h
    exact S.form_ne z fun x w => hφ.2 _ (h x w)
  -- `W` and `X_L` as identities of linear maps
  have hW' : ∀ x, (S.coup e₁ z₁).a z p (((S.coup e₂ z₀).a z₁ p').lTensor _
      (TensorProduct.assoc ℂ _ _ _ (((S.coup e₁ e₂).b π l).rTensor _ x))) = (w : ℂ) • (S.coup π z₀).a z q x := by
    intro x
    induction x using TensorProduct.inductionOn with
    | add x x' h h' => simp only [map_add, h, h', smul_add]
    | tmul v' u' => rw [LinearMap.rTensor_tmul]; exact hW v' u'
  have hL' : ∀ y, (S.coup π z₀).a z q (((S.coup e₁ e₂).a π l).rTensor _
      ((TensorProduct.assoc ℂ _ _ _).symm (((S.coup e₂ z₀).b z₁ p').lTensor _ y))) = (κ : ℂ) •
          (S.coup e₁ z₁).a z p y := by
    intro y
    induction y using TensorProduct.inductionOn with
    | add y y' h h' => simp only [map_add, h, h', smul_add]
    | tmul v' u' =>
      rw [← hL v' u', LinearMap.lTensor_tmul]
      congr 1
      induction ((S.coup e₂ z₀).b z₁ p' u') using TensorProduct.inductionOn with
      | add t t' h h' => simp only [tmul_add, map_add, h, h']
      | tmul s t => simp
  set x := (S.coup π z₀).b z q u
  set R := (TensorProduct.assoc ℂ _ _ _).symm (((S.coup e₂ z₀).b z₁ p').lTensor _ ((S.coup e₁ z₁).b z p v))
  have h1 := gram_left S (hN e₁ z₁) z p (((S.coup e₂ z₀).a z₁ p').lTensor _
    (TensorProduct.assoc ℂ _ _ _ (((S.coup e₁ e₂).b π l).rTensor _ x))) v
  rw [S.sum_uniq p, hW', LinearMap.map_smul₂ (S.bil φ z) (w : ℂ) _ v] at h1
  have h2 := S.adj_lTensor hN p' (TensorProduct.assoc ℂ _ _ _ (((S.coup e₁ e₂).b π l).rTensor _ x))
    ((S.coup e₁ z₁).b z p v)
  rw [show ((S.coup e₂ z₀).b z₁ p').lTensor _ ((S.coup e₁ z₁).b z p v) = TensorProduct.assoc ℂ _ _ _ R by simp [R],
    tForm_assoc (S.bil φ), adj_rTensor S hN l x R] at h2
  have h3 := gram_right S (hN π z₀) z q u (((S.coup e₁ e₂).a π l).rTensor _ R)
  rw [S.sum_uniq q, hL', (S.coup e₁ z₁).orth, ite_eq_left rfl, map_smul] at h3
  have hx : (S.coup π z₀).a z q x = u := by rw [(S.coup π z₀).orth, ite_eq_left rfl]
  rw [hx] at h1
  rw [h1, h3] at h2
  have := mul_right_cancel₀ hne (show (w : ℂ) * ((N e₁ z₁ z p p : ℂ) * N e₂ z₀ z₁ p' p') * S.bil φ z u v =
    κ * ((N e₁ e₂ π l l : ℂ) * N π z₀ z q q) * S.bil φ z u v by linear_combination h2)
  exact_mod_cast this

end Sys

namespace RacahGeneral

open Finset Su2Coupling Su2Corep

lemma mu_sq (n₁ n₂ p : ℕ) : mu n₁ n₂ p ^ 2 = ((kf n₁ n₂ p ^ 2 * normK n₁ n₂ p : ℚ) : ℝ) := by
  rw [mu, mul_pow, Real.sq_sqrt (by exact_mod_cast (normK_pos n₁ n₂ p).le)]; push_cast; ring

lemma mu_pos (n₁ n₂ p : ℕ) : 0 < mu n₁ n₂ p := by
  have := kf_pos n₁ n₂ p
  have := normK_pos n₁ n₂ p
  unfold mu
  have : (0 : ℝ) < (normK n₁ n₂ p : ℝ) := by exact_mod_cast this
  have : (0 : ℝ) < (kf n₁ n₂ p : ℝ) := by exact_mod_cast ‹0 < kf n₁ n₂ p›
  positivity

/-- **`W` against `X_L`, for spins**: `W ν(e₁,z₁;z) ν(e₂,z₀;z₁) = X_L ν(e₁,e₂;π) ν(π,z₀;z)`. -/
theorem wVal_eq {e₁ e₂ π z₀ z₁ z : ℕ} (l : Lab e₁ e₂ π) (p' : Lab e₂ z₀ z₁) (p : Lab e₁ z₁ z) (q : Lab π z₀ z) :
    (wVal l p' p q : ℝ) * (nuJ p * nuJ p') = xL l q p' p * (nuJ l * nuJ q) := by
  choose N hN using fun x y => sysSU2.exists_gram unit_SU2 (tForm_inv (sysSU2.bil_inv unit_SU2 x)
    (sysSU2.bil_inv unit_SU2 y)) (sysSU2.coup x y)
  have h := sysSU2.recW_recL unit_SU2 hN (isRecW l p' p q) (isRecL l q p' p)
  rwa [nu_SU2 (hN _ _) p, nu_SU2 (hN _ _) p', nu_SU2 (hN _ _) l, nu_SU2 (hN _ _) q] at h

/-- **`W` is a 6j symbol**, for all spins:
`W = (-1)^((e₁+e₂+z₀+z)/2) √((π+1)(z₁+1)) {e₁ e₂ π; z₀ z z₁} μ(e₁,e₂;π) μ(π,z₀;z) / (μ(e₁,z₁;z) μ(e₂,z₀;z₁))`. -/
theorem wVal_sixj {e₁ e₂ π z₀ z₁ z : ℕ} (l : Lab e₁ e₂ π) (p' : Lab e₂ z₀ z₁) (p : Lab e₁ z₁ z) (q : Lab π z₀ z) :
    (wVal l p' p q : ℝ) = (-1) ^ ((e₁ + e₂ + z₀ + z) / 2) * √(((π + 1) * (z₁ + 1) : ℕ) : ℝ) *
      sixj e₁ e₂ π z₀ z z₁ * (mu e₁ e₂ l.1 * mu π z₀ q.1 / (mu e₁ z₁ p.1 * mu e₂ z₀ p'.1)) := by
  have h := wVal_eq l p' p q
  rw [xL_sixj, nuJ_eq, nuJ_eq, nuJ_eq, nuJ_eq, ← mu_sq, ← mu_sq, ← mu_sq, ← mu_sq] at h
  have := mu_pos e₁ e₂ l.1
  have := mu_pos π z₀ q.1
  have := mu_pos e₁ z₁ p.1
  have := mu_pos e₂ z₀ p'.1
  have hz : ∀ n : ℕ, (n : ℝ) + 1 ≠ 0 := fun n => by positivity
  have := hz e₁; have := hz e₂; have := hz π; have := hz z₀; have := hz z₁; have := hz z
  field_simp at h ⊢
  linear_combination h

end RacahGeneral
