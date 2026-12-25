import LeanFS.NineMult
import Mathlib.LinearAlgebra.Trace

/-!
# A one-dimensional channel occurs at most once in a product (relativistic stage, step 3, holes)

`Sys` takes `uniq` (no multiplicity at all) as an assumption. With multiplicity (`MSys`) the theorems on holes need
it only for the channel `o` of the closed shell, and there it is a **theorem**: if `X o` is one-dimensional, then
`x ⊗ y` contains `o` at most once, for any system with `D = ℝ`.

The proof is the "snake" of a coupling `a_p : X x ⊗ X y → X o` and the invariant vector `t = b_q ω₀` of a copy `q`
(`ω₀` spans `X o`, `φ ω₀ = 1`): `snakeL a_p t : v ↦ Σ φ(a_p(v ⊗ yᵢ)) xᵢ` on `X x` and `snakeR a_q t : w ↦
Σ φ(a_q(xᵢ ⊗ w)) yᵢ` on `X y`, for `t = Σ xᵢ ⊗ yᵢ`.
* `snakeL_comm`, `snakeR_comm` : they commute with the group (also with the antilinear elements: the phases of
  `X o` cancel), so they are real numbers (`D = ℝ`);
* `trace_snakeL`, `trace_snakeR` : their traces are `φ(a(t))`, so `δ_pq = r · dim`;
* `snake_dual` : `φ(a_p(v ⊗ snakeR a_q t w)) = φ(a_q(snakeL a_p t v ⊗ w))`;
* **`uniq_of_finrank_one`** : for `p ≠ q` the left snake is `0` and the right one is invertible, so `a_p = 0`, which
  is impossible.
-/

open TensorProduct Corep

namespace MSys

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} {X : C → Type*}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
section Snake

variable {x y o : C} (φ : X o →ₗ[ℂ] ℂ)

/-- The left snake: `a ⊗ b ↦ (v ↦ φ(f(v ⊗ b)) • a)`. -/
noncomputable def snakeL (f : X x ⊗[ℂ] X y →ₗ[ℂ] X o) : X x ⊗[ℂ] X y →ₗ[ℂ] Module.End ℂ (X x) :=
  TensorProduct.lift (LinearMap.mk₂ ℂ (fun a b => (φ ∘ₗ f ∘ₗ (TensorProduct.mk ℂ (X x) (X y)).flip b).smulRight a)
    (fun a a' b => LinearMap.ext fun v => by simp [smul_add])
    (fun c a b => LinearMap.ext fun v => by simp [smul_smul, mul_comm])
    (fun a b b' => LinearMap.ext fun v => by simp [add_smul])
    (fun c a b => LinearMap.ext fun v => by simp [smul_smul]))

/-- The right snake: `a ⊗ b ↦ (w ↦ φ(f(a ⊗ w)) • b)`. -/
noncomputable def snakeR (f : X x ⊗[ℂ] X y →ₗ[ℂ] X o) : X x ⊗[ℂ] X y →ₗ[ℂ] Module.End ℂ (X y) :=
  TensorProduct.lift (LinearMap.mk₂ ℂ (fun a b => (φ ∘ₗ f ∘ₗ TensorProduct.mk ℂ (X x) (X y) a).smulRight b)
    (fun a a' b => LinearMap.ext fun w => by simp [add_smul])
    (fun c a b => LinearMap.ext fun w => by simp [smul_smul])
    (fun a b b' => LinearMap.ext fun w => by simp [smul_add])
    (fun c a b => LinearMap.ext fun w => by simp [smul_smul, mul_comm]))

lemma snakeL_tmul (f : X x ⊗[ℂ] X y →ₗ[ℂ] X o) (a : X x) (b : X y) (v : X x) :
    snakeL φ f (a ⊗ₜ b) v = φ (f (v ⊗ₜ b)) • a := rfl

lemma snakeR_tmul (f : X x ⊗[ℂ] X y →ₗ[ℂ] X o) (a : X x) (b : X y) (w : X y) :
    snakeR φ f (a ⊗ₜ b) w = φ (f (a ⊗ₜ w)) • b := rfl

/-- **The trace of the left snake** is `φ(f(t))`. -/
lemma trace_snakeL [FiniteDimensional ℂ (X x)] (f : X x ⊗[ℂ] X y →ₗ[ℂ] X o) (t : X x ⊗[ℂ] X y) :
    LinearMap.trace ℂ (X x) (snakeL φ f t) = φ (f t) := by
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, map_add]
  | tmul a b =>
    change LinearMap.trace ℂ (X x) ((φ ∘ₗ f ∘ₗ (TensorProduct.mk ℂ (X x) (X y)).flip b).smulRight a) = _
    rw [LinearMap.trace_smulRight]
    rfl

/-- **The trace of the right snake** is `φ(f(t))`. -/
lemma trace_snakeR [FiniteDimensional ℂ (X y)] (f : X x ⊗[ℂ] X y →ₗ[ℂ] X o) (t : X x ⊗[ℂ] X y) :
    LinearMap.trace ℂ (X y) (snakeR φ f t) = φ (f t) := by
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, map_add]
  | tmul a b =>
    change LinearMap.trace ℂ (X y) ((φ ∘ₗ f ∘ₗ TensorProduct.mk ℂ (X x) (X y) a).smulRight b) = _
    rw [LinearMap.trace_smulRight]
    rfl

/-- **The two snakes are dual**: `φ(f(v ⊗ snakeR f' t w)) = φ(f'(snakeL f t v ⊗ w))`. -/
lemma snake_dual (f f' : X x ⊗[ℂ] X y →ₗ[ℂ] X o) (t : X x ⊗[ℂ] X y) (v : X x) (w : X y) :
    φ (f (v ⊗ₜ snakeR φ f' t w)) = φ (f' (snakeL φ f t v ⊗ₜ w)) := by
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, TensorProduct.tmul_add, TensorProduct.add_tmul, hs, ht]
  | tmul a b =>
    simp only [snakeR_tmul, snakeL_tmul, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', map_smul, smul_eq_mul]
    ring

variable (ω₀ : X o)

/-- The phase of `g` on `X o`. -/
lemma op_o (g : G) (c : ℂ) : φ ((τ o).op g (c • ω₀)) = (if anti g then (starRingEnd ℂ) c else c) * φ ((τ o).op g ω₀) := by
  rw [(τ o).semilinear, map_smul, smul_eq_mul]

variable (hspan : ∀ ω, ω = φ ω • ω₀)
include hspan

/-- **The left snake commutes with the group**, up to the phase of `X o`. -/
lemma snakeL_op {f : X x ⊗[ℂ] X y →ₗ[ℂ] X o} (hf : Comm ((τ x).tprod (τ y)) (τ o) f) (g : G) (t : X x ⊗[ℂ] X y)
    (v : X x) : snakeL φ f (((τ x).tprod (τ y)).op g t) ((τ x).op g v)
      = φ ((τ o).op g ω₀) • (τ x).op g (snakeL φ f t v) := by
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht, smul_add]
  | tmul a b =>
    rw [tprod_tmul, snakeL_tmul, snakeL_tmul, ← tprod_tmul, hf]
    conv_lhs => rw [hspan (f (v ⊗ₜ b))]
    rw [op_o φ ω₀, (τ x).semilinear, smul_smul, mul_comm]

/-- **The right snake commutes with the group**, up to the phase of `X o`. -/
lemma snakeR_op {f : X x ⊗[ℂ] X y →ₗ[ℂ] X o} (hf : Comm ((τ x).tprod (τ y)) (τ o) f) (g : G) (t : X x ⊗[ℂ] X y)
    (w : X y) : snakeR φ f (((τ x).tprod (τ y)).op g t) ((τ y).op g w)
      = φ ((τ o).op g ω₀) • (τ y).op g (snakeR φ f t w) := by
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht, smul_add]
  | tmul a b =>
    rw [tprod_tmul, snakeR_tmul, snakeR_tmul, ← tprod_tmul, hf]
    conv_lhs => rw [hspan (f (a ⊗ₜ w))]
    rw [op_o φ ω₀, (τ y).semilinear, smul_smul, mul_comm]

/-- The phase is not zero. -/
lemma phase_ne (h1 : φ ω₀ = 1) (g : G) : φ ((τ o).op g ω₀) ≠ 0 := fun h0 => by
  have e : (τ o).op g ω₀ = 0 := by rw [hspan ((τ o).op g ω₀), h0, zero_smul]
  have e2 := congrArg ((τ o).op g⁻¹) e
  rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self, map_zero] at e2
  rw [e2, map_zero] at h1
  exact zero_ne_one h1

/-- An invariant vector of `x ⊗ y` from a coupling to `o`. -/
lemma op_b {b : X o →ₗ[ℂ] X x ⊗[ℂ] X y} (hb : Comm (τ o) ((τ x).tprod (τ y)) b) (g : G) :
    ((τ x).tprod (τ y)).op g (b ω₀) = φ ((τ o).op g ω₀) • b ω₀ := by
  rw [← hb]
  conv_lhs => rw [hspan ((τ o).op g ω₀)]
  rw [map_smul]

/-- **The snakes of an invariant vector commute with the group.** -/
lemma comm_snakeL (h1 : φ ω₀ = 1) {f : X x ⊗[ℂ] X y →ₗ[ℂ] X o} (hf : Comm ((τ x).tprod (τ y)) (τ o) f)
    {b : X o →ₗ[ℂ] X x ⊗[ℂ] X y} (hb : Comm (τ o) ((τ x).tprod (τ y)) b) :
    Comm (τ x) (τ x) (snakeL φ f (b ω₀)) := fun g v => by
  have e := snakeL_op φ ω₀ hspan hf g (b ω₀) v
  rw [op_b φ ω₀ hspan hb, map_smul, LinearMap.smul_apply] at e
  exact smul_right_injective _ (phase_ne φ ω₀ hspan h1 g) e

lemma comm_snakeR (h1 : φ ω₀ = 1) {f : X x ⊗[ℂ] X y →ₗ[ℂ] X o} (hf : Comm ((τ x).tprod (τ y)) (τ o) f)
    {b : X o →ₗ[ℂ] X x ⊗[ℂ] X y} (hb : Comm (τ o) ((τ x).tprod (τ y)) b) :
    Comm (τ y) (τ y) (snakeR φ f (b ω₀)) := fun g w => by
  have e := snakeR_op φ ω₀ hspan hf g (b ω₀) w
  rw [op_b φ ω₀ hspan hb, map_smul, LinearMap.smul_apply] at e
  exact smul_right_injective _ (phase_ne φ ω₀ hspan h1 g) e

end Snake

variable [DecidableEq C] {L : C → C → C → Type*} [∀ x y z, Fintype (L x y z)]
  [∀ x y z, DecidableEq (L x y z)] [∀ x y, Fintype (Σ z, L x y z)] (S : MSys τ L)

include S in
/-- **A one-dimensional channel occurs at most once in a product** (`D = ℝ`, any multiplicity elsewhere). -/
theorem uniq_of_finrank_one {x y o : C} [FiniteDimensional ℂ (X x)] [FiniteDimensional ℂ (X y)]
    (ho : Module.finrank ℂ (X o) = 1) (p q : L x y o) : p = q := by
  by_contra hpq
  have hfo : Module.Finite ℂ (X o) := Module.finite_of_finrank_pos (by rw [ho]; norm_num)
  let bo := Module.finBasisOfFinrankEq ℂ (X o) ho
  let ω0 : X o := bo 0
  let φ : X o →ₗ[ℂ] ℂ := bo.coord 0
  have h1 : φ ω0 = 1 := by simp [φ, ω0]
  have hspan : ∀ ω, ω = φ ω • ω0 := fun ω => by
    conv_lhs => rw [← bo.sum_repr ω]
    simp [φ, ω0]
  let D := S.coup x y
  obtain ⟨r, hr⟩ := S.real (comm_snakeL φ ω0 hspan h1 (D.ha o p) (D.hb o q))
  obtain ⟨r', hr'⟩ := S.real (comm_snakeR φ ω0 hspan h1 (D.ha o q) (D.hb o q))
  have hxn := (S.distinct.1 x).1
  have hyn := (S.distinct.1 y).1
  have hx : (0 : ℂ) ≠ Module.finrank ℂ (X x) := by
    have : 0 < Module.finrank ℂ (X x) := Module.finrank_pos
    exact_mod_cast this.ne
  have hy : (0 : ℂ) ≠ Module.finrank ℂ (X y) := by
    have : 0 < Module.finrank ℂ (X y) := Module.finrank_pos
    exact_mod_cast this.ne
  -- the left snake of `p` and `q`: trace `0`, so it is `0`
  have tL := trace_snakeL φ (D.a o p) (D.b o q ω0)
  rw [D.orth, ite_eq_right hpq, map_zero] at tL
  rw [show snakeL φ (D.a o p) (D.b o q ω0) = ((r : ℂ)) • LinearMap.id from LinearMap.ext hr, map_smul,
    LinearMap.trace_id, smul_eq_mul] at tL
  have hr0 : (r : ℂ) = 0 := (mul_eq_zero.mp tL).resolve_right hx.symm
  -- the right snake of `q`: trace `1`, so it is invertible
  have tR := trace_snakeR φ (D.a o q) (D.b o q ω0)
  rw [D.orth, ite_eq_left rfl, h1] at tR
  rw [show snakeR φ (D.a o q) (D.b o q ω0) = ((r' : ℂ)) • LinearMap.id from LinearMap.ext hr', map_smul,
    LinearMap.trace_id, smul_eq_mul] at tR
  have hr'0 : (r' : ℂ) ≠ 0 := fun h0 => by rw [h0, zero_mul] at tR; exact zero_ne_one tR
  -- so `a_p = 0`
  have hz : ∀ v w, φ (D.a o p (v ⊗ₜ w)) = 0 := fun v w => by
    have e := snake_dual φ (D.a o p) (D.a o q) (D.b o q ω0) v w
    rw [hr', hr, hr0, zero_smul, TensorProduct.zero_tmul, map_zero, map_zero, TensorProduct.tmul_smul, map_smul,
      map_smul, smul_eq_mul] at e
    exact (mul_eq_zero.mp e).resolve_left hr'0
  have ha : D.a o p = 0 := TensorProduct.ext' fun v w => by
    rw [hspan (D.a o p (v ⊗ₜ w)), hz, zero_smul, LinearMap.zero_apply]
  have e := D.orth o p p ω0
  rw [ha, LinearMap.zero_apply, ite_eq_left rfl] at e
  rw [← e, map_zero] at h1
  exact zero_ne_one h1

end MSys
