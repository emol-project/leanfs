import LeanFS.FormD
import LeanFS.Shell

/-!
# Holes over a division algebra, with multiplicity

The hole theorem of `Shell` without `D = ℝ`, multiplicity freedom or self-dual channels: what molecular double
groups need. Channels are irreducible and distinct (`Distinct τ`); `θ : ⋀ᴺ → W` is any intertwiner to a
one-dimensional `W`.
* `Forms` : the reference forms, a dual channel `J̄` for each channel and a nonzero invariant `f_J : J ⊗ J̄ → W`.
* `hole` : the hole matrix, **with entries in the division algebra `endo (τ J̄)`**: `θ (x ∧ y)` for `x` in channel
  `J` (label `r`) and `y` in `J̄` (label `s`) is `f_J (u ⊗ P(r,s) w)`; other pairs of channels give `0`.
* `hole_map` : the particle–hole relation of the couplings, in any four conventions, with the cfp as maps.
* `hole_coord` : the same with the cfp expanded in **any** complete couplings `K` of `e ⊗ J₀` (multiplicity
  allowed): the coefficients `c_p(t,r) ∈ D_J`, their adjoints `c†`, and the recoupling maps `Λ_p` replace the real
  numbers `c`, `κ` of `Shell.cfp_hole`. Composing with couplings of `e ⊗ J̄` gives matrix entries in `D`.
-/

open TensorProduct exteriorPower Corep
open Su2Corep (pair comm_pair create_hole leftMap comm_left)

namespace Corep

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} [DecidableEq C] {X : C → Type*}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] [∀ x, FiniteDimensional ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] {ω : Cor anti W}

/-- Reference forms: a dual channel for each channel, and a nonzero invariant form. -/
structure Forms (τ : ∀ x, Cor anti (X x)) (ω : Cor anti W) where
  dual : C → C
  inj : Function.Injective dual
  f : ∀ J, X J ⊗[ℂ] X (dual J) →ₗ[ℂ] W
  comm : ∀ J, Comm ((τ J).tprod (τ (dual J))) ω (f J)
  ne : ∀ J, f J ≠ 0

variable (F : Forms τ ω) (hτ : Distinct τ) (hW : Module.finrank ℂ W = 1)
variable {hg : IsGrading anti} {e : C} {N : ℕ} {θ : ⋀[ℂ]^N (X e) →ₗ[ℂ] W}
  (hθ : Comm (extCor hg (τ e) N) ω θ)
variable {k l : ℕ} {R₀ R₁ R₂ R₃ : C → Type*}
variable [∀ x, Fintype (R₀ x)] [∀ x, DecidableEq (R₀ x)] [Fintype (Σ x, R₀ x)]
variable [∀ x, Fintype (R₁ x)] [∀ x, DecidableEq (R₁ x)] [Fintype (Σ x, R₁ x)]
variable [∀ x, Fintype (R₂ x)] [∀ x, DecidableEq (R₂ x)] [Fintype (Σ x, R₂ x)]
variable [∀ x, Fintype (R₃ x)] [∀ x, DecidableEq (R₃ x)] [Fintype (Σ x, R₃ x)]

/-- `u ⊗ w ↦ θ (b_r u ∧ b'_s w)`. -/
noncomputable def gmap (θ : ⋀[ℂ]^N (X e) →ₗ[ℂ] W) {a b : ℕ} (h : a + b = N) (D : Decomp (extCor hg (τ e) a) τ R₀)
    (D' : Decomp (extCor hg (τ e) b) τ R₂) (J J' : C) (r : R₀ J) (s : R₂ J') : X J ⊗[ℂ] X J' →ₗ[ℂ] W :=
  TensorProduct.lift (((pair h).compl₁₂ (D.b J r) (D'.b J' s)).compr₂ θ)

omit [DecidableEq C] [∀ x, FiniteDimensional ℂ (X x)] [FiniteDimensional ℂ W] in
include hθ in
lemma comm_gmap {a b : ℕ} (h : a + b = N) (D : Decomp (extCor hg (τ e) a) τ R₀)
    (D' : Decomp (extCor hg (τ e) b) τ R₂) (J J' : C) (r : R₀ J) (s : R₂ J') :
    Comm ((τ J).tprod (τ J')) ω (gmap θ h D D' J J' r s) :=
  comm_of_tmul fun g u w => by
    change θ (pair h (D.b J r _) (D'.b J' s _)) = ω.op g (θ (pair h (D.b J r u) (D'.b J' s w)))
    rw [D.hb, D'.hb, comm_pair, hθ]

/-- **The hole matrix, `D`-valued**: `θ (b_r u ∧ b'_s w) = f_J (u ⊗ P(r,s) w)`. -/
noncomputable def hole {a b : ℕ} (h : a + b = N) (D : Decomp (extCor hg (τ e) a) τ R₀)
    (D' : Decomp (extCor hg (τ e) b) τ R₂) (J : C) (r : R₀ J) (s : R₂ (F.dual J)) : endo (τ (F.dual J)) :=
  ⟨factor (F.comm J) (hτ.1 J) (hτ.1 _) (F.ne J) hW (gmap θ h D D' J (F.dual J) r s),
    factor_comm (F.comm J) (hτ.1 J) (hτ.1 _) (F.ne J) hW (comm_gmap hθ h D D' J _ r s)⟩

omit [DecidableEq C] in
lemma hole_spec {a b : ℕ} (h : a + b = N) (D : Decomp (extCor hg (τ e) a) τ R₀)
    (D' : Decomp (extCor hg (τ e) b) τ R₂) (J : C) (r : R₀ J) (s : R₂ (F.dual J)) (u : X J) (w : X (F.dual J)) :
    F.f J (u ⊗ₜ (hole F hτ hW hθ h D D' J r s : X (F.dual J) →ₗ[ℂ] X (F.dual J)) w)
      = θ (pair h (D.b J r u) (D'.b (F.dual J) s w)) :=
  factor_spec (F.comm J) (hτ.1 J) (hτ.1 _) (F.ne J) hW (gmap θ h D D' J (F.dual J) r s) u w

omit [DecidableEq C] in
include F hτ hW hθ in
/-- Pairs of channels other than `(J, J̄)` give zero. -/
theorem gmap_zero {a b : ℕ} (h : a + b = N) (D : Decomp (extCor hg (τ e) a) τ R₀)
    (D' : Decomp (extCor hg (τ e) b) τ R₂) {J J' : C} (hJ : J' ≠ F.dual J) (r : R₀ J) (s : R₂ J') :
    gmap θ h D D' J J' r s = 0 :=
  factor_zero (F.comm J) (hτ.1 J) (hτ.1 _) (F.ne J) hW (hτ.1 J') (comm_gmap hθ h D D' J J' r s)
    (hτ.2 J' (F.dual J) hJ)

omit [DecidableEq C] in
/-- Expansion of `θ (x ∧ y)` in the couplings of `x`. -/
lemma pair_left {a b : ℕ} (h : a + b = N) (D : Decomp (extCor hg (τ e) a) τ R₀)
    (D' : Decomp (extCor hg (τ e) b) τ R₂) (J : C) (s : R₂ (F.dual J)) (x : ⋀[ℂ]^a (X e)) (w : X (F.dual J)) :
    θ (pair h x (D'.b (F.dual J) s w))
      = ∑ t, F.f J (D.a J t x ⊗ₜ (hole F hτ hW hθ h D D' J t s : X (F.dual J) →ₗ[ℂ] X (F.dual J)) w) := by
  conv_lhs => rw [← D.complete x, map_sum, LinearMap.sum_apply, map_sum]
  rw [sum_channel J _ fun i hi => ?_]
  · exact Finset.sum_congr rfl fun t _ => (hole_spec F hτ hW hθ h D D' J t s _ w).symm
  · have := gmap_zero F hτ hW hθ h D D' (J := i.1) (fun q => hi (F.inj q).symm) i.2 s
    exact LinearMap.congr_fun this (D.a i.1 i.2 x ⊗ₜ w)

omit [DecidableEq C] in
/-- Expansion of `θ (x ∧ y)` in the couplings of `y`. -/
lemma pair_right {a b : ℕ} (h : a + b = N) (D : Decomp (extCor hg (τ e) a) τ R₀)
    (D' : Decomp (extCor hg (τ e) b) τ R₂) (J : C) (r : R₀ J) (u : X J) (y : ⋀[ℂ]^b (X e)) :
    θ (pair h (D.b J r u) y) = ∑ t, F.f J (u ⊗ₜ
      (hole F hτ hW hθ h D D' J r t : X (F.dual J) →ₗ[ℂ] X (F.dual J)) (D'.a (F.dual J) t y)) := by
  conv_lhs => rw [← D'.complete y, map_sum, map_sum]
  rw [sum_channel (F.dual J) _ fun i hi => ?_]
  · exact Finset.sum_congr rfl fun t _ => (hole_spec F hτ hW hθ h D D' J r t u _).symm
  · exact LinearMap.congr_fun (gmap_zero F hτ hW hθ h D D' hi r i.2) (u ⊗ₜ D'.a i.1 i.2 y)

omit [DecidableEq C] in
/-- **Particle–hole relation over `D`**, any four conventions, cfp as maps. -/
theorem hole_map (h : k + 1 + l = N) (h' : k + (l + 1) = N) (D₀ : Decomp (extCor hg (τ e) k) τ R₀)
    (D₁ : Decomp (extCor hg (τ e) (k + 1)) τ R₁) (D₂ : Decomp (extCor hg (τ e) l) τ R₂)
    (D₃ : Decomp (extCor hg (τ e) (l + 1)) τ R₃) (J₀ J : C) (r : R₀ J₀) (s : R₂ (F.dual J))
    (v : X e) (u : X J₀) (w : X (F.dual J)) :
    ∑ t, F.f J (D₁.a J t (create (X e) k (v ⊗ₜ D₀.b J₀ r u)) ⊗ₜ
        (hole F hτ hW hθ h D₁ D₂ J t s : X (F.dual J) →ₗ[ℂ] X (F.dual J)) w)
      = (-1 : ℂ) ^ k • ∑ t, F.f J₀ (u ⊗ₜ (hole F hτ hW hθ h' D₀ D₃ J₀ r t : X (F.dual J₀) →ₗ[ℂ] X (F.dual J₀))
        (D₃.a (F.dual J₀) t (create (X e) l (v ⊗ₜ D₂.b (F.dual J) s w)))) := by
  rw [← pair_left F hτ hW hθ h D₁ D₂, create_hole h h', map_smul, pair_right F hτ hW hθ h' D₀ D₃]

/-! ### Coordinates: cfp in `D`, recoupling maps -/

variable {M : C → Type*} [∀ x, Fintype (M x)] [∀ x, DecidableEq (M x)] [Fintype (Σ x, M x)]

/-- The cfp in `D_J`: `D₁.a_t ∘ create ∘ (1 ⊗ D₀.b_r) ∘ K.b_p`. -/
noncomputable def cfpD {J₀ : C} (K : Decomp ((τ e).tprod (τ J₀)) τ M) (D₀ : Decomp (extCor hg (τ e) k) τ R₀)
    (D₁ : Decomp (extCor hg (τ e) (k + 1)) τ R₁) (J : C) (p : M J) (t : R₁ J) (r : R₀ J₀) : endo (τ J) :=
  ⟨D₁.a J t ∘ₗ create (X e) k ∘ₗ (D₀.b J₀ r).lTensor (X e) ∘ₗ K.b J p,
    Comm.comp (D₁.ha J t) (Comm.comp (comm_create k) (Comm.comp (comm_lTensor (τ e) (D₀.hb J₀ r)) (K.hb J p)))⟩

omit [DecidableEq C] [∀ x, FiniteDimensional ℂ (X x)] in
include hτ in
lemma cfpD_expand {J₀ : C} (K : Decomp ((τ e).tprod (τ J₀)) τ M) (D₀ : Decomp (extCor hg (τ e) k) τ R₀)
    (D₁ : Decomp (extCor hg (τ e) (k + 1)) τ R₁) (J : C) (t : R₁ J) (r : R₀ J₀) (v : X e) (u : X J₀) :
    D₁.a J t (create (X e) k (v ⊗ₜ D₀.b J₀ r u))
      = ∑ p, (cfpD K D₀ D₁ J p t r : X J →ₗ[ℂ] X J) (K.a J p (v ⊗ₜ u)) :=
  K.expand hτ J (D₁.a J t ∘ₗ create (X e) k ∘ₗ (D₀.b J₀ r).lTensor (X e))
    (Comm.comp (D₁.ha J t) (Comm.comp (comm_create k) (comm_lTensor (τ e) (D₀.hb J₀ r)))) (v ⊗ₜ u)

/-- The recoupling map `Λ_p : e ⊗ J̄ → J̄₀`: `f_J (K_p (v ⊗ u) ⊗ w) = f_{J₀} (u ⊗ Λ_p (v ⊗ w))`. -/
noncomputable def recD {J₀ J : C} (K : Decomp ((τ e).tprod (τ J₀)) τ M) (p : M J) :
    X e ⊗[ℂ] X (F.dual J) →ₗ[ℂ] X (F.dual J₀) :=
  factor (F.comm J₀) (hτ.1 J₀) (hτ.1 _) (F.ne J₀) hW (leftMap (K.a J p) (F.f J))

omit [DecidableEq C] in
lemma recD_spec {J₀ J : C} (K : Decomp ((τ e).tprod (τ J₀)) τ M) (p : M J) (u : X J₀) (v : X e)
    (w : X (F.dual J)) :
    F.f J₀ (u ⊗ₜ recD F hτ hW K p (v ⊗ₜ w)) = F.f J (K.a J p (v ⊗ₜ u) ⊗ₜ w) :=
  factor_spec (F.comm J₀) (hτ.1 J₀) (hτ.1 _) (F.ne J₀) hW (leftMap (K.a J p) (F.f J)) u (v ⊗ₜ w)

omit [DecidableEq C] in
/-- **The hole relation in coordinates**: `∑ Λ_p ∘ (1 ⊗ c_p(t,r)† P(t,s)) = (-1)ᵏ ∑ P₀(r,t) ∘ c'(t,s)`, as maps
`e ⊗ J̄ → J̄₀`; all quantities `D`-valued, `K` any complete couplings of `e ⊗ J₀`. -/
theorem hole_coord (h : k + 1 + l = N) (h' : k + (l + 1) = N) {J₀ : C} (K : Decomp ((τ e).tprod (τ J₀)) τ M)
    (D₀ : Decomp (extCor hg (τ e) k) τ R₀) (D₁ : Decomp (extCor hg (τ e) (k + 1)) τ R₁)
    (D₂ : Decomp (extCor hg (τ e) l) τ R₂) (D₃ : Decomp (extCor hg (τ e) (l + 1)) τ R₃) (J : C) (r : R₀ J₀)
    (s : R₂ (F.dual J)) :
    ∑ t, ∑ p, recD F hτ hW K p ∘ₗ (((adj (F.comm J) (hτ.1 J) (hτ.1 _) (F.ne J) hW (cfpD K D₀ D₁ J p t r) *
        hole F hτ hW hθ h D₁ D₂ J t s : endo (τ (F.dual J))) : X (F.dual J) →ₗ[ℂ] X (F.dual J)).lTensor (X e))
      = (-1 : ℂ) ^ k • ∑ t, (hole F hτ hW hθ h' D₀ D₃ J₀ r t : X (F.dual J₀) →ₗ[ℂ] X (F.dual J₀)) ∘ₗ
        D₃.a (F.dual J₀) t ∘ₗ create (X e) l ∘ₗ (D₂.b (F.dual J) s).lTensor (X e) := by
  refine TensorProduct.ext' fun v w => sub_eq_zero.mp <| nondeg_right (F.comm J₀) (hτ.1 _) (F.ne J₀) fun u => ?_
  rw [tmul_sub, map_sub, sub_eq_zero]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.lTensor_tmul, tmul_sum, tmul_smul, map_sum, map_smul, recD_spec]
  rw [← hole_map F hτ hW hθ h h' D₀ D₁ D₂ D₃ J₀ J r s v u w]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [cfpD_expand hτ K D₀ D₁ J t r v u, sum_tmul, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← adj_spec (F.comm J) (hτ.1 J) (hτ.1 _) (F.ne J) hW]
  rfl

end Corep
