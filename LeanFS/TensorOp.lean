import LeanFS.Covariance

/-!
# Tensor operators and their coupled products (stage C1)

A **tensor operator** of the channel `k` from `W` to `W'` is an intertwiner `X k ⊗ W → W'` (`TOp`): its components
are carried by `X k`, on the left as in `h_k Θ_{k-1}` of hexpr.
* `wigner_eckart_left`, `reduced_gauge_left` : Wigner–Eckart with the operator on the left (right trees `rtree`).
* `cprod`, `cprod_tmul` : **the coupled product** `(A B)^e` of `A` of channel `a` and `B` of channel `b` through a
  coupling `a ⊗ b → e` (any convention `K`, label `s`): `(A B)^e (v ⊗ w) = A (1 ⊗ B) (K.b v ⊗ w)`.
* `uncoupled_expand` : the uncoupled product `A (1 ⊗ B)` is the sum of the coupled products after `K.a`.
* `cprod_gauge` : in another convention `K'` of the coupling, the coupled products are combined by the gauge matrix
  (entries in `D` of `e`).
* `scalOp`, `scal_rmat` : a tensor operator of a trivial channel on an invariant vector `u₀` is an operator; its matrix
  is its reduced matrix through the coupling `o ⊗ x → x` (rank 0; for hexpr `⟨Ψ|Θ|Φ⟩` against `⟨Ψ̃ Θ Φ⟩`).
-/

open TensorProduct

namespace Corep

variable {G : Type*} [Group G] {anti : G → Bool}
variable {C : Type*}
variable {X : C → Type*} [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)]
variable {τ : ∀ x, Cor anti (X x)}
variable {W W' W'' V : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
variable [AddCommGroup W''] [Module ℂ W''] [AddCommGroup V] [Module ℂ V]
variable {ω : Cor anti W} {ω' : Cor anti W'} {ω'' : Cor anti W''} {ν : Cor anti V}
variable {R R₂ R' R₂' : C → Type*}
variable [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]
variable [∀ x, Fintype (R₂ x)] [∀ x, DecidableEq (R₂ x)] [Fintype (Σ x, R₂ x)]
variable [∀ x, Fintype (R' x)] [∀ x, DecidableEq (R' x)] [Fintype (Σ x, R' x)]
variable [∀ x, Fintype (R₂' x)] [∀ x, DecidableEq (R₂' x)] [Fintype (Σ x, R₂' x)]
variable {S S₂ : C → C → Type*} [∀ x y, Fintype (S x y)] [∀ x y, DecidableEq (S x y)]
variable [∀ x, Fintype (Σ y, S x y)]
variable [∀ x y, Fintype (S₂ x y)] [∀ x y, DecidableEq (S₂ x y)] [∀ x, Fintype (Σ y, S₂ x y)]

/-- A tensor operator of the channel `k`: an intertwiner `X k ⊗ W → W'`. -/
noncomputable abbrev TOp (τ : ∀ x, Cor anti (X x)) (k : C) (ω : Cor anti W) (ω' : Cor anti W') := Hom ((τ k).tprod ω) ω'

/-! ### Wigner–Eckart with the operator on the left -/

section Left

variable [DecidableEq C]

/-- **Wigner–Eckart** for `T : V ⊗ W → W'`: `reduced matrix × coupling`, through the right trees `V ⊗ (W → x)`. -/
theorem wigner_eckart_left (hτ : Distinct τ) (D : Decomp ω τ R) (D' : Decomp ω' τ R')
    (B : ∀ x, Decomp (ν.tprod (τ x)) τ (S x)) (T : Hom (ν.tprod ω) ω') (y : C) (r : R' y) (x : C)
    (s : R x) (v : V) (u : X x) : D'.a y r (T.1 (v ⊗ₜ D.b x s u))
      = ∑ t : S x y, (rmat (D.rtree hτ B) D' T y r ⟨x, s, t⟩).1 ((B x).a y t (v ⊗ₜ u)) :=
  (B x).expand hτ y (D'.a y r ∘ₗ T.1 ∘ₗ (D.b x s).lTensor V)
    (Comm.comp (D'.ha y r) (Comm.comp T.2 (comm_lTensor ν (D.hb x s)))) (v ⊗ₜ u)

/-- Gauge transform of the reduced matrices (operator on the left). -/
theorem reduced_gauge_left (hτ : Distinct τ) (D : Decomp ω τ R) (D₂ : Decomp ω τ R₂)
    (D' : Decomp ω' τ R') (D₂' : Decomp ω' τ R₂') (B : ∀ x, Decomp (ν.tprod (τ x)) τ (S x))
    (B₂ : ∀ x, Decomp (ν.tprod (τ x)) τ (S₂ x)) (T : Hom (ν.tprod ω) ω') (y : C) :
    rmat (D₂.rtree hτ B₂) D₂' T y = gaugeMat D' D₂' y * rmat (D.rtree hτ B) D' T y *
      gaugeMat (D₂.rtree hτ B₂) (D.rtree hτ B) y :=
  rmat_covariant hτ _ _ _ _ T y

end Left

/-! ### Coupled products -/

section Product

variable {a b e : C} {Sab : C → Type*} [∀ x, Fintype (Sab x)] [∀ x, DecidableEq (Sab x)] [Fintype (Σ x, Sab x)]

/-- The uncoupled product `A (1 ⊗ B) : (X a ⊗ X b) ⊗ W → W''`. -/
noncomputable def uprod (A : TOp τ a ω' ω'') (B : TOp τ b ω ω') : (X a ⊗[ℂ] X b) ⊗[ℂ] W →ₗ[ℂ] W'' :=
  A.1 ∘ₗ B.1.lTensor (X a) ∘ₗ (TensorProduct.assoc ℂ (X a) (X b) W).toLinearMap

lemma comm_uprod (A : TOp τ a ω' ω'') (B : TOp τ b ω ω') :
    Comm (((τ a).tprod (τ b)).tprod ω) ω'' (uprod A B) :=
  Comm.comp A.2 (Comm.comp (comm_lTensor (τ a) B.2) (comm_assoc (τ a) (τ b) ω))

/-- **The coupled product** `(A B)^e`, through the coupling `s` of the convention `K` of `a ⊗ b`. -/
noncomputable def cprod (K : Decomp ((τ a).tprod (τ b)) τ Sab) (e : C) (s : Sab e) (A : TOp τ a ω' ω'')
    (B : TOp τ b ω ω') : TOp τ e ω ω'' :=
  ⟨uprod A B ∘ₗ (K.b e s).rTensor W, Comm.comp (comm_uprod A B) (comm_rTensor ω (K.hb e s))⟩

lemma cprod_tmul (K : Decomp ((τ a).tprod (τ b)) τ Sab) (s : Sab e) (A : TOp τ a ω' ω'') (B : TOp τ b ω ω')
    (v : X e) (w : W) : (cprod K e s A B).1 (v ⊗ₜ w) = uprod A B (K.b e s v ⊗ₜ w) := rfl

/-- **The uncoupled product is the sum of the coupled products.** -/
theorem uncoupled_expand (K : Decomp ((τ a).tprod (τ b)) τ Sab) (A : TOp τ a ω' ω'') (B : TOp τ b ω ω')
    (t : (X a ⊗[ℂ] X b) ⊗[ℂ] W) :
    uprod A B t = ∑ i : Σ x, Sab x, (cprod K i.1 i.2 A B).1 ((K.a i.1 i.2).rTensor W t) := by
  induction t using TensorProduct.inductionOn with
  | add t t' ht ht' => simp only [map_add, ht, ht', Finset.sum_add_distrib]
  | tmul p w =>
    conv_lhs => rw [← K.complete p, TensorProduct.sum_tmul, map_sum]
    rfl

/-- **The coupled products in another convention** `K'` of `a ⊗ b → e`: combinations of those of `K` with the
gauge matrix. -/
theorem cprod_gauge (hτ : Distinct τ) (K : Decomp ((τ a).tprod (τ b)) τ Sab)
    {Sab' : C → Type*} [∀ x, Fintype (Sab' x)] [∀ x, DecidableEq (Sab' x)] [Fintype (Σ x, Sab' x)]
    (K' : Decomp ((τ a).tprod (τ b)) τ Sab') (s' : Sab' e) (A : TOp τ a ω' ω'') (B : TOp τ b ω ω') :
    (cprod K' e s' A B).1 = ∑ s, (cprod K e s A B).1 ∘ₗ (gaugeMat K' K e s s').1.rTensor W := by
  refine TensorProduct.ext' fun v w => ?_
  have hb : K'.b e s' v = ∑ s, K.b e s ((gaugeMat K' K e s s').1 v) := by
    conv_lhs => rw [← K.complete (K'.b e s' v)]
    rw [sum_channel e]
    · rfl
    · rintro ⟨y, r⟩ hy
      have h0 := LinearMap.congr_fun (cross_zero hτ K' K (Hom.one _) (Ne.symm hy) r s') v
      change K.b y r (K.a y r (K'.b e s' v)) = 0
      rw [show K.a y r (K'.b e s' v) = 0 from h0, map_zero]
  rw [cprod_tmul, hb, TensorProduct.sum_tmul, map_sum, LinearMap.sum_apply]
  rfl

end Product

/-! ### Rank zero -/

section Scalar

variable [DecidableEq C] {o : C}

/-- A tensor operator of the channel `o` on an invariant vector `u₀`: an operator `W → W'`. -/
def scalOp (Θ : TOp τ o ω ω') (u₀ : X o) (hu : ∀ g, (τ o).op g u₀ = u₀) : Hom ω ω' :=
  ⟨Θ.1 ∘ₗ TensorProduct.mk ℂ (X o) W u₀, fun g w => by
    change Θ.1 (u₀ ⊗ₜ ω.op g w) = ω'.op g (Θ.1 (u₀ ⊗ₜ w))
    conv_lhs => rw [← hu g]
    rw [← tprod_tmul, Θ.2]⟩

/-- **Rank zero**: the matrix of `Θ` on `u₀` is its reduced matrix through the couplings `o ⊗ x → x`. -/
theorem scal_rmat (hτ : Distinct τ) (D : Decomp ω τ R) (D' : Decomp ω' τ R')
    (B : ∀ x, Decomp ((τ o).tprod (τ x)) τ (S x))
    (Θ : TOp τ o ω ω') (u₀ : X o) (hu : ∀ g, (τ o).op g u₀ = u₀) (y : C) (r : R' y) (s : R y) (v : X y) :
    (rmat D D' (scalOp Θ u₀ hu) y r s).1 v
      = ∑ t : S y y, (rmat (D.rtree hτ B) D' Θ y r ⟨y, s, t⟩).1 ((B y).a y t (u₀ ⊗ₜ v)) :=
  wigner_eckart_left hτ D D' B Θ y r y s u₀ v

end Scalar

end Corep
