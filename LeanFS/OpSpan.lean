import LeanFS.TensorOp
import LeanFS.ExtForm

/-!
# Every operator is a sum of components of tensor operators (stage E2, the general part)

With a nondegenerate invariant bilinear form `β` on each `X x` (finite dimensional), a linear map `f : W → W'`
between spaces with conventions `D`, `D'` is a linear combination of **components of tensor operators**
`T(e ⊗ ·)`, `T : X z ⊗ W → W'` an intertwiner (`TOp`) and `e ∈ X z`:
* `exists_dualB` : the dual basis through `β`; `exists_tensor` : `f v = ∑ β(v, w_c) u_c` for a tensor `∑ u_c ⊗ w_c`.
* `bendOp`, `comm_bendOp` : the coupling `X z → X y ⊗ X x` bent by `β` into the tensor operator `X z ⊗ X x → X y`.
* `irr_span` : between irreducible spaces, `f` is in the span of the components (the channels of `y ⊗ x`).
* `op_span` : **any `f : W → W'` is in the span of the components of tensor operators.** For one orbital of hexpr
  this is the statement that the components of the one-orbital tensor operators span all operators.
-/

open TensorProduct

namespace Corep

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} [DecidableEq C] {X : C → Type*}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {L : C → C → C → Type*} [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)]
variable [∀ x y, Fintype (Σ z, L x y z)]
variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

/-! ### Linear algebra -/

/-- The dual basis through a nondegenerate form: `v = ∑ β(v, d c) • e c`. -/
lemma exists_dualB [FiniteDimensional ℂ E] {β : Bil E} (hβ : Nondeg β) :
    ∃ (n : ℕ) (e d : Fin n → E), ∀ v, v = ∑ c, β v (d c) • e c := by
  have hi : Function.Injective (β.flip : E →ₗ[ℂ] Module.Dual ℂ E) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    exact hβ w fun u => LinearMap.congr_fun hw u
  have hdim : Module.finrank ℂ E = Module.finrank ℂ (Module.Dual ℂ E) := Subspace.dual_finrank_eq.symm
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi
  have hd : ∀ φ : Module.Dual ℂ E, ∃ w, ∀ u, β u w = φ u := fun φ => by
    obtain ⟨w, hw⟩ := hs φ
    exact ⟨w, fun u => LinearMap.congr_fun hw u⟩
  obtain ⟨b⟩ : Nonempty (Module.Basis (Fin (Module.finrank ℂ E)) ℂ E) := ⟨Module.finBasis ℂ E⟩
  choose d hd' using fun c => hd (b.coord c)
  refine ⟨_, b, d, fun v => ?_⟩
  conv_lhs => rw [← b.sum_repr v]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hd', Module.Basis.coord_apply]
/-- `t ↦ (v ↦ ∑ β(v, w) u)` for `t = ∑ u ⊗ w`. -/
noncomputable def psi (β : Bil E) (v : E) : F ⊗[ℂ] E →ₗ[ℂ] F := (TensorProduct.rid ℂ F).toLinearMap ∘ₗ (β v).lTensor F

lemma psi_tmul (β : Bil E) (v : E) (u : F) (w : E) : psi β v (u ⊗ₜ w) = β v w • u := by simp [psi]

/-- Every linear map is `psi` of a tensor. -/
lemma exists_tensor [FiniteDimensional ℂ E] {β : Bil E} (hβ : Nondeg β) (f : E →ₗ[ℂ] F) :
    ∃ t : F ⊗[ℂ] E, ∀ v, f v = psi β v t := by
  obtain ⟨n, e, d, h⟩ := exists_dualB hβ
  refine ⟨∑ c, f (e c) ⊗ₜ d c, fun v => ?_⟩
  conv_lhs => rw [h v]
  simp [map_sum, psi_tmul]

lemma psi_op (β : Bil E) {ρ : Cor anti E} {σ : Cor anti F} (hβ : Inv ρ β) (g : G) (v : E) (t : F ⊗[ℂ] E) :
    psi β (ρ.op g v) ((σ.tprod ρ).op g t) = σ.op g (psi β v t) := by
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul u w => rw [tprod_tmul, psi_tmul, psi_tmul, hβ, op_cj]

/-! ### The couplings bent into tensor operators -/

variable (S : Sys τ L)

omit [DecidableEq C] [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)] [∀ x y, Fintype (Σ z, L x y z)] in

/-- The coupling `b : X z → X y ⊗ X x` bent by `β` into `X z ⊗ X x → X y`. -/
noncomputable def bendOp (S : Sys τ L) {x : C} (β : Bil (X x)) {y z : C} (p : L y x z) : X z ⊗[ℂ] X x →ₗ[ℂ] X y :=
  TensorProduct.lift (LinearMap.mk₂ ℂ (fun e v => psi β v ((S.coup y x).b z p e))
    (fun e e' v => by simp only [map_add]) (fun c e v => by simp only [map_smul])
    (fun e v v' => by simp only [map_add, LinearMap.add_apply, psi, LinearMap.lTensor_add, LinearMap.comp_add])
    (fun c e v => by simp only [map_smul, psi, LinearMap.lTensor_smul, LinearMap.comp_smul, LinearMap.smul_apply]))

lemma bendOp_tmul {x : C} (β : Bil (X x)) {y z : C} (p : L y x z) (e : X z) (v : X x) :
    bendOp S β p (e ⊗ₜ v) = psi β v ((S.coup y x).b z p e) := rfl

/-- **The bent coupling is a tensor operator.** -/
lemma comm_bendOp {x : C} {β : Bil (X x)} (hβ : Inv (τ x) β) {y z : C} (p : L y x z) :
    Comm ((τ z).tprod (τ x)) (τ y) (bendOp S β p) :=
  comm_of_tmul fun g e v => by rw [bendOp_tmul, bendOp_tmul, (S.coup y x).hb, psi_op β hβ]

/-- The components of the tensor operators `W → W'`. -/
def comps (τ : ∀ x, Cor anti (X x)) {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
    (ω : Cor anti W) (ω' : Cor anti W') : Set (W →ₗ[ℂ] W') :=
  {g | ∃ (z : C) (T : TOp τ z ω ω') (e : X z), g = T.1 ∘ₗ TensorProduct.mk ℂ _ _ e}

include S in
/-- **Between irreducible spaces**: `f : X x → X y` is in the span of the components of tensor operators. -/
theorem irr_span {x y : C} [FiniteDimensional ℂ (X x)] {β : Bil (X x)} (hn : Nondeg β) (hi : Inv (τ x) β)
    (f : X x →ₗ[ℂ] X y) : f ∈ Submodule.span ℂ (comps τ (τ x) (τ y)) := by
  obtain ⟨t, ht⟩ := exists_tensor hn f
  have hf : f = ∑ i : Σ z, L y x z,
      bendOp S β i.2 ∘ₗ TensorProduct.mk ℂ _ _ ((S.coup y x).a i.1 i.2 t) := by
    refine LinearMap.ext fun v => ?_
    rw [ht, LinearMap.sum_apply]
    simp only [LinearMap.comp_apply, TensorProduct.mk_apply, bendOp_tmul]
    rw [← map_sum, (S.coup y x).complete t]
  rw [hf]
  exact Submodule.sum_mem _ fun i _ => Submodule.subset_span
    ⟨i.1, ⟨bendOp S β i.2, comm_bendOp S hi i.2⟩, _, rfl⟩

variable {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W'] {ω : Cor anti W}
  {ω' : Cor anti W'} {R R' : C → Type*} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]
  [∀ x, Fintype (R' x)] [∀ x, DecidableEq (R' x)] [Fintype (Σ x, R' x)]

omit [DecidableEq C] in
/-- Components between irreducible spaces carried into `W → W'` by the conventions. -/
lemma span_carry (D : Decomp ω τ R) (D' : Decomp ω' τ R') {x y : C} (r : R x) (r' : R' y) {h : X x →ₗ[ℂ] X y}
    (hh : h ∈ Submodule.span ℂ (comps τ (τ x) (τ y))) :
    D'.b y r' ∘ₗ h ∘ₗ D.a x r ∈ Submodule.span ℂ (comps τ ω ω') := by
  induction hh using Submodule.span_induction with
  | mem h hh =>
    obtain ⟨z, T, e, rfl⟩ := hh
    refine Submodule.subset_span ⟨z, ⟨D'.b y r' ∘ₗ T.1 ∘ₗ (D.a x r).lTensor (X z),
      Comm.comp (D'.hb y r') (Comm.comp T.2 (comm_lTensor _ (D.ha x r)))⟩, e, ?_⟩
    ext w
    simp
  | zero => simp
  | add h h' _ _ hh hh' => simpa [LinearMap.add_comp, LinearMap.comp_add] using Submodule.add_mem _ hh hh'
  | smul c h _ hh => simpa [LinearMap.smul_comp, LinearMap.comp_smul] using Submodule.smul_mem _ c hh

include S in
/-- **Every operator is in the span of the components of tensor operators**, for spaces with conventions and
nondegenerate invariant forms on the irreducible spaces. -/
theorem op_span [∀ x, FiniteDimensional ℂ (X x)] {β : ∀ x, Bil (X x)} (hn : ∀ x, Nondeg (β x))
    (hi : ∀ x, Inv (τ x) (β x)) (D : Decomp ω τ R) (D' : Decomp ω' τ R') (f : W →ₗ[ℂ] W') :
    f ∈ Submodule.span ℂ (comps τ ω ω') := by
  have hf : f = ∑ i : Σ x, R x, ∑ j : Σ y, R' y,
      D'.b j.1 j.2 ∘ₗ (D'.a j.1 j.2 ∘ₗ f ∘ₗ D.b i.1 i.2) ∘ₗ D.a i.1 i.2 := by
    ext w
    simp only [LinearMap.sum_apply, LinearMap.comp_apply]
    conv_lhs => rw [← D.complete w, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [D'.complete]
  rw [hf]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    span_carry D D' i.2 j.2 (irr_span S (hn i.1) (hi i.1) _)

/-- **A tensor operator between spaces of one label each is a real multiple of the coupling** (Schur). -/
theorem top_unique (D : Decomp ω τ R) (D' : Decomp ω' τ R') {x y z : C} (r : R x) (r' : R' y)
    (hD : ∀ i : Σ x, R x, i = ⟨x, r⟩) (hD' : ∀ j : Σ y, R' y, j = ⟨y, r'⟩) (p : L z x y) (T : TOp τ z ω ω') :
    ∃ c : ℝ, T.1 = (c : ℂ) • (D'.b y r' ∘ₗ (S.coup z x).a y p ∘ₗ (D.a x r).lTensor (X z)) := by
  obtain ⟨c, hc⟩ := S.coup_unique p (D'.a y r' ∘ₗ T.1 ∘ₗ (D.b x r).lTensor (X z))
    (Comm.comp (D'.ha y r') (Comm.comp T.2 (comm_lTensor _ (D.hb x r))))
  refine ⟨c, TensorProduct.ext' fun v w => ?_⟩
  have hw : w = D.b x r (D.a x r w) := by
    conv_lhs => rw [← D.complete w]
    rw [Fintype.sum_eq_single ⟨x, r⟩ fun i hi => absurd (hD i) hi]
  have hT : ∀ t, t = D'.b y r' (D'.a y r' t) := fun t => by
    conv_lhs => rw [← D'.complete t]
    rw [Fintype.sum_eq_single ⟨y, r'⟩ fun i hi => absurd (hD' i) hi]
  have e := hc (v ⊗ₜ D.a x r w)
  simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, ← hw] at e
  rw [hT (T.1 (v ⊗ₜ w)), e]
  simp

include S in
/-- Without a coupling `z ⊗ x → y` such a tensor operator is zero. -/
theorem top_zero (D : Decomp ω τ R) (D' : Decomp ω' τ R') {x y z : C} (r : R x) (r' : R' y)
    (hD : ∀ i : Σ x, R x, i = ⟨x, r⟩) (hD' : ∀ j : Σ y, R' y, j = ⟨y, r'⟩) (hL : IsEmpty (L z x y))
    (T : TOp τ z ω ω') : T.1 = 0 := by
  refine TensorProduct.ext' fun v w => ?_
  have hw : w = D.b x r (D.a x r w) := by
    conv_lhs => rw [← D.complete w]
    rw [Fintype.sum_eq_single ⟨x, r⟩ fun i hi => absurd (hD i) hi]
  have hT : ∀ t, t = D'.b y r' (D'.a y r' t) := fun t => by
    conv_lhs => rw [← D'.complete t]
    rw [Fintype.sum_eq_single ⟨y, r'⟩ fun i hi => absurd (hD' i) hi]
  have e := (S.coup z x).expand S.distinct y (D'.a y r' ∘ₗ T.1 ∘ₗ (D.b x r).lTensor (X z))
    (Comm.comp (D'.ha y r') (Comm.comp T.2 (comm_lTensor _ (D.hb x r)))) (v ⊗ₜ D.a x r w)
  rw [Finset.univ_eq_empty, Finset.sum_empty] at e
  simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, ← hw] at e
  rw [hT (T.1 (v ⊗ₜ w)), e, map_zero, LinearMap.zero_apply]

include S in
/-- **A nonzero tensor operator spans its channel** between spaces of one label each. -/
theorem top_mult (D : Decomp ω τ R) (D' : Decomp ω' τ R') {x y z : C} (r : R x) (r' : R' y)
    (hD : ∀ i : Σ x, R x, i = ⟨x, r⟩) (hD' : ∀ j : Σ y, R' y, j = ⟨y, r'⟩) (p : L z x y) (T T₀ : TOp τ z ω ω')
    (h₀ : T₀.1 ≠ 0) : ∃ d : ℂ, T.1 = d • T₀.1 := by
  obtain ⟨c, hc⟩ := top_unique S D D' r r' hD hD' p T
  obtain ⟨c₀, hc₀⟩ := top_unique S D D' r r' hD hD' p T₀
  have h0 : (c₀ : ℂ) ≠ 0 := fun h => h₀ (by rw [hc₀, h, zero_smul])
  exact ⟨c / c₀, by rw [hc, hc₀, smul_smul, div_mul_cancel₀ _ h0]⟩

end Corep