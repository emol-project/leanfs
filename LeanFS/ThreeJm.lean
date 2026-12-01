import LeanFS.Pentagon
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# 3jm of corepresentations

A 3jm is an intertwiner from a triple product to the trivial corepresentation. The space of 3jm
is real (`triv_endo`, `threejm_gauge`), and its dimension is `M = m · dim_ℝ D` (`threejm_count`),
with `m` the multiplicity of the coupling. `M` does not depend on which of the three is singled
out, `m` does (`mult_symmetry`); cf. Newmarch and Golding, J. Math. Phys. 22, 233 (1981), §3, §5.
-/

open TensorProduct ComplexConjugate

namespace Corep

variable {G : Type*} [Group G] {anti : G → Bool}
variable {E F W : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
variable [AddCommGroup W] [Module ℂ W]

/-- `anti` is a homomorphism: the product of two antilinear elements is linear. -/
def IsGrading (anti : G → Bool) : Prop := ∀ g h, anti (g * h) = xor (anti g) (anti h)

lemma IsGrading.one (h : IsGrading anti) : anti 1 = false := by
  have := h 1 1
  rw [mul_one] at this
  cases h1 : anti 1 <;> simp_all

lemma IsGrading.inv (h : IsGrading anti) (g : G) : anti g⁻¹ = anti g := by
  have := h g g⁻¹
  rw [mul_inv_cancel, h.one] at this
  cases h1 : anti g <;> cases h2 : anti g⁻¹ <;> simp_all

/-- Complex conjugation for antilinear elements. -/
def cj (b : Bool) : ℂ →+* ℂ := if b then starRingEnd ℂ else RingHom.id ℂ

lemma cj_cj (a b : Bool) (z : ℂ) : cj a (cj b z) = cj (xor a b) z := by
  cases a <;> cases b <;> simp [cj]

lemma cj_eq (b : Bool) (z : ℂ) : cj b z = if b then conj z else z := by
  cases b <;> simp [cj]

lemma cj_real (b : Bool) (r : ℝ) : cj b (r : ℂ) = r := by
  cases b <;> simp [cj]

/-- The trivial corepresentation. -/
noncomputable def triv (h : IsGrading anti) : Cor anti ℂ where
  op :=
    { toFun := fun g =>
        { toFun := cj (anti g)
          map_add' := map_add _
          map_smul' := fun r z => by
            rw [Complex.real_smul, map_mul, cj_real]; rfl }
      map_one' := by
        refine LinearMap.ext fun z => ?_
        change cj (anti 1) z = z
        rw [h.one]; rfl
      map_mul' := fun a b => by
        refine LinearMap.ext fun z => ?_
        change cj (anti (a * b)) z = cj (anti a) (cj (anti b) z)
        rw [cj_cj, h] }
  semilinear g c z := by
    change cj (anti g) (c * z) = _ * cj (anti g) z
    rw [map_mul, cj_eq (anti g) c]

/-- With at least one antilinear element, the self-intertwiners of the trivial corepresentation
are the **real** numbers. -/
theorem triv_endo (h : IsGrading anti) {g : G} (hg : anti g = true) (f : endo (triv h)) :
    ∃ r : ℝ, ∀ z, f.1 z = r * z := by
  have h1 : f.1 (conj (1 : ℂ)) = conj (f.1 1) := by
    have := f.2 g 1
    change f.1 (cj (anti g) 1) = cj (anti g) (f.1 1) at this
    rwa [hg, cj_eq, cj_eq] at this
  rw [map_one] at h1
  obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.mp h1.symm
  refine ⟨r, fun z => ?_⟩
  have : f.1 z = z * f.1 1 := by
    conv_lhs => rw [← mul_one z, ← smul_eq_mul, map_smul, smul_eq_mul]
  rw [this, hr, mul_comm]

/-- The dual corepresentation: `(g φ)(v) = φ(g⁻¹ v)`, conjugated for antilinear `g`. -/
noncomputable def Cor.dual (h : IsGrading anti) (ρ : Cor anti E) :
    Cor anti (Module.Dual ℂ E) where
  op :=
    { toFun := fun g =>
        { toFun := fun φ =>
            { toFun := fun v => cj (anti g) (φ (ρ.op g⁻¹ v))
              map_add' := fun v w => by rw [map_add, map_add, map_add]
              map_smul' := fun c v => by
                rw [ρ.semilinear, h.inv, map_smul, smul_eq_mul, map_mul, ← cj_eq, cj_cj,
                  Bool.xor_self]
                rfl }
          map_add' := fun φ ψ => LinearMap.ext fun v => map_add (cj (anti g)) _ _
          map_smul' := fun r φ => LinearMap.ext fun v => by
            change cj (anti g) ((r : ℂ) * φ (ρ.op g⁻¹ v)) = (r : ℂ) * cj (anti g) (φ (ρ.op g⁻¹ v))
            rw [map_mul, cj_real] }
      map_one' := by
        refine LinearMap.ext fun φ => LinearMap.ext fun v => ?_
        change cj (anti 1) (φ (ρ.op 1⁻¹ v)) = φ v
        rw [h.one, inv_one, map_one]; rfl
      map_mul' := fun a b => by
        refine LinearMap.ext fun φ => LinearMap.ext fun v => ?_
        change cj (anti (a * b)) (φ (ρ.op (a * b)⁻¹ v))
          = cj (anti a) (cj (anti b) (φ (ρ.op b⁻¹ (ρ.op a⁻¹ v))))
        rw [cj_cj, h, mul_inv_rev, map_mul]; rfl }
  semilinear g c φ := by
    refine LinearMap.ext fun v => ?_
    change cj (anti g) (c * φ (ρ.op g⁻¹ v)) = _ * cj (anti g) (φ (ρ.op g⁻¹ v))
    rw [map_mul, cj_eq (anti g) c]

/-- Pairing of `g φ` with `g v`. -/
lemma dual_op (h : IsGrading anti) (ρ : Cor anti E) (g : G) (φ : Module.Dual ℂ E) (v : E) :
    (ρ.dual h).op g φ (ρ.op g v) = cj (anti g) (φ v) := by
  change cj (anti g) (φ (ρ.op g⁻¹ (ρ.op g v))) = _
  have : ρ.op g⁻¹ (ρ.op g v) = v := by
    change (ρ.op g⁻¹ * ρ.op g) v = v
    rw [← map_mul, inv_mul_cancel, map_one]; rfl
  rw [this]

/-! ### Couplings and 3jm -/

/-- The 3jm `w ⊗ φ ↦ φ (f w)` of a coupling `f`. -/
noncomputable def threejm (f : W →ₗ[ℂ] E) : W ⊗[ℂ] Module.Dual ℂ E →ₗ[ℂ] ℂ :=
  TensorProduct.lift (LinearMap.flip ((LinearMap.lcomp ℂ ℂ f) : _ →ₗ[ℂ] W →ₗ[ℂ] ℂ))

lemma threejm_tmul (f : W →ₗ[ℂ] E) (w : W) (φ : Module.Dual ℂ E) :
    threejm f (w ⊗ₜ φ) = φ (f w) := rfl

/-- The coupling of a 3jm (finite-dimensional target). -/
noncomputable def coupling [FiniteDimensional ℂ E] (t : W ⊗[ℂ] Module.Dual ℂ E →ₗ[ℂ] ℂ) :
    W →ₗ[ℂ] E :=
  (Module.evalEquiv ℂ E).symm.toLinearMap ∘ₗ TensorProduct.curry t

lemma coupling_apply [FiniteDimensional ℂ E] (t : W ⊗[ℂ] Module.Dual ℂ E →ₗ[ℂ] ℂ) (w : W)
    (φ : Module.Dual ℂ E) : φ (coupling t w) = t (w ⊗ₜ φ) := by
  have : Module.evalEquiv ℂ E (coupling t w) = TensorProduct.curry t w :=
    LinearEquiv.apply_symm_apply _ _
  exact LinearMap.congr_fun this φ

/-- **Couplings `W → E` and 3jm `W ⊗ E* → 1` are the same real vector space.** -/
noncomputable def threejmEquiv [FiniteDimensional ℂ E] (h : IsGrading anti) (ω : Cor anti W)
    (ρ : Cor anti E) : Hom ω ρ ≃ₗ[ℝ] Hom (ω.tprod (ρ.dual h)) (triv h) where
  toFun f := ⟨threejm f.1, comm_of_tmul fun g w φ => by
    rw [threejm_tmul, threejm_tmul, f.2 g w, dual_op]; rfl⟩
  map_add' f k := Subtype.ext (TensorProduct.ext' fun w φ => map_add φ (f.1 w) (k.1 w))
  map_smul' r f := Subtype.ext (TensorProduct.ext' fun w φ => map_smul φ (r : ℂ) (f.1 w))
  invFun t := ⟨coupling t.1, fun g w => by
    rw [← sub_eq_zero]
    refine (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun φ => ?_
    -- write `φ = g ψ`
    obtain ⟨ψ, rfl⟩ : ∃ ψ, (ρ.dual h).op g ψ = φ :=
      ⟨(ρ.dual h).op g⁻¹ φ, by
        change ((ρ.dual h).op g * (ρ.dual h).op g⁻¹) φ = φ
        rw [← map_mul, mul_inv_cancel, map_one]; rfl⟩
    rw [map_sub, coupling_apply, dual_op, coupling_apply, ← tprod_tmul, t.2 g]
    exact sub_self _⟩
  left_inv f := Subtype.ext (LinearMap.ext fun w => by
    rw [← sub_eq_zero]
    refine (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun φ => ?_
    rw [map_sub, coupling_apply, threejm_tmul, sub_self])
  right_inv t := Subtype.ext (TensorProduct.ext' fun w φ => coupling_apply t.1 w φ)

/-- Transport of intertwiners along an equivalence of the source. -/
def homPre {ρ : Cor anti E} {σ : Cor anti F} {ω : Cor anti W} (e : E ≃ₗ[ℂ] F)
    (he : Comm ρ σ e.toLinearMap) : Hom σ ω ≃ₗ[ℝ] Hom ρ ω where
  toFun f := ⟨f.1 ∘ₗ e.toLinearMap, Comm.comp f.2 he⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨f.1 ∘ₗ e.symm.toLinearMap, Comm.comp f.2 (Comm.symm he)⟩
  left_inv f := Subtype.ext (LinearMap.ext fun v => congrArg f.1 (e.apply_symm_apply v))
  right_inv f := Subtype.ext (LinearMap.ext fun v => congrArg f.1 (e.symm_apply_apply v))

/-- Exchange of the last two factors. -/
lemma comm_rightComm (ρ : Cor anti E) (σ : Cor anti F) (ω : Cor anti W) :
    Comm ((ρ.tprod σ).tprod ω) ((ρ.tprod ω).tprod σ)
      (TensorProduct.rightComm ℂ E F W).toLinearMap := by
  refine comm_of_tmul fun g t z => ?_
  induction t using TensorProduct.inductionOn with
  | tmul v w =>
    rw [tprod_tmul]
    change (ρ.op g v ⊗ₜ ω.op g z) ⊗ₜ σ.op g w = ((ρ.tprod ω).tprod σ).op g ((v ⊗ₜ z) ⊗ₜ w)
    rw [tprod_tmul, tprod_tmul]
  | add x y hx hy =>
    rw [map_add, TensorProduct.add_tmul, map_add, hx, hy, TensorProduct.add_tmul, map_add, map_add]

section Count

variable {C : Type*}
variable {X : C → Type*} [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)]
variable [∀ x, FiniteDimensional ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {R R' : C → Type*} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)]
variable [∀ x, Fintype (R' x)] [∀ x, DecidableEq (R' x)]
variable [Fintype (Σ x, R x)] [Fintype (Σ x, R' x)]

/-- **`M = m · dim_ℝ D`**: the number of independent 3jm of `W, X x *`. -/
theorem threejm_count (h : IsGrading anti) {ω : Cor anti W} (D : Decomp ω τ R) (hτ : Distinct τ)
    (x : C) : Module.finrank ℝ (Hom (ω.tprod ((τ x).dual h)) (triv h))
      = Fintype.card (R x) * Module.finrank ℝ (endo (τ x)) := by
  rw [← (threejmEquiv h ω (τ x)).finrank_eq, hom_finrank D hτ]

/-- **Symmetry of `m · dim_ℝ D`**: the multiplicity of `x` in `ρ ⊗ y*` and the one of `y` in
`ρ ⊗ x*` differ when the division algebras have different dimensions. -/
theorem mult_symmetry (h : IsGrading anti) {ρ : Cor anti E} (hτ : Distinct τ) (x y : C)
    (A : Decomp (ρ.tprod ((τ y).dual h)) τ R) (B : Decomp (ρ.tprod ((τ x).dual h)) τ R') :
    Fintype.card (R x) * Module.finrank ℝ (endo (τ x))
      = Fintype.card (R' y) * Module.finrank ℝ (endo (τ y)) := by
  rw [← threejm_count h A hτ x, ← threejm_count h B hτ y]
  exact (homPre _ (comm_rightComm ρ ((τ y).dual h) ((τ x).dual h))).finrank_eq.symm

end Count

/-- **The gauge of the 3jm is real**: two bases of the space of 3jm are related by a real
invertible matrix. -/
theorem threejm_gauge (h : IsGrading anti) {ω : Cor anti W} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (α β : Module.Basis ι ℝ (Hom ω (triv h))) :
    ∃ u u' : Matrix ι ι ℝ, u' * u = 1 ∧ u * u' = 1 ∧ ⇑α = RacahGauge.gauge u β := by
  refine ⟨(β.toMatrix α).transpose, (α.toMatrix β).transpose, ?_, ?_, ?_⟩
  · rw [← Matrix.transpose_mul, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.transpose_one]
  · rw [← Matrix.transpose_mul, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.transpose_one]
  · funext r
    simp only [RacahGauge.gauge, Matrix.transpose_apply]
    exact (Module.Basis.sum_toMatrix_smul_self β α r).symm

end Corep
