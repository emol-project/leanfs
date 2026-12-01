import LeanFS.Pentagon
import Mathlib.Algebra.Algebra.Spectrum.Pi

/-!
# Matrices of intertwiners in any convention

A convention for a space `W` is a complete set of couplings (`Decomp`). An intertwiner
`f : W → W'` then has a matrix over the division algebra `D` in every channel (`rmat`).

* `rmat_comp` : products of operators are products of matrices, through any convention in between.
* `rmat_covariant` : **the matrix in other conventions is the gauge transform of the matrix.**
* `rmat_expand`, `cross_zero` : nothing else is needed, and channels do not mix.
* `matEquiv` : in one convention, operators are exactly the matrices; `spectrum_eq` : the spectrum
  is the union of the spectra of the matrices, in any convention (`spectrum_gauge`).
* `wigner_eckart` : a tensor operator `W ⊗ K → W'` is given by its reduced matrix (rows: couplings of
  `W'`; columns: couplings of `W` and of the operator). `reduced_gauge` : its gauge transform.
* `cfp_complete`, `cfp_projector`, `twoStep` : coefficients of fractional parentage.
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
variable {R R₂ R' R₂' R'' : C → Type*}
variable [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]
variable [∀ x, Fintype (R₂ x)] [∀ x, DecidableEq (R₂ x)] [Fintype (Σ x, R₂ x)]
variable [∀ x, Fintype (R' x)] [∀ x, DecidableEq (R' x)] [Fintype (Σ x, R' x)]
variable [∀ x, Fintype (R₂' x)] [∀ x, DecidableEq (R₂' x)] [Fintype (Σ x, R₂' x)]
variable [∀ x, Fintype (R'' x)] [∀ x, DecidableEq (R'' x)] [Fintype (Σ x, R'' x)]

/-- The matrix of an intertwiner in the channel `x`. -/
def rmat (D : Decomp ω τ R) (D' : Decomp ω' τ R') (f : Hom ω ω') (x : C) :
    Matrix (R' x) (R x) (endo (τ x)) := fun r s =>
  ⟨D'.a x r ∘ₗ f.1 ∘ₗ D.b x s, Comm.comp (D'.ha x r) (Comm.comp f.2 (D.hb x s))⟩

/-- Intertwiners compose. -/
def Hom.comp (g : Hom ω' ω'') (f : Hom ω ω') : Hom ω ω'' := ⟨g.1 ∘ₗ f.1, Comm.comp g.2 f.2⟩

/-- The identity. -/
def Hom.one (ω : Cor anti W) : Hom ω ω := ⟨LinearMap.id, Comm.id⟩

lemma rmat_apply (D : Decomp ω τ R) (D' : Decomp ω' τ R') (f : Hom ω ω') (x : C) (r : R' x)
    (s : R x) (v : X x) : (rmat D D' f x r s).1 v = D'.a x r (f.1 (D.b x s v)) := rfl

/-- A gauge matrix is the matrix of the identity. -/
theorem rmat_one_gauge (D : Decomp ω τ R) (D' : Decomp ω τ R₂) (x : C) :
    rmat D D' (Hom.one ω) x = gaugeMat D D' x := rfl

theorem rmat_one (D : Decomp ω τ R) (x : C) : rmat D D (Hom.one ω) x = 1 := by
  ext1 r s
  refine Subtype.ext (LinearMap.ext fun v => ?_)
  rw [rmat_apply, Matrix.one_apply]
  refine (D.orth x r s v).trans ?_
  split_ifs <;> rfl

theorem rmat_add (D : Decomp ω τ R) (D' : Decomp ω' τ R') (f g : Hom ω ω') (x : C) :
    rmat D D' (f + g) x = rmat D D' f x + rmat D D' g x := by
  ext1 r s
  exact Subtype.ext (LinearMap.ext fun v => map_add (D'.a x r) _ _)

theorem rmat_smul (D : Decomp ω τ R) (D' : Decomp ω' τ R') (c : ℝ) (f : Hom ω ω') (x : C) :
    rmat D D' (c • f) x = c • rmat D D' f x := by
  ext1 r s
  exact Subtype.ext (LinearMap.ext fun v => map_smul (D'.a x r) (c : ℂ) _)

/-- **Products of operators**, through any convention of the space in between. -/
theorem rmat_comp (hτ : Distinct τ) (D : Decomp ω τ R) (D' : Decomp ω' τ R')
    (D'' : Decomp ω'' τ R'') (g : Hom ω' ω'') (f : Hom ω ω') (x : C) :
    rmat D D'' (Hom.comp g f) x = rmat D' D'' g x * rmat D D' f x := by
  ext1 r t
  refine Subtype.ext (LinearMap.ext fun v => ?_)
  have h := D'.expand hτ x (D''.a x r ∘ₗ g.1) (Comm.comp (D''.ha x r) g.2) (f.1 (D.b x t v))
  rw [Matrix.mul_apply]
  simp only [AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply]
  exact h

/-- **Covariance**: the matrix in other conventions is the gauge transform of the matrix. -/
theorem rmat_covariant (hτ : Distinct τ) (D : Decomp ω τ R) (D₂ : Decomp ω τ R₂)
    (D' : Decomp ω' τ R') (D₂' : Decomp ω' τ R₂') (f : Hom ω ω') (x : C) :
    rmat D₂ D₂' f x = gaugeMat D' D₂' x * rmat D D' f x * gaugeMat D₂ D x := by
  rw [← rmat_one_gauge, ← rmat_one_gauge, ← rmat_comp hτ, ← rmat_comp hτ]
  rfl

/-- An operator on one space: conjugation by the gauge matrix. -/
theorem rmat_conj (hτ : Distinct τ) (D : Decomp ω τ R) (D₂ : Decomp ω τ R₂) (f : Hom ω ω) (x : C) :
    rmat D₂ D₂ f x = gaugeMat D D₂ x * rmat D D f x * gaugeMat D₂ D x ∧
      gaugeMat D D₂ x * gaugeMat D₂ D x = 1 ∧ gaugeMat D₂ D x * gaugeMat D D₂ x = 1 :=
  ⟨rmat_covariant hτ D D₂ D D₂ f x, (any_convention D D₂ hτ x).2⟩

/-- Different channels do not mix. -/
theorem cross_zero (hτ : Distinct τ) (D : Decomp ω τ R) (D' : Decomp ω' τ R') (f : Hom ω ω')
    {x y : C} (h : x ≠ y) (r : R' y) (s : R x) : D'.a y r ∘ₗ f.1 ∘ₗ D.b x s = 0 :=
  (schur (hτ.1 x) (hτ.1 y) _ (Comm.comp (D'.ha y r) (Comm.comp f.2 (D.hb x s)))).resolve_right
    (hτ.2 x y h _ (Comm.comp (D'.ha y r) (Comm.comp f.2 (D.hb x s))))

/-- The operator is recovered from its matrices. -/
theorem rmat_expand (hτ : Distinct τ) (D : Decomp ω τ R) (D' : Decomp ω' τ R') (f : Hom ω ω')
    (w : W) : f.1 w = ∑ i : Σ x, R' x, D'.b i.1 i.2
      (∑ s, (rmat D D' f i.1 i.2 s).1 (D.a i.1 s w)) := by
  rw [← D'.complete (f.1 w)]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  exact D.expand hτ i.1 (D'.a i.1 i.2 ∘ₗ f.1) (Comm.comp (D'.ha _ _) f.2) w

theorem rmat_injective (hτ : Distinct τ) (D : Decomp ω τ R) (D' : Decomp ω' τ R') {f g : Hom ω ω'}
    (h : ∀ x, rmat D D' f x = rmat D D' g x) : f = g :=
  Subtype.ext (LinearMap.ext fun w => by
    rw [rmat_expand hτ D D' f, rmat_expand hτ D D' g]
    simp only [h])

/-- The operator with given matrices. -/
def ofMat (D : Decomp ω τ R) (D' : Decomp ω' τ R') (M : ∀ x, Matrix (R' x) (R x) (endo (τ x))) :
    Hom ω ω' :=
  ⟨∑ i : Σ x, R' x, ∑ s, D'.b i.1 i.2 ∘ₗ (M i.1 i.2 s).1 ∘ₗ D.a i.1 s,
    Submodule.sum_mem (Hom ω ω') fun i _ => Submodule.sum_mem (Hom ω ω') fun s _ =>
      Comm.comp (D'.hb _ _) (Comm.comp (M i.1 i.2 s).2 (D.ha _ _))⟩

lemma a_b (hτ : Distinct τ) (D : Decomp ω τ R) (x : C) (r : R x) (i : Σ x, R x) (u : X i.1)
    (h : i ≠ ⟨x, r⟩) : D.a x r (D.b i.1 i.2 u) = 0 := by
  obtain ⟨y, s⟩ := i
  by_cases hy : y = x
  · subst hy
    rw [D.orth, ite_eq_right fun q => h (by rw [q])]
  · exact LinearMap.congr_fun (cross_zero hτ D D (Hom.one ω) hy r s) u

theorem rmat_ofMat (hτ : Distinct τ) (D : Decomp ω τ R) (D' : Decomp ω' τ R')
    (M : ∀ x, Matrix (R' x) (R x) (endo (τ x))) (x : C) : rmat D D' (ofMat D D' M) x = M x := by
  classical
  ext1 r s
  refine Subtype.ext (LinearMap.ext fun v => ?_)
  rw [rmat_apply]
  simp only [ofMat, LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
  rw [Finset.sum_eq_single (⟨x, r⟩ : Σ x, R' x), Finset.sum_eq_single s]
  · simp [D.orth, D'.orth]
  · intro t _ ht
    rw [D.orth, ite_eq_right ht]; simp
  · simp
  · intro i _ hi
    exact Finset.sum_eq_zero fun t _ => a_b hτ D' x r i _ hi
  · simp

/-- **In one convention, operators are exactly the matrices.** -/
def matEquiv (hτ : Distinct τ) (D : Decomp ω τ R) :
    endo ω ≃ₐ[ℝ] ∀ x, Matrix (R x) (R x) (endo (τ x)) where
  toFun f x := rmat D D ⟨f.1, f.2⟩ x
  invFun M := ⟨(ofMat D D M).1, (ofMat D D M).2⟩
  left_inv f := Subtype.ext (congrArg Subtype.val
    (rmat_injective hτ D D (g := ⟨f.1, f.2⟩) fun x => rmat_ofMat hτ D D _ x))
  right_inv M := funext fun x => rmat_ofMat hτ D D M x
  map_mul' f g := funext fun x => rmat_comp hτ D D D ⟨f.1, f.2⟩ ⟨g.1, g.2⟩ x
  map_add' f g := funext fun x => rmat_add D D ⟨f.1, f.2⟩ ⟨g.1, g.2⟩ x
  commutes' c := funext fun x => by
    have h := rmat_smul D D c (Hom.one ω) x
    rw [rmat_one] at h
    exact h.trans (Algebra.algebraMap_eq_smul_one (A := Matrix (R x) (R x) (endo (τ x))) c).symm

/-- **The spectrum** (real values) is the union over the channels. -/
theorem spectrum_eq (hτ : Distinct τ) (D : Decomp ω τ R) (f : endo ω) :
    spectrum ℝ f = ⋃ x, spectrum ℝ (rmat D D ⟨f.1, f.2⟩ x) := by
  rw [← AlgEquiv.spectrum_eq (matEquiv hτ D) f, Pi.spectrum_eq]
  rfl

/-- The spectrum in one channel does not depend on the convention. -/
theorem spectrum_gauge (hτ : Distinct τ) (D : Decomp ω τ R) (D₂ : Decomp ω τ R) (f : Hom ω ω)
    (x : C) : spectrum ℝ (rmat D₂ D₂ f x) = spectrum ℝ (rmat D D f x) := by
  obtain ⟨h, h1, h2⟩ := rmat_conj hτ D D₂ f x
  let u : (Matrix (R x) (R x) (endo (τ x)))ˣ := ⟨gaugeMat D D₂ x, gaugeMat D₂ D x, h1, h2⟩
  rw [h]
  exact spectrum.units_conjugate (u := u)

/-! ### Tensor operators -/

section Tensor

variable [DecidableEq C]
variable {S S₂ : C → C → Type*} [∀ x y, Fintype (S x y)] [∀ x y, DecidableEq (S x y)]
variable [∀ x, Fintype (Σ y, S x y)]
variable [∀ x y, Fintype (S₂ x y)] [∀ x y, DecidableEq (S₂ x y)] [∀ x, Fintype (Σ y, S₂ x y)]

/-- **Wigner–Eckart**: a tensor operator `T : W ⊗ V → W'` (`V` carries its components) is
`reduced matrix × coupling`; the reduced matrix has entries in `D`. -/
theorem wigner_eckart (hτ : Distinct τ) (D : Decomp ω τ R) (D' : Decomp ω' τ R')
    (B : ∀ x, Decomp ((τ x).tprod ν) τ (S x)) (T : Hom (ω.tprod ν) ω') (y : C) (r : R' y) (x : C)
    (s : R x) (u : X x) (v : V) : D'.a y r (T.1 (D.b x s u ⊗ₜ v))
      = ∑ t : S x y, (rmat (D.tree hτ B) D' T y r ⟨x, s, t⟩).1 ((B x).a y t (u ⊗ₜ v)) := by
  have h := (B x).expand hτ y (D'.a y r ∘ₗ T.1 ∘ₗ (D.b x s).rTensor V)
    (Comm.comp (D'.ha y r) (Comm.comp T.2 (comm_rTensor ν (D.hb x s)))) (u ⊗ₜ v)
  exact h

/-- **Gauge transform of reduced matrices**: states and couplings may all change. -/
theorem reduced_gauge (hτ : Distinct τ) (D : Decomp ω τ R) (D₂ : Decomp ω τ R₂)
    (D' : Decomp ω' τ R') (D₂' : Decomp ω' τ R₂') (B : ∀ x, Decomp ((τ x).tprod ν) τ (S x))
    (B₂ : ∀ x, Decomp ((τ x).tprod ν) τ (S₂ x)) (T : Hom (ω.tprod ν) ω') (y : C) :
    rmat (D₂.tree hτ B₂) D₂' T y = gaugeMat D' D₂' y * rmat (D.tree hτ B) D' T y *
      gaugeMat (D₂.tree hτ B₂) (D.tree hτ B) y :=
  rmat_covariant hτ _ _ _ _ T y

/-- `f ⊗ 1` in the trees: only `x = x'`, and `rmat f` carried through the outer coupling. -/
theorem rmat_rTensor (hτ : Distinct τ) (D : Decomp ω τ R) (D' : Decomp ω' τ R')
    (B : ∀ x, Decomp ((τ x).tprod ν) τ (S x)) (f : Hom ω ω') (y x : C) (r : R' x) (s : R x)
    (t t' : S x y) (v : X y) :
    (rmat (D.tree hτ B) (D'.tree hτ B) ⟨f.1.rTensor V, comm_rTensor ν f.2⟩ y ⟨x, r, t'⟩ ⟨x, s, t⟩).1 v
      = (B x).a y t' ((rmat D D' f x r s).1.rTensor V ((B x).b y t v)) := by
  change (B x).a y t' ((D'.a x r).rTensor V (f.1.rTensor V ((D.b x s).rTensor V ((B x).b y t v)))) = _
  rw [← LinearMap.rTensor_comp_apply, ← LinearMap.rTensor_comp_apply]
  rfl

end Tensor

/-! ### Fractional parentage

`i : W → P` and `q : P → W` with `q i = 1`. For `N` particles `W` is the antisymmetric space, `P` is
`(N-1 particles) ⊗ (one particle)`; `rmat D K i` are the coefficients of fractional parentage. -/

theorem cfp_complete (hτ : Distinct τ) (D : Decomp ω τ R) (K : Decomp ω' τ R') (i : Hom ω ω')
    (q : Hom ω' ω) (h : Hom.comp q i = Hom.one ω) (x : C) : rmat K D q x * rmat D K i x = 1 := by
  rw [← rmat_comp hτ, h, rmat_one]

/-- The parentage projector. -/
theorem cfp_projector (hτ : Distinct τ) (D : Decomp ω τ R) (K : Decomp ω' τ R') (i : Hom ω ω')
    (q : Hom ω' ω) (h : Hom.comp q i = Hom.one ω) (x : C) :
    (rmat D K i x * rmat K D q x) * (rmat D K i x * rmat K D q x) = rmat D K i x * rmat K D q x ∧
      rmat D K i x * rmat K D q x = rmat K K (Hom.comp i q) x := by
  refine ⟨?_, (rmat_comp hτ K D K i q x).symm⟩
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (rmat K D q x), cfp_complete hτ D K i q h,
    Matrix.one_mul]

/-- The matrix of `q h i` (an operator of the parent space) from the coefficients of fractional parentage,
with **any** convention of the parent space. -/
theorem twoStep (hτ : Distinct τ) (D : Decomp ω τ R) (K : Decomp ω' τ R') (i : Hom ω ω')
    (q : Hom ω' ω) (h : Hom ω' ω') (x : C) :
    rmat D D (Hom.comp q (Hom.comp h i)) x = rmat K D q x * (rmat K K h x * rmat D K i x) := by
  rw [rmat_comp hτ D K D, rmat_comp hτ D K K]

end Corep
