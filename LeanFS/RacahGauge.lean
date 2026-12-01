import Mathlib.RepresentationTheory.Basic
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Tactic.Module

/-!
# Racah algebra of a general group with multiplicity: gauge

Couplings are intertwiners `V ⊗ W → X`. When `X` occurs several times, they carry a
multiplicity label `r`, and a change of convention is an invertible matrix on `r`
(Derome and Sharp, J. Math. Phys. 6, 1584 (1965), Eq. (2.4)), not just a sign.

* `recoup_gauge` : the 6j matrix of three-fold couplings changes by the block matrices
  `u x ⊗ w x` of the multiplicity spaces.
* `block_charpoly_unitary` : for unitary gauge, each block of the 6j has a gauge invariant.
* `assemble_gauge`, `product_formula_gauge` : operators rebuilt from reduced matrix
  elements do not depend on the gauge.
* `perm_gauge` : the permutation matrix `M` (Eq. (2.7)) changes by conjugation.
-/

open TensorProduct Matrix Kronecker

namespace RacahGauge

section Families

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
variable {ι κ l : Type*} [Fintype ι] [Fintype κ] [Fintype l]

/-- The family `v` after the change of basis `A`. -/
def gauge (A : Matrix l ι K) (v : ι → V) : l → V := fun i => ∑ j, A i j • v j

/-- `F` is the recoupling (6j) matrix from `L` to `R`. -/
def IsRecoup (L : ι → V) (R : κ → V) (F : Matrix ι κ K) : Prop := L = gauge F R

omit [Fintype l] in
lemma gauge_mul (A : Matrix l ι K) (B : Matrix ι κ K) (v : κ → V) :
    gauge A (gauge B v) = gauge (A * B) v := by
  ext i
  simp only [gauge, Matrix.mul_apply, Finset.smul_sum, Finset.sum_smul, smul_smul]
  exact Finset.sum_comm

theorem IsRecoup.gauge [DecidableEq κ] {L : ι → V} {R : κ → V} {F : Matrix ι κ K}
    (h : IsRecoup L R F) (A : Matrix ι ι K) (B B' : Matrix κ κ K) (hB : B' * B = 1) :
    IsRecoup (gauge A L) (gauge B R) (A * F * B') := by
  rw [IsRecoup, gauge_mul, Matrix.mul_assoc, hB, Matrix.mul_one, ← gauge_mul, ← h]

/-- An operator rebuilt from reduced matrix elements `t` and couplings `v`. -/
def assemble (t : ι → K) (v : ι → V) : V := ∑ i, t i • v i

/-- **Convention independence**: with couplings `u v` and reduced matrix elements `t u⁻¹`,
the operator is the same. -/
theorem assemble_gauge [DecidableEq ι] (u u' : Matrix ι ι K) (hu : u' * u = 1) (t : ι → K)
    (v : ι → V) : assemble (t ᵥ* u') (RacahGauge.gauge u v) = assemble t v := by
  have key : ∀ (s : ι → K), assemble s (RacahGauge.gauge u v) = assemble (s ᵥ* u) v := by
    intro s
    simp only [assemble, RacahGauge.gauge, Matrix.vecMul, dotProduct, Finset.smul_sum,
      Finset.sum_smul, smul_smul]
    exact Finset.sum_comm
  rw [key, Matrix.vecMul_vecMul, hu, Matrix.vecMul_one]

/-- Recoupling formula: reduced matrix elements `t` for `L` give `t F` for `R`. -/
theorem product_formula {L : ι → V} {R : κ → V} {F : Matrix ι κ K} (h : IsRecoup L R F)
    (t : ι → K) : assemble t L = assemble (t ᵥ* F) R := by
  rw [h]
  simp only [assemble, RacahGauge.gauge, Matrix.vecMul, dotProduct, Finset.smul_sum,
    Finset.sum_smul, smul_smul]
  exact Finset.sum_comm

/-- The recoupling formula, written with the couplings, 6j and reduced matrix elements of
**any** other convention, gives the same operator. -/
theorem product_formula_gauge [DecidableEq ι] [DecidableEq κ] {L : ι → V} {R : κ → V}
    {F : Matrix ι κ K} (h : IsRecoup L R F) (t : ι → K) (A A' : Matrix ι ι K)
    (hA : A' * A = 1) (B B' : Matrix κ κ K) (hB : B' * B = 1) :
    assemble ((t ᵥ* A') ᵥ* (A * F * B')) (RacahGauge.gauge B R) = assemble t L := by
  rw [← product_formula (h.gauge A B B' hB), assemble_gauge A A' hA]

/-- The permutation matrix: if a permutation `σ` of the arguments maps the couplings by `M`,
it maps the new couplings by `u M u⁻¹`. -/
theorem perm_gauge [DecidableEq ι] (σ : V →ₗ[K] V) (v : ι → V) (M u u' : Matrix ι ι K)
    (hu : u' * u = 1) (hM : ∀ r, σ (v r) = RacahGauge.gauge M v r) (r : ι) :
    σ (RacahGauge.gauge u v r) = RacahGauge.gauge (u * M * u') (RacahGauge.gauge u v) r := by
  rw [gauge_mul, Matrix.mul_assoc, hu, Matrix.mul_one, ← gauge_mul]
  simp only [RacahGauge.gauge, map_sum, map_smul, hM]

/-- A block of the 6j under unitary gauge: `B Bᴴ` keeps its characteristic polynomial. -/
theorem block_charpoly_unitary [StarRing K] [DecidableEq ι] [DecidableEq κ]
    (P : Matrix.unitaryGroup ι K) (Q : Matrix.unitaryGroup κ K) (B : Matrix ι κ K) :
    (((P : Matrix ι ι K) * B * (Q : Matrix κ κ K)ᴴ) *
      ((P : Matrix ι ι K) * B * (Q : Matrix κ κ K)ᴴ)ᴴ).charpoly = (B * Bᴴ).charpoly := by
  have hQ : (Q : Matrix κ κ K)ᴴ * (Q : Matrix κ κ K) = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.UnitaryGroup.star_mul_self Q
  have hP : (P : Matrix ι ι K)ᴴ * (P : Matrix ι ι K) = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.UnitaryGroup.star_mul_self P
  have e : ((P : Matrix ι ι K) * B * (Q : Matrix κ κ K)ᴴ) *
      ((P : Matrix ι ι K) * B * (Q : Matrix κ κ K)ᴴ)ᴴ
      = (P : Matrix ι ι K) * (B * Bᴴ * (P : Matrix ι ι K)ᴴ) := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Q : Matrix κ κ K)ᴴ, hQ, Matrix.one_mul]
  rw [e, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hP, Matrix.mul_one]

end Families

/-! ## Couplings as intertwiners -/

section Group

variable {K G : Type*} [CommRing K] [Group G]
variable {V₁ V₂ V₃ U X Y : Type*}
variable [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
variable [AddCommGroup V₃] [Module K V₃] [AddCommGroup U] [Module K U]
variable [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]

/-- `f` commutes with the group. -/
def IsIntertwiner (ρ : Representation K G X) (σ : Representation K G Y) (f : X →ₗ[K] Y) : Prop :=
  ∀ g, f ∘ₗ ρ g = σ g ∘ₗ f

/-- `((V₁ ⊗ V₂ → X) ⊗ V₃ → U)`. -/
def leftTree (α : V₁ ⊗[K] V₂ →ₗ[K] X) (β : X ⊗[K] V₃ →ₗ[K] U) :
    (V₁ ⊗[K] V₂) ⊗[K] V₃ →ₗ[K] U := β ∘ₗ α.rTensor V₃

/-- `(V₁ ⊗ (V₂ ⊗ V₃ → Y) → U)`, on the same space. -/
def rightTree (γ : V₂ ⊗[K] V₃ →ₗ[K] Y) (δ : V₁ ⊗[K] Y →ₗ[K] U) :
    (V₁ ⊗[K] V₂) ⊗[K] V₃ →ₗ[K] U :=
  δ ∘ₗ γ.lTensor V₁ ∘ₗ (TensorProduct.assoc K V₁ V₂ V₃).toLinearMap

variable (ρ₁ : Representation K G V₁) (ρ₂ : Representation K G V₂)
  (ρ₃ : Representation K G V₃) (σ : Representation K G U) (τ : Representation K G X)

theorem leftTree_intertwiner {α : V₁ ⊗[K] V₂ →ₗ[K] X} {β : X ⊗[K] V₃ →ₗ[K] U}
    (hα : IsIntertwiner (ρ₁.tprod ρ₂) τ α) (hβ : IsIntertwiner (τ.tprod ρ₃) σ β) :
    IsIntertwiner ((ρ₁.tprod ρ₂).tprod ρ₃) σ (leftTree α β) := by
  intro g
  apply TensorProduct.ext'
  intro x z
  have h1 := LinearMap.congr_fun (hα g) x
  have h2 := LinearMap.congr_fun (hβ g) (α x ⊗ₜ z)
  simp only [LinearMap.comp_apply, Representation.tprod_apply, TensorProduct.map_tmul] at h1 h2
  simp only [leftTree, LinearMap.comp_apply, Representation.tprod_apply, TensorProduct.map_tmul,
    LinearMap.rTensor_tmul]
  rw [h1, h2]

theorem rightTree_intertwiner {γ : V₂ ⊗[K] V₃ →ₗ[K] X} {δ : V₁ ⊗[K] X →ₗ[K] U}
    (hγ : IsIntertwiner (ρ₂.tprod ρ₃) τ γ) (hδ : IsIntertwiner (ρ₁.tprod τ) σ δ) :
    IsIntertwiner ((ρ₁.tprod ρ₂).tprod ρ₃) σ (rightTree γ δ) := by
  intro g
  apply TensorProduct.ext_threefold
  intro x y z
  have h1 := LinearMap.congr_fun (hγ g) (y ⊗ₜ z)
  have h2 := LinearMap.congr_fun (hδ g) (x ⊗ₜ γ (y ⊗ₜ z))
  simp only [LinearMap.comp_apply, Representation.tprod_apply, TensorProduct.map_tmul] at h1 h2
  simp only [rightTree, LinearMap.comp_apply, Representation.tprod_apply,
    TensorProduct.map_tmul, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
    TensorProduct.assoc_tmul]
  rw [h1, h2]

end Group

/-! ## Families of couplings with channel and multiplicity labels -/

section Trees

variable {K : Type*} [CommRing K] {V₁ V₂ V₃ U : Type*}
variable [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
variable [AddCommGroup V₃] [Module K V₃] [AddCommGroup U] [Module K U]
variable {C : Type*} [Fintype C] [DecidableEq C]
variable {X : C → Type*} [∀ x, AddCommGroup (X x)] [∀ x, Module K (X x)]
variable {R S : C → Type*} [∀ x, Fintype (R x)] [∀ x, Fintype (S x)]

/-- All left trees: label `(x, (r, s))` = channel and two multiplicity labels. -/
def leftTrees (α : ∀ x, R x → V₁ ⊗[K] V₂ →ₗ[K] X x) (β : ∀ x, S x → X x ⊗[K] V₃ →ₗ[K] U) :
    (Σ x, R x × S x) → ((V₁ ⊗[K] V₂) ⊗[K] V₃ →ₗ[K] U) :=
  fun i => leftTree (α i.1 i.2.1) (β i.1 i.2.2)

/-- All right trees. -/
def rightTrees (γ : ∀ x, R x → V₂ ⊗[K] V₃ →ₗ[K] X x) (δ : ∀ x, S x → V₁ ⊗[K] X x →ₗ[K] U) :
    (Σ x, R x × S x) → ((V₁ ⊗[K] V₂) ⊗[K] V₃ →ₗ[K] U) :=
  fun i => rightTree (γ i.1 i.2.1) (δ i.1 i.2.2)

/-- The gauge matrix on all labels: `u x ⊗ w x` on channel `x`, nothing between channels. -/
def bigGauge (u : ∀ x, Matrix (R x) (R x) K) (w : ∀ x, Matrix (S x) (S x) K) :
    Matrix (Σ x, R x × S x) (Σ x, R x × S x) K :=
  Matrix.blockDiagonal' fun x => u x ⊗ₖ w x

omit [Fintype C] [∀ x, Fintype (R x)] [∀ x, Fintype (S x)] in
lemma bigGauge_one [∀ x, DecidableEq (R x)] [∀ x, DecidableEq (S x)] :
    bigGauge (K := K) (fun x => (1 : Matrix (R x) (R x) K)) (fun x => (1 : Matrix (S x) (S x) K))
      = 1 := by
  simp only [bigGauge, Matrix.one_kronecker_one]
  exact Matrix.blockDiagonal'_one

lemma bigGauge_mul (u u' : ∀ x, Matrix (R x) (R x) K) (w w' : ∀ x, Matrix (S x) (S x) K) :
    bigGauge u' w' * bigGauge u w = bigGauge (fun x => u' x * u x) (fun x => w' x * w x) := by
  simp only [bigGauge, ← Matrix.blockDiagonal'_mul, Matrix.mul_kronecker_mul]

/-- Expansion of `gauge (bigGauge u w)` on one label: only the same channel contributes. -/
lemma gauge_bigGauge {W : Type*} [AddCommGroup W] [Module K W]
    (u : ∀ x, Matrix (R x) (R x) K) (w : ∀ x, Matrix (S x) (S x) K)
    (v : (Σ x, R x × S x) → W) (x : C) (r : R x) (s : S x) :
    gauge (bigGauge u w) v ⟨x, (r, s)⟩
      = ∑ r', ∑ s', (u x r r' * w x s s') • v ⟨x, (r', s')⟩ := by
  simp only [gauge, bigGauge, Fintype.sum_sigma]
  rw [Finset.sum_eq_single x]
  · simp only [Matrix.blockDiagonal'_apply_eq, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  · intro y _ hy
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hy), zero_smul]
  · simp

/-- Changing the convention of each coupling changes the left trees by `bigGauge`. -/
theorem leftTrees_gauge (α : ∀ x, R x → V₁ ⊗[K] V₂ →ₗ[K] X x)
    (β : ∀ x, S x → X x ⊗[K] V₃ →ₗ[K] U)
    (u : ∀ x, Matrix (R x) (R x) K) (w : ∀ x, Matrix (S x) (S x) K) :
    leftTrees (fun x => gauge (u x) (α x)) (fun x => gauge (w x) (β x))
      = gauge (bigGauge u w) (leftTrees α β) := by
  funext ⟨x, r, s⟩
  rw [gauge_bigGauge]
  refine TensorProduct.ext' fun a b => ?_
  simp only [leftTrees, leftTree, gauge, LinearMap.comp_apply, LinearMap.rTensor_tmul,
    LinearMap.sum_apply, LinearMap.smul_apply, TensorProduct.sum_tmul, map_sum]
  simp only [← TensorProduct.smul_tmul', map_smul, smul_smul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

/-- The same for the right trees. -/
theorem rightTrees_gauge (γ : ∀ x, R x → V₂ ⊗[K] V₃ →ₗ[K] X x)
    (δ : ∀ x, S x → V₁ ⊗[K] X x →ₗ[K] U)
    (u : ∀ x, Matrix (R x) (R x) K) (w : ∀ x, Matrix (S x) (S x) K) :
    rightTrees (fun x => gauge (u x) (γ x)) (fun x => gauge (w x) (δ x))
      = gauge (bigGauge u w) (rightTrees γ δ) := by
  funext ⟨x, r, s⟩
  rw [gauge_bigGauge]
  refine TensorProduct.ext_threefold fun a b c => ?_
  simp only [rightTrees, rightTree, gauge, LinearMap.comp_apply, LinearMap.lTensor_tmul,
    LinearEquiv.coe_coe, TensorProduct.assoc_tmul, LinearMap.sum_apply, LinearMap.smul_apply,
    TensorProduct.tmul_sum, TensorProduct.tmul_smul, map_sum, map_smul, Finset.smul_sum,
    smul_smul]

variable {D : Type*} [Fintype D] [DecidableEq D]
variable {Y : D → Type*} [∀ y, AddCommGroup (Y y)] [∀ y, Module K (Y y)]
variable {R' S' : D → Type*} [∀ y, Fintype (R' y)] [∀ y, Fintype (S' y)]
variable [∀ y, DecidableEq (R' y)] [∀ y, DecidableEq (S' y)]

/-- **6j under a change of convention, with multiplicity.** All four kinds of couplings are
changed independently; the 6j matrix changes by the corresponding block matrices. -/
theorem recoup_gauge (α : ∀ x, R x → V₁ ⊗[K] V₂ →ₗ[K] X x)
    (β : ∀ x, S x → X x ⊗[K] V₃ →ₗ[K] U)
    (γ : ∀ y, R' y → V₂ ⊗[K] V₃ →ₗ[K] Y y) (δ : ∀ y, S' y → V₁ ⊗[K] Y y →ₗ[K] U)
    (F : Matrix (Σ x, R x × S x) (Σ y, R' y × S' y) K)
    (h : IsRecoup (leftTrees α β) (rightTrees γ δ) F)
    (u : ∀ x, Matrix (R x) (R x) K) (w : ∀ x, Matrix (S x) (S x) K)
    (p p' : ∀ y, Matrix (R' y) (R' y) K) (q q' : ∀ y, Matrix (S' y) (S' y) K)
    (hp : ∀ y, p' y * p y = 1) (hq : ∀ y, q' y * q y = 1) :
    IsRecoup (leftTrees (fun x => gauge (u x) (α x)) (fun x => gauge (w x) (β x)))
      (rightTrees (fun y => gauge (p y) (γ y)) (fun y => gauge (q y) (δ y)))
      (bigGauge u w * F * bigGauge p' q') := by
  rw [leftTrees_gauge, rightTrees_gauge]
  refine h.gauge _ _ _ ?_
  rw [bigGauge_mul]
  simp only [hp, hq]
  exact bigGauge_one

end Trees

end RacahGauge
