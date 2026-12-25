import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Tactic

/-!
# Orbital shells as intertwiners

A shell of orbitals is an isometric intertwiner `f : X → V` from the space `X` of a real irrep (with the basis of the
table) into the one-electron space `V`. Everything here is stated for a **family of operators** `τ s`, `ρ s`
(`s : S`), not for a group: the generators are enough. Two kinds of generators are covered by one condition, a pair of
families that are adjoint to each other (`AdjPair τ τ'`): orthogonal operators, `τ' s = (τ s)⁻¹`, and the skew
generators of a continuous group (`d/dφ` of a linear molecule), `τ' s = -τ s`.

* `Inter`, `RealType`, `AdjPair` : intertwiners; "only the scalars commute"; adjoint families.
* `inter_closure`, `inter_exp` : the condition for generators gives it for the group they generate.
* `inv_form` : an invariant bilinear form between two shells is `c ⟪x, y⟫` (**Schur**): `h(a_i, d_l) = h(a, d) δ_il`;
  `inv_form_trace` : `c` is the mean of the diagonal elements; `inv_form_zero` : zero between different irreps.
* `shell_unique` : two shells in the same subspace differ by one sign.
* `inter_comp`, `expand`, `op_matrix` : a commuting operator is a matrix on the multiplicity space.
* `inter_map`, `inter_leib`, `two_electron`, `two_electron_sum` : the reduced two-electron integral, and its linear
  change with the shells.
* `nearest` : the shell part of any set of orbitals, with the distance.
* `grad_fixed`, `stationary` : an invariant energy is stationary in all directions if it is so for the symmetric ones.
* `linear_realType` : `Λ > 0` of a linear molecule, with the two generators `d/dφ` and one reflection, has real type;
  `linear_inter` : the condition in formulas.
-/

open scoped RealInnerProductSpace TensorProduct
open Module

namespace OrbShell

variable {S : Type*} {X Y K : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable [NormedAddCommGroup K] [InnerProductSpace ℝ K]

section Def

variable {U V W : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- `f` carries every operator `τ s` into `ρ s`. -/
def Inter (τ : S → U →ₗ[ℝ] U) (ρ : S → V →ₗ[ℝ] V) (f : U →ₗ[ℝ] V) : Prop := ∀ s x, f (τ s x) = ρ s (f x)

/-- Only the scalars commute with all `τ s`. -/
def RealType (τ : S → U →ₗ[ℝ] U) : Prop := ∀ A : U →ₗ[ℝ] U, Inter τ τ A → ∃ c : ℝ, ∀ x, A x = c • x

theorem inter_comp {τ : S → U →ₗ[ℝ] U} {ρ : S → V →ₗ[ℝ] V} {ω : S → W →ₗ[ℝ] W} {f : U →ₗ[ℝ] V} {T : V →ₗ[ℝ] W}
    (hT : Inter ρ ω T) (hf : Inter τ ρ f) : Inter τ ω (T ∘ₗ f) := fun s x => by
  rw [LinearMap.comp_apply, hf, hT, LinearMap.comp_apply]

theorem inter_sum {ι : Type*} (t : Finset ι) {τ : S → U →ₗ[ℝ] U} {ρ : S → V →ₗ[ℝ] V} {f : ι → U →ₗ[ℝ] V}
    (hf : ∀ i, Inter τ ρ (f i)) (c : ι → ℝ) : Inter τ ρ (∑ i ∈ t, c i • f i) := fun s x => by
  simp [LinearMap.sum_apply, hf _ s x, map_sum]

theorem inter_sub {τ : S → U →ₗ[ℝ] U} {ρ : S → V →ₗ[ℝ] V} {f g : U →ₗ[ℝ] V} (hf : Inter τ ρ f) (hg : Inter τ ρ g) :
    Inter τ ρ (f - g) := fun s x => by simp [hf s x, hg s x]

/-- The condition for a set of elements gives it for all products of them. -/
theorem inter_closure {G : Type*} [Monoid G] (τ : G →* End ℝ U) (ρ : G →* End ℝ V) {f : U →ₗ[ℝ] V} (A : Set G)
    (h : ∀ g ∈ A, ∀ x, f (τ g x) = ρ g (f x)) {g : G} (hg : g ∈ Submonoid.closure A) (x : U) :
    f (τ g x) = ρ g (f x) := by
  induction hg using Submonoid.closure_induction generalizing x with
  | mem g hg => exact h g hg x
  | one => simp
  | mul a b _ _ ha hb =>
    rw [map_mul, map_mul]
    change f (τ a (τ b x)) = ρ a (ρ b (f x))
    rw [ha, hb]

end Def

/-- The condition for a skew generator gives it for the one-parameter group `exp (t D)`. -/
theorem inter_exp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [FiniteDimensional ℝ X]
    (D : X →L[ℝ] X) (E : V →L[ℝ] V) (f : X →L[ℝ] V) (h : ∀ x, f (D x) = E (f x)) (t : ℝ) (x : X) :
    f (NormedSpace.exp (t • D) x) = NormedSpace.exp (t • E) (f x) := by
  have : CompleteSpace X := FiniteDimensional.completeSpace ℝ X
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have hp : ∀ (n : ℕ) (x : X), f (((t • D) ^ n) x) = ((t • E) ^ n) (f x) := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih => intro x; rw [pow_succ, pow_succ]; simp [ih, h]
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • D)).mapL
    (f ∘L (ContinuousLinearMap.apply ℝ X x))
  have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • E)).mapL (ContinuousLinearMap.apply ℝ V (f x))
  refine h1.unique ?_
  convert h2 using 2 with n
  · simp [hp]
  · rfl

/-- `τ' s` is the adjoint of `τ s`. -/
def AdjPair (τ τ' : S → X →ₗ[ℝ] X) : Prop := ∀ s x y, ⟪τ s x, y⟫ = ⟪x, τ' s y⟫

section Form

variable {V V' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V']
variable {τ τ' : S → X →ₗ[ℝ] X} {σ' : S → Y →ₗ[ℝ] Y} {ρ : S → V →ₗ[ℝ] V} {ρ' : S → V' →ₗ[ℝ] V'}
variable {b : V →ₗ[ℝ] V' →ₗ[ℝ] ℝ} {f : X →ₗ[ℝ] V}

/-- An invariant form between two intertwiners is given by an intertwiner of the irreps. -/
theorem riesz [FiniteDimensional ℝ X] (hb : ∀ s v w, b (ρ s v) w = b v (ρ' s w)) (hτ : AdjPair τ τ')
    (hf : Inter τ ρ f) {g : Y →ₗ[ℝ] V'} (hg : Inter σ' ρ' g) :
    ∃ A : Y →ₗ[ℝ] X, (∀ x y, ⟪x, A y⟫ = b (f x) (g y)) ∧ Inter σ' τ' A := by
  let e := stdOrthonormalBasis ℝ X
  let A : Y →ₗ[ℝ] X := ∑ i, ((b (f (e i))) ∘ₗ g).smulRight (e i)
  have hA : ∀ x y, ⟪x, A y⟫ = b (f x) (g y) := fun x y => by
    conv_rhs => rw [← e.sum_repr x]
    simp only [A, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.comp_apply, inner_sum, inner_smul_right,
      map_sum, map_smul, LinearMap.smul_apply, smul_eq_mul, e.repr_apply_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm, mul_comm]
  refine ⟨A, hA, fun s y => ext_inner_left ℝ fun x => ?_⟩
  rw [hA, hg, ← hb, ← hf, ← hA, hτ]

/-- **Schur's lemma for integrals.** An invariant form between two shells of the same irrep of real type is one
number times the scalar product: `h(a_i, d_l) = h(a, d) δ_il`. -/
theorem inv_form [FiniteDimensional ℝ X] (hb : ∀ s v w, b (ρ s v) w = b v (ρ' s w)) (hτ : AdjPair τ τ')
    (hr : RealType τ') (hf : Inter τ ρ f) {g : X →ₗ[ℝ] V'} (hg : Inter τ' ρ' g) :
    ∃ c : ℝ, ∀ x y, b (f x) (g y) = c * ⟪x, y⟫ := by
  obtain ⟨A, hA, hi⟩ := riesz hb hτ hf hg
  obtain ⟨c, hc⟩ := hr A hi
  exact ⟨c, fun x y => by rw [← hA, hc, inner_smul_right]⟩

/-- The number is the mean of the diagonal elements. -/
theorem inv_form_trace {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ X) {g : X →ₗ[ℝ] V'} {c : ℝ}
    (h : ∀ x y, b (f x) (g y) = c * ⟪x, y⟫) : ∑ i, b (f (e i)) (g (e i)) = Fintype.card ι * c := by
  simp [h, Finset.sum_const, Finset.card_univ]

/-- Zero between irreps without a common intertwiner. -/
theorem inv_form_zero [FiniteDimensional ℝ X] (hb : ∀ s v w, b (ρ s v) w = b v (ρ' s w)) (hτ : AdjPair τ τ')
    (hn : ∀ A : Y →ₗ[ℝ] X, Inter σ' τ' A → A = 0) (hf : Inter τ ρ f) {g : Y →ₗ[ℝ] V'} (hg : Inter σ' ρ' g)
    (x : X) (y : Y) : b (f x) (g y) = 0 := by
  obtain ⟨A, hA, hi⟩ := riesz hb hτ hf hg
  rw [← hA, hn A hi, LinearMap.zero_apply, inner_zero_right]

end Form

section Shell

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {τ τ' : S → X →ₗ[ℝ] X} {ρ ρ' : S → V →ₗ[ℝ] V}

/-- **The freedom of a shell**: two isometric intertwiners into the same subspace differ by one sign. -/
theorem shell_unique [Nontrivial X] (hr : RealType τ) (f f' : X →ₗᵢ[ℝ] V) (hf : Inter τ ρ f.toLinearMap)
    (hf' : Inter τ ρ f'.toLinearMap) (hle : LinearMap.range f'.toLinearMap ≤ LinearMap.range f.toLinearMap) :
    (∀ x, f' x = f x) ∨ ∀ x, f' x = -f x := by
  let e := LinearEquiv.ofInjective f.toLinearMap f.injective
  let A : X →ₗ[ℝ] X := e.symm.toLinearMap ∘ₗ
    f'.toLinearMap.codRestrict (LinearMap.range f.toLinearMap) fun x => hle ⟨x, rfl⟩
  have hA : ∀ x, f (A x) = f' x := fun x =>
    congrArg Subtype.val (e.apply_symm_apply ⟨f' x, hle ⟨x, rfl⟩⟩)
  obtain ⟨c, hc⟩ := hr A fun s x => f.injective <| by
    have h1 := hf s (A x)
    have h2 := hf' s x
    simp only [LinearIsometry.coe_toLinearMap] at h1 h2
    rw [hA, h1, hA, h2]
  have hc' : ∀ x, f' x = c • f x := fun x => by rw [← hA, hc, map_smul]
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  have hn : |c| = 1 := by
    have := congrArg norm (hc' x)
    rw [f'.norm_map, norm_smul, f.norm_map, Real.norm_eq_abs] at this
    exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hx) (by rw [one_mul]; exact this.symm)
  rcases eq_or_eq_neg_of_abs_eq hn with h | h
  · exact Or.inl fun x => by rw [hc', h, one_smul]
  · exact Or.inr fun x => by rw [hc', h, neg_smul, one_smul]

/-- `T` as a form `⟪v, T w⟫`. -/
noncomputable def formOf (T : V →ₗ[ℝ] V) : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun v w => ⟪v, T w⟫) (fun _ _ _ => inner_add_left _ _ _) (fun _ _ _ => real_inner_smul_left _ _ _)
    (fun _ _ _ => by rw [map_add, inner_add_right]) (fun _ _ _ => by rw [map_smul, inner_smul_right, smul_eq_mul])

@[simp] lemma formOf_apply (T : V →ₗ[ℝ] V) (v w : V) : formOf T v w = ⟪v, T w⟫ := rfl

/-- The matrix element of a commuting operator between two shells. -/
theorem op_matrix [FiniteDimensional ℝ X] (hτ : AdjPair τ τ') (hρ : AdjPair ρ ρ') (hr : RealType τ')
    {T : V →ₗ[ℝ] V} (hT : Inter ρ' ρ' T) {f g : X →ₗ[ℝ] V} (hf : Inter τ ρ f) (hg : Inter τ' ρ' g) :
    ∃ c : ℝ, ∀ x y, ⟪f x, T (g y)⟫ = c * ⟪x, y⟫ :=
  inv_form (b := formOf T) (fun s v w => by rw [formOf_apply, formOf_apply, hρ, hT]) hτ hr hf hg

/-- **The multiplicity space.** If `f i` are orthonormal shells and no intertwiner is orthogonal to all of them, every
intertwiner is a combination of them, with its overlaps as coefficients. With `g = T ∘ f d`: a commuting operator is the
matrix `h(a, d)` on the multiplicity space. -/
theorem expand [FiniteDimensional ℝ X] [Nontrivial X] {ι : Type*} [Fintype ι] [DecidableEq ι] (hτ : AdjPair τ τ')
    (hρ : AdjPair ρ ρ') (hr : RealType τ') {f : ι → X →ₗ[ℝ] V} (hf : ∀ i, Inter τ ρ (f i))
    (hf' : ∀ i, Inter τ' ρ' (f i)) (ho : ∀ i j x y, ⟪f i x, f j y⟫ = if i = j then ⟪x, y⟫ else 0)
    (hc : ∀ g : X →ₗ[ℝ] V, Inter τ' ρ' g → (∀ i x y, ⟪f i x, g y⟫ = 0) → g = 0) {g : X →ₗ[ℝ] V} (hg : Inter τ' ρ' g) :
    ∃ c : ι → ℝ, (∀ i x y, ⟪f i x, g y⟫ = c i * ⟪x, y⟫) ∧ g = ∑ i, c i • f i := by
  choose c hcc using fun i => op_matrix (T := LinearMap.id) hτ hρ hr (fun _ _ => rfl) (hf i) hg
  simp only [LinearMap.id_apply] at hcc
  refine ⟨c, hcc, sub_eq_zero.mp (hc _ (inter_sub hg (inter_sum _ hf' c)) fun i x y => ?_)⟩
  simp [inner_sub_right, inner_sum, inner_smul_right, hcc, ho, LinearMap.sum_apply]

/-- **The nearest shell part.** `f0` any set of orbitals labelled by the irrep, `C i` its mean overlap with the shell
`f i`. The distance to `∑ a i • f i` is smallest for `a = C`. -/
theorem nearest {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] (e : OrthonormalBasis κ ℝ X)
    {f : ι → X →ₗ[ℝ] V} (ho : ∀ i j x y, ⟪f i x, f j y⟫ = if i = j then ⟪x, y⟫ else 0) (f0 : X →ₗ[ℝ] V) (C a : ι → ℝ)
    (hC : ∀ i, ∑ k, ⟪f i (e k), f0 (e k)⟫ = Fintype.card κ * C i) :
    ∑ k, ‖f0 (e k) - ∑ i, a i • f i (e k)‖ ^ 2
      = ∑ k, ‖f0 (e k) - ∑ i, C i • f i (e k)‖ ^ 2 + Fintype.card κ * ∑ i, (a i - C i) ^ 2 := by
  have key : ∀ a : ι → ℝ, ∑ k, ‖f0 (e k) - ∑ i, a i • f i (e k)‖ ^ 2
      = ∑ k, ‖f0 (e k)‖ ^ 2 - 2 * (Fintype.card κ * ∑ i, a i * C i) + Fintype.card κ * ∑ i, a i ^ 2 := by
    intro a
    have h1 : ∀ k, ‖f0 (e k) - ∑ i, a i • f i (e k)‖ ^ 2
        = ‖f0 (e k)‖ ^ 2 - 2 * ∑ i, a i * ⟪f i (e k), f0 (e k)⟫ + ∑ i, a i ^ 2 := fun k => by
      rw [norm_sub_sq_real, inner_sum, ← real_inner_self_eq_norm_sq (∑ i, a i • f i (e k)), sum_inner]
      congr 1
      · congr 2
        exact Finset.sum_congr rfl fun i _ => by rw [inner_smul_right, real_inner_comm]
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp [inner_sum, inner_smul_left, inner_smul_right, ho, sq]
    simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    rw [Finset.sum_comm]
    congr 3
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, hC]; ring
  have h2 : ∑ i, (a i - C i) ^ 2 = ∑ i, a i ^ 2 - 2 * ∑ i, a i * C i + ∑ i, C i * C i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [key a, key C, h2]
  simp only [sq (C _)]
  ring

end Shell

section Two

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {τ : S → X →ₗ[ℝ] X} {σ : S → Y →ₗ[ℝ] Y} {ρ : S → V →ₗ[ℝ] V}

/-- Products of orbitals, elements of a group. -/
theorem inter_map {f : X →ₗ[ℝ] V} {g : Y →ₗ[ℝ] V} (hf : Inter τ ρ f) (hg : Inter σ ρ g) :
    Inter (fun s => TensorProduct.map (τ s) (σ s)) (fun s => TensorProduct.map (ρ s) (ρ s))
      (TensorProduct.map f g) := fun s t => by
  induction t with
  | tmul x y => simp [hf s x, hg s y]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]

/-- Products of orbitals, generators that act by the product rule. -/
theorem inter_leib {f : X →ₗ[ℝ] V} {g : Y →ₗ[ℝ] V} (hf : Inter τ ρ f) (hg : Inter σ ρ g) :
    Inter (fun s => TensorProduct.map (τ s) LinearMap.id + TensorProduct.map LinearMap.id (σ s))
      (fun s => TensorProduct.map (ρ s) LinearMap.id + TensorProduct.map LinearMap.id (ρ s))
      (TensorProduct.map f g) := fun s t => by
  induction t with
  | tmul x y => simp [hf s x, hg s y]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]

variable {X' Y' : Type*} [AddCommGroup X'] [Module ℝ X'] [AddCommGroup Y'] [Module ℝ Y']

/-- **The reduced two-electron integral.** `B`, `B'` couple the pairs of irreps to `κ`; the repulsion `b` between the
products is invariant. Then `∑ B B' (a_i b_j | c_k d_l) = X^κ(ab; cd) δ`. -/
theorem two_electron [FiniteDimensional ℝ K] {κ κ' : S → K →ₗ[ℝ] K} (hκ : AdjPair κ κ') (hr : RealType κ')
    {b : V ⊗[ℝ] V →ₗ[ℝ] V ⊗[ℝ] V →ₗ[ℝ] ℝ} {ω ω' : S → V ⊗[ℝ] V →ₗ[ℝ] V ⊗[ℝ] V}
    (hb : ∀ s v w, b (ω s v) w = b v (ω' s w)) {α : S → X ⊗[ℝ] Y →ₗ[ℝ] X ⊗[ℝ] Y}
    {α' : S → X' ⊗[ℝ] Y' →ₗ[ℝ] X' ⊗[ℝ] Y'} {B : K →ₗ[ℝ] X ⊗[ℝ] Y} {B' : K →ₗ[ℝ] X' ⊗[ℝ] Y'}
    (hB : Inter κ α B) (hB' : Inter κ' α' B') {fa : X →ₗ[ℝ] V} {fb : Y →ₗ[ℝ] V} {fc : X' →ₗ[ℝ] V} {fd : Y' →ₗ[ℝ] V}
    (h : Inter α ω (TensorProduct.map fa fb)) (h' : Inter α' ω' (TensorProduct.map fc fd)) :
    ∃ c : ℝ, ∀ q q', b (TensorProduct.map fa fb (B q)) (TensorProduct.map fc fd (B' q')) = c * ⟪q, q'⟫ :=
  inv_form (f := TensorProduct.map fa fb ∘ₗ B) (g := TensorProduct.map fc fd ∘ₗ B') hb hκ hr
    (inter_comp h hB) (inter_comp h' hB')

/-- The reduced integrals change with the shells only: `a = ∑ C μ • χ μ` gives `X(ab; cd) = ∑ C μ X(μ b; cd)`.
(The other three places in the same way.) -/
theorem two_electron_sum {ι : Type*} [Fintype ι] (b : V ⊗[ℝ] V →ₗ[ℝ] V ⊗[ℝ] V →ₗ[ℝ] ℝ) {B : K →ₗ[ℝ] X ⊗[ℝ] Y}
    {w : K → V ⊗[ℝ] V} (χ : ι → X →ₗ[ℝ] V) (C c : ι → ℝ) (fb : Y →ₗ[ℝ] V)
    (h : ∀ μ q q', b (TensorProduct.map (χ μ) fb (B q)) (w q') = c μ * ⟪q, q'⟫) (q q' : K) :
    b (TensorProduct.map (∑ μ, C μ • χ μ) fb (B q)) (w q') = (∑ μ, C μ * c μ) * ⟪q, q'⟫ := by
  have e : TensorProduct.map (∑ μ, C μ • χ μ) fb = ∑ μ, C μ • TensorProduct.map (χ μ) fb := by
    ext x y
    simp [TensorProduct.sum_tmul, TensorProduct.smul_tmul']
  rw [e, LinearMap.sum_apply, map_sum, LinearMap.sum_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun μ _ => by
    rw [LinearMap.smul_apply, map_smul, LinearMap.smul_apply, h, smul_eq_mul, mul_assoc]

end Two

section Stationary

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The derivative of an invariant function at a symmetric point is invariant. -/
theorem grad_fixed {E : V → ℝ} {E' : V →L[ℝ] ℝ} {p : V} (hE : HasFDerivAt E E' p) (u : S → V →L[ℝ] V)
    (hinv : ∀ s v, E (u s v) = E v) (hp : ∀ s, u s p = p) (s : S) (v : V) : E' (u s v) = E' v := by
  have h1 : HasFDerivAt (fun v => E (u s v)) (E' ∘L u s) p :=
    HasFDerivAt.comp p (by rw [hp s]; exact hE) (u s).hasFDerivAt
  rw [show (fun v => E (u s v)) = E from funext (hinv s)] at h1
  exact congrArg (fun L : V →L[ℝ] ℝ => L v) (h1.unique hE)

/-- **Symmetric stationary points.** `E` invariant, `p` symmetric. If the derivative is zero in every symmetric
direction, it is zero in every direction: an orbital optimization that keeps the shells is a full one. The condition
is on `E`: the energy of a whole term (the mean over its components), not of one component. -/
theorem stationary [FiniteDimensional ℝ V] {E : V → ℝ} {E' : V →L[ℝ] ℝ} {p : V} (hE : HasFDerivAt E E' p)
    (u u' : S → V →L[ℝ] V) (hu : ∀ s x y, ⟪u s x, y⟫ = ⟪x, u' s y⟫) (hinv : ∀ s v, E (u s v) = E v)
    (hp : ∀ s, u s p = p) (h0 : ∀ v, (∀ s, u' s v = v) → E' v = 0) : E' = 0 := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  let g := (InnerProductSpace.toDual ℝ V).symm E'
  have hg : ∀ v, ⟪g, v⟫ = E' v := fun v => InnerProductSpace.toDual_symm_apply
  have hfix : ∀ s, u' s g = g := fun s => ext_inner_left ℝ fun v => by
    rw [← hu, real_inner_comm, hg, grad_fixed hE u hinv hp, ← hg, real_inner_comm]
  have h1 := h0 g hfix
  rw [← hg, inner_self_eq_zero] at h1
  ext v
  rw [← hg, h1, inner_zero_left, zero_apply]

end Stationary

section Linear

/-- The two generators for `Λ` in the basis `c = cos Λφ`, `s = sin Λφ`: `d/dφ` (`D c = -Λ s`, `D s = Λ c`) and the
reflection `φ → -φ`. -/
noncomputable def linGen (Λ : ℝ) : Bool → EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)
  | true => Matrix.toEuclideanLin !![0, Λ; -Λ, 0]
  | false => Matrix.toEuclideanLin !![1, 0; 0, -1]

/-- `Λ ≠ 0` has real type already for these two operators. -/
theorem linear_realType {Λ : ℝ} (hΛ : Λ ≠ 0) : RealType (linGen Λ) := by
  intro A hA
  let c : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let s : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hx : ∀ x : EuclideanSpace ℝ (Fin 2), x = x 0 • c + x 1 • s := fun x => by
    ext i; fin_cases i <;> simp [c, s]
  have hc : linGen Λ false c = c := by
    ext i; fin_cases i <;> simp [linGen, c, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hD : linGen Λ true s = Λ • c := by
    ext i; fin_cases i <;> simp [linGen, c, s, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hDc : linGen Λ true c = -Λ • s := by
    ext i; fin_cases i <;> simp [linGen, c, s, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  -- `A c` is even, so a multiple of `c`
  have h1 : A c = A c 0 • c := by
    have h := hA false c
    rw [hc] at h
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
    simp [linGen, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h2
    have h3 : A c 1 = 0 := by linarith
    conv_lhs => rw [hx (A c), h3, zero_smul, add_zero]
  -- and `s = -(1/Λ) D c`
  have h2 : A s = A c 0 • s := by
    have h := hA true c
    rw [hDc, map_smul] at h
    conv_rhs at h => rw [h1, map_smul, hDc]
    have h3 : (-Λ) • (A s - A c 0 • s) = 0 := by rw [smul_sub, h, smul_comm, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h3).resolve_left (neg_ne_zero.mpr hΛ))
  refine ⟨A c 0, fun x => ?_⟩
  conv_lhs => rw [hx x, map_add, map_smul, map_smul, h1, h2]
  conv_rhs => rw [hx x]
  rw [smul_add, smul_comm (x 0), smul_comm (x 1)]

/-- The adjoint family: `d/dφ` is skew, the reflection is symmetric. -/
theorem linear_adj (Λ : ℝ) : AdjPair (linGen Λ) (linGen (-Λ)) := by
  intro b x y
  cases b <;> simp [linGen, Matrix.mulVec, dotProduct, Fin.sum_univ_two, PiLp.inner_apply]
  ring

/-- The shell `x ↦ x₀ c + x₁ s` of two orbitals. -/
noncomputable def pairMap {V : Type*} [AddCommGroup V] [Module ℝ V] (c s : V) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] V where
  toFun x := x 0 • c + x 1 • s
  map_add' x y := by simp only [PiLp.add_apply, add_smul]; abel
  map_smul' a x := by simp [mul_smul]

/-- **The condition for a linear molecule**: `D c = -Λ s`, `D s = Λ c`, `σ c = c`, `σ s = -s`. -/
theorem linear_inter {V : Type*} [AddCommGroup V] [Module ℝ V] {Λ : ℝ} (ρ : Bool → V →ₗ[ℝ] V) (c s : V) :
    Inter (linGen Λ) ρ (pairMap c s) ↔
      ρ true c = -(Λ • s) ∧ ρ true s = Λ • c ∧ ρ false c = c ∧ ρ false s = -s := by
  constructor
  · intro h
    have h1 := h true (EuclideanSpace.single 0 1)
    have h2 := h true (EuclideanSpace.single 1 1)
    have h3 := h false (EuclideanSpace.single 0 1)
    have h4 := h false (EuclideanSpace.single 1 1)
    simp [linGen, pairMap, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1 h2 h3 h4
    exact ⟨h1.symm, h2.symm, h3.symm, h4.symm⟩
  · rintro ⟨h1, h2, h3, h4⟩ b x
    cases b
    · simp [linGen, pairMap, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h3, h4]
    · simp [linGen, pairMap, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h1, h2, smul_smul, mul_comm, add_comm]

end Linear

end OrbShell
