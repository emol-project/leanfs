import LeanFS.ProdCorep
import Mathlib.RepresentationTheory.AlgebraRepresentation.Basic

/-!
# Intertwiners of outer products: irreducibility, `D = ℝ`, distinct channels (stage 155, F2)

The factors are corepresentations of `G₀ × Z₄` and `H₀ × Z₄` that are irreducible already on the linear elements
(`IrrLin`; then `D = ℝ`, `endo_real_of_lin`). This holds for the channels of the spatial groups and of SU(2) in
this library.

* `burnside` : **Burnside's theorem** from Jacobson's density theorem: a family of operators on a finite-dimensional
  complex space with no common invariant subspace generates all operators.
* `irrLin_outer`, `irreducible_outer` : **the outer product of two such factors is irreducible**, already for the
  linear elements `(g, h, 1)`: an invariant subspace is invariant under `φ ⊗ 1` and `1 ⊗ ψ` for all `φ`, `ψ`
  (`inv_rTensor`, `inv_lTensor`), and rank-one maps pick a product `v ⊗ w` out of any nonzero vector
  (`map_smulRight`, `eq_zero_of_pair`).
* `endo_real_outer` : **`D = ℝ` for the outer product.**
* `slice_left`, `slice_right` : a nonzero map of outer products that commutes with `G₀` (with `H₀`) gives a nonzero
  map of the left (right) factors that commutes with `G₀` (`H₀`).
* `cor_of_lin` : a linear isomorphism of two such factors with the same `T² = c` gives an isomorphism of
  corepresentations (the phase `μ` with `μ = conj μ · λ`).
* `distinct_outer` : **the outer products of two families of distinct channels are distinct**, when `T²` is one
  number `c` on all channels of the first family (`c = 1` for spatial groups).
-/

open ComplexConjugate TensorProduct

namespace Corep

/-! ### Burnside's theorem -/

section Burnside

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]

/-- **Burnside's theorem**: operators without a common invariant subspace generate all operators. -/
theorem burnside [Nontrivial E] (S : Set (Module.End ℂ E))
    (h : ∀ p : Submodule ℂ E, (∀ s ∈ S, ∀ v ∈ p, s v ∈ p) → p = ⊥ ∨ p = ⊤) (φ : Module.End ℂ E) :
    φ ∈ Algebra.adjoin ℂ S := by
  set A := Algebra.adjoin ℂ S
  have : IsSimpleModule A E :=
    { exists_pair_ne := ⟨⊥, ⊤, by
        intro e
        obtain ⟨v, hv⟩ := exists_ne (0 : E)
        have : v ∈ (⊥ : Submodule A E) := e ▸ Submodule.mem_top
        exact hv ((Submodule.mem_bot A).mp this)⟩
      eq_bot_or_eq_top := fun p => by
        have hp := h (p.restrictScalars ℂ) fun s hs v hv =>
          (p.smul_mem (⟨s, Algebra.subset_adjoin hs⟩ : A) hv : _)
        rcases hp with hp | hp
        · exact Or.inl ((Submodule.restrictScalars_eq_bot_iff ℂ A E).mp hp)
        · exact Or.inr ((Submodule.restrictScalars_eq_top_iff ℂ A E).mp hp) }
  have : Module.Finite (Module.End A E) E := Module.Finite.of_restrictScalars_finite ℂ _ _
  have hS := IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed ℂ (A := A) (V := E)
  let φ' : Module.End (Module.End A E) E :=
    { toFun := φ
      map_add' := φ.map_add
      map_smul' := fun c v => by
        obtain ⟨t, rfl⟩ := hS.2 c
        change φ (t • v) = t • φ v
        exact φ.map_smul t v }
  obtain ⟨a, ha⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective (R := A) (M := E) φ'
  have : a.1 = φ := LinearMap.ext fun v => congrArg (fun f : Module.End (Module.End A E) E => f v) ha
  exact this ▸ a.2

end Burnside

/-! ### Pairing a tensor with two functionals -/

section Pairing

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

/-- `v ⊗ w ↦ α v · β w`. -/
noncomputable def pair (α : Module.Dual ℂ E) (β : Module.Dual ℂ F) : E ⊗[ℂ] F →ₗ[ℂ] ℂ :=
  (TensorProduct.lid ℂ ℂ).toLinearMap ∘ₗ TensorProduct.map α β

lemma pair_tmul (α : Module.Dual ℂ E) (β : Module.Dual ℂ F) (v : E) (w : F) :
    pair α β (v ⊗ₜ w) = α v * β w := by
  simp [pair]

/-- A tensor that all pairings kill is zero. -/
theorem eq_zero_of_pair [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] {x : E ⊗[ℂ] F}
    (h : ∀ α β, pair α β x = 0) : x = 0 := by
  let b := Module.finBasis ℂ E
  let c := Module.finBasis ℂ F
  have key : ∀ i j, (b.tensorProduct c).repr x (i, j) = pair (b.coord i) (c.coord j) x := by
    intro i j
    have e : ((b.tensorProduct c).coord (i, j)) = pair (b.coord i) (c.coord j) :=
      TensorProduct.ext' fun v w => by
        rw [Module.Basis.coord_apply, Module.Basis.tensorProduct_repr_tmul_apply, pair_tmul,
          Module.Basis.coord_apply, Module.Basis.coord_apply, smul_eq_mul, mul_comm]
    exact LinearMap.congr_fun e x
  refine (b.tensorProduct c).ext_elem fun ij => ?_
  rw [key, h, map_zero, Finsupp.zero_apply]

lemma tmul_ne_zero [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] {v : E} {w : F} (hv : v ≠ 0) (hw : w ≠ 0) :
    v ⊗ₜ[ℂ] w ≠ 0 := by
  obtain ⟨α, hα⟩ : ∃ α : Module.Dual ℂ E, α v ≠ 0 := by
    by_contra hc; push Not at hc; exact hv ((Module.forall_dual_apply_eq_zero_iff ℂ v).mp hc)
  obtain ⟨β, hβ⟩ : ∃ β : Module.Dual ℂ F, β w ≠ 0 := by
    by_contra hc; push Not at hc; exact hw ((Module.forall_dual_apply_eq_zero_iff ℂ w).mp hc)
  intro h0
  have := pair_tmul α β v w
  rw [h0, map_zero] at this
  exact mul_ne_zero hα hβ this.symm

/-- Rank-one maps on both factors pick out `v ⊗ w`. -/
lemma map_smulRight (α : Module.Dual ℂ E) (β : Module.Dual ℂ F) (v : E) (w : F) (x : E ⊗[ℂ] F) :
    TensorProduct.map (α.smulRight v) (β.smulRight w) x = pair α β x • (v ⊗ₜ w) := by
  induction x using TensorProduct.inductionOn with
  | tmul u u' => rw [map_tmul, LinearMap.smulRight_apply, LinearMap.smulRight_apply, smul_tmul_smul, pair_tmul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_smul]

/-- A functional of the left factor after contracting the right one. -/
lemma pair_rid (α : Module.Dual ℂ E) (β : Module.Dual ℂ F) (y : E ⊗[ℂ] F) :
    α (TensorProduct.rid ℂ E (β.lTensor E y)) = pair α β y := by
  induction y using TensorProduct.inductionOn with
  | tmul a b => rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul, pair_tmul, smul_eq_mul, mul_comm]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, map_add]

/-- A functional of the right factor after contracting the left one. -/
lemma pair_lid (α : Module.Dual ℂ E) (β : Module.Dual ℂ F) (y : E ⊗[ℂ] F) :
    β (TensorProduct.lid ℂ F (α.rTensor F y)) = pair α β y := by
  induction y using TensorProduct.inductionOn with
  | tmul a b => rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul, pair_tmul, smul_eq_mul]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, map_add]

end Pairing

/-! ### Corepresentations irreducible on the linear elements -/

section Lin

variable {G₀ : Type*} [Group G₀] {E E' : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup E'] [Module ℂ E']

/-- The linear element `(g, 1)` as a complex-linear map. -/
def lin (ρ : Cor (antiT (G₀ := G₀)) E) (g : G₀) : Module.End ℂ E where
  toFun := ρ.op (g, 1)
  map_add' := map_add _
  map_smul' c v := by rw [ρ.semilinear]; rfl

lemma lin_apply (ρ : Cor (antiT (G₀ := G₀)) E) (g : G₀) (v : E) : lin ρ g v = ρ.op (g, 1) v := rfl

/-- Irreducible already on the linear elements. -/
def IrrLin (ρ : Cor (antiT (G₀ := G₀)) E) : Prop :=
  Nontrivial E ∧ ∀ p : Submodule ℂ E, (∀ g : G₀, ∀ v ∈ p, ρ.op (g, 1) v ∈ p) → p = ⊥ ∨ p = ⊤

variable {ρ : Cor (antiT (G₀ := G₀)) E} {ρ' : Cor (antiT (G₀ := G₀)) E'}

/-- The linear elements generate all operators. -/
lemma IrrLin.adjoin [FiniteDimensional ℂ E] (h : IrrLin ρ) (φ : Module.End ℂ E) :
    φ ∈ Algebra.adjoin ℂ (Set.range (lin ρ)) :=
  have := h.1
  burnside _ (fun p hp => h.2 p fun g v hv => hp (lin ρ g) (Set.mem_range_self g) v hv) φ

/-- An operator commuting with the linear elements is a number. -/
lemma IrrLin.scalar [FiniteDimensional ℂ E] (h : IrrLin ρ) (f : Module.End ℂ E)
    (hf : ∀ g v, f (ρ.op (g, 1) v) = ρ.op (g, 1) (f v)) : ∃ μ : ℂ, ∀ v, f v = μ • v := by
  have := h.1
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue f
  obtain ⟨v₀, hv₀⟩ := hμ.exists_hasEigenvector
  have hK := h.2 (Module.End.eigenspace f μ) fun g v hv => by
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    rw [hf, hv]
    exact map_smul (lin ρ g) μ v
  rcases hK with hK | hK
  · exact absurd (hK ▸ hv₀.1 : v₀ ∈ (⊥ : Submodule ℂ E)) (by simpa using hv₀.2)
  · exact ⟨μ, fun v => Module.End.mem_eigenspace_iff.mp (hK ▸ Submodule.mem_top)⟩

/-- A nonzero map commuting with the linear elements is bijective. -/
lemma IrrLin.bij (h : IrrLin ρ) (h' : IrrLin ρ') (L : E →ₗ[ℂ] E')
    (hL : ∀ g v, L (ρ.op (g, 1) v) = ρ'.op (g, 1) (L v)) (hne : L ≠ 0) : Function.Bijective L := by
  have hk := h.2 (LinearMap.ker L) fun g v hv => by
    rw [LinearMap.mem_ker] at hv ⊢
    rw [hL, hv, map_zero]
  have hr := h'.2 (LinearMap.range L) fun g w hw => by
    obtain ⟨v, rfl⟩ := hw
    exact ⟨ρ.op (g, 1) v, hL g v⟩
  rcases hk with hk | hk
  · rcases hr with hr | hr
    · exact absurd (LinearMap.range_eq_bot.mp hr) hne
    · exact ⟨LinearMap.ker_eq_bot.mp hk, LinearMap.range_eq_top.mp hr⟩
  · exact absurd (LinearMap.ker_eq_top.mp hk) hne

/-- Time reversal of `G₀ × Z₄`. -/
def trT : G₀ × Multiplicative (ZMod 4) := (1, Multiplicative.ofAdd 1)

lemma trT_comm (g : G₀) : (trT : G₀ × Multiplicative (ZMod 4)) * (g, 1) = (g, 1) * trT :=
  Prod.ext (by simp [trT]) (by simp [trT])

lemma op_trT_inv (ρ : Cor (antiT (G₀ := G₀)) E) (v : E) : ρ.op trT (ρ.op trT⁻¹ v) = v := by
  rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]

lemma op_inv_trT (ρ : Cor (antiT (G₀ := G₀)) E) (v : E) : ρ.op trT⁻¹ (ρ.op trT v) = v := by
  rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]

lemma antiT_trT : antiT (trT : G₀ × Multiplicative (ZMod 4)) = true := rfl

lemma antiT_trT_inv : antiT (trT⁻¹ : G₀ × Multiplicative (ZMod 4)) = true := by
  have h := gradingT (G₀ := G₀) trT⁻¹ trT
  rw [inv_mul_cancel, antiT_trT] at h
  have h1 : antiT (1 : G₀ × Multiplicative (ZMod 4)) = false := rfl
  rw [h1] at h
  cases hb : antiT (trT⁻¹ : G₀ × Multiplicative (ZMod 4)) <;> simp_all

lemma trT_smul (ρ : Cor (antiT (G₀ := G₀)) E) (a : ℂ) (v : E) : ρ.op trT (a • v) = conj a • ρ.op trT v := by
  rw [ρ.semilinear, antiT_trT]; rfl

lemma trT_inv_smul (ρ : Cor (antiT (G₀ := G₀)) E) (a : ℂ) (v : E) :
    ρ.op trT⁻¹ (a • v) = conj a • ρ.op trT⁻¹ v := by
  rw [ρ.semilinear, antiT_trT_inv]; rfl

/-- Every element is a linear element times a power of `T`. -/
lemma elem_eq (x : G₀ × Multiplicative (ZMod 4)) : x = (x.1, 1) * trT ^ (Multiplicative.toAdd x.2).val := by
  have key : ∀ a : ZMod 4, (Multiplicative.ofAdd (1 : ZMod 4)) ^ a.val = Multiplicative.ofAdd a := by decide
  refine Prod.ext (by simp [trT]) ?_
  simp only [Prod.snd_mul, Prod.pow_snd, trT, one_mul]
  exact (key _).symm

/-- **A linear isomorphism with the same `T²` gives an isomorphism of corepresentations.** -/
theorem cor_of_lin [FiniteDimensional ℂ E] (h : IrrLin ρ) (c : ℂ)
    (hc : ∀ v, ρ.op trT (ρ.op trT v) = c • v) (hc' : ∀ v, ρ'.op trT (ρ'.op trT v) = c • v) (hc0 : c ≠ 0)
    (L : E →ₗ[ℂ] E') (hL : ∀ g v, L (ρ.op (g, 1) v) = ρ'.op (g, 1) (L v)) (hb : Function.Bijective L) :
    ∃ M : E →ₗ[ℂ] E', Comm ρ ρ' M ∧ Function.Bijective M := by
  have := h.1
  let e := LinearEquiv.ofBijective L hb
  -- `N = L⁻¹ T' L T⁻¹` commutes with the linear elements
  let N : Module.End ℂ E :=
    { toFun := fun v => e.symm (ρ'.op trT (L (ρ.op trT⁻¹ v)))
      map_add' := fun u v => by simp only [map_add]
      map_smul' := fun a v => by
        rw [trT_inv_smul, map_smul, trT_smul, Complex.conj_conj]; exact map_smul e.symm a _ }
  have hN : ∀ g v, N (ρ.op (g, 1) v) = ρ.op (g, 1) (N v) := by
    intro g v
    change e.symm (ρ'.op trT (L (ρ.op trT⁻¹ (ρ.op (g, 1) v)))) = ρ.op (g, 1) (e.symm (ρ'.op trT (L (ρ.op trT⁻¹ v))))
    have hcomm : (trT⁻¹ : G₀ × Multiplicative (ZMod 4)) * (g, 1) = (g, 1) * trT⁻¹ :=
      Prod.ext (by simp [trT]) (by simp [trT])
    have h1 : ρ.op trT⁻¹ (ρ.op (g, 1) v) = ρ.op (g, 1) (ρ.op trT⁻¹ v) := by
      rw [← mul_apply_eq_comp, ← map_mul, hcomm, map_mul, mul_apply_eq_comp]
    have h2 : ∀ u, ρ'.op trT (ρ'.op (g, 1) u) = ρ'.op (g, 1) (ρ'.op trT u) := fun u => by
      rw [← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul, trT_comm]
    have h3 : ∀ u, e.symm (ρ'.op (g, 1) u) = ρ.op (g, 1) (e.symm u) := fun u =>
      e.injective (by rw [LinearEquiv.apply_symm_apply]; exact (by
        change ρ'.op (g, 1) u = L (ρ.op (g, 1) (e.symm u))
        rw [hL]; congr 1; exact (e.apply_symm_apply u).symm))
    rw [h1, hL, h2, h3]
  obtain ⟨lam, hlam⟩ := h.scalar N hN
  -- `T' L = λ L T`
  have hTL : ∀ u, ρ'.op trT (L u) = lam • L (ρ.op trT u) := by
    intro u
    have := hlam (ρ.op trT u)
    change e.symm (ρ'.op trT (L (ρ.op trT⁻¹ (ρ.op trT u)))) = _ at this
    rw [op_inv_trT] at this
    have := congrArg e this
    rw [LinearEquiv.apply_symm_apply, map_smul] at this
    exact this
  -- `|λ| = 1`
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : E)
  have hLu : L u₀ ≠ 0 := fun h0 => hu₀ (hb.1 (h0.trans (map_zero L).symm))
  have habs : conj lam * lam = 1 := by
    have e1 := hTL (ρ.op trT u₀)
    rw [hc] at e1
    have e2 : ρ'.op trT (ρ'.op trT (L u₀)) = c • L u₀ := hc' _
    rw [hTL, trT_smul, e1, map_smul, smul_smul, smul_smul] at e2
    have : (conj lam * lam * c - c) • L u₀ = 0 := by rw [sub_smul, e2, sub_self]
    have h0 := (smul_eq_zero.mp this).resolve_right hLu
    have : (conj lam * lam - 1) * c = 0 := by rw [sub_mul, one_mul]; exact h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hc0)
  -- the phase
  obtain ⟨μ, hμ, hμ0⟩ : ∃ μ : ℂ, conj μ * lam = μ ∧ μ ≠ 0 := by
    by_cases hl : lam = -1
    · refine ⟨Complex.I, ?_, Complex.I_ne_zero⟩
      rw [hl, Complex.conj_I]; ring
    · refine ⟨1 + lam, ?_, fun h0 => hl (by linear_combination h0)⟩
      rw [map_add, map_one, add_mul, one_mul, habs, add_comm]
  let M : E →ₗ[ℂ] E' := μ • L
  have hMT : ∀ u, M (ρ.op trT u) = ρ'.op trT (M u) := by
    intro u
    change μ • L (ρ.op trT u) = ρ'.op trT (μ • L u)
    rw [trT_smul, hTL, smul_smul, hμ]
  have hMl : ∀ g u, M (ρ.op (g, 1) u) = ρ'.op (g, 1) (M u) := by
    intro g u
    change μ • L (ρ.op (g, 1) u) = ρ'.op (g, 1) (μ • L u)
    rw [hL]
    exact (map_smul (lin ρ' g) μ (L u)).symm
  have hMpow : ∀ (k : ℕ) u, M (ρ.op (trT ^ k) u) = ρ'.op (trT ^ k) (M u) := by
    intro k
    induction k with
    | zero => intro u; rw [pow_zero, map_one, map_one]; rfl
    | succ k ih => intro u; rw [pow_succ, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, ih, hMT]
  refine ⟨M, fun x u => ?_, ?_⟩
  · rw [elem_eq x, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hMl, hMpow]
  · have hμb : Function.Bijective (μ • L) :=
      ⟨fun a b hab => hb.1 (smul_right_injective E' hμ0 hab), fun y => by
        obtain ⟨x, hx⟩ := hb.2 (μ⁻¹ • y)
        exact ⟨x, by change μ • L x = y; rw [hx, smul_smul, mul_inv_cancel₀ hμ0, one_smul]⟩⟩
    exact hμb

end Lin

/-! ### Outer products -/

section Outer

variable {G₀ H₀ : Type*} [Group G₀] [Group H₀]
variable {E F E' F' : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  [AddCommGroup E'] [Module ℂ E'] [AddCommGroup F'] [Module ℂ F']
variable {ρ : Cor (antiT (G₀ := G₀)) E} {σ : Cor (antiT (G₀ := H₀)) F}
  {ρ' : Cor (antiT (G₀ := G₀)) E'} {σ' : Cor (antiT (G₀ := H₀)) F'}

lemma outer_inl_eq (ρ : Cor (antiT (G₀ := G₀)) E) (σ : Cor (antiT (G₀ := H₀)) F) (g : G₀) (x : E ⊗[ℂ] F) :
    (ρ.outer σ).op (inl g) x = (lin ρ g).rTensor F x := by
  induction x using TensorProduct.inductionOn with
  | tmul v w => rw [outer_inl, LinearMap.rTensor_tmul]; rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]

lemma outer_inr_eq (ρ : Cor (antiT (G₀ := G₀)) E) (σ : Cor (antiT (G₀ := H₀)) F) (h : H₀) (x : E ⊗[ℂ] F) :
    (ρ.outer σ).op (inr h) x = (lin σ h).lTensor E x := by
  induction x using TensorProduct.inductionOn with
  | tmul v w => rw [outer_inr, LinearMap.lTensor_tmul]; rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]

lemma rTensor_algebraMap (c : ℂ) (x : E ⊗[ℂ] F) : (algebraMap ℂ (Module.End ℂ E) c).rTensor F x = c • x := by
  induction x using TensorProduct.inductionOn with
  | tmul v w => rw [LinearMap.rTensor_tmul, Module.algebraMap_end_apply, smul_tmul']
  | add x y hx hy => rw [map_add, hx, hy, smul_add]

lemma lTensor_algebraMap (c : ℂ) (x : E ⊗[ℂ] F) : (algebraMap ℂ (Module.End ℂ F) c).lTensor E x = c • x := by
  induction x using TensorProduct.inductionOn with
  | tmul v w => rw [LinearMap.lTensor_tmul, Module.algebraMap_end_apply, tmul_smul]
  | add x y hx hy => rw [map_add, hx, hy, smul_add]

/-- A subspace invariant under `G₀` is invariant under every `φ ⊗ 1`. -/
lemma inv_rTensor [FiniteDimensional ℂ E] (hρ : IrrLin ρ) (p : Submodule ℂ (E ⊗[ℂ] F))
    (hp : ∀ g : G₀, ∀ x ∈ p, (ρ.outer σ).op (inl g) x ∈ p) (φ : Module.End ℂ E) :
    ∀ x ∈ p, φ.rTensor F x ∈ p := by
  induction hρ.adjoin φ using Algebra.adjoin_induction with
  | mem φ hφ =>
    obtain ⟨g, rfl⟩ := hφ
    intro x hx
    rw [← outer_inl_eq ρ σ g x]
    exact hp g x hx
  | algebraMap c => intro x hx; rw [rTensor_algebraMap]; exact p.smul_mem c hx
  | add φ ψ _ _ h₁ h₂ =>
    intro x hx; rw [LinearMap.rTensor_add, LinearMap.add_apply]; exact p.add_mem (h₁ x hx) (h₂ x hx)
  | mul φ ψ _ _ h₁ h₂ => intro x hx; rw [LinearMap.rTensor_mul, mul_apply_eq_comp]; exact h₁ _ (h₂ x hx)

/-- A subspace invariant under `H₀` is invariant under every `1 ⊗ ψ`. -/
lemma inv_lTensor [FiniteDimensional ℂ F] (hσ : IrrLin σ) (p : Submodule ℂ (E ⊗[ℂ] F))
    (hp : ∀ h : H₀, ∀ x ∈ p, (ρ.outer σ).op (inr h) x ∈ p) (ψ : Module.End ℂ F) :
    ∀ x ∈ p, ψ.lTensor E x ∈ p := by
  induction hσ.adjoin ψ using Algebra.adjoin_induction with
  | mem ψ hψ =>
    obtain ⟨h, rfl⟩ := hψ
    intro x hx
    rw [← outer_inr_eq ρ σ h x]
    exact hp h x hx
  | algebraMap c => intro x hx; rw [lTensor_algebraMap]; exact p.smul_mem c hx
  | add φ ψ _ _ h₁ h₂ =>
    intro x hx; rw [LinearMap.lTensor_add, LinearMap.add_apply]; exact p.add_mem (h₁ x hx) (h₂ x hx)
  | mul φ ψ _ _ h₁ h₂ => intro x hx; rw [LinearMap.lTensor_mul, mul_apply_eq_comp]; exact h₁ _ (h₂ x hx)

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

/-- **The outer product is irreducible already on the linear elements `(g, h, 1)`.** -/
theorem irrLin_outer (hρ : IrrLin ρ) (hσ : IrrLin σ) (p : Submodule ℂ (E ⊗[ℂ] F))
    (hp : ∀ (g : G₀) (h : H₀), ∀ x ∈ p, (ρ.outer σ).op (g, h, 1) x ∈ p) : p = ⊥ ∨ p = ⊤ := by
  have hl := inv_rTensor hρ p fun g x hx => hp g 1 x hx
  have hr := inv_lTensor hσ p fun h x hx => hp 1 h x hx
  by_cases h0 : p = ⊥
  · exact Or.inl h0
  right
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨α, β, hab⟩ : ∃ α β, pair α β x ≠ 0 := by
    by_contra hc; push Not at hc; exact hx0 (eq_zero_of_pair hc)
  rw [eq_top_iff, ← TensorProduct.span_tmul_eq_top, Submodule.span_le]
  rintro _ ⟨v, w, rfl⟩
  have hm := hl (α.smulRight v) _ (hr (β.smulRight w) x hx)
  rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor, map_smulRight] at hm
  have := p.smul_mem (pair α β x)⁻¹ hm
  rwa [inv_smul_smul₀ hab] at this

lemma nontrivial_outer (hρ : IrrLin ρ) (hσ : IrrLin σ) : Nontrivial (E ⊗[ℂ] F) := by
  have := hρ.1
  have := hσ.1
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨w, hw⟩ := exists_ne (0 : F)
  exact ⟨⟨v ⊗ₜ w, 0, tmul_ne_zero hv hw⟩⟩

/-- **The outer product is irreducible.** -/
theorem irreducible_outer (hρ : IrrLin ρ) (hσ : IrrLin σ) : Irreducible (ρ.outer σ) :=
  ⟨nontrivial_outer hρ hσ, fun p hp => irrLin_outer hρ hσ p fun _ _ x hx => hp _ x hx⟩

/-- **`D = ℝ` for the outer product.** -/
theorem endo_real_outer (hρ : IrrLin ρ) (hσ : IrrLin σ) {f : Module.End ℂ (E ⊗[ℂ] F)}
    (hf : Comm (ρ.outer σ) (ρ.outer σ) f) : ∃ r : ℝ, ∀ x, f x = (r : ℂ) • x := by
  have := nontrivial_outer hρ hσ
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue f
  obtain ⟨v₀, hv₀⟩ := hμ.exists_hasEigenvector
  have hK := irrLin_outer hρ hσ (Module.End.eigenspace f μ) fun g h v hv => by
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    have e : (ρ.outer σ).op (g, h, 1) (μ • v) = μ • (ρ.outer σ).op (g, h, 1) v := by
      rw [(ρ.outer σ).semilinear]; rfl
    rw [hf, hv, e]
  have hall : ∀ v, f v = μ • v := by
    rcases hK with h | h
    · exact absurd (h ▸ hv₀.1 : v₀ ∈ (⊥ : Submodule ℂ _)) (by simpa using hv₀.2)
    · exact fun v => Module.End.mem_eigenspace_iff.mp (h ▸ Submodule.mem_top)
  have hT := hf trP v₀
  have ha : antiPr (trP : Pr G₀ H₀) = true := rfl
  rw [hall, hall, (ρ.outer σ).semilinear, ha] at hT
  simp only [↓reduceIte] at hT
  have hne : (ρ.outer σ).op trP v₀ ≠ 0 := fun h0 => by
    have e : (ρ.outer σ).op trP⁻¹ ((ρ.outer σ).op trP v₀) = v₀ := by
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
    rw [h0, map_zero] at e
    exact hv₀.2 e.symm
  have hc : μ = conj μ := by
    have : (μ - conj μ) • (ρ.outer σ).op trP v₀ = 0 := by rw [sub_smul, sub_eq_zero]; exact hT
    exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hne)
  obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.mp hc.symm
  exact ⟨r, fun v => by rw [hall, hr]⟩

variable [FiniteDimensional ℂ E'] [FiniteDimensional ℂ F']

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
/-- **The left slice**: a nonzero map of outer products commuting with `G₀` gives a nonzero map of the left
factors commuting with `G₀`. -/
theorem slice_left {f : E ⊗[ℂ] F →ₗ[ℂ] E' ⊗[ℂ] F'}
    (hf : ∀ g x, f ((ρ.outer σ).op (inl g) x) = (ρ'.outer σ').op (inl g) (f x)) (hne : f ≠ 0) :
    ∃ L : E →ₗ[ℂ] E', L ≠ 0 ∧ ∀ g v, L (ρ.op (g, 1) v) = ρ'.op (g, 1) (L v) := by
  obtain ⟨v, w, hvw⟩ : ∃ v w, f (v ⊗ₜ w) ≠ 0 := by
    by_contra hc; push Not at hc
    exact hne (TensorProduct.ext' fun v w => by rw [hc v w, LinearMap.zero_apply])
  obtain ⟨α, β, hab⟩ : ∃ α β, pair α β (f (v ⊗ₜ w)) ≠ 0 := by
    by_contra hc; push Not at hc; exact hvw (eq_zero_of_pair hc)
  let L : E →ₗ[ℂ] E' := (TensorProduct.rid ℂ E').toLinearMap ∘ₗ β.lTensor E' ∘ₗ f ∘ₗ (TensorProduct.mk ℂ E F).flip w
  refine ⟨L, fun h0 => hab ?_, fun g u => ?_⟩
  · rw [← pair_rid]
    change α (L v) = 0
    rw [h0, LinearMap.zero_apply, map_zero]
  · change TensorProduct.rid ℂ E' (β.lTensor E' (f (ρ.op (g, 1) u ⊗ₜ w))) =
      ρ'.op (g, 1) (TensorProduct.rid ℂ E' (β.lTensor E' (f (u ⊗ₜ w))))
    rw [← outer_inl ρ σ g u w, hf, outer_inl_eq]
    generalize f (u ⊗ₜ w) = y
    induction y using TensorProduct.inductionOn with
    | tmul a b =>
      rw [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
        TensorProduct.rid_tmul]
      exact (map_smul (lin ρ' g) (β b) a).symm
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, map_add, map_add, map_add]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
/-- **The right slice.** -/
theorem slice_right {f : E ⊗[ℂ] F →ₗ[ℂ] E' ⊗[ℂ] F'}
    (hf : ∀ h x, f ((ρ.outer σ).op (inr h) x) = (ρ'.outer σ').op (inr h) (f x)) (hne : f ≠ 0) :
    ∃ L : F →ₗ[ℂ] F', L ≠ 0 ∧ ∀ h w, L (σ.op (h, 1) w) = σ'.op (h, 1) (L w) := by
  obtain ⟨v, w, hvw⟩ : ∃ v w, f (v ⊗ₜ w) ≠ 0 := by
    by_contra hc; push Not at hc
    exact hne (TensorProduct.ext' fun v w => by rw [hc v w, LinearMap.zero_apply])
  obtain ⟨α, β, hab⟩ : ∃ α β, pair α β (f (v ⊗ₜ w)) ≠ 0 := by
    by_contra hc; push Not at hc; exact hvw (eq_zero_of_pair hc)
  let L : F →ₗ[ℂ] F' := (TensorProduct.lid ℂ F').toLinearMap ∘ₗ α.rTensor F' ∘ₗ f ∘ₗ TensorProduct.mk ℂ E F v
  refine ⟨L, fun h0 => hab ?_, fun h u => ?_⟩
  · rw [← pair_lid]
    change β (L w) = 0
    rw [h0, LinearMap.zero_apply, map_zero]
  · change TensorProduct.lid ℂ F' (α.rTensor F' (f (v ⊗ₜ σ.op (h, 1) u))) =
      σ'.op (h, 1) (TensorProduct.lid ℂ F' (α.rTensor F' (f (v ⊗ₜ u))))
    rw [← outer_inr ρ σ h v u, hf, outer_inr_eq]
    generalize f (v ⊗ₜ u) = y
    induction y using TensorProduct.inductionOn with
    | tmul a b =>
      rw [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
        TensorProduct.lid_tmul]
      exact (map_smul (lin σ' h) (α a) b).symm
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, map_add, map_add, map_add]

end Outer

/-! ### Distinct channels of the product -/

section Distinct

variable {G₀ H₀ : Type*} [Group G₀] [Group H₀]
variable {C C' : Type*} {X : C → Type*} [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)]
  [∀ x, FiniteDimensional ℂ (X x)] {Y : C' → Type*} [∀ s, AddCommGroup (Y s)] [∀ s, Module ℂ (Y s)]
  [∀ s, FiniteDimensional ℂ (Y s)]

/-- **The outer products of distinct channels are distinct** when `T² = c` on all channels of the first family
(`c = 1` for the spatial channels) and `T²` is a nonzero number on each channel of the second. -/
theorem distinct_outer (τ : ∀ x, Cor (antiT (G₀ := G₀)) (X x)) (σ : ∀ s, Cor (antiT (G₀ := H₀)) (Y s))
    (hτ : Distinct τ) (hσ : Distinct σ) (hτl : ∀ x, IrrLin (τ x)) (hσl : ∀ s, IrrLin (σ s))
    (c : ℂ) (hc0 : c ≠ 0) (hcτ : ∀ x v, (τ x).op trT ((τ x).op trT v) = c • v)
    (ε : C' → ℂ) (hε0 : ∀ s, ε s ≠ 0) (hεσ : ∀ s w, (σ s).op trT ((σ s).op trT w) = ε s • w) :
    Distinct (fun p : C × C' => (τ p.1).outer (σ p.2)) := by
  refine ⟨fun p => irreducible_outer (hτl p.1) (hσl p.2), fun p q hpq f hf hb => hpq ?_⟩
  have := nontrivial_outer (hτl p.1) (hσl p.2)
  have hne : f ≠ 0 := by
    obtain ⟨x, hx⟩ := exists_ne (0 : X p.1 ⊗[ℂ] Y p.2)
    intro h0
    exact hx (hb.1 (by rw [h0, LinearMap.zero_apply, map_zero]))
  -- the left channels
  have h1 : p.1 = q.1 := by
    by_contra hne1
    obtain ⟨L, hL0, hL⟩ := slice_left (fun g x => hf (inl g) x) hne
    obtain ⟨M, hM, hMb⟩ := cor_of_lin (hτl p.1) c (hcτ p.1) (hcτ q.1) hc0 L hL
      ((hτl p.1).bij (hτl q.1) L hL hL0)
    exact hτ.2 _ _ hne1 M hM hMb
  -- `T²` of the products, so the same `T²` on the right channels
  have hε : ε p.2 = ε q.2 := by
    obtain ⟨x, hx⟩ := exists_ne (0 : X p.1 ⊗[ℂ] Y p.2)
    have hfx : f x ≠ 0 := fun h0 => hx (hb.1 (h0.trans (map_zero f).symm))
    have e := hf trP ((τ p.1).outer (σ p.2) |>.op trP x)
    rw [hf trP x, outer_tr_sq (τ p.1) (σ p.2) c (ε p.2) (hcτ p.1) (hεσ p.2),
      outer_tr_sq (τ q.1) (σ q.2) c (ε q.2) (hcτ q.1) (hεσ q.2), map_smul] at e
    have : (c * ε p.2 - c * ε q.2) • f x = 0 := by rw [sub_smul, e, sub_self]
    have h0 := (smul_eq_zero.mp this).resolve_right hfx
    rw [← mul_sub] at h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hc0)
  have h2 : p.2 = q.2 := by
    by_contra hne2
    obtain ⟨L, hL0, hL⟩ := slice_right (fun h x => hf (inr h) x) hne
    obtain ⟨M, hM, hMb⟩ := cor_of_lin (hσl p.2) (ε p.2) (hεσ p.2) (hε ▸ hεσ q.2) (hε0 p.2) L hL
      ((hσl p.2).bij (hσl q.2) L hL hL0)
    exact hσ.2 _ _ hne2 M hM hMb
  exact Prod.ext h1 h2

end Distinct

end Corep
