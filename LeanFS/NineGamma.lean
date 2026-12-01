import LeanFS.Pentagon
import LeanFS.LinCoupling
import LeanFS.Shell

/-!
# The 9-Γ of corepresentations

Four corepresentations `ρ₁ ⊗ ρ₂ ⊗ ρ₃ ⊗ ρ₄` coupled as `(12)(34)` and as `(13)(24)`: the **9-Γ** is the gauge
matrix between the two trees, with entries in the division algebra `D` of the target channel. For SU(2) its
entries are, up to normalization, Wigner's 9j symbols; in Sasaki's reduction the bra, the operator and the ket of
one orbital are recoupled by it.
* `midSwap`, `comm_midSwap` : `((1 ⊗ 2) ⊗ 3) ⊗ 4 ≃ ((1 ⊗ 3) ⊗ 2) ⊗ 4`, an intertwiner.
* `Data9`, `Ta`, `Tb` : the elementary couplings and the two trees; `nine` : the 9-Γ.
* `Ta_b`, `Tb_a`, `nine_apply` : **the entry** `B'.a ∘ (A₁₃.a ⊗ A₂₄.a) ∘ (middle exchange) ∘ (A₁₂.b ⊗ A₃₄.b) ∘ B.b`.
* `nine_inv` : it is invertible; `nine_gauge` : in other conventions it is `G' · nine · G`.
* `nine_real` : for multiplicity free couplings with `D = ℝ` (`Sys`) the entries are real numbers.
-/

open TensorProduct

namespace Corep

variable {G : Type*} [Group G] {anti : G → Bool}
variable {C : Type*} [DecidableEq C]
variable {X : C → Type*} [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)]
variable {τ : ∀ x, Cor anti (X x)}

section Nine

variable {V₁ V₂ V₃ V₄ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
variable [AddCommGroup V₃] [Module ℂ V₃] [AddCommGroup V₄] [Module ℂ V₄]
variable {ρ₁ : Cor anti V₁} {ρ₂ : Cor anti V₂} {ρ₃ : Cor anti V₃} {ρ₄ : Cor anti V₄}

/-- The middle exchange `((1 ⊗ 2) ⊗ 3) ⊗ 4 ≃ ((1 ⊗ 3) ⊗ 2) ⊗ 4`. -/
noncomputable def midSwap (V₁ V₂ V₃ V₄ : Type*) [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    [AddCommGroup V₃] [Module ℂ V₃] [AddCommGroup V₄] [Module ℂ V₄] :
    (((V₁ ⊗[ℂ] V₂) ⊗[ℂ] V₃) ⊗[ℂ] V₄) ≃ₗ[ℂ] (((V₁ ⊗[ℂ] V₃) ⊗[ℂ] V₂) ⊗[ℂ] V₄) :=
  LinearEquiv.rTensor V₄ ((TensorProduct.assoc ℂ V₁ V₂ V₃).trans
    ((LinearEquiv.lTensor V₁ (TensorProduct.comm ℂ V₂ V₃)).trans (TensorProduct.assoc ℂ V₁ V₃ V₂).symm))

lemma midSwap_tmul (a : V₁) (b : V₂) (c : V₃) (d : V₄) :
    midSwap V₁ V₂ V₃ V₄ (((a ⊗ₜ b) ⊗ₜ c) ⊗ₜ d) = ((a ⊗ₜ c) ⊗ₜ b) ⊗ₜ d := by
  simp [midSwap]

lemma midSwap_eq : (midSwap V₁ V₂ V₃ V₄).toLinearMap = LinearMap.rTensor V₄
    ((TensorProduct.assoc ℂ V₁ V₃ V₂).symm.toLinearMap ∘ₗ (TensorProduct.comm ℂ V₂ V₃).toLinearMap.lTensor V₁ ∘ₗ
      (TensorProduct.assoc ℂ V₁ V₂ V₃).toLinearMap) := by
  refine TensorProduct.ext_fourfold fun a b c d => ?_
  rw [LinearEquiv.coe_coe, midSwap_tmul]
  simp

theorem comm_midSwap : Comm (((ρ₁.tprod ρ₂).tprod ρ₃).tprod ρ₄) (((ρ₁.tprod ρ₃).tprod ρ₂).tprod ρ₄)
    (midSwap V₁ V₂ V₃ V₄).toLinearMap := by
  rw [midSwap_eq]
  exact comm_rTensor ρ₄ (Comm.comp (Comm.symm (comm_assoc ρ₁ ρ₃ ρ₂))
    (Comm.comp (comm_lTensor ρ₁ (comm_tcomm ρ₂ ρ₃)) (comm_assoc ρ₁ ρ₂ ρ₃)))

variable {R₁₂ R₃₄ R₁₃ R₂₄ : C → Type*}
variable [∀ x, Fintype (R₁₂ x)] [∀ x, DecidableEq (R₁₂ x)] [∀ x, Fintype (R₃₄ x)] [∀ x, DecidableEq (R₃₄ x)]
variable [∀ x, Fintype (R₁₃ x)] [∀ x, DecidableEq (R₁₃ x)] [∀ x, Fintype (R₂₄ x)] [∀ x, DecidableEq (R₂₄ x)]
variable [Fintype (Σ x, R₁₂ x)] [Fintype (Σ x, R₃₄ x)] [Fintype (Σ x, R₁₃ x)] [Fintype (Σ x, R₂₄ x)]
variable {S S' : C → C → C → Type*} [∀ x z y, Fintype (S x z y)] [∀ x z y, DecidableEq (S x z y)]
variable [∀ x z y, Fintype (S' x z y)] [∀ x z y, DecidableEq (S' x z y)]
variable [∀ x z, Fintype (Σ y, S x z y)] [∀ x z, Fintype (Σ y, S' x z y)]

/-- The elementary couplings of the two trees `(12)(34)` and `(13)(24)` (one convention for each). -/
structure Data9 (τ : ∀ x, Cor anti (X x)) (ρ₁ : Cor anti V₁) (ρ₂ : Cor anti V₂) (ρ₃ : Cor anti V₃)
    (ρ₄ : Cor anti V₄) (R₁₂ R₃₄ R₁₃ R₂₄ : C → Type*) (S S' : C → C → C → Type*)
    [∀ x, Fintype (R₁₂ x)] [∀ x, DecidableEq (R₁₂ x)] [∀ x, Fintype (R₃₄ x)] [∀ x, DecidableEq (R₃₄ x)]
    [∀ x, Fintype (R₁₃ x)] [∀ x, DecidableEq (R₁₃ x)] [∀ x, Fintype (R₂₄ x)] [∀ x, DecidableEq (R₂₄ x)]
    [Fintype (Σ x, R₁₂ x)] [Fintype (Σ x, R₃₄ x)] [Fintype (Σ x, R₁₃ x)] [Fintype (Σ x, R₂₄ x)]
    [∀ x z y, Fintype (S x z y)] [∀ x z y, DecidableEq (S x z y)]
    [∀ x z y, Fintype (S' x z y)] [∀ x z y, DecidableEq (S' x z y)]
    [∀ x z, Fintype (Σ y, S x z y)] [∀ x z, Fintype (Σ y, S' x z y)] where
  A₁₂ : Decomp (ρ₁.tprod ρ₂) τ R₁₂
  A₃₄ : Decomp (ρ₃.tprod ρ₄) τ R₃₄
  A₁₃ : Decomp (ρ₁.tprod ρ₃) τ R₁₃
  A₂₄ : Decomp (ρ₂.tprod ρ₄) τ R₂₄
  B : ∀ x z, Decomp ((τ x).tprod (τ z)) τ (S x z)
  B' : ∀ x z, Decomp ((τ x).tprod (τ z)) τ (S' x z)

variable (hτ : Distinct τ) (Z : Data9 τ ρ₁ ρ₂ ρ₃ ρ₄ R₁₂ R₃₄ R₁₃ R₂₄ S S')

/-- `(12)(34)`. -/
noncomputable def Ta := (Z.A₁₂.tree hτ fun x => Z.A₃₄.rtree hτ (Z.B x)).pull _ (comm_assoc (ρ₁.tprod ρ₂) ρ₃ ρ₄)

/-- `(13)(24)`. -/
noncomputable def Tc : Decomp (((ρ₁.tprod ρ₃).tprod ρ₂).tprod ρ₄) τ (fun y => Σ x, R₁₃ x × Σ z, R₂₄ z × S' x z y) :=
  (Z.A₁₃.tree hτ fun x => Z.A₂₄.rtree hτ (Z.B' x)).pull _ (comm_assoc (ρ₁.tprod ρ₃) ρ₂ ρ₄)

/-- `(13)(24)`, on the space of `(12)(34)` through the middle exchange. -/
noncomputable def Tb : Decomp (((ρ₁.tprod ρ₂).tprod ρ₃).tprod ρ₄) τ (fun y => Σ x, R₁₃ x × Σ z, R₂₄ z × S' x z y) :=
  (Tc hτ Z).pull (midSwap V₁ V₂ V₃ V₄) comm_midSwap

/-- **The 9-Γ**: the gauge matrix from `(12)(34)` to `(13)(24)`, over `D` of the target `u`. -/
noncomputable def nine (u : C) := gaugeMat (Ta hτ Z) (Tb hτ Z) u

/-- The couplings of `(12)(34)`. -/
lemma Ta_b (u x z : C) (r : R₁₂ x) (s : R₃₄ z) (t : S x z u) (v : X u) :
    (Ta hτ Z).b u ⟨x, r, z, s, t⟩ v = (TensorProduct.assoc ℂ (V₁ ⊗[ℂ] V₂) V₃ V₄).symm
      (TensorProduct.map (Z.A₁₂.b x r) (Z.A₃₄.b z s) ((Z.B x z).b u t v)) := by
  change (TensorProduct.assoc ℂ (V₁ ⊗[ℂ] V₂) V₃ V₄).symm (((Z.A₁₂.b x r).rTensor (V₃ ⊗[ℂ] V₄))
    (((Z.A₃₄.b z s).lTensor (X x)) ((Z.B x z).b u t v))) = _
  rw [← LinearMap.comp_apply (LinearMap.rTensor _ _), LinearMap.rTensor_comp_lTensor]

/-- The couplings of `(13)(24)`. -/
lemma Tb_a (u x z : C) (r : R₁₃ x) (s : R₂₄ z) (t : S' x z u) (w : ((V₁ ⊗[ℂ] V₂) ⊗[ℂ] V₃) ⊗[ℂ] V₄) :
    (Tb hτ Z).a u ⟨x, r, z, s, t⟩ w = (Z.B' x z).a u t (TensorProduct.map (Z.A₁₃.a x r) (Z.A₂₄.a z s)
      (TensorProduct.assoc ℂ (V₁ ⊗[ℂ] V₃) V₂ V₄ (midSwap V₁ V₂ V₃ V₄ w))) := by
  change (Z.B' x z).a u t (((Z.A₂₄.a z s).lTensor (X x)) (((Z.A₁₃.a x r).rTensor (V₂ ⊗[ℂ] V₄))
    (TensorProduct.assoc ℂ (V₁ ⊗[ℂ] V₃) V₂ V₄ (midSwap V₁ V₂ V₃ V₄ w)))) = _
  rw [← LinearMap.comp_apply (LinearMap.lTensor _ _), LinearMap.lTensor_comp_rTensor]

/-- **The entry of the 9-Γ**: couple `(12)` and `(34)` back to `u`, exchange `2` and `3`, project onto `(13)(24)`. -/
theorem nine_apply (u : C) (x z x' z' : C) (r : R₁₂ x) (s : R₃₄ z) (t : S x z u) (r' : R₁₃ x') (s' : R₂₄ z')
    (t' : S' x' z' u) (v : X u) :
    (nine hτ Z u ⟨x', r', z', s', t'⟩ ⟨x, r, z, s, t⟩).1 v = (Z.B' x' z').a u t'
      (TensorProduct.map (Z.A₁₃.a x' r') (Z.A₂₄.a z' s') (TensorProduct.assoc ℂ (V₁ ⊗[ℂ] V₃) V₂ V₄
        (midSwap V₁ V₂ V₃ V₄ ((TensorProduct.assoc ℂ (V₁ ⊗[ℂ] V₂) V₃ V₄).symm
          (TensorProduct.map (Z.A₁₂.b x r) (Z.A₃₄.b z s) ((Z.B x z).b u t v)))))) := by
  rw [nine, gaugeMat_apply, Ta_b, Tb_a]

/-- **The 9-Γ is invertible**: its inverse is the gauge matrix back. -/
theorem nine_inv (u : C) : nine hτ Z u * gaugeMat (Tb hτ Z) (Ta hτ Z) u = 1 ∧
    gaugeMat (Tb hτ Z) (Ta hτ Z) u * nine hτ Z u = 1 :=
  ⟨(any_convention (Tb hτ Z) (Ta hτ Z) hτ u).2.2, (any_convention (Tb hτ Z) (Ta hτ Z) hτ u).2.1⟩

/-- **In other conventions** `Z'` the 9-Γ is `G' · nine · G`, with the gauge matrices of the two trees. -/
theorem nine_gauge {R₁₂' R₃₄' R₁₃' R₂₄' : C → Type*}
    [∀ x, Fintype (R₁₂' x)] [∀ x, DecidableEq (R₁₂' x)] [∀ x, Fintype (R₃₄' x)] [∀ x, DecidableEq (R₃₄' x)]
    [∀ x, Fintype (R₁₃' x)] [∀ x, DecidableEq (R₁₃' x)] [∀ x, Fintype (R₂₄' x)] [∀ x, DecidableEq (R₂₄' x)]
    [Fintype (Σ x, R₁₂' x)] [Fintype (Σ x, R₃₄' x)] [Fintype (Σ x, R₁₃' x)] [Fintype (Σ x, R₂₄' x)]
    {T T' : C → C → C → Type*} [∀ x z y, Fintype (T x z y)] [∀ x z y, DecidableEq (T x z y)]
    [∀ x z y, Fintype (T' x z y)] [∀ x z y, DecidableEq (T' x z y)]
    [∀ x z, Fintype (Σ y, T x z y)] [∀ x z, Fintype (Σ y, T' x z y)]
    (Z' : Data9 τ ρ₁ ρ₂ ρ₃ ρ₄ R₁₂' R₃₄' R₁₃' R₂₄' T T') (u : C) :
    nine hτ Z' u = gaugeMat (Tb hτ Z) (Tb hτ Z') u * nine hτ Z u * gaugeMat (Ta hτ Z') (Ta hτ Z) u := by
  rw [nine, nine, Matrix.mul_assoc, ← gaugeMat_trans hτ (Ta hτ Z') (Ta hτ Z) (Tb hτ Z),
    ← gaugeMat_trans hτ (Ta hτ Z') (Tb hτ Z) (Tb hτ Z')]

end Nine

end Corep

namespace Sys

open Corep

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} [DecidableEq C] {X : C → Type*}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {L : C → C → C → Type*} [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)]
variable [∀ x y, Fintype (Σ z, L x y z)] (S : Sys τ L)

/-- **For `Sys` the entries of the 9-Γ are real numbers.** -/
theorem nine_real {V₁ V₂ V₃ V₄ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    [AddCommGroup V₃] [Module ℂ V₃] [AddCommGroup V₄] [Module ℂ V₄]
    {ρ₁ : Cor anti V₁} {ρ₂ : Cor anti V₂} {ρ₃ : Cor anti V₃} {ρ₄ : Cor anti V₄}
    {R₁₂ R₃₄ R₁₃ R₂₄ : C → Type*}
    [∀ x, Fintype (R₁₂ x)] [∀ x, DecidableEq (R₁₂ x)] [∀ x, Fintype (R₃₄ x)] [∀ x, DecidableEq (R₃₄ x)]
    [∀ x, Fintype (R₁₃ x)] [∀ x, DecidableEq (R₁₃ x)] [∀ x, Fintype (R₂₄ x)] [∀ x, DecidableEq (R₂₄ x)]
    [Fintype (Σ x, R₁₂ x)] [Fintype (Σ x, R₃₄ x)] [Fintype (Σ x, R₁₃ x)] [Fintype (Σ x, R₂₄ x)]
    (Z : Data9 τ ρ₁ ρ₂ ρ₃ ρ₄ R₁₂ R₃₄ R₁₃ R₂₄ L L) (u : C) (i j) :
    ∃ c : ℝ, ∀ v, (nine S.distinct Z u i j).1 v = (c : ℂ) • v :=
  S.real (nine S.distinct Z u i j).2

end Sys
