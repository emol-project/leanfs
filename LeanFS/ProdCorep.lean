import LeanFS.LinGroup
import LeanFS.LS

/-!
# Two groups with one time reversal: spatial group × spin (stage 154, F1)

The symmetry of nonrelativistic CSFs is a spatial group `G₀` and the spin group `H₀ = SU(2)` with **one** time
reversal acting on both. `Corep.Pr G₀ H₀ = G₀ × H₀ × Z₄` (`T` the generator of `Z₄`) has the projections `pr₁`,
`pr₂` onto the two groups with time reversal `G₀ × Z₄` and `H₀ × Z₄`, the form of `Cor.ofLinT` and `Su2Corep.Gr`.

* `Cor.outer ρ σ` : **the outer product** `ρ ⊠ σ` on `E ⊗[ℂ] F`: `(g, h, Tᵏ)` acts as `ρ (g, Tᵏ) ⊗ σ (h, Tᵏ)`, so
  time reversal acts as antilinear ⊗ antilinear (`outer_tmul`); `G₀` acts on the left factor only, `H₀` on the
  right (`outer_inl`, `outer_inr`).
* `outer_tr_sq` : `T²` of the product is the product of the `T²` (a spatial `T² = 1` with a spin `T² = -1` gives
  `-1`).
* `comm_outer`, `Hom.outer` : tensor products of intertwiners intertwine the outer products.
* `comm_mid` : **coupling commutes with the outer product**: the exchange `(E ⊗ F) ⊗ (E' ⊗ F') → (E ⊗ E') ⊗ (F ⊗ F')`
  intertwines `(ρ ⊠ σ) ⊗ (ρ' ⊠ σ')` with `(ρ ⊗ ρ') ⊠ (σ ⊗ σ')`, so couplings of the factors give couplings of the
  product.
* `LS.term_outer` : the `LS` terms are the outer products of two spins.
-/

open ComplexConjugate TensorProduct

namespace Corep

/-- `(g, h, power of T)`: two groups with one time reversal. -/
abbrev Pr (G₀ H₀ : Type*) [Group G₀] [Group H₀] := G₀ × H₀ × Multiplicative (ZMod 4)

variable {G₀ H₀ : Type*} [Group G₀] [Group H₀]

/-- The first group with time reversal. -/
def pr₁ : Pr G₀ H₀ →* G₀ × Multiplicative (ZMod 4) :=
  (MonoidHom.fst _ _).prod ((MonoidHom.snd _ _).comp (MonoidHom.snd _ _))

/-- The second group with time reversal. -/
def pr₂ : Pr G₀ H₀ →* H₀ × Multiplicative (ZMod 4) := MonoidHom.snd _ _

/-- Odd powers of `T` are antilinear; the same seen through either factor. -/
def antiPr (g : Pr G₀ H₀) : Bool := antiT (pr₂ g)

lemma antiPr_pr₁ (g : Pr G₀ H₀) : antiT (pr₁ g) = antiPr g := rfl

theorem gradingPr : IsGrading (antiPr (G₀ := G₀) (H₀ := H₀)) := fun g h => by
  rw [antiPr, map_mul]; exact gradingT _ _

/-- `G₀` inside the product. -/
def inl (g : G₀) : Pr G₀ H₀ := (g, 1, 1)

/-- `H₀` inside the product. -/
def inr (h : H₀) : Pr G₀ H₀ := (1, h, 1)

/-- Time reversal. -/
def trP : Pr G₀ H₀ := (1, 1, Multiplicative.ofAdd 1)

variable {E F E' F' : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  [AddCommGroup E'] [Module ℂ E'] [AddCommGroup F'] [Module ℂ F']

/-- **The outer product** `ρ ⊠ σ`: both corepresentations pulled back to the product, then tensored. -/
noncomputable def Cor.outer (ρ : Cor (antiT (G₀ := G₀)) E) (σ : Cor (antiT (G₀ := H₀)) F) :
    Cor (antiPr (G₀ := G₀) (H₀ := H₀)) (E ⊗[ℂ] F) :=
  (LS.pull pr₁ antiPr_pr₁ ρ).tprod (LS.pull pr₂ (fun _ => rfl) σ)

lemma outer_tmul (ρ : Cor (antiT (G₀ := G₀)) E) (σ : Cor (antiT (G₀ := H₀)) F) (g : Pr G₀ H₀) (v : E) (w : F) :
    (ρ.outer σ).op g (v ⊗ₜ w) = ρ.op (pr₁ g) v ⊗ₜ σ.op (pr₂ g) w :=
  tprod_tmul _ _ g v w

lemma outer_inl (ρ : Cor (antiT (G₀ := G₀)) E) (σ : Cor (antiT (G₀ := H₀)) F) (g : G₀) (v : E) (w : F) :
    (ρ.outer σ).op (inl g) (v ⊗ₜ w) = ρ.op (g, 1) v ⊗ₜ w := by
  rw [outer_tmul]
  have : pr₂ (inl g : Pr G₀ H₀) = 1 := rfl
  rw [this, map_one]; rfl

lemma outer_inr (ρ : Cor (antiT (G₀ := G₀)) E) (σ : Cor (antiT (G₀ := H₀)) F) (h : H₀) (v : E) (w : F) :
    (ρ.outer σ).op (inr h) (v ⊗ₜ w) = v ⊗ₜ σ.op (h, 1) w := by
  rw [outer_tmul]
  have : pr₁ (inr h : Pr G₀ H₀) = 1 := rfl
  rw [this, map_one]; rfl

/-- **`T²` of the outer product** is the product of the two `T²`. -/
theorem outer_tr_sq (ρ : Cor (antiT (G₀ := G₀)) E) (σ : Cor (antiT (G₀ := H₀)) F) (c₁ c₂ : ℂ)
    (h₁ : ∀ v, ρ.op (1, Multiplicative.ofAdd 1) (ρ.op (1, Multiplicative.ofAdd 1) v) = c₁ • v)
    (h₂ : ∀ w, σ.op (1, Multiplicative.ofAdd 1) (σ.op (1, Multiplicative.ofAdd 1) w) = c₂ • w)
    (x : E ⊗[ℂ] F) : (ρ.outer σ).op trP ((ρ.outer σ).op trP x) = (c₁ * c₂) • x := by
  induction x using TensorProduct.inductionOn with
  | tmul v w =>
    rw [outer_tmul, outer_tmul]
    change ρ.op (1, Multiplicative.ofAdd 1) (ρ.op (1, Multiplicative.ofAdd 1) v) ⊗ₜ
      σ.op (1, Multiplicative.ofAdd 1) (σ.op (1, Multiplicative.ofAdd 1) w) = _
    rw [h₁, h₂, smul_tmul_smul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, smul_add]

variable {ρ : Cor (antiT (G₀ := G₀)) E} {σ : Cor (antiT (G₀ := H₀)) F}
  {ρ' : Cor (antiT (G₀ := G₀)) E'} {σ' : Cor (antiT (G₀ := H₀)) F'}

/-- Tensor products of intertwiners intertwine the outer products. -/
theorem comm_outer {f : E →ₗ[ℂ] E'} {k : F →ₗ[ℂ] F'} (hf : Comm ρ ρ' f) (hk : Comm σ σ' k) :
    Comm (ρ.outer σ) (ρ'.outer σ') (TensorProduct.map f k) := by
  intro g t
  induction t using TensorProduct.inductionOn with
  | tmul v w => rw [outer_tmul, map_tmul, map_tmul, outer_tmul, hf, hk]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- The product of two intertwiners. -/
noncomputable def Hom.outer (f : Hom ρ ρ') (k : Hom σ σ') : Hom (ρ.outer σ) (ρ'.outer σ') :=
  ⟨TensorProduct.map f.1 k.1, comm_outer f.2 k.2⟩

lemma Hom.outer_tmul (f : Hom ρ ρ') (k : Hom σ σ') (v : E) (w : F) :
    (Hom.outer f k).1 (v ⊗ₜ w) = f.1 v ⊗ₜ k.1 w := rfl

/-- **Coupling commutes with the outer product**: the middle exchange intertwines `(ρ ⊠ σ) ⊗ (ρ' ⊠ σ')` with
`(ρ ⊗ ρ') ⊠ (σ ⊗ σ')`. -/
theorem comm_mid (ρ : Cor (antiT (G₀ := G₀)) E) (σ : Cor (antiT (G₀ := H₀)) F)
    (ρ' : Cor (antiT (G₀ := G₀)) E') (σ' : Cor (antiT (G₀ := H₀)) F') :
    Comm ((ρ.outer σ).tprod (ρ'.outer σ')) ((ρ.tprod ρ').outer (σ.tprod σ'))
      (TensorProduct.tensorTensorTensorComm ℂ E F E' F').toLinearMap := by
  refine comm_of_tmul fun g x y => ?_
  induction x using TensorProduct.inductionOn with
  | tmul v w =>
    induction y using TensorProduct.inductionOn with
    | tmul v' w' =>
      simp only [outer_tmul, LinearEquiv.coe_coe, tensorTensorTensorComm_tmul, tprod_tmul]
    | add y₁ y₂ h₁ h₂ => simp only [map_add, tmul_add, h₁, h₂]
  | add x₁ x₂ h₁ h₂ => simp only [map_add, add_tmul, h₁, h₂]

/-- The middle exchange as an isomorphism of corepresentations. -/
noncomputable def Hom.mid (ρ : Cor (antiT (G₀ := G₀)) E) (σ : Cor (antiT (G₀ := H₀)) F)
    (ρ' : Cor (antiT (G₀ := G₀)) E') (σ' : Cor (antiT (G₀ := H₀)) F') :
    Hom ((ρ.outer σ).tprod (ρ'.outer σ')) ((ρ.tprod ρ').outer (σ.tprod σ')) :=
  ⟨(TensorProduct.tensorTensorTensorComm ℂ E F E' F').toLinearMap, comm_mid ρ σ ρ' σ'⟩

/-- Its inverse intertwines as well. -/
theorem comm_mid_symm (ρ : Cor (antiT (G₀ := G₀)) E) (σ : Cor (antiT (G₀ := H₀)) F)
    (ρ' : Cor (antiT (G₀ := G₀)) E') (σ' : Cor (antiT (G₀ := H₀)) F') :
    Comm ((ρ.tprod ρ').outer (σ.tprod σ')) ((ρ.outer σ).tprod (ρ'.outer σ'))
      (TensorProduct.tensorTensorTensorComm ℂ E F E' F').symm.toLinearMap :=
  Comm.symm (comm_mid ρ σ ρ' σ')

end Corep

namespace LS

open Corep

/-- The `LS` terms are the outer products of two spins. -/
theorem term_outer (l s : ℕ) : term l s = (Su2Corep.spin l).outer (Su2Corep.spin s) := rfl

end LS
