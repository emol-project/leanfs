import LeanFS.CatCor
import LeanFS.ThreeJm
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Transport
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The category of corepresentations is symmetric monoidal (stage K2)

For a grading `anti` (`IsGrading anti`, so that the trivial corepresentation `triv` exists), `CorCat anti` is a
**symmetric monoidal, `ℝ`-linear** category:
* `⊗` is the tensor product over `ℂ` of corepresentations (`Cor.tprod`; time reversal acts as antilinear ⊗
  antilinear), the unit is `ℂ` with complex conjugation for the antilinear elements (`triv`);
* the associator, the unitors and the braiding are `TensorProduct.assoc`, `lid`, `rid`, `comm`
  (`lin_associator_hom`, `lin_leftUnitor_hom`, `lin_rightUnitor_hom`, `lin_braiding_hom`).

The structure is induced from `ModuleCat ℂ` along the faithful functor `forget₂C` (`Monoidal.induced`), so the
pentagon and the triangle are those of complex vector spaces, and `forget₂C` is monoidal (`μ` the identity). The
spaces are in `Type` (the unit of `ModuleCat ℂ` is `ℂ`).

* `isoOfEquiv` : an isomorphism from a complex linear equivalence that commutes with the group.
* `comm_lid`, `comm_rid`, `comm_tmap`, `comm_braid` : the structure maps intertwine.
* `MonoidalPreadditive`, **`MonoidalLinear ℝ`**, **`SymmetricCategory`** instances.
-/

open CategoryTheory MonoidalCategory TensorProduct

namespace Corep

variable {G : Type*} [Group G] {anti : G → Bool}
variable {E F E' F' : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
variable [AddCommGroup E'] [Module ℂ E'] [AddCommGroup F'] [Module ℂ F']

/-! ### The structure maps intertwine -/

lemma comm_lid (h : IsGrading anti) (ρ : Cor anti E) :
    Comm ((triv h).tprod ρ) ρ (TensorProduct.lid ℂ E).toLinearMap :=
  comm_of_tmul fun g c v => by
    rw [LinearEquiv.coe_coe, TensorProduct.lid_tmul, TensorProduct.lid_tmul, ρ.semilinear, ← cj_eq]
    rfl

lemma comm_rid (h : IsGrading anti) (ρ : Cor anti E) :
    Comm (ρ.tprod (triv h)) ρ (TensorProduct.rid ℂ E).toLinearMap :=
  comm_of_tmul fun g v c => by
    rw [LinearEquiv.coe_coe, TensorProduct.rid_tmul, TensorProduct.rid_tmul, ρ.semilinear, ← cj_eq]
    rfl

lemma comm_tmap {ρ : Cor anti E} {σ : Cor anti F} {ρ' : Cor anti E'} {σ' : Cor anti F'}
    {f : E →ₗ[ℂ] E'} {g : F →ₗ[ℂ] F'} (hf : Comm ρ ρ' f) (hg : Comm σ σ' g) :
    Comm (ρ.tprod σ) (ρ'.tprod σ') (TensorProduct.map f g) :=
  comm_of_tmul fun k v w => by rw [map_tmul, map_tmul, tprod_tmul, hf, hg]

lemma comm_braid (ρ : Cor anti E) (σ : Cor anti F) :
    Comm (ρ.tprod σ) (σ.tprod ρ) (TensorProduct.comm ℂ E F).toLinearMap :=
  comm_of_tmul fun g v w => by
    simp only [LinearEquiv.coe_coe, TensorProduct.comm_tmul, tprod_tmul]

namespace CorCat

/-- An isomorphism from a complex linear equivalence that commutes with the group. -/
def isoOfEquiv {X Y : CorCat.{u} anti} (e : X.V ≃ₗ[ℂ] Y.V) (he : Comm X.ρ Y.ρ e.toLinearMap) : X ≅ Y where
  hom := mk' e.toLinearMap he
  inv := mk' e.symm.toLinearMap (Comm.symm he)
  hom_inv_id := by ext v; exact e.symm_apply_apply v
  inv_hom_id := by ext w; exact e.apply_symm_apply w

@[simp] lemma lin_isoOfEquiv_hom {X Y : CorCat.{u} anti} (e : X.V ≃ₗ[ℂ] Y.V)
    (he : Comm X.ρ Y.ρ e.toLinearMap) : lin (isoOfEquiv e he).hom = e.toLinearMap := rfl
@[simp] lemma lin_isoOfEquiv_inv {X Y : CorCat.{u} anti} (e : X.V ≃ₗ[ℂ] Y.V)
    (he : Comm X.ρ Y.ρ e.toLinearMap) : lin (isoOfEquiv e he).inv = e.symm.toLinearMap := rfl

variable [hg : Fact (IsGrading anti)]

/-- The tensor product of two objects. -/
noncomputable def tensorObj' (X Y : CorCat.{0} anti) : CorCat.{0} anti := ⟨X.V ⊗[ℂ] Y.V, X.ρ.tprod Y.ρ⟩

/-- The unit: `ℂ`, with complex conjugation for the antilinear elements. -/
noncomputable def unitObj : CorCat.{0} anti := of (triv hg.out)

noncomputable instance : MonoidalCategoryStruct (CorCat.{0} anti) where
  tensorObj := tensorObj'
  whiskerLeft X _ _ f := mk' ((lin f).lTensor X.V) (comm_lTensor X.ρ (lin_comm f))
  whiskerRight f Y := mk' ((lin f).rTensor Y.V) (comm_rTensor Y.ρ (lin_comm f))
  tensorHom f g := mk' (TensorProduct.map (lin f) (lin g)) (comm_tmap (lin_comm f) (lin_comm g))
  tensorUnit := unitObj
  associator X Y Z := isoOfEquiv (TensorProduct.assoc ℂ X.V Y.V Z.V) (comm_assoc X.ρ Y.ρ Z.ρ)
  leftUnitor X := isoOfEquiv (TensorProduct.lid ℂ X.V) (comm_lid hg.out X.ρ)
  rightUnitor X := isoOfEquiv (TensorProduct.rid ℂ X.V) (comm_rid hg.out X.ρ)

variable {X Y Z X' Y' : CorCat.{0} anti}

@[simp] lemma tensor_V (X Y : CorCat.{0} anti) : (X ⊗ Y).V = (X.V ⊗[ℂ] Y.V) := rfl
lemma tensor_ρ (X Y : CorCat.{0} anti) : (X ⊗ Y).ρ = X.ρ.tprod Y.ρ := rfl
@[simp] lemma unit_V : (𝟙_ (CorCat.{0} anti)).V = ℂ := rfl
lemma unit_ρ : (𝟙_ (CorCat.{0} anti)).ρ = triv hg.out := rfl

@[simp] lemma lin_whiskerLeft (X : CorCat.{0} anti) (f : Y ⟶ Z) : lin (X ◁ f) = (lin f).lTensor X.V := rfl
@[simp] lemma lin_whiskerRight (f : Y ⟶ Z) (X : CorCat.{0} anti) : lin (f ▷ X) = (lin f).rTensor X.V := rfl
@[simp] lemma lin_tensorHom (f : X ⟶ Y) (g : X' ⟶ Y') : lin (f ⊗ₘ g) = TensorProduct.map (lin f) (lin g) := rfl
@[simp] lemma lin_associator_hom (X Y Z : CorCat.{0} anti) :
    lin (α_ X Y Z).hom = (TensorProduct.assoc ℂ X.V Y.V Z.V).toLinearMap := rfl
@[simp] lemma lin_associator_inv (X Y Z : CorCat.{0} anti) :
    lin (α_ X Y Z).inv = (TensorProduct.assoc ℂ X.V Y.V Z.V).symm.toLinearMap := rfl
@[simp] lemma lin_leftUnitor_hom (X : CorCat.{0} anti) :
    lin (λ_ X).hom = (TensorProduct.lid ℂ X.V).toLinearMap := rfl
@[simp] lemma lin_rightUnitor_hom (X : CorCat.{0} anti) :
    lin (ρ_ X).hom = (TensorProduct.rid ℂ X.V).toLinearMap := rfl

/-- The data that induce the monoidal structure from `ModuleCat ℂ`. -/
noncomputable def inducingData : Monoidal.InducingFunctorData (forget₂C (anti := anti)) where
  μIso _ _ := Iso.refl _
  whiskerLeft_eq _ _ _ _ := ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)
  whiskerRight_eq _ _ := ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)
  tensorHom_eq _ _ := ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)
  εIso := Iso.refl _
  associator_eq _ _ _ := ModuleCat.hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
  leftUnitor_eq _ := ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)
  rightUnitor_eq _ := ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)

/-- **The monoidal structure**, induced from complex vector spaces. -/
noncomputable instance : MonoidalCategory (CorCat.{0} anti) :=
  Monoidal.induced forget₂C inducingData

/-- `forget₂C` is monoidal. -/
noncomputable instance : (forget₂C (anti := anti)).Monoidal :=
  Monoidal.fromInducedMonoidal forget₂C inducingData

instance : MonoidalPreadditive (CorCat.{0} anti) where
  whiskerLeft_zero := by intros; ext1; exact LinearMap.lTensor_zero _
  zero_whiskerRight := by intros; ext1; exact LinearMap.rTensor_zero _
  whiskerLeft_add := by intros; ext1; exact LinearMap.lTensor_add _ _ _
  add_whiskerRight := by intros; ext1; exact LinearMap.rTensor_add _ _ _

/-- **The tensor product is `ℝ`-bilinear.** -/
instance : MonoidalLinear ℝ (CorCat.{0} anti) where
  whiskerLeft_smul X _ _ r f := hom_ext (TensorProduct.ext' fun a b => by
    change a ⊗ₜ[ℂ] ((r : ℂ) • lin f b) = (r : ℂ) • (a ⊗ₜ[ℂ] lin f b)
    rw [tmul_smul])
  smul_whiskerRight r _ _ f X := hom_ext (TensorProduct.ext' fun a b => by
    change ((r : ℂ) • lin f a) ⊗ₜ[ℂ] b = (r : ℂ) • (lin f a ⊗ₜ[ℂ] b)
    rw [smul_tmul'])

/-- The braiding: exchange of the factors. -/
noncomputable def braidIso (X Y : CorCat.{0} anti) : X ⊗ Y ≅ Y ⊗ X :=
  isoOfEquiv (TensorProduct.comm ℂ X.V Y.V) (comm_braid X.ρ Y.ρ)

/-- **The braiding**, induced from complex vector spaces. -/
noncomputable instance : BraidedCategory (CorCat.{0} anti) :=
  BraidedCategory.ofFaithful forget₂C braidIso fun _ _ =>
    ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)

@[simp] lemma lin_braiding_hom (X Y : CorCat.{0} anti) :
    lin (β_ X Y).hom = (TensorProduct.comm ℂ X.V Y.V).toLinearMap := rfl

/-- **The category of corepresentations is symmetric monoidal.** -/
noncomputable instance : SymmetricCategory (CorCat.{0} anti) where
  symmetry _ _ := hom_ext (TensorProduct.ext' fun _ _ => rfl)

end CorCat

end Corep
