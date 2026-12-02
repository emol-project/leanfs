import LeanFS.CorepSixJ
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Simple
import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# The category of corepresentations (stage K1)

The corepresentations of a group with time reversal (`Cor anti E`, finite-dimensional) form a category
`CorCat anti`: morphisms are the complex linear maps that commute with all elements (`Corep.Hom`). Only real
multiples of a morphism are morphisms, so the category is **`ℝ`-linear**, not `ℂ`-linear.

* `CorCat.of`, `CorCat.mk'`, `CorCat.lin` : objects and morphisms from and to the language of `Corep`.
* `forget₂C` : the faithful functor to `ModuleCat ℂ` (used for the monoidal structure in `CatMon`).
* `isIso_iff` : **isomorphisms are the bijective intertwiners**; `mono_iff_injective` : monomorphisms are the
  injective ones (through the kernel as a sub-corepresentation `Cor.sub`).
* **`simple_iff`** : **simple objects are the irreducible corepresentations**; `distinct_iff` : `Distinct` is
  "simple and pairwise non-isomorphic".
* `schur'` : a morphism of simple objects is zero or an isomorphism.
* **`endEquiv`** : `End X ≃ₐ[ℝ] endo X.ρ`; for simple `X` it is a division ring (`endDivisionRing`) of real dimension
  1, 2 or 4 (**`end_finrank`**): the Homs of the category are modules over `D = ℝ, ℂ, ℍ`.
-/

open CategoryTheory

universe u

namespace Corep

variable {G : Type*} [Group G] {anti : G → Bool}
variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-! ### Sub-corepresentations -/

/-- The restriction of a corepresentation to an invariant subspace. -/
def Cor.sub (ρ : Cor anti E) (p : Submodule ℂ E) (hp : ∀ g, ∀ v ∈ p, ρ.op g v ∈ p) : Cor anti p where
  op :=
    { toFun := fun g =>
        { toFun := fun v => ⟨ρ.op g v, hp g v v.2⟩
          map_add' := fun v w => Subtype.ext (map_add (ρ.op g) (v : E) w)
          map_smul' := fun c v => Subtype.ext (by
            change ρ.op g ((c : ℝ) • (v : E)) = c • ρ.op g v
            exact map_smul (ρ.op g) c (v : E)) }
      map_one' := LinearMap.ext fun v => Subtype.ext (by
        change ρ.op 1 v = v
        rw [map_one]; rfl)
      map_mul' := fun g h => LinearMap.ext fun v => Subtype.ext (by
        change ρ.op (g * h) v = ρ.op g (ρ.op h v)
        rw [map_mul]; rfl) }
  semilinear g c v := Subtype.ext (by
    change ρ.op g (c • (v : E)) = _
    rw [ρ.semilinear]
    split_ifs <;> rfl)

lemma Cor.sub_comm (ρ : Cor anti E) (p : Submodule ℂ E) (hp : ∀ g, ∀ v ∈ p, ρ.op g v ∈ p) :
    Comm (ρ.sub p hp) ρ p.subtype := fun _ _ => rfl

/-! ### The category -/

/-- An object: a finite-dimensional complex space with a corepresentation. -/
structure CorCat (anti : G → Bool) : Type _ where
  /-- The underlying space. -/
  V : Type u
  [acg : AddCommGroup V]
  [mod : Module ℂ V]
  [fin : FiniteDimensional ℂ V]
  /-- The corepresentation. -/
  ρ : Cor anti V

attribute [instance] CorCat.acg CorCat.mod CorCat.fin

namespace CorCat

instance : Category.{u} (CorCat.{u} anti) where
  Hom X Y := Corep.Hom X.ρ Y.ρ
  id X := ⟨LinearMap.id, Comm.id⟩
  comp f g := ⟨g.1 ∘ₗ f.1, Comm.comp g.2 f.2⟩

variable {X Y Z : CorCat.{u} anti}

/-- The underlying linear map of a morphism. -/
def lin (f : X ⟶ Y) : X.V →ₗ[ℂ] Y.V := (f : Corep.Hom X.ρ Y.ρ).1

lemma lin_comm (f : X ⟶ Y) : Comm X.ρ Y.ρ (lin f) := (f : Corep.Hom X.ρ Y.ρ).2

/-- A morphism from an intertwiner. -/
def mk' (f : X.V →ₗ[ℂ] Y.V) (hf : Comm X.ρ Y.ρ f) : X ⟶ Y := (⟨f, hf⟩ : Corep.Hom X.ρ Y.ρ)

@[simp] lemma lin_mk' (f : X.V →ₗ[ℂ] Y.V) (hf : Comm X.ρ Y.ρ f) : lin (mk' f hf) = f := rfl

@[ext] lemma hom_ext {f g : X ⟶ Y} (h : lin f = lin g) : f = g := Subtype.ext h

@[simp] lemma lin_comp (f : X ⟶ Y) (g : Y ⟶ Z) : lin (f ≫ g) = lin g ∘ₗ lin f := rfl
@[simp] lemma lin_id (X : CorCat.{u} anti) : lin (𝟙 X) = LinearMap.id := rfl

lemma lin_comp_apply (f : X ⟶ Y) (g : Y ⟶ Z) (v : X.V) : lin (f ≫ g) v = lin g (lin f v) := rfl

instance : Preadditive (CorCat.{u} anti) where
  homGroup X Y := inferInstanceAs (AddCommGroup (Corep.Hom X.ρ Y.ρ))
  add_comp _ _ _ _ _ _ := Subtype.ext (LinearMap.comp_add _ _ _)
  comp_add _ _ _ _ _ _ := Subtype.ext (LinearMap.add_comp _ _ _)

@[simp] lemma lin_add (f g : X ⟶ Y) : lin (f + g) = lin f + lin g := rfl
@[simp] lemma lin_zero : lin (0 : X ⟶ Y) = 0 := rfl
@[simp] lemma lin_neg (f : X ⟶ Y) : lin (-f) = -lin f := rfl

instance : Linear ℝ (CorCat.{u} anti) where
  homModule X Y := inferInstanceAs (Module ℝ (Corep.Hom X.ρ Y.ρ))
  smul_comp _ _ _ r f g := Subtype.ext (LinearMap.ext fun v => by
    change lin g ((r : ℂ) • lin f v) = (r : ℂ) • lin g (lin f v)
    rw [map_smul])
  comp_smul _ _ _ _ _ _ := Subtype.ext (LinearMap.ext fun v => rfl)

@[simp] lemma lin_smul (r : ℝ) (f : X ⟶ Y) : lin (r • f) = r • lin f := rfl

/-- The real space of morphisms is the real space of intertwiners `Corep.Hom`. -/
def homEquiv (X Y : CorCat.{u} anti) : (X ⟶ Y) ≃ₗ[ℝ] Corep.Hom X.ρ Y.ρ := LinearEquiv.refl ℝ _

/-- The object of a finite-dimensional corepresentation. -/
def of {E : Type u} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] (ρ : Cor anti E) :
    CorCat.{u} anti := ⟨E, ρ⟩

@[simp] lemma of_V {E : Type u} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] (ρ : Cor anti E) :
    (of ρ).V = E := rfl

/-! ### The forgetful functor -/

/-- The faithful functor to complex vector spaces. -/
noncomputable def forget₂C : CorCat.{u} anti ⥤ ModuleCat.{u} ℂ where
  obj X := ModuleCat.of ℂ X.V
  map f := ModuleCat.ofHom (lin f)

@[simp] lemma forget₂C_map (f : X ⟶ Y) : (forget₂C.map f).hom = lin f := rfl

instance : (forget₂C (anti := anti)).Faithful where
  map_injective {_ _} _ _ h := hom_ext (congrArg ModuleCat.Hom.hom h)

/-! ### Isomorphisms and monomorphisms -/

/-- **Isomorphisms are the bijective intertwiners.** -/
theorem isIso_iff (f : X ⟶ Y) : IsIso f ↔ Function.Bijective (lin f) := by
  constructor
  · rintro ⟨g, h1, h2⟩
    refine Function.bijective_iff_has_inverse.mpr ⟨lin g, fun v => ?_, fun w => ?_⟩
    · exact LinearMap.congr_fun (congrArg lin h1) v
    · exact LinearMap.congr_fun (congrArg lin h2) w
  · intro hb
    let e := LinearEquiv.ofBijective (lin f) hb
    have he : Comm X.ρ Y.ρ e.toLinearMap := lin_comm f
    refine ⟨⟨mk' e.symm.toLinearMap (Comm.symm he), ?_, ?_⟩⟩
    · ext v
      exact e.symm_apply_apply v
    · ext w
      exact e.apply_symm_apply w

/-- An isomorphism from a bijective intertwiner. -/
noncomputable def isoOfBijective (f : X ⟶ Y) (hb : Function.Bijective (lin f)) : X ≅ Y :=
  haveI := (isIso_iff f).mpr hb
  asIso f

lemma ker_inv (f : X ⟶ Y) : ∀ g, ∀ v ∈ LinearMap.ker (lin f), X.ρ.op g v ∈ LinearMap.ker (lin f) :=
  fun g v hv => by
    rw [LinearMap.mem_ker] at hv ⊢
    rw [lin_comm f, hv, map_zero]

/-- The kernel of a morphism, as an object. -/
def kerObj (f : X ⟶ Y) : CorCat.{u} anti := of (X.ρ.sub (LinearMap.ker (lin f)) (ker_inv f))

/-- The inclusion of the kernel. -/
def kerι (f : X ⟶ Y) : kerObj f ⟶ X :=
  mk' (LinearMap.ker (lin f)).subtype (Cor.sub_comm _ _ (ker_inv f))

/-- **Monomorphisms are the injective intertwiners.** -/
theorem mono_iff_injective (f : X ⟶ Y) : Mono f ↔ Function.Injective (lin f) := by
  constructor
  · intro hm
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have h0 : kerι f ≫ f = 0 ≫ f := by
      ext w
      rw [lin_comp_apply, lin_comp_apply, lin_zero, LinearMap.zero_apply, map_zero]
      exact LinearMap.mem_ker.mp w.2
    exact LinearMap.congr_fun (congrArg lin (hm.right_cancellation _ _ h0)) ⟨v, hv⟩
  · intro hi
    exact ⟨fun g h e => hom_ext (LinearMap.ext fun v => hi (LinearMap.congr_fun (congrArg lin e) v))⟩

/-! ### Simple objects -/

/-- The object of an invariant subspace and its inclusion. -/
def subObj (X : CorCat.{u} anti) (p : Submodule ℂ X.V) (hp : ∀ g, ∀ v ∈ p, X.ρ.op g v ∈ p) :
    CorCat.{u} anti := of (X.ρ.sub p hp)

/-- The inclusion of an invariant subspace. -/
def subι (X : CorCat.{u} anti) (p : Submodule ℂ X.V) (hp : ∀ g, ∀ v ∈ p, X.ρ.op g v ∈ p) :
    subObj X p hp ⟶ X := mk' p.subtype (Cor.sub_comm _ _ hp)

lemma lin_eq_zero_iff (f : X ⟶ Y) : f = 0 ↔ lin f = 0 :=
  ⟨fun h => h ▸ rfl, fun h => hom_ext h⟩

/-- **Simple objects are the irreducible corepresentations.** -/
theorem simple_iff (X : CorCat.{u} anti) : Simple X ↔ Irreducible X.ρ := by
  constructor
  · intro hs
    refine ⟨?_, fun p hp => ?_⟩
    · by_contra hn
      rw [not_nontrivial_iff_subsingleton] at hn
      apply id_ne_zero X
      ext v
      exact Subsingleton.elim _ _
    · by_cases hb : p = ⊥
      · exact Or.inl hb
      · right
        have hm : Mono (subι X p hp) := (mono_iff_injective _).mpr Subtype.val_injective
        have hne : subι X p hp ≠ 0 := by
          intro h0
          apply hb
          rw [Submodule.eq_bot_iff]
          intro v hv
          exact LinearMap.congr_fun (congrArg lin h0) ⟨v, hv⟩
        have hi := (Simple.mono_isIso_iff_nonzero (subι X p hp)).mpr hne
        rw [isIso_iff] at hi
        rw [eq_top_iff]
        intro w _
        obtain ⟨v, rfl⟩ := hi.2 w
        exact v.2
  · intro hX
    have := hX.1
    refine ⟨fun {Y} f hm => ?_⟩
    have hi := (mono_iff_injective f).mp hm
    rw [isIso_iff]
    constructor
    · intro hb h0
      obtain ⟨w, hw⟩ := exists_ne (0 : X.V)
      obtain ⟨v, rfl⟩ := hb.2 w
      exact hw (by rw [h0]; rfl)
    · intro hne
      refine ⟨hi, ?_⟩
      have hr := hX.2 (LinearMap.range (lin f)) (fun g w hw => by
        obtain ⟨v, rfl⟩ := hw
        exact ⟨Y.ρ.op g v, lin_comm f g v⟩)
      rcases hr with hr | hr
      · exact absurd (hom_ext (LinearMap.range_eq_bot.mp hr)) hne
      · exact LinearMap.range_eq_top.mp hr

/-- **Schur's lemma**: a morphism of simple objects is zero or an isomorphism. -/
theorem schur' [Simple X] [Simple Y] (f : X ⟶ Y) : f = 0 ∨ IsIso f := by
  rcases schur ((simple_iff X).mp ‹_›) ((simple_iff Y).mp ‹_›) (lin f) (lin_comm f) with h | h
  · exact Or.inl (hom_ext h)
  · exact Or.inr ((isIso_iff f).mpr h)

/-- **`Distinct`** is: simple, and pairwise not isomorphic. -/
theorem distinct_iff {C : Type*} (X : C → CorCat.{u} anti) :
    Distinct (fun x => (X x).ρ) ↔ (∀ x, Simple (X x)) ∧ ∀ x y, x ≠ y → IsEmpty (X x ≅ X y) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun x => (simple_iff _).mpr (h1 x), fun x y hxy => ⟨fun i => ?_⟩⟩
    exact h2 x y hxy (lin i.hom) (lin_comm i.hom) ((isIso_iff i.hom).mp inferInstance)
  · rintro ⟨h1, h2⟩
    refine ⟨fun x => (simple_iff _).mp (h1 x), fun x y hxy f hf hb => ?_⟩
    exact (h2 x y hxy).false (isoOfBijective (mk' f hf) hb)

/-! ### Endomorphisms: the division algebra `D` -/

/-- **`End X` is the algebra `endo X.ρ`** of self-intertwiners. -/
def endEquiv (X : CorCat.{u} anti) : End X ≃ₐ[ℝ] endo X.ρ where
  toFun f := ⟨lin f.asHom, lin_comm f.asHom⟩
  invFun d := .of (mk' d.1 d.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' r := Subtype.ext (LinearMap.ext fun v => by
    change (r : ℂ) • v = (algebraMap ℝ (Module.End ℂ X.V) r) v
    rw [Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self]
    rfl)

/-- For a simple object, `End X` is a division ring. -/
noncomputable abbrev endDivisionRing (X : CorCat.{u} anti) [Simple X] : DivisionRing (End X) :=
  haveI := ((simple_iff X).mp ‹_›).1
  DivisionRing.ofIsUnitOrEqZero fun f => by
    by_cases hf : f = 0
    · exact Or.inr hf
    · left
      have hne : f.asHom ≠ 0 := fun h => hf (End.ext h)
      rcases schur' f.asHom with h | h
      · exact absurd h hne
      · exact (isUnit_iff_isIso f).mpr h

/-- **Frobenius**: `End X` of a simple object has real dimension 1, 2 or 4 (`D = ℝ, ℂ, ℍ`). -/
theorem end_finrank (X : CorCat.{u} anti) [Simple X] :
    Module.finrank ℝ (End X) = 1 ∨ Module.finrank ℝ (End X) = 2 ∨ Module.finrank ℝ (End X) = 4 := by
  rw [(endEquiv X).toLinearEquiv.finrank_eq]
  exact endo_finrank ((simple_iff X).mp ‹_›)

end CorCat

end Corep
