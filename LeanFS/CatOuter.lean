import LeanFS.CatMon
import LeanFS.ProdHom

/-!
# The outer product as a bifunctor (stage K5)

Two groups with gradings `a₁`, `a₂` and a third group `K` with homomorphisms `p₁ : K →* G₁`, `p₂ : K →* G₂` that
respect the gradings (`a₁ (p₁ k) = a' k = a₂ (p₂ k)`). Pulling back along `p₁`, `p₂` and tensoring gives the
**outer product** `X ⊠ Y`. The two cases of this library:
* one time reversal for both factors: `K = Pr G₀ H₀`, `p₁ = pr₁`, `p₂ = pr₂` (`Cor.outer`, `outerT`);
* no antilinear elements: `K = G × H`, `p₁ = fst`, `p₂ = snd` (`outerLin`, for the Howe duality).

* `pullF` : pulling back along a homomorphism is a faithful, additive, `ℝ`-linear functor.
* **`outerF`** : `CorCat a₁ × CorCat a₂ ⥤ CorCat a'`, `(X, Y) ↦ X ⊠ Y`, on morphisms `f ⊗ g`;
  `outerF_map_add_left`, …, `outerF_map_smul_right` : **`ℝ`-bilinear**.
* `midIso`, **`midNatIso`** : the middle exchange `(X ⊠ Y) ⊗ (X' ⊠ Y') ≅ (X ⊗ X') ⊠ (Y ⊗ Y')`, natural in all four
  (from `comm_mid`); **`outerF.Monoidal`** : with it and `ℂ ≅ ℂ ⊗ ℂ`, `⊠` is a monoidal functor from the product
  monoidal category.
* With one time reversal (`outerT`): **`simple_outerT`** (simple ⊠ simple is simple when both factors are
  irreducible on the linear elements, `IrrLin`), **`end_outerT`** (`D = ℝ`: every endomorphism is a real
  multiple of the identity), **`distinct_outerT`** (products of two families of distinct
  channels are distinct, simple and pairwise non-isomorphic; the hypotheses of `distinct_outer`).
-/

open CategoryTheory MonoidalCategory TensorProduct

universe u v

namespace Corep

namespace CorCat

/-! ### Pulling back along a homomorphism -/

section Pull

variable {G K : Type*} [Group G] [Group K] {a : G → Bool} {a' : K → Bool} (f : K →* G) (hf : ∀ k, a (f k) = a' k)

lemma comm_pull {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F] {ρ : Cor a E}
    {σ : Cor a F} {L : E →ₗ[ℂ] F} (h : Comm ρ σ L) : Comm (LS.pull f hf ρ) (LS.pull f hf σ) L :=
  fun k v => h (f k) v

/-- **Pulling back** along a homomorphism of groups. -/
def pullF : CorCat.{u} a ⥤ CorCat.{u} a' where
  obj X := ⟨X.V, LS.pull f hf X.ρ⟩
  map {X Y} g := mk' (lin (X := X) (Y := Y) g) (comm_pull f hf (lin_comm (X := X) (Y := Y) g))
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] lemma lin_pullF_map {X Y : CorCat.{u} a} (g : X ⟶ Y) : lin ((pullF f hf).map g) = lin g := rfl

instance : (pullF.{u} f hf).Faithful where
  map_injective {X Y} _ _ h := hom_ext (congrArg (lin (X := (pullF f hf).obj X) (Y := (pullF f hf).obj Y)) h)

instance : (pullF.{u} f hf).Additive where
  map_add := rfl

instance : (pullF.{u} f hf).Linear ℝ where
  map_smul _ _ := rfl

end Pull

/-! ### The outer product -/

section Outer

variable {G₁ G₂ K : Type*} [Group G₁] [Group G₂] [Group K] {a₁ : G₁ → Bool} {a₂ : G₂ → Bool} {a' : K → Bool}
variable (p₁ : K →* G₁) (h₁ : ∀ k, a₁ (p₁ k) = a' k) (p₂ : K →* G₂) (h₂ : ∀ k, a₂ (p₂ k) = a' k)

/-- The outer product of two objects. -/
noncomputable def outerObj (X : CorCat.{0} a₁) (Y : CorCat.{0} a₂) : CorCat.{0} a' :=
  ⟨X.V ⊗[ℂ] Y.V, (LS.pull p₁ h₁ X.ρ).tprod (LS.pull p₂ h₂ Y.ρ)⟩

/-- **The outer product as a bifunctor.** -/
noncomputable def outerF : CorCat.{0} a₁ × CorCat.{0} a₂ ⥤ CorCat.{0} a' where
  obj P := outerObj p₁ h₁ p₂ h₂ P.1 P.2
  map fg := mk' (TensorProduct.map (lin fg.1) (lin fg.2))
    (comm_tmap (comm_pull p₁ h₁ (lin_comm fg.1)) (comm_pull p₂ h₂ (lin_comm fg.2)))
  map_id _ := hom_ext (TensorProduct.ext' fun _ _ => rfl)
  map_comp _ _ := hom_ext (TensorProduct.ext' fun _ _ => rfl)

variable {X X' X₂ : CorCat.{0} a₁} {Y Y' Y₂ : CorCat.{0} a₂}

@[simp] lemma outerF_obj_V (P : CorCat.{0} a₁ × CorCat.{0} a₂) :
    ((outerF p₁ h₁ p₂ h₂).obj P).V = (P.1.V ⊗[ℂ] P.2.V) := rfl

lemma lin_outerF_map {P Q : CorCat.{0} a₁ × CorCat.{0} a₂} (fg : P ⟶ Q) :
    lin ((outerF p₁ h₁ p₂ h₂).map fg) = TensorProduct.map (lin fg.1) (lin fg.2) := rfl

lemma outerF_map_tmul {P Q : CorCat.{0} a₁ × CorCat.{0} a₂} (fg : P ⟶ Q) (v : P.1.V) (w : P.2.V) :
    lin ((outerF p₁ h₁ p₂ h₂).map fg) (v ⊗ₜ w) = lin fg.1 v ⊗ₜ lin fg.2 w := rfl

/-! #### `ℝ`-bilinear -/

lemma outerF_map_add_left (f f' : X ⟶ X') (g : Y ⟶ Y') :
    (outerF p₁ h₁ p₂ h₂).map ((f + f', g) : (X, Y) ⟶ (X', Y'))
      = (outerF p₁ h₁ p₂ h₂).map ((f, g) : (X, Y) ⟶ (X', Y'))
        + (outerF p₁ h₁ p₂ h₂).map ((f', g) : (X, Y) ⟶ (X', Y')) :=
  hom_ext (TensorProduct.map_add_left _ _ _)

lemma outerF_map_add_right (f : X ⟶ X') (g g' : Y ⟶ Y') :
    (outerF p₁ h₁ p₂ h₂).map ((f, g + g') : (X, Y) ⟶ (X', Y'))
      = (outerF p₁ h₁ p₂ h₂).map ((f, g) : (X, Y) ⟶ (X', Y'))
        + (outerF p₁ h₁ p₂ h₂).map ((f, g') : (X, Y) ⟶ (X', Y')) :=
  hom_ext (TensorProduct.map_add_right _ _ _)

lemma outerF_map_smul_left (r : ℝ) (f : X ⟶ X') (g : Y ⟶ Y') :
    (outerF p₁ h₁ p₂ h₂).map ((r • f, g) : (X, Y) ⟶ (X', Y'))
      = r • (outerF p₁ h₁ p₂ h₂).map ((f, g) : (X, Y) ⟶ (X', Y')) :=
  hom_ext (TensorProduct.ext' fun v w => by
    change ((r : ℂ) • lin f v) ⊗ₜ[ℂ] lin g w = (r : ℂ) • (lin f v ⊗ₜ[ℂ] lin g w)
    rw [smul_tmul'])

lemma outerF_map_smul_right (r : ℝ) (f : X ⟶ X') (g : Y ⟶ Y') :
    (outerF p₁ h₁ p₂ h₂).map ((f, r • g) : (X, Y) ⟶ (X', Y'))
      = r • (outerF p₁ h₁ p₂ h₂).map ((f, g) : (X, Y) ⟶ (X', Y')) :=
  hom_ext (TensorProduct.ext' fun v w => by
    change lin f v ⊗ₜ[ℂ] ((r : ℂ) • lin g w) = (r : ℂ) • (lin f v ⊗ₜ[ℂ] lin g w)
    rw [tmul_smul])

/-! #### The middle exchange -/

lemma pull_tprod_tmul {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F] {G : Type*}
    [Group G] {a : G → Bool} (f : K →* G) (hf : ∀ k, a (f k) = a' k) (ρ : Cor a E) (σ : Cor a F) (k : K) (v : E)
    (w : F) : (LS.pull f hf (ρ.tprod σ)).op k (v ⊗ₜ w) = ρ.op (f k) v ⊗ₜ σ.op (f k) w :=
  tprod_tmul ρ σ (f k) v w

/-- **Coupling commutes with the outer product** (the general form of `comm_mid`). -/
lemma comm_mid_pull {E F E' F' : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup E'] [Module ℂ E'] [AddCommGroup F'] [Module ℂ F'] (ρ : Cor a₁ E) (σ : Cor a₂ F)
    (ρ' : Cor a₁ E') (σ' : Cor a₂ F') :
    Comm (((LS.pull p₁ h₁ ρ).tprod (LS.pull p₂ h₂ σ)).tprod ((LS.pull p₁ h₁ ρ').tprod (LS.pull p₂ h₂ σ')))
      ((LS.pull p₁ h₁ (ρ.tprod ρ')).tprod (LS.pull p₂ h₂ (σ.tprod σ')))
      (TensorProduct.tensorTensorTensorComm ℂ E F E' F').toLinearMap := by
  refine comm_of_tmul fun k x y => ?_
  induction x using TensorProduct.inductionOn with
  | tmul v w =>
    induction y using TensorProduct.inductionOn with
    | tmul v' w' =>
      simp only [tprod_tmul, LinearEquiv.coe_coe, tensorTensorTensorComm_tmul]
      rw [pull_tprod_tmul, pull_tprod_tmul]
      rfl
    | add y₁ y₂ e₁ e₂ => simp only [map_add, tmul_add, e₁, e₂]
  | add x₁ x₂ e₁ e₂ => simp only [map_add, add_tmul, e₁, e₂]

variable [Fact (IsGrading a₁)] [Fact (IsGrading a₂)] [Fact (IsGrading a')]

/-- **The middle exchange** `(X ⊠ Y) ⊗ (X' ⊠ Y') ≅ (X ⊗ X') ⊠ (Y ⊗ Y')`. -/
noncomputable def midIso (X : CorCat.{0} a₁) (Y : CorCat.{0} a₂) (X' : CorCat.{0} a₁) (Y' : CorCat.{0} a₂) :
    outerObj p₁ h₁ p₂ h₂ X Y ⊗ outerObj p₁ h₁ p₂ h₂ X' Y' ≅ outerObj p₁ h₁ p₂ h₂ (X ⊗ X') (Y ⊗ Y') :=
  isoOfEquiv (X := outerObj p₁ h₁ p₂ h₂ X Y ⊗ outerObj p₁ h₁ p₂ h₂ X' Y')
    (Y := outerObj p₁ h₁ p₂ h₂ (X ⊗ X') (Y ⊗ Y'))
    (TensorProduct.tensorTensorTensorComm ℂ X.V Y.V X'.V Y'.V) (comm_mid_pull p₁ h₁ p₂ h₂ X.ρ Y.ρ X'.ρ Y'.ρ)

lemma midIso_hom_tmul (v : X.V) (w : Y.V) (v' : X'.V) (w' : Y'.V) :
    lin (midIso p₁ h₁ p₂ h₂ X Y X' Y').hom ((v ⊗ₜ w) ⊗ₜ (v' ⊗ₜ w')) = (v ⊗ₜ v') ⊗ₜ (w ⊗ₜ w') := rfl

/-- **The middle exchange is natural** in all four objects. -/
theorem midIso_natural (f : X ⟶ X₂) (g : Y ⟶ Y₂) (f' : X' ⟶ X₂') (g' : Y' ⟶ Y₂') :
    ((outerF p₁ h₁ p₂ h₂).map ((f, g) : (X, Y) ⟶ (X₂, Y₂))
        ⊗ₘ (outerF p₁ h₁ p₂ h₂).map ((f', g') : (X', Y') ⟶ (X₂', Y₂'))) ≫ (midIso p₁ h₁ p₂ h₂ X₂ Y₂ X₂' Y₂').hom
      = (midIso p₁ h₁ p₂ h₂ X Y X' Y').hom
        ≫ (outerF p₁ h₁ p₂ h₂).map ((f ⊗ₘ f', g ⊗ₘ g') : (X ⊗ X', Y ⊗ Y') ⟶ (X₂ ⊗ X₂', Y₂ ⊗ Y₂')) :=
  hom_ext (TensorProduct.ext_fourfold' fun _ _ _ _ => rfl)

/-- **The middle exchange as a natural isomorphism** of functors `(C₁ × C₂) × (C₁ × C₂) ⥤ C'`:
`⊠` then `⊗` against `⊗` (of the product category) then `⊠`. -/
noncomputable def midNatIso :
    (outerF p₁ h₁ p₂ h₂).prod (outerF p₁ h₁ p₂ h₂) ⋙ tensor (CorCat.{0} a')
      ≅ tensor (CorCat.{0} a₁ × CorCat.{0} a₂) ⋙ outerF p₁ h₁ p₂ h₂ :=
  NatIso.ofComponents (fun P => midIso p₁ h₁ p₂ h₂ P.1.1 P.1.2 P.2.1 P.2.2)
    (fun _ => hom_ext (TensorProduct.ext_fourfold' fun _ _ _ _ => rfl))

lemma comm_unit_outer :
    Comm (outerObj p₁ h₁ p₂ h₂ (𝟙_ (CorCat.{0} a₁)) (𝟙_ (CorCat.{0} a₂))).ρ (𝟙_ (CorCat.{0} a')).ρ
      (TensorProduct.lid ℂ ℂ).toLinearMap :=
  comm_of_tmul fun k c d => by
    change cj (a₁ (p₁ k)) (show ℂ from c) • cj (a₂ (p₂ k)) (show ℂ from d)
      = cj (a' k) ((show ℂ from c) • (show ℂ from d))
    rw [h₁, h₂, smul_eq_mul, smul_eq_mul, map_mul]

/-- The unit: `ℂ ≅ ℂ ⊠ ℂ`. -/
noncomputable def unitIso : 𝟙_ (CorCat.{0} a') ≅ outerObj p₁ h₁ p₂ h₂ (𝟙_ (CorCat.{0} a₁)) (𝟙_ (CorCat.{0} a₂)) :=
  (isoOfEquiv (X := outerObj p₁ h₁ p₂ h₂ (𝟙_ (CorCat.{0} a₁)) (𝟙_ (CorCat.{0} a₂))) (Y := 𝟙_ (CorCat.{0} a'))
    (TensorProduct.lid ℂ ℂ) (comm_unit_outer p₁ h₁ p₂ h₂)).symm

omit [Fact (IsGrading a₁)] [Fact (IsGrading a₂)] [Fact (IsGrading a')] in
lemma ext6 {M₁ M₂ M₃ M₄ M₅ M₆ N : Type*} [AddCommGroup M₁] [Module ℂ M₁] [AddCommGroup M₂] [Module ℂ M₂]
    [AddCommGroup M₃] [Module ℂ M₃] [AddCommGroup M₄] [Module ℂ M₄] [AddCommGroup M₅] [Module ℂ M₅]
    [AddCommGroup M₆] [Module ℂ M₆] [AddCommGroup N] [Module ℂ N]
    {φ ψ : ((M₁ ⊗[ℂ] M₂) ⊗[ℂ] (M₃ ⊗[ℂ] M₄)) ⊗[ℂ] (M₅ ⊗[ℂ] M₆) →ₗ[ℂ] N}
    (h : ∀ a b c d e f, φ (((a ⊗ₜ b) ⊗ₜ (c ⊗ₜ d)) ⊗ₜ (e ⊗ₜ f)) = ψ (((a ⊗ₜ b) ⊗ₜ (c ⊗ₜ d)) ⊗ₜ (e ⊗ₜ f))) :
    φ = ψ := by
  refine TensorProduct.ext_threefold fun x y z => ?_
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [add_tmul, map_add, hx, hx']
  | tmul a b =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [add_tmul, tmul_add, map_add, hy, hy']
    | tmul c d =>
      induction z using TensorProduct.inductionOn with
      | add z z' hz hz' => simp only [tmul_add, map_add, hz, hz']
      | tmul e f => exact h a b c d e f

/-- **`⊠` is a monoidal functor** from the product monoidal category, with the middle exchange. -/
noncomputable def outerCore : (outerF p₁ h₁ p₂ h₂).CoreMonoidal where
  εIso := unitIso p₁ h₁ p₂ h₂
  μIso P Q := midIso p₁ h₁ p₂ h₂ P.1 P.2 Q.1 Q.2
  μIso_hom_natural_left _ _ := hom_ext (TensorProduct.ext_fourfold' fun _ _ _ _ => rfl)
  μIso_hom_natural_right _ _ := hom_ext (TensorProduct.ext_fourfold' fun _ _ _ _ => rfl)
  associativity _ _ _ := hom_ext (ext6 fun _ _ _ _ _ _ => rfl)
  left_unitality _ := hom_ext (TensorProduct.ext_threefold' fun c v w => by
    change (show ℂ from c) • (v ⊗ₜ[ℂ] w) = (1 : ℂ) • v ⊗ₜ[ℂ] ((show ℂ from c) • w)
    rw [one_smul, tmul_smul])
  right_unitality _ := hom_ext (TensorProduct.ext_threefold fun v w c => by
    change (show ℂ from c) • (v ⊗ₜ[ℂ] w) = (1 : ℂ) • v ⊗ₜ[ℂ] ((show ℂ from c) • w)
    rw [one_smul, tmul_smul])

noncomputable instance : (outerF p₁ h₁ p₂ h₂).Monoidal := (outerCore p₁ h₁ p₂ h₂).toMonoidal

end Outer

/-! ### One time reversal for both factors -/

section OneT

variable {G₀ H₀ : Type v} [Group G₀] [Group H₀]

instance factT : Fact (IsGrading (antiT (G₀ := G₀))) := ⟨gradingT⟩
instance factPr : Fact (IsGrading (antiPr (G₀ := G₀) (H₀ := H₀))) := ⟨gradingPr⟩

/-- **The outer product with one time reversal** (`Cor.outer`): spatial group × spin. -/
noncomputable abbrev outerT :
    CorCat.{0} (antiT (G₀ := G₀)) × CorCat.{0} (antiT (G₀ := H₀)) ⥤ CorCat.{0} (antiPr (G₀ := G₀) (H₀ := H₀)) :=
  outerF pr₁ antiPr_pr₁ pr₂ (fun _ => rfl)

variable {X : CorCat.{0} (antiT (G₀ := G₀))} {Y : CorCat.{0} (antiT (G₀ := H₀))}

lemma outerT_ρ (X : CorCat.{0} (antiT (G₀ := G₀))) (Y : CorCat.{0} (antiT (G₀ := H₀))) :
    (outerT.obj (X, Y)).ρ = X.ρ.outer Y.ρ := rfl

/-- The middle exchange of `outerT` is `Hom.mid` of `ProdCorep`. -/
lemma lin_midIso_T (X X' : CorCat.{0} (antiT (G₀ := G₀))) (Y Y' : CorCat.{0} (antiT (G₀ := H₀))) :
    lin (midIso (a₁ := antiT (G₀ := G₀)) (a₂ := antiT (G₀ := H₀)) (a' := antiPr (G₀ := G₀) (H₀ := H₀))
      pr₁ antiPr_pr₁ pr₂ (fun _ => rfl) X Y X' Y').hom = (Hom.mid X.ρ Y.ρ X'.ρ Y'.ρ).1 := rfl

/-- **Simple ⊠ simple is simple** (both factors irreducible on the linear elements). -/
theorem simple_outerT (hX : IrrLin X.ρ) (hY : IrrLin Y.ρ) : Simple (outerT.obj (X, Y)) :=
  (simple_iff _).mpr (irreducible_outer hX hY)

/-- **`D = ℝ`**: an endomorphism of `X ⊠ Y` is a real multiple of the identity. -/
theorem end_outerT (hX : IrrLin X.ρ) (hY : IrrLin Y.ρ) (f : outerT.obj (X, Y) ⟶ outerT.obj (X, Y)) :
    ∃ r : ℝ, f = r • 𝟙 _ := by
  obtain ⟨r, hr⟩ := endo_real_outer hX hY (lin_comm f)
  exact ⟨r, hom_ext (LinearMap.ext fun x => hr x)⟩

/-- **Distinct channels of the product**: for two families of distinct channels (irreducible on the linear
elements, `T² = c` on all of the first, a nonzero number on each of the second) the outer products are simple and
pairwise non-isomorphic. -/
theorem distinct_outerT {C C' : Type*} (Xo : C → CorCat.{0} (antiT (G₀ := G₀)))
    (Yo : C' → CorCat.{0} (antiT (G₀ := H₀))) (hX : Distinct fun x => (Xo x).ρ) (hY : Distinct fun s => (Yo s).ρ)
    (hXl : ∀ x, IrrLin (Xo x).ρ) (hYl : ∀ s, IrrLin (Yo s).ρ)
    (c : ℂ) (hc0 : c ≠ 0) (hcX : ∀ x v, (Xo x).ρ.op trT ((Xo x).ρ.op trT v) = c • v)
    (ε : C' → ℂ) (hε0 : ∀ s, ε s ≠ 0) (hεY : ∀ s w, (Yo s).ρ.op trT ((Yo s).ρ.op trT w) = ε s • w) :
    (∀ p : C × C', Simple (outerT.obj (Xo p.1, Yo p.2))) ∧
      ∀ p q : C × C', p ≠ q → IsEmpty (outerT.obj (Xo p.1, Yo p.2) ≅ outerT.obj (Xo q.1, Yo q.2)) :=
  (distinct_iff (fun p : C × C' => outerT.obj (Xo p.1, Yo p.2))).mp
    (distinct_outer (fun x => (Xo x).ρ) (fun s => (Yo s).ρ) hX hY hXl hYl c hc0 hcX ε hε0 hεY)

end OneT

/-! ### No antilinear elements -/

section Lin

variable (G H : Type v) [Group G] [Group H]

instance factLin : Fact (IsGrading (fun _ : G => false)) := ⟨fun _ _ => rfl⟩

/-- **The outer product without antilinear elements**: `G × H` acting factorwise (for the Howe duality). -/
noncomputable abbrev outerLin :
    CorCat.{0} (fun _ : G => false) × CorCat.{0} (fun _ : H => false) ⥤ CorCat.{0} (fun _ : G × H => false) :=
  outerF (MonoidHom.fst G H) (fun _ => rfl) (MonoidHom.snd G H) (fun _ => rfl)

variable {G H}

lemma outerLin_tmul (X : CorCat.{0} (fun _ : G => false)) (Y : CorCat.{0} (fun _ : H => false)) (g : G) (h : H)
    (v : X.V) (w : Y.V) : ((outerLin G H).obj (X, Y)).ρ.op (g, h) (v ⊗ₜ w) = X.ρ.op g v ⊗ₜ Y.ρ.op h w :=
  tprod_tmul _ _ _ v w

end Lin

end CorCat

end Corep
