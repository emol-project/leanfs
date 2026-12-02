import LeanFS.CatCor
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Direct sums, conventions as isomorphisms, gauges as automorphisms (stage K3)

`CorCat anti` has finite biproducts (`Cor.pi`, `piBicone`). For a family of channels `Xo x` and multiplicity
labels `R x`, write `⨁ fam` for the direct sum of the `Xo i.1` over `i : Σ x, R x`.

* **`Decomp.biprodIso`**, **`Decomp.ofBiprod`**, **`decompEquiv`** : **a convention (complete set of couplings, `Decomp`)
  is the same as an isomorphism `W ≅ ⨁ fam`** (for distinct channels). The couplings `a` and partners `b` are the
  components `e.hom ≫ π` and `ι ≫ e.inv`.
* **`gaugeIso`**, `gauge_entry`, `gauge_cross`, **`eq_ofBiprod_gauge`** : two conventions differ by the automorphism
  `D.biprodIso⁻¹ ≫ D'.biprodIso` of `⨁ fam`; it is **block diagonal** (zero between different channels) and its block entries
  are the gauge matrices `gaugeMat` over `D = End (Xo x)`. Conversely every automorphism gives a convention.
* **`couplingBasis`** : **the couplings of a convention are a basis of `Hom(W, Xo x)` as a module over
  `End (Xo x)`** (the division algebra `D`, acting by composition).
* `IsSemisimpleObj`, `semisimple_of_decomp` : semisimple objects, direct sums of simple ones.
-/

open CategoryTheory Limits

universe u

namespace Corep

variable {G : Type*} [Group G] {anti : G → Bool}

/-! ### Products of corepresentations -/

/-- The product of a family of corepresentations. -/
def Cor.pi {J : Type*} {V : J → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
    (ρ : ∀ j, Cor anti (V j)) : Cor anti (∀ j, V j) where
  op :=
    { toFun := fun g =>
        { toFun := fun v j => (ρ j).op g (v j)
          map_add' := fun v w => funext fun j => map_add ((ρ j).op g) (v j) (w j)
          map_smul' := fun c v => funext fun j => map_smul ((ρ j).op g) c (v j) }
      map_one' := LinearMap.ext fun v => funext fun j => by
        change (ρ j).op 1 (v j) = v j
        rw [map_one]; rfl
      map_mul' := fun g h => LinearMap.ext fun v => funext fun j => by
        change (ρ j).op (g * h) (v j) = (ρ j).op g ((ρ j).op h (v j))
        rw [map_mul]; rfl }
  semilinear g c v := funext fun j => (ρ j).semilinear g c (v j)

lemma Cor.pi_apply {J : Type*} {V : J → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
    (ρ : ∀ j, Cor anti (V j)) (g : G) (v : ∀ j, V j) (j : J) : (Cor.pi ρ).op g v j = (ρ j).op g (v j) := rfl

namespace CorCat

/-- `lin` as an additive map. -/
def linAdd (X Y : CorCat.{u} anti) : (X ⟶ Y) →+ (X.V →ₗ[ℂ] Y.V) where
  toFun := lin
  map_zero' := rfl
  map_add' _ _ := rfl

lemma lin_sum {X Y : CorCat.{u} anti} {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    lin (∑ i ∈ s, f i) = ∑ i ∈ s, lin (f i) := map_sum (linAdd X Y) f s

/-! ### Biproducts -/

section Biprod

variable {J : Type} [Fintype J] [DecidableEq J] (f : J → CorCat.{u} anti)

/-- The product object. -/
def piObj : CorCat.{u} anti := of (Cor.pi fun j => (f j).ρ)

/-- The product as a bicone: projections and inclusions. -/
def piBicone : Bicone f where
  pt := piObj f
  π j := mk' (LinearMap.proj (R := ℂ) (φ := fun j => (f j).V) j) fun _ _ => rfl
  ι j := mk' (LinearMap.single ℂ (fun j => (f j).V) j) fun g v => by
    funext k
    change Pi.single (M := fun j => (f j).V) j ((f j).ρ.op g v) k
      = (f k).ρ.op g (Pi.single (M := fun j => (f j).V) j v k)
    by_cases hk : k = j
    · subst hk; simp
    · rw [Pi.single_eq_of_ne hk, Pi.single_eq_of_ne hk, map_zero]
  ι_π j j' := by
    split_ifs with h
    · subst h
      rw [eqToHom_refl]
      ext v
      change Pi.single (M := fun j => (f j).V) j v j = v
      exact Pi.single_eq_same _ _
    · ext v
      change Pi.single (M := fun j => (f j).V) j v j' = 0
      exact Pi.single_eq_of_ne (M := fun j => (f j).V) (Ne.symm h) v

lemma piBicone_total : ∑ j, (piBicone f).π j ≫ (piBicone f).ι j = 𝟙 (piBicone f).pt := by
  ext v
  rw [lin_sum, LinearMap.sum_apply]
  change ∑ j, Pi.single (M := fun j => (f j).V) j (v j) = v
  exact Finset.univ_sum_single v

end Biprod

instance hasBiproduct {J : Type} [Finite J] (f : J → CorCat.{u} anti) : HasBiproduct f := by
  classical
  cases nonempty_fintype J
  exact HasBiproduct.mk ⟨piBicone f, isBilimitOfTotal _ (piBicone_total f)⟩

instance : HasFiniteBiproducts (CorCat.{u} anti) :=
  ⟨fun _ => ⟨fun _ => inferInstance⟩⟩

/-! ### Conventions as isomorphisms with a direct sum -/

section Conv

variable {C : Type} [DecidableEq C] (Xo : C → CorCat.{u} anti)
variable {R : C → Type} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]
variable {W : CorCat.{u} anti}

/-- The family of channels with multiplicity. -/
abbrev fam (R : C → Type) : (Σ x, R x) → CorCat.{u} anti := fun i => Xo i.1

variable {Xo}

/-- A convention as a bicone of the channels with vertex `W`. -/
def _root_.Corep.Decomp.biprodBicone (D : Decomp W.ρ (fun x => (Xo x).ρ) R) (hτ : Distinct fun x => (Xo x).ρ) :
    Bicone (fam Xo R) where
  pt := W
  π i := mk' (D.a i.1 i.2) (D.ha i.1 i.2)
  ι i := mk' (D.b i.1 i.2) (D.hb i.1 i.2)
  ι_π i j := by
    obtain ⟨x, r⟩ := i
    obtain ⟨y, s⟩ := j
    by_cases hxy : x = y
    · subst hxy
      by_cases hrs : r = s
      · subst hrs
        rw [dite_eq_left rfl, eqToHom_refl]
        ext v
        change D.a x r (D.b x r v) = v
        rw [D.orth, ite_eq_left rfl]
      · rw [dite_eq_right (fun h => hrs (eq_of_heq (Sigma.mk.inj_iff.mp h).2))]
        ext v
        change D.a x s (D.b x r v) = 0
        rw [D.orth, ite_eq_right (Ne.symm hrs)]
    · rw [dite_eq_right (fun h => hxy (Sigma.mk.inj_iff.mp h).1)]
      ext v
      exact D.cross hτ (Ne.symm hxy) s r v

lemma _root_.Corep.Decomp.biprodBicone_total (D : Decomp W.ρ (fun x => (Xo x).ρ) R) (hτ : Distinct fun x => (Xo x).ρ) :
    ∑ i, (D.biprodBicone hτ).π i ≫ (D.biprodBicone hτ).ι i = 𝟙 (D.biprodBicone hτ).pt := by
  ext w
  rw [lin_sum, LinearMap.sum_apply]
  exact D.complete w

/-- **The isomorphism `W ≅ ⨁ fam` of a convention.** -/
noncomputable def _root_.Corep.Decomp.biprodIso (D : Decomp W.ρ (fun x => (Xo x).ρ) R) (hτ : Distinct fun x => (Xo x).ρ) :
    W ≅ ⨁ fam Xo R :=
  biproduct.uniqueUpToIso (fam Xo R) (isBilimitOfTotal _ (D.biprodBicone_total hτ))

@[simp] lemma _root_.Corep.Decomp.biprodIso_hom_π (D : Decomp W.ρ (fun x => (Xo x).ρ) R) (hτ : Distinct fun x => (Xo x).ρ)
    (i : Σ x, R x) : (D.biprodIso hτ).hom ≫ biproduct.π (fam Xo R) i = mk' (D.a i.1 i.2) (D.ha i.1 i.2) :=
  biproduct.lift_π _ _

@[simp] lemma _root_.Corep.Decomp.ι_biprodIso_inv (D : Decomp W.ρ (fun x => (Xo x).ρ) R) (hτ : Distinct fun x => (Xo x).ρ)
    (i : Σ x, R x) : biproduct.ι (fam Xo R) i ≫ (D.biprodIso hτ).inv = mk' (D.b i.1 i.2) (D.hb i.1 i.2) :=
  biproduct.ι_desc _ _

/-- **The convention of an isomorphism `W ≅ ⨁ fam`**: couplings `e.hom ≫ π`, partners `ι ≫ e.inv`. -/
noncomputable def _root_.Corep.Decomp.ofBiprod (e : W ≅ ⨁ fam Xo R) : Decomp W.ρ (fun x => (Xo x).ρ) R where
  a x r := lin (e.hom ≫ biproduct.π (fam Xo R) ⟨x, r⟩)
  b x r := lin (biproduct.ι (fam Xo R) ⟨x, r⟩ ≫ e.inv)
  ha _ _ := lin_comm _
  hb _ _ := lin_comm _
  complete w := by
    have h : ∑ i : Σ x, R x, (e.hom ≫ biproduct.π (fam Xo R) i) ≫ (biproduct.ι (fam Xo R) i ≫ e.inv)
        = 𝟙 W := by
      calc ∑ i : Σ x, R x, (e.hom ≫ biproduct.π (fam Xo R) i) ≫ (biproduct.ι (fam Xo R) i ≫ e.inv)
          = e.hom ≫ (∑ i, biproduct.π (fam Xo R) i ≫ biproduct.ι (fam Xo R) i) ≫ e.inv := by
            simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
        _ = 𝟙 W := by rw [biproduct.total, Category.id_comp, Iso.hom_inv_id]
    have := LinearMap.congr_fun (congrArg lin h) w
    rw [lin_sum, LinearMap.sum_apply] at this
    exact this
  orth x r s v := by
    have h : (biproduct.ι (fam Xo R) ⟨x, s⟩ ≫ e.inv) ≫ (e.hom ≫ biproduct.π (fam Xo R) ⟨x, r⟩)
        = biproduct.ι (fam Xo R) ⟨x, s⟩ ≫ biproduct.π (fam Xo R) ⟨x, r⟩ := by
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
    have hv := LinearMap.congr_fun (congrArg lin h) v
    change lin (_ ≫ _) v = _ at hv
    refine hv.trans ?_
    by_cases hrs : r = s
    · subst hrs
      rw [biproduct.ι_π_self, ite_eq_left rfl]; rfl
    · rw [biproduct.ι_π_ne _ (fun h => hrs (eq_of_heq (Sigma.mk.inj_iff.mp h).2).symm), ite_eq_right hrs]; rfl

omit [DecidableEq C] in
/-- Two conventions with the same couplings and partners are equal. -/
lemma _root_.Corep.Decomp.ext_ab {D D' : Decomp W.ρ (fun x => (Xo x).ρ) R} (ha : D.a = D'.a) (hb : D.b = D'.b) : D = D' := by
  cases D; cases D'; cases ha; cases hb; rfl

lemma _root_.Corep.Decomp.ofBiprod_biprodIso (D : Decomp W.ρ (fun x => (Xo x).ρ) R) (hτ : Distinct fun x => (Xo x).ρ) :
    Decomp.ofBiprod (D.biprodIso hτ) = D := by
  refine Decomp.ext_ab (funext fun x => funext fun r => ?_) (funext fun x => funext fun r => ?_)
  · change lin ((D.biprodIso hτ).hom ≫ biproduct.π (fam Xo R) ⟨x, r⟩) = _
    rw [D.biprodIso_hom_π]; rfl
  · change lin (biproduct.ι (fam Xo R) ⟨x, r⟩ ≫ (D.biprodIso hτ).inv) = _
    rw [D.ι_biprodIso_inv]; rfl

lemma _root_.Corep.Decomp.biprodIso_ofBiprod (e : W ≅ ⨁ fam Xo R) (hτ : Distinct fun x => (Xo x).ρ) :
    (Decomp.ofBiprod e).biprodIso hτ = e := by
  ext1
  refine biproduct.hom_ext _ _ fun i => ?_
  rw [Decomp.biprodIso_hom_π]
  rfl

/-- **Conventions are isomorphisms with the direct sum of the channels.** -/
noncomputable def decompEquiv (hτ : Distinct fun x => (Xo x).ρ) :
    Decomp W.ρ (fun x => (Xo x).ρ) R ≃ (W ≅ ⨁ fam Xo R) where
  toFun D := D.biprodIso hτ
  invFun e := Decomp.ofBiprod e
  left_inv D := D.ofBiprod_biprodIso hτ
  right_inv e := Decomp.biprodIso_ofBiprod e hτ

/-! ### Gauges as automorphisms of the direct sum -/

/-- The automorphism of `⨁ fam` between two conventions. -/
noncomputable def gaugeIso (D D' : Decomp W.ρ (fun x => (Xo x).ρ) R) (hτ : Distinct fun x => (Xo x).ρ) :
    (⨁ fam Xo R) ≅ ⨁ fam Xo R :=
  (D.biprodIso hτ).symm ≪≫ D'.biprodIso hτ

/-- **The blocks of the gauge automorphism are the gauge matrices over `D`.** -/
theorem gauge_entry (D D' : Decomp W.ρ (fun x => (Xo x).ρ) R) (hτ : Distinct fun x => (Xo x).ρ) (x : C)
    (r s : R x) :
    lin (biproduct.ι (fam Xo R) ⟨x, s⟩ ≫ (gaugeIso D D' hτ).hom ≫ biproduct.π (fam Xo R) ⟨x, r⟩)
      = (gaugeMat D D' x r s : Module.End ℂ (Xo x).V) := by
  simp only [gaugeIso, Iso.trans_hom, Iso.symm_hom, Category.assoc, Decomp.biprodIso_hom_π]
  rw [← Category.assoc, Decomp.ι_biprodIso_inv]
  rfl

/-- **The gauge automorphism is block diagonal**: no mixing of different channels. -/
theorem gauge_cross (D D' : Decomp W.ρ (fun x => (Xo x).ρ) R) (hτ : Distinct fun x => (Xo x).ρ) {x y : C}
    (hxy : x ≠ y) (r : R x) (s : R y) :
    biproduct.ι (fam Xo R) ⟨y, s⟩ ≫ (gaugeIso D D' hτ).hom ≫ biproduct.π (fam Xo R) ⟨x, r⟩ = 0 := by
  simp only [gaugeIso, Iso.trans_hom, Iso.symm_hom, Category.assoc, Decomp.biprodIso_hom_π]
  rw [← Category.assoc, Decomp.ι_biprodIso_inv]
  ext v
  have hc : Comm (Xo y).ρ (Xo x).ρ (D'.a x r ∘ₗ D.b y s) := Comm.comp (D'.ha x r) (D.hb y s)
  exact LinearMap.congr_fun
    ((schur (hτ.1 y) (hτ.1 x) _ hc).resolve_right (hτ.2 y x (Ne.symm hxy) _ hc)) v

/-- **Every convention is the gauge transform of any other** by its automorphism of `⨁ fam`. -/
theorem eq_ofBiprod_gauge (D D' : Decomp W.ρ (fun x => (Xo x).ρ) R) (hτ : Distinct fun x => (Xo x).ρ) :
    D' = Decomp.ofBiprod (D.biprodIso hτ ≪≫ gaugeIso D D' hτ) := by
  have : D.biprodIso hτ ≪≫ gaugeIso D D' hτ = D'.biprodIso hτ := by
    ext1; simp [gaugeIso]
  rw [this, D'.ofBiprod_biprodIso]

/-! ### Couplings as a basis over `D = End (Xo x)` -/

/-- Coefficients of a morphism `W ⟶ Xo x` in the couplings of a convention, in `End (Xo x)`. -/
noncomputable def coordEquiv (D : Decomp W.ρ (fun x => (Xo x).ρ) R) (hτ : Distinct fun x => (Xo x).ρ) (x : C) :
    (W ⟶ Xo x) ≃ₗ[End (Xo x)] (R x → End (Xo x)) where
  toFun f r := End.of (mk' (D.b x r) (D.hb x r) ≫ f)
  map_add' f g := funext fun r => End.ext (Preadditive.comp_add _ _ _ _ _ _)
  map_smul' c f := funext fun r => End.ext (by
    change mk' (D.b x r) (D.hb x r) ≫ (f ≫ c.asHom) = (mk' (D.b x r) (D.hb x r) ≫ f) ≫ c.asHom
    rw [Category.assoc])
  invFun c := ∑ r, c r • mk' (D.a x r) (D.ha x r)
  left_inv f := by
    ext w
    rw [lin_sum, LinearMap.sum_apply, D.expand hτ x (lin f) (lin_comm f) w]
    rfl
  right_inv c := funext fun s => End.ext (by
    change mk' (D.b x s) (D.hb x s) ≫ ∑ r, mk' (D.a x r) (D.ha x r) ≫ (c r).asHom = (c s).asHom
    rw [Preadditive.comp_sum, Finset.sum_eq_single s]
    · rw [← Category.assoc]
      convert Category.id_comp (c s).asHom
      ext v
      change D.a x s (D.b x s v) = v
      rw [D.orth, ite_eq_left rfl]
    · intro r _ hr
      rw [← Category.assoc]
      convert zero_comp
      ext v
      change D.a x r (D.b x s v) = 0
      rw [D.orth, ite_eq_right hr]
    · simp)

/-- **The couplings of a convention are a basis of `Hom(W, Xo x)` over `End (Xo x)`.** -/
noncomputable def couplingBasis (D : Decomp W.ρ (fun x => (Xo x).ρ) R) (hτ : Distinct fun x => (Xo x).ρ)
    (x : C) : Module.Basis (R x) (End (Xo x)) (W ⟶ Xo x) :=
  Module.Basis.ofEquivFun (coordEquiv D hτ x)

omit [DecidableEq C] in
theorem couplingBasis_apply (D : Decomp W.ρ (fun x => (Xo x).ρ) R) (hτ : Distinct fun x => (Xo x).ρ)
    (x : C) (r : R x) : couplingBasis D hτ x r = mk' (D.a x r) (D.ha x r) := by
  rw [couplingBasis, Module.Basis.coe_ofEquivFun]
  change ∑ s, (Pi.single r 1 : R x → End (Xo x)) s • mk' (D.a x s) (D.ha x s) = _
  rw [Finset.sum_eq_single r]
  · rw [Pi.single_eq_same, one_smul]
  · intro s _ hs
    rw [Pi.single_eq_of_ne hs, zero_smul]
  · simp

/-! ### Semisimple objects -/

/-- A direct sum of finitely many simple objects. -/
def IsSemisimpleObj (W : CorCat.{u} anti) : Prop :=
  ∃ (J : Type) (_ : Finite J) (f : J → CorCat.{u} anti), (∀ j, Simple (f j)) ∧ Nonempty (W ≅ ⨁ f)

/-- **An object with a convention in distinct channels is semisimple.** -/
theorem semisimple_of_decomp (D : Decomp W.ρ (fun x => (Xo x).ρ) R) (hτ : Distinct fun x => (Xo x).ρ) :
    IsSemisimpleObj W :=
  ⟨Σ x, R x, inferInstance, fam Xo R, fun i => ((distinct_iff Xo).mp hτ).1 i.1, ⟨D.biprodIso hτ⟩⟩

end Conv

end CorCat

end Corep
