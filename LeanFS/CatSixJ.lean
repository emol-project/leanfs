import LeanFS.CatMon
import LeanFS.CatSemi
import LeanFS.Pentagon

/-!
# The 6-Γ is the associator (stage K4)

In the monoidal category `CorCat anti` the associator `α_ a b c` acts on the real spaces of morphisms by composition,
`assocHom : Hom(y, (a ⊗ b) ⊗ c) ≃ Hom(y, a ⊗ (b ⊗ c))`; this map is defined without any convention.

* `aHom`, `bHom` : couplings and partners of a convention as morphisms; `expand_from` : every morphism `Xo y ⟶ W`
  is `∑ (f ≫ a_r) ≫ b_r` (Schur's lemma kills the other channels).
* **`sixj_eq_assoc`** : **the gauge matrix between a convention of `(a ⊗ b) ⊗ c` and one of `a ⊗ (b ⊗ c)` carried
  by the associator (the 6-Γ) is the matrix of `assocHom`**: entry `b_t ≫ α ≫ a'_r`; `assoc_expand` : `assocHom`
  of a partner is the sum over the partners of the other convention with these entries.
* `bHom_tree`, `aHom_rtree`, **`sixj_tree`** : for trees the entry is `b_s ≫ (b_r ▷ c) ≫ α ≫ (a ◁ a'_r') ≫ a'_s'`,
  the F-symbol of a monoidal category.
* `sixj_gauge` : other conventions on either side change the 6-Γ by the gauge matrices.
* `pentagon_lin` : Mathlib's pentagon for `CorCat`, as an identity of linear maps; `Decomp.eq_of_a_eq` : the couplings
  determine the partners; **`T₄_eq`** : so the tree `T₄` of `Pentagon` (built through `1((23)4)`) is the tree
  `1(2(34))` carried by `α_(1,2,34) ∘ α_(12,3,4)`; **`pentagon_edge`** : the edge `T₅ → T₄` of the pentagon is the 6-Γ
  of the associator `α_(1,2,34)`, like `T₁ → T₅` is that of `α_(12,3,4)`.
-/

open CategoryTheory MonoidalCategory TensorProduct

namespace Corep

variable {G : Type*} [Group G] {anti : G → Bool}

/-- **The couplings determine the partners** (for distinct channels). -/
theorem Decomp.eq_of_a_eq {C : Type*} [DecidableEq C] {X : C → Type*} [∀ x, AddCommGroup (X x)]
    [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)} {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ω : Cor anti W} {R : C → Type*} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]
    (hτ : Distinct τ) {D D' : Decomp ω τ R} (h : D.a = D'.a) : D = D' := by
  have hb : D.b = D'.b := by
    funext x r
    refine LinearMap.ext fun v => ?_
    conv_lhs => rw [← D'.complete (D.b x r v)]
    rw [sum_channel x]
    · dsimp only
      rw [Finset.sum_eq_single r]
      · rw [← h, D.orth, ite_eq_left rfl]
      · intro s _ hs
        rw [← h, D.orth, ite_eq_right hs, map_zero]
      · simp
    · rintro ⟨y, s⟩ hy
      rw [← h, D.cross hτ hy s r v, map_zero]
  cases D; cases D'; cases h; cases hb; rfl

namespace CorCat

variable {C : Type} [DecidableEq C] {Xo : C → CorCat.{u} anti}
variable {R : C → Type} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]

/-- The coupling `a x r` of a convention, as a morphism. -/
def aHom {W : CorCat.{u} anti} (D : Decomp W.ρ (fun x => (Xo x).ρ) R) (x : C) (r : R x) : W ⟶ Xo x :=
  mk' (D.a x r) (D.ha x r)

/-- The partner `b x r` of a convention, as a morphism. -/
def bHom {W : CorCat.{u} anti} (D : Decomp W.ρ (fun x => (Xo x).ρ) R) (x : C) (r : R x) : Xo x ⟶ W :=
  mk' (D.b x r) (D.hb x r)

omit [DecidableEq C] in
/-- Every morphism from a channel is a sum over the partners of a convention. -/
theorem expand_from {W : CorCat.{u} anti} (D : Decomp W.ρ (fun x => (Xo x).ρ) R)
    (hτ : Distinct fun x => (Xo x).ρ) (y : C) (f : Xo y ⟶ W) :
    f = ∑ r, (f ≫ aHom D y r) ≫ bHom D y r := by
  ext v
  rw [lin_sum, LinearMap.sum_apply]
  conv_lhs => rw [← D.complete (lin f v)]
  rw [sum_channel y]
  · rfl
  · rintro ⟨x, r⟩ hx
    have hc : Comm (Xo y).ρ (Xo x).ρ (D.a x r ∘ₗ lin f) := Comm.comp (D.ha x r) (lin_comm f)
    have h0 := (schur (hτ.1 y) (hτ.1 x) _ hc).resolve_right (hτ.2 y x (Ne.symm hx) _ hc)
    change D.b x r ((D.a x r ∘ₗ lin f) v) = 0
    rw [h0, LinearMap.zero_apply, map_zero]

variable [Fact (IsGrading anti)]
variable {Xo : C → CorCat.{0} anti}

/-- **The associator on morphisms**, `f ↦ f ≫ α`: defined without conventions. -/
noncomputable def assocHom (a b c y : CorCat.{0} anti) : (y ⟶ (a ⊗ b) ⊗ c) ≃ₗ[ℝ] (y ⟶ a ⊗ (b ⊗ c)) where
  toFun f := f ≫ (α_ a b c).hom
  invFun g := g ≫ (α_ a b c).inv
  map_add' f g := Preadditive.add_comp _ _ _ _ _ _
  map_smul' r f := Linear.smul_comp _ _ _ _ _ _
  left_inv f := by simp
  right_inv g := by simp

lemma assocHom_apply (a b c y : CorCat.{0} anti) (f : y ⟶ (a ⊗ b) ⊗ c) :
    assocHom a b c y f = f ≫ (α_ a b c).hom := rfl

variable (a b c : CorCat.{0} anti)

/-- The associator as a linear equivalence of the underlying spaces. -/
noncomputable def assocE : ((a ⊗ b) ⊗ c).V ≃ₗ[ℂ] (a ⊗ (b ⊗ c)).V := TensorProduct.assoc ℂ a.V b.V c.V

lemma assocC : Comm ((a ⊗ b) ⊗ c).ρ (a ⊗ (b ⊗ c)).ρ (assocE a b c).toLinearMap := comm_assoc a.ρ b.ρ c.ρ

lemma assocE_apply_eq : (assocE a b c).toLinearMap = (TensorProduct.assoc ℂ a.V b.V c.V).toLinearMap := rfl
variable {R' : C → Type} [∀ x, Fintype (R' x)] [∀ x, DecidableEq (R' x)] [Fintype (Σ x, R' x)]

omit [DecidableEq C] in
/-- **The 6-Γ is the matrix of the associator**: the gauge matrix between a convention `L` of `(a ⊗ b) ⊗ c` and a
convention `M` of `a ⊗ (b ⊗ c)` carried by the associator has the entries `b_t ≫ α ≫ a_r`. -/
theorem sixj_eq_assoc (L : Decomp ((a ⊗ b) ⊗ c).ρ (fun x => (Xo x).ρ) R)
    (M : Decomp (a ⊗ (b ⊗ c)).ρ (fun x => (Xo x).ρ) R') (y : C) (r : R' y) (t : R y) :
    (gaugeMat L (M.pull (assocE a b c) (assocC a b c)) y r t
        : Module.End ℂ (Xo y).V)
      = lin (assocHom a b c (Xo y) (bHom L y t) ≫ aHom M y r) := rfl

omit [DecidableEq C] in
/-- `assocHom` of a partner of `L` in the partners of `M`, with the entries of the 6-Γ. -/
theorem assoc_expand (hτ : Distinct fun x => (Xo x).ρ) (L : Decomp ((a ⊗ b) ⊗ c).ρ (fun x => (Xo x).ρ) R)
    (M : Decomp (a ⊗ (b ⊗ c)).ρ (fun x => (Xo x).ρ) R') (y : C) (t : R y) :
    assocHom a b c (Xo y) (bHom L y t)
      = ∑ r, (assocHom a b c (Xo y) (bHom L y t) ≫ aHom M y r) ≫ bHom M y r :=
  expand_from M hτ y _

variable {S S' : C → C → Type} [∀ x y, Fintype (S x y)] [∀ x y, DecidableEq (S x y)]
variable [∀ x y, Fintype (S' x y)] [∀ x y, DecidableEq (S' x y)]
variable [∀ x, Fintype (Σ y, S x y)] [∀ x, Fintype (Σ y, S' x y)]

/-- The partners of a left tree are composites with `▷`. -/
theorem bHom_tree (hτ : Distinct fun x => (Xo x).ρ) (A : Decomp (a ⊗ b).ρ (fun x => (Xo x).ρ) R)
    (B : ∀ x, Decomp ((Xo x).ρ.tprod c.ρ) (fun x => (Xo x).ρ) (S x)) (y x : C) (r : R x) (s : S x y) :
    bHom (W := (a ⊗ b) ⊗ c) (A.tree hτ B) y ⟨x, r, s⟩
      = bHom (W := Xo x ⊗ c) (B x) y s ≫ (bHom A x r ▷ c) := rfl

/-- The couplings of a right tree are composites with `◁`. -/
theorem aHom_rtree (hτ : Distinct fun x => (Xo x).ρ) (A : Decomp (b ⊗ c).ρ (fun x => (Xo x).ρ) R)
    (B : ∀ x, Decomp (a.ρ.tprod (Xo x).ρ) (fun x => (Xo x).ρ) (S x)) (y x : C) (r : R x) (s : S x y) :
    aHom (W := a ⊗ (b ⊗ c)) (A.rtree hτ B) y ⟨x, r, s⟩
      = (a ◁ aHom A x r) ≫ aHom (W := a ⊗ Xo x) (B x) y s := rfl

/-- **The 6-Γ of trees is the F-symbol** `b_s ≫ (b_r ▷ c) ≫ α ≫ (a ◁ a'_r') ≫ a'_s'`. -/
theorem sixj_tree (hτ : Distinct fun x => (Xo x).ρ) (A : Decomp (a ⊗ b).ρ (fun x => (Xo x).ρ) R)
    (B : ∀ x, Decomp ((Xo x).ρ.tprod c.ρ) (fun x => (Xo x).ρ) (S x))
    (A' : Decomp (b ⊗ c).ρ (fun x => (Xo x).ρ) R')
    (B' : ∀ x, Decomp (a.ρ.tprod (Xo x).ρ) (fun x => (Xo x).ρ) (S' x))
    (y x x' : C) (r : R x) (s : S x y) (r' : R' x') (s' : S' x' y) :
    (gaugeMat (A.tree hτ B) ((A'.rtree hτ B').pull (assocE a b c) (assocC a b c))
        y ⟨x', r', s'⟩ ⟨x, r, s⟩ : Module.End ℂ (Xo y).V)
      = lin (bHom (W := Xo x ⊗ c) (B x) y s ≫ (bHom A x r ▷ c) ≫ (α_ a b c).hom ≫ (a ◁ aHom A' x' r')
          ≫ aHom (W := a ⊗ Xo x') (B' x') y s') := rfl

omit [DecidableEq C] in
/-- **Change of conventions**: the 6-Γ in other conventions is the gauge transform. -/
theorem sixj_gauge (hτ : Distinct fun x => (Xo x).ρ) (L L' : Decomp ((a ⊗ b) ⊗ c).ρ (fun x => (Xo x).ρ) R)
    (M M' : Decomp (a ⊗ (b ⊗ c)).ρ (fun x => (Xo x).ρ) R') (y : C) :
    gaugeMat L' (M'.pull (assocE a b c) (assocC a b c)) y
      = gaugeMat M M' y * gaugeMat L (M.pull (assocE a b c) (assocC a b c)) y
          * gaugeMat L' L y := by
  rw [← gaugeMat_pull M M' (assocE a b c) (assocC a b c) y, ← gaugeMat_trans hτ, ← gaugeMat_trans hτ]

/-! ### The pentagon -/

/-- **Mathlib's pentagon** for corepresentations, as an identity of linear maps. -/
theorem pentagon_lin (o₁ o₂ o₃ o₄ : CorCat.{0} anti) :
    (TensorProduct.assoc ℂ o₂.V o₃.V o₄.V).toLinearMap.lTensor o₁.V
        ∘ₗ (TensorProduct.assoc ℂ o₁.V (o₂.V ⊗[ℂ] o₃.V) o₄.V).toLinearMap
        ∘ₗ (TensorProduct.assoc ℂ o₁.V o₂.V o₃.V).toLinearMap.rTensor o₄.V
      = (TensorProduct.assoc ℂ o₁.V o₂.V (o₃.V ⊗[ℂ] o₄.V)).toLinearMap
        ∘ₗ (TensorProduct.assoc ℂ (o₁.V ⊗[ℂ] o₂.V) o₃.V o₄.V).toLinearMap :=
  congrArg lin (MonoidalCategory.pentagon o₁ o₂ o₃ o₄)

section Four

variable (o₁ o₂ o₃ o₄ : CorCat.{0} anti)
variable {R₁₂ R₂₃ R₃₄ : C → Type} [∀ x, Fintype (R₁₂ x)] [∀ x, DecidableEq (R₁₂ x)]
variable [∀ x, Fintype (R₂₃ x)] [∀ x, DecidableEq (R₂₃ x)]
variable [∀ x, Fintype (R₃₄ x)] [∀ x, DecidableEq (R₃₄ x)]
variable [Fintype (Σ x, R₁₂ x)] [Fintype (Σ x, R₂₃ x)] [Fintype (Σ x, R₃₄ x)]
variable {S₁ S₂ S₃ S₄ : C → C → Type} [∀ x y, Fintype (S₁ x y)] [∀ x y, DecidableEq (S₁ x y)]
variable [∀ x y, Fintype (S₂ x y)] [∀ x y, DecidableEq (S₂ x y)]
variable [∀ x y, Fintype (S₃ x y)] [∀ x y, DecidableEq (S₃ x y)]
variable [∀ x y, Fintype (S₄ x y)] [∀ x y, DecidableEq (S₄ x y)]
variable {S₅ : C → C → C → Type} [∀ x z y, Fintype (S₅ x z y)] [∀ x z y, DecidableEq (S₅ x z y)]
variable [∀ x, Fintype (Σ y, S₁ x y)] [∀ x, Fintype (Σ y, S₂ x y)]
variable [∀ x, Fintype (Σ y, S₃ x y)] [∀ x, Fintype (Σ y, S₄ x y)]
variable [∀ x z, Fintype (Σ y, S₅ x z y)]
variable (hτ : Distinct fun x => (Xo x).ρ)
variable (Z : Data (fun x => (Xo x).ρ) o₁.ρ o₂.ρ o₃.ρ o₄.ρ R₁₂ R₂₃ R₃₄ S₁ S₂ S₃ S₄ S₅)

/-- The tree `1(2(34))` carried by `α_(1,2,34) ∘ α_(12,3,4)` (the other side of the pentagon). -/
noncomputable def T₄' := Decomp.pull (W' := ((o₁.V ⊗[ℂ] o₂.V) ⊗[ℂ] o₃.V) ⊗[ℂ] o₄.V)
  (ω' := ((o₁.ρ.tprod o₂.ρ).tprod o₃.ρ).tprod o₄.ρ) ((Z.A₃₄.rtree hτ Z.B₂).rtree hτ Z.B₁)
  ((TensorProduct.assoc ℂ (o₁.V ⊗[ℂ] o₂.V) o₃.V o₄.V).trans (TensorProduct.assoc ℂ o₁.V o₂.V (o₃.V ⊗[ℂ] o₄.V)))
  (by exact Comm.comp (comm_assoc o₁.ρ o₂.ρ (o₃.ρ.tprod o₄.ρ)) (comm_assoc (o₁.ρ.tprod o₂.ρ) o₃.ρ o₄.ρ))

omit [Fact (IsGrading anti)] in
lemma T₄_a (y : C) (i : Σ x, (Σ x', R₃₄ x' × S₂ x' x) × S₁ x y) :
    (T₄ hτ Z).a y i = ((Z.B₁ i.1).a y i.2.2 ∘ₗ ((Z.A₃₄.rtree hτ Z.B₂).a i.1 i.2.1).lTensor o₁.V)
      ∘ₗ ((TensorProduct.assoc ℂ o₂.V o₃.V o₄.V).toLinearMap.lTensor o₁.V
        ∘ₗ (TensorProduct.assoc ℂ o₁.V (o₂.V ⊗[ℂ] o₃.V) o₄.V).toLinearMap
        ∘ₗ (TensorProduct.assoc ℂ o₁.V o₂.V o₃.V).toLinearMap.rTensor o₄.V) := by
  change ((Z.B₁ i.1).a y i.2.2 ∘ₗ ((Z.A₃₄.rtree hτ Z.B₂).a i.1 i.2.1
      ∘ₗ (TensorProduct.assoc ℂ o₂.V o₃.V o₄.V).toLinearMap).lTensor o₁.V)
      ∘ₗ (TensorProduct.assoc ℂ o₁.V (o₂.V ⊗[ℂ] o₃.V) o₄.V).toLinearMap
      ∘ₗ (TensorProduct.assoc ℂ o₁.V o₂.V o₃.V).toLinearMap.rTensor o₄.V = _
  rw [LinearMap.lTensor_comp]
  rfl

/-- **By Mathlib's pentagon**, the tree `T₄` (through `1((23)4)`) is the tree `1(2(34))` carried by
`α_(1,2,34) ∘ α_(12,3,4)`. -/
theorem T₄_eq : T₄ hτ Z = T₄' o₁ o₂ o₃ o₄ hτ Z := by
  refine Decomp.eq_of_a_eq hτ (funext fun y => funext fun i => ?_)
  rw [T₄_a, pentagon_lin]
  rfl

/-- **The edge `T₅ → T₄` of the pentagon is the 6-Γ of the associator `α_(1,2,34)`** (on the trees of
`(12)(34)` and `1(2(34))`), the common transport by `α_(12,3,4)` dropped. -/
theorem pentagon_edge (u : C) :
    gaugeMat (T₅ hτ Z) (T₄ hτ Z) u
      = gaugeMat (Z.A₁₂.tree hτ fun x => Z.A₃₄.rtree hτ (Z.B₅ x))
          (((Z.A₃₄.rtree hτ Z.B₂).rtree hτ Z.B₁).pull (TensorProduct.assoc ℂ o₁.V o₂.V (o₃.V ⊗[ℂ] o₄.V))
            (comm_assoc o₁.ρ o₂.ρ (o₃.ρ.tprod o₄.ρ))) u := by
  rw [T₄_eq]
  have : T₄' o₁ o₂ o₃ o₄ hτ Z
      = ((((Z.A₃₄.rtree hτ Z.B₂).rtree hτ Z.B₁).pull (TensorProduct.assoc ℂ o₁.V o₂.V (o₃.V ⊗[ℂ] o₄.V))
          (comm_assoc o₁.ρ o₂.ρ (o₃.ρ.tprod o₄.ρ))).pull (TensorProduct.assoc ℂ (o₁.V ⊗[ℂ] o₂.V) o₃.V o₄.V)
          (comm_assoc (o₁.ρ.tprod o₂.ρ) o₃.ρ o₄.ρ)) :=
    Decomp.eq_of_a_eq hτ rfl
  rw [this, T₅, gaugeMat_pull]

end Four

end CorCat

end Corep
