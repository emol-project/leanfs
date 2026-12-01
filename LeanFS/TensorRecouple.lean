import LeanFS.TensorOp
import LeanFS.NineGamma

/-!
# Recoupling of products of tensor operators (stage C2)

Products of tensor operators coupled along a tree are the uncoupled product after the couplings `b` of the tree.
Changing the tree is then the gauge matrix of the trees (the 6-Γ for three operators, the 9-Γ for four).
* `Decomp.b_gauge` : `D'.b j = Σ_i D.b i ∘ G(D', D)_ij`.
* `uprod₃`, `cprod_left`, `cprod_right`, `cprod_assoc` : **three operators**, `(A (B C)^h)^g` as a combination of
  `((A B)^f C)^g` with the gauge matrix of the trees `(ab)c` and `a(bc)` (a 6-Γ, entries in `D` of `g`).
* `uprod₄`, `cprod_four`, `uprod₄_swap`, `cprod_nine` : **four operators**, `((A B)^x (C D)^z)^g` as a combination
  of `((A C)^x' (B D)^z')^g` with the 9-Γ (`nine`), when `B (1 ⊗ C) = σ C (1 ⊗ B)` (`σ = ±1` for fermion operators).
  For SU(2) this is Sasaki's `((AB)^E (CD)^F)^G = Σ √([E][F][H][J]) {9j} ((AC)^H (BD)^J)^G`, up to the norms `μ`
  (`nine_sixj`, `check_ninej.py`).
-/

open TensorProduct

namespace Corep

variable {G : Type*} [Group G] {anti : G → Bool}
variable {C : Type*}
variable {X : C → Type*} [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)]
variable {τ : ∀ x, Cor anti (X x)}
variable {W W₁ W₂ W₃ U : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W₁] [Module ℂ W₁]
variable [AddCommGroup W₂] [Module ℂ W₂] [AddCommGroup W₃] [Module ℂ W₃] [AddCommGroup U] [Module ℂ U]
variable {ω : Cor anti W} {ω₁ : Cor anti W₁} {ω₂ : Cor anti W₂} {ω₃ : Cor anti W₃} {υ : Cor anti U}
variable {R R' : C → Type*}
variable [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]
variable [∀ x, Fintype (R' x)] [∀ x, DecidableEq (R' x)] [Fintype (Σ x, R' x)]

/-- A coupling of one convention is a combination of the couplings of another, by the gauge matrix. -/
theorem Decomp.b_gauge (hτ : Distinct τ) (D : Decomp υ τ R) (D' : Decomp υ τ R') (x : C) (j : R' x) (v : X x) :
    D'.b x j v = ∑ i, D.b x i ((gaugeMat D' D x i j).1 v) := by
  conv_lhs => rw [← D.complete (D'.b x j v)]
  rw [sum_channel x]
  · rfl
  · rintro ⟨y, r⟩ hy
    have h0 := LinearMap.congr_fun (cross_zero hτ D' D (Hom.one _) (Ne.symm hy) r j) v
    change D.b y r (D.a y r (D'.b x j v)) = 0
    rw [show D.a y r (D'.b x j v) = 0 from h0, map_zero]

/-! ### Three operators -/

section Three

variable {a b c : C}

/-- The uncoupled product `A (1 ⊗ B (1 ⊗ C))` of three tensor operators. -/
noncomputable def uprod₃ (A : TOp τ a ω₂ ω₃) (B : TOp τ b ω₁ ω₂) (Cc : TOp τ c ω ω₁) :
    ((X a ⊗[ℂ] X b) ⊗[ℂ] X c) ⊗[ℂ] W →ₗ[ℂ] W₃ :=
  uprod A B ∘ₗ Cc.1.lTensor _ ∘ₗ (TensorProduct.assoc ℂ (X a ⊗[ℂ] X b) (X c) W).toLinearMap

variable [DecidableEq C] (hτ : Distinct τ)
variable {S S' : C → C → Type*} [∀ x y, Fintype (S x y)] [∀ x y, DecidableEq (S x y)]
variable [∀ x, Fintype (Σ y, S x y)]
variable [∀ x y, Fintype (S' x y)] [∀ x y, DecidableEq (S' x y)] [∀ x, Fintype (Σ y, S' x y)]

/-- `((A B)^f C)^g` is the uncoupled product after the couplings of the tree `(ab)c`. -/
theorem cprod_left (K₁ : Decomp ((τ a).tprod (τ b)) τ R) (K₂ : ∀ f, Decomp ((τ f).tprod (τ c)) τ (S f))
    (g f : C) (s : R f) (t : S f g) (A : TOp τ a ω₂ ω₃) (B : TOp τ b ω₁ ω₂) (Cc : TOp τ c ω ω₁) :
    (cprod (K₂ f) g t (cprod K₁ f s A B) Cc).1 = uprod₃ A B Cc ∘ₗ ((K₁.tree hτ K₂).b g ⟨f, s, t⟩).rTensor W := by
  refine TensorProduct.ext' fun v w => ?_
  change (cprod K₁ f s A B).1 (Cc.1.lTensor (X f) (TensorProduct.assoc ℂ _ _ _ ((K₂ f).b g t v ⊗ₜ w)))
    = uprod₃ A B Cc (((K₁.b f s).rTensor (X c) ((K₂ f).b g t v)) ⊗ₜ w)
  generalize (K₂ f).b g t v = T
  induction T using TensorProduct.inductionOn with
  | add T T' h h' => simp only [TensorProduct.add_tmul, map_add, h, h']
  | tmul p q => rfl

/-- `(A (B C)^h)^g` is the uncoupled product after the couplings of the tree `a(bc)`. -/
theorem cprod_right (K₃ : Decomp ((τ b).tprod (τ c)) τ R') (K₄ : ∀ h, Decomp ((τ a).tprod (τ h)) τ (S' h))
    (g h : C) (s : R' h) (t : S' h g) (A : TOp τ a ω₂ ω₃) (B : TOp τ b ω₁ ω₂) (Cc : TOp τ c ω ω₁) :
    (cprod (K₄ h) g t A (cprod K₃ h s B Cc)).1 = uprod₃ A B Cc ∘ₗ
      (((K₃.rtree hτ K₄).pull _ (comm_assoc (τ a) (τ b) (τ c))).b g ⟨h, s, t⟩).rTensor W := by
  refine TensorProduct.ext' fun v w => ?_
  change A.1 ((cprod K₃ h s B Cc).1.lTensor (X a) (TensorProduct.assoc ℂ _ _ _ ((K₄ h).b g t v ⊗ₜ w)))
    = uprod₃ A B Cc ((TensorProduct.assoc ℂ _ _ _).symm ((K₃.b h s).lTensor (X a) ((K₄ h).b g t v)) ⊗ₜ w)
  generalize (K₄ h).b g t v = T
  induction T using TensorProduct.inductionOn with
  | add T T' h h' => simp only [TensorProduct.add_tmul, map_add, h, h']
  | tmul p q =>
    change A.1 (p ⊗ₜ uprod B Cc (K₃.b h s q ⊗ₜ w)) = uprod₃ A B Cc ((TensorProduct.assoc ℂ _ _ _).symm
      (p ⊗ₜ K₃.b h s q) ⊗ₜ w)
    generalize K₃.b h s q = T
    induction T using TensorProduct.inductionOn with
    | add T T' h h' => simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, h, h']
    | tmul β γ => rfl

/-- **Three operators**: `(A (B C)^h)^g` is a combination of the `((A B)^f C)^g`, with the 6-Γ of the trees. -/
theorem cprod_assoc (K₁ : Decomp ((τ a).tprod (τ b)) τ R) (K₂ : ∀ f, Decomp ((τ f).tprod (τ c)) τ (S f))
    (K₃ : Decomp ((τ b).tprod (τ c)) τ R') (K₄ : ∀ h, Decomp ((τ a).tprod (τ h)) τ (S' h))
    (g h : C) (s : R' h) (t : S' h g) (A : TOp τ a ω₂ ω₃) (B : TOp τ b ω₁ ω₂) (Cc : TOp τ c ω ω₁) :
    (cprod (K₄ h) g t A (cprod K₃ h s B Cc)).1 = ∑ i, (cprod (K₂ i.1) g i.2.2 (cprod K₁ i.1 i.2.1 A B) Cc).1 ∘ₗ
      (gaugeMat ((K₃.rtree hτ K₄).pull _ (comm_assoc (τ a) (τ b) (τ c))) (K₁.tree hτ K₂) g i
        ⟨h, s, t⟩).1.rTensor W := by
  rw [cprod_right hτ]
  simp only [cprod_left hτ]
  refine TensorProduct.ext' fun v w => ?_
  rw [LinearMap.comp_apply, LinearMap.rTensor_tmul, Decomp.b_gauge hτ (K₁.tree hτ K₂), TensorProduct.sum_tmul,
    map_sum, LinearMap.sum_apply]
  rfl

end Three

/-! ### Four operators -/

section Four

variable {a b c d : C}

/-- The uncoupled product `A (1 ⊗ B (1 ⊗ C (1 ⊗ D)))` of four tensor operators on one space. -/
noncomputable def uprod₄ (A : TOp τ a ω ω) (B : TOp τ b ω ω) (Cc : TOp τ c ω ω) (Dd : TOp τ d ω ω) :
    (((X a ⊗[ℂ] X b) ⊗[ℂ] X c) ⊗[ℂ] X d) ⊗[ℂ] W →ₗ[ℂ] W :=
  uprod₃ A B Cc ∘ₗ Dd.1.lTensor _ ∘ₗ (TensorProduct.assoc ℂ ((X a ⊗[ℂ] X b) ⊗[ℂ] X c) (X d) W).toLinearMap

/-- `((A B)^x (C D)^z)^g` is the uncoupled product after the couplings `(ab)(cd)`. -/
theorem cprod_four {x z g : C} {R₀ : C → Type*} [∀ x, Fintype (R₀ x)] [∀ x, DecidableEq (R₀ x)]
    [Fintype (Σ x, R₀ x)] (K : Decomp ((τ x).tprod (τ z)) τ R₀) (K₁ : Decomp ((τ a).tprod (τ b)) τ R)
    (K₂ : Decomp ((τ c).tprod (τ d)) τ R') (r : R x) (s : R' z) (t : R₀ g)
    (A : TOp τ a ω ω) (B : TOp τ b ω ω) (Cc : TOp τ c ω ω) (Dd : TOp τ d ω ω) (v : X g) (w : W) :
    (cprod K g t (cprod K₁ x r A B) (cprod K₂ z s Cc Dd)).1 (v ⊗ₜ w) = uprod₄ A B Cc Dd
      ((TensorProduct.assoc ℂ (X a ⊗[ℂ] X b) (X c) (X d)).symm
        (TensorProduct.map (K₁.b x r) (K₂.b z s) (K.b g t v)) ⊗ₜ w) := by
  change (cprod K₁ x r A B).1 ((cprod K₂ z s Cc Dd).1.lTensor (X x) (TensorProduct.assoc ℂ _ _ _ (K.b g t v ⊗ₜ w)))
    = _
  generalize K.b g t v = T
  induction T using TensorProduct.inductionOn with
  | add T T' h h' => simp only [TensorProduct.add_tmul, map_add, h, h']
  | tmul p q =>
    change uprod A B (K₁.b x r p ⊗ₜ uprod Cc Dd (K₂.b z s q ⊗ₜ w)) = uprod₄ A B Cc Dd
      ((TensorProduct.assoc ℂ (X a ⊗[ℂ] X b) (X c) (X d)).symm (K₁.b x r p ⊗ₜ K₂.b z s q) ⊗ₜ w)
    generalize K₁.b x r p = P
    generalize K₂.b z s q = T
    induction T using TensorProduct.inductionOn with
    | add T T' h h' => simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, h, h']
    | tmul γ δ => rfl

/-- **Exchange of the middle operators**: if `B (1 ⊗ C) = σ C (1 ⊗ B)`, the uncoupled products differ by `σ` and the
middle exchange. -/
theorem uprod₄_swap (A : TOp τ a ω ω) (B : TOp τ b ω ω) (Cc : TOp τ c ω ω) (Dd : TOp τ d ω ω) {σ : ℂ}
    (hBC : ∀ β γ w, B.1 (β ⊗ₜ Cc.1 (γ ⊗ₜ w)) = σ • Cc.1 (γ ⊗ₜ B.1 (β ⊗ₜ w))) (y : ((X a ⊗[ℂ] X b) ⊗[ℂ] X c) ⊗[ℂ] X d)
    (w : W) : uprod₄ A B Cc Dd (y ⊗ₜ w) = σ • uprod₄ A Cc B Dd (midSwap _ _ _ _ y ⊗ₜ w) := by
  have key : uprod₄ A B Cc Dd ∘ₗ (TensorProduct.mk ℂ _ W).flip w
      = σ • (uprod₄ A Cc B Dd ∘ₗ (TensorProduct.mk ℂ _ W).flip w ∘ₗ (midSwap (X a) (X b) (X c) (X d)).toLinearMap) :=
    TensorProduct.ext_fourfold fun α β γ δ => by
      simp [uprod₄, uprod₃, uprod, midSwap_tmul, hBC]
  exact LinearMap.congr_fun key y

variable [DecidableEq C] (hτ : Distinct τ)
variable {R₁₂ R₃₄ R₁₃ R₂₄ : C → Type*}
variable [∀ x, Fintype (R₁₂ x)] [∀ x, DecidableEq (R₁₂ x)] [∀ x, Fintype (R₃₄ x)] [∀ x, DecidableEq (R₃₄ x)]
variable [∀ x, Fintype (R₁₃ x)] [∀ x, DecidableEq (R₁₃ x)] [∀ x, Fintype (R₂₄ x)] [∀ x, DecidableEq (R₂₄ x)]
variable [Fintype (Σ x, R₁₂ x)] [Fintype (Σ x, R₃₄ x)] [Fintype (Σ x, R₁₃ x)] [Fintype (Σ x, R₂₄ x)]
variable {S S' : C → C → C → Type*} [∀ x z y, Fintype (S x z y)] [∀ x z y, DecidableEq (S x z y)]
variable [∀ x z y, Fintype (S' x z y)] [∀ x z y, DecidableEq (S' x z y)]
variable [∀ x z, Fintype (Σ y, S x z y)] [∀ x z, Fintype (Σ y, S' x z y)]

/-- The couplings of `(13)(24)` before the middle exchange. -/
lemma Tc_b (Z : Data9 τ (τ a) (τ b) (τ c) (τ d) R₁₂ R₃₄ R₁₃ R₂₄ S S') (u x z : C) (r : R₁₃ x) (s : R₂₄ z)
    (t : S' x z u) (v : X u) :
    (Tc hτ Z).b u ⟨x, r, z, s, t⟩ v = (TensorProduct.assoc ℂ (X a ⊗[ℂ] X c) (X b) (X d)).symm
      (TensorProduct.map (Z.A₁₃.b x r) (Z.A₂₄.b z s) ((Z.B' x z).b u t v)) := by
  change (TensorProduct.assoc ℂ (X a ⊗[ℂ] X c) (X b) (X d)).symm (((Z.A₁₃.b x r).rTensor (X b ⊗[ℂ] X d))
    (((Z.A₂₄.b z s).lTensor (X x)) ((Z.B' x z).b u t v))) = _
  rw [← LinearMap.comp_apply (LinearMap.rTensor _ _), LinearMap.rTensor_comp_lTensor]

/-- **Four operators**: if `B (1 ⊗ C) = σ C (1 ⊗ B)`, then `((A B)^x (C D)^z)^g` is `σ` times a combination of the
`((A C)^x' (B D)^z')^g`, with the 9-Γ. -/
theorem cprod_nine (Z : Data9 τ (τ a) (τ b) (τ c) (τ d) R₁₂ R₃₄ R₁₃ R₂₄ S S')
    (A : TOp τ a ω ω) (B : TOp τ b ω ω) (Cc : TOp τ c ω ω) (Dd : TOp τ d ω ω) {σ : ℂ}
    (hBC : ∀ β γ w, B.1 (β ⊗ₜ Cc.1 (γ ⊗ₜ w)) = σ • Cc.1 (γ ⊗ₜ B.1 (β ⊗ₜ w)))
    (g x z : C) (r : R₁₂ x) (s : R₃₄ z) (t : S x z g) (v : X g) (w : W) :
    (cprod (Z.B x z) g t (cprod Z.A₁₂ x r A B) (cprod Z.A₃₄ z s Cc Dd)).1 (v ⊗ₜ w)
      = σ • ∑ j : Σ x', R₁₃ x' × Σ z', R₂₄ z' × S' x' z' g,
          (cprod (Z.B' j.1 j.2.2.1) g j.2.2.2.2 (cprod Z.A₁₃ j.1 j.2.1 A Cc) (cprod Z.A₂₄ j.2.2.1 j.2.2.2.1 B Dd)).1
            ((nine hτ Z g j ⟨x, r, z, s, t⟩).1 v ⊗ₜ w) := by
  rw [cprod_four, ← Ta_b, Decomp.b_gauge hτ (Tb hτ Z), TensorProduct.sum_tmul, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨x', r', z', s', t'⟩ := j
  rw [uprod₄_swap A B Cc Dd hBC, cprod_four]
  congr 2
  change midSwap _ _ _ _ ((midSwap _ _ _ _).symm ((Tc hτ Z).b g ⟨x', r', z', s', t'⟩ _)) ⊗ₜ w = _
  rw [LinearEquiv.apply_symm_apply, Tc_b]
  rfl

end Four

end Corep
