import LeanFS.ProdHom
import LeanFS.NineGamma

/-!
# Couplings and recoupling of outer products (stage 156, F3)

Couplings of the spatial factors and of the spin factors give couplings of the outer products, and every gauge
matrix and every 9-Γ of the product is the product of those of the factors: the spatial 9-Γ times the spin 9j.

* `PL R S` : the labels `(r, s)` of a product channel `(x, s)`; `fintypeSigmaPL`.
* `Decomp.outer D D'` : **the product of two complete sets of couplings**, `A ⊗ A'`, complete and orthonormal.
* `gaugeMat_outer` : **the gauge matrix of the product is the Kronecker product**; with real entries (`D = ℝ`) the
  entries multiply (`map_real`).
* `exch_eq` : the middle exchange of the 9-Γ, between the associators, is `tensorTensorTensorComm`.
* `Data9.outer Z Z'` : the couplings of the two trees of four outer products, each the product of the couplings of
  the factors transported by the middle exchange `(ρ ⊠ σ) ⊗ (ρ' ⊠ σ') ≅ (ρ ⊗ ρ') ⊠ (σ ⊗ σ')` (`comm_mid`).
* `nine_outer` : **the 9-Γ of the product is the product of the 9-Γ**: entry by entry, the map of the product
  channel `(u, u')` is `nine Z ⊗ nine Z'` (`mid8` checks the rearrangement of the eight factors); with real entries
  the entries multiply (`nine_outer_real`).
* `Sys.outer` : **the product of two multiplicity-free systems with `D = ℝ` is one** (channels irreducible on the
  linear elements, `T²` one number on the first family), with the couplings `coup` the products of the couplings.
-/

open TensorProduct

namespace Corep

/-! ### Labels of a product -/

/-- The labels of a product channel. -/
abbrev PL {C C' : Type*} (R : C → Type*) (S : C' → Type*) (p : C × C') : Type _ := R p.1 × S p.2

/-- The labels of all product channels. -/
def sigmaPL {C C' : Type*} (R : C → Type*) (S : C' → Type*) : (Σ x, R x) × (Σ s, S s) ≃ Σ p, PL R S p where
  toFun q := ⟨(q.1.1, q.2.1), (q.1.2, q.2.2)⟩
  invFun q := (⟨q.1.1, q.2.1⟩, ⟨q.1.2, q.2.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance fintypeSigmaPL {C C' : Type*} (R : C → Type*) (S : C' → Type*) [Fintype (Σ x, R x)]
    [Fintype (Σ s, S s)] : Fintype (Σ p, PL R S p) :=
  Fintype.ofEquiv _ (sigmaPL R S)

/-! ### Products of couplings -/

section DecompOuter

variable {G₀ H₀ : Type*} [Group G₀] [Group H₀]
variable {C C' : Type*} {X : C → Type*} [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)]
  {Y : C' → Type*} [∀ s, AddCommGroup (Y s)] [∀ s, Module ℂ (Y s)]
  {τ : ∀ x, Cor (antiT (G₀ := G₀)) (X x)} {σ : ∀ s, Cor (antiT (G₀ := H₀)) (Y s)}
variable {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  {ω : Cor (antiT (G₀ := G₀)) W} {ω' : Cor (antiT (G₀ := H₀)) W'}
variable {R R₁ : C → Type*} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]
  [∀ x, Fintype (R₁ x)] [∀ x, DecidableEq (R₁ x)] [Fintype (Σ x, R₁ x)]
  {S S₁ : C' → Type*} [∀ s, Fintype (S s)] [∀ s, DecidableEq (S s)] [Fintype (Σ s, S s)]
  [∀ s, Fintype (S₁ s)] [∀ s, DecidableEq (S₁ s)] [Fintype (Σ s, S₁ s)]

/-- **The product of two complete sets of couplings.** -/
noncomputable def Decomp.outer (D : Decomp ω τ R) (D' : Decomp ω' σ S) :
    Decomp (ω.outer ω') (fun p : C × C' => (τ p.1).outer (σ p.2)) (PL R S) where
  a p i := TensorProduct.map (D.a p.1 i.1) (D'.a p.2 i.2)
  b p i := TensorProduct.map (D.b p.1 i.1) (D'.b p.2 i.2)
  ha p i := comm_outer (D.ha p.1 i.1) (D'.ha p.2 i.2)
  hb p i := comm_outer (D.hb p.1 i.1) (D'.hb p.2 i.2)
  complete w := by
    rw [← (sigmaPL R S).sum_comp, Fintype.sum_prod_type]
    induction w using TensorProduct.inductionOn with
    | tmul v v' =>
      conv_rhs => rw [← D.complete v, ← D'.complete v', TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_tmul, map_tmul]; rfl
    | add x y hx hy => simp only [map_add, Finset.sum_add_distrib, hx, hy]
  orth p i j v := by
    induction v using TensorProduct.inductionOn with
    | tmul a b =>
      rw [map_tmul, map_tmul, D.orth, D'.orth]
      by_cases h1 : i.1 = j.1 <;> by_cases h2 : i.2 = j.2 <;> simp [h1, h2, Prod.ext_iff]
    | add x y hx hy => rw [map_add, map_add, hx, hy]; split_ifs <;> simp

lemma Decomp.outer_a (D : Decomp ω τ R) (D' : Decomp ω' σ S) (p : C × C') (i : PL R S p) :
    (D.outer D').a p i = TensorProduct.map (D.a p.1 i.1) (D'.a p.2 i.2) := rfl

lemma Decomp.outer_b (D : Decomp ω τ R) (D' : Decomp ω' σ S) (p : C × C') (i : PL R S p) :
    (D.outer D').b p i = TensorProduct.map (D.b p.1 i.1) (D'.b p.2 i.2) := rfl

/-- **The gauge matrix of the product is the Kronecker product.** -/
theorem gaugeMat_outer (D : Decomp ω τ R) (D₁ : Decomp ω τ R₁) (D' : Decomp ω' σ S) (D₁' : Decomp ω' σ S₁)
    (p : C × C') (i : PL R₁ S₁ p) (j : PL R S p) :
    (gaugeMat (D.outer D') (D₁.outer D₁') p i j).1 =
      TensorProduct.map (gaugeMat D D₁ p.1 i.1 j.1).1 (gaugeMat D' D₁' p.2 i.2 j.2).1 :=
  (TensorProduct.map_comp _ _ _ _).symm

end DecompOuter

/-- Real numbers on the factors multiply. -/
lemma map_real {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    {f : Module.End ℂ E} {f' : Module.End ℂ F} {c c' : ℝ} (hf : ∀ v, f v = (c : ℂ) • v)
    (hf' : ∀ v, f' v = (c' : ℂ) • v) (x : E ⊗[ℂ] F) : TensorProduct.map f f' x = ((c * c' : ℝ) : ℂ) • x := by
  induction x using TensorProduct.inductionOn with
  | tmul v w => rw [map_tmul, hf, hf', smul_tmul_smul, Complex.ofReal_mul]
  | add x y hx hy => rw [map_add, hx, hy, smul_add]

/-! ### The middle exchange -/

/-- The middle exchange of the 9-Γ between the associators is `tensorTensorTensorComm`. -/
lemma exch_eq (V₁ V₂ V₃ V₄ : Type*) [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    [AddCommGroup V₃] [Module ℂ V₃] [AddCommGroup V₄] [Module ℂ V₄] (y : (V₁ ⊗[ℂ] V₂) ⊗[ℂ] (V₃ ⊗[ℂ] V₄)) :
    TensorProduct.assoc ℂ (V₁ ⊗[ℂ] V₃) V₂ V₄ (midSwap V₁ V₂ V₃ V₄ ((TensorProduct.assoc ℂ (V₁ ⊗[ℂ] V₂) V₃ V₄).symm y))
      = tensorTensorTensorComm ℂ V₁ V₂ V₃ V₄ y := by
  have : (TensorProduct.assoc ℂ (V₁ ⊗[ℂ] V₃) V₂ V₄).toLinearMap ∘ₗ (midSwap V₁ V₂ V₃ V₄).toLinearMap ∘ₗ
      (TensorProduct.assoc ℂ (V₁ ⊗[ℂ] V₂) V₃ V₄).symm.toLinearMap =
      (tensorTensorTensorComm ℂ V₁ V₂ V₃ V₄).toLinearMap :=
    TensorProduct.ext_fourfold' fun a b c d => by simp [midSwap_tmul]
  exact LinearMap.congr_fun this y

/-- The rearrangement of the eight factors in the 9-Γ of a product. -/
lemma mid8 {V₁ V₂ V₃ V₄ F₁ F₂ F₃ F₄ P₁ P₂ Q₁ Q₂ U U' : Type*}
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂] [AddCommGroup V₃] [Module ℂ V₃]
    [AddCommGroup V₄] [Module ℂ V₄] [AddCommGroup F₁] [Module ℂ F₁] [AddCommGroup F₂] [Module ℂ F₂]
    [AddCommGroup F₃] [Module ℂ F₃] [AddCommGroup F₄] [Module ℂ F₄] [AddCommGroup P₁] [Module ℂ P₁]
    [AddCommGroup P₂] [Module ℂ P₂] [AddCommGroup Q₁] [Module ℂ Q₁] [AddCommGroup Q₂] [Module ℂ Q₂]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup U'] [Module ℂ U']
    (g₁₃ : V₁ ⊗[ℂ] V₃ →ₗ[ℂ] P₁) (g₂₄ : V₂ ⊗[ℂ] V₄ →ₗ[ℂ] P₂) (g₁₃' : F₁ ⊗[ℂ] F₃ →ₗ[ℂ] Q₁)
    (g₂₄' : F₂ ⊗[ℂ] F₄ →ₗ[ℂ] Q₂) (f : P₁ ⊗[ℂ] P₂ →ₗ[ℂ] U) (f' : Q₁ ⊗[ℂ] Q₂ →ₗ[ℂ] U')
    (s₁ : V₁ ⊗[ℂ] V₂) (s₂ : V₃ ⊗[ℂ] V₄) (s₁' : F₁ ⊗[ℂ] F₂) (s₂' : F₃ ⊗[ℂ] F₄) :
    TensorProduct.map f f' (tensorTensorTensorComm ℂ P₁ Q₁ P₂ Q₂
      (TensorProduct.map (TensorProduct.map g₁₃ g₁₃' ∘ₗ (tensorTensorTensorComm ℂ V₁ F₁ V₃ F₃).toLinearMap)
        (TensorProduct.map g₂₄ g₂₄' ∘ₗ (tensorTensorTensorComm ℂ V₂ F₂ V₄ F₄).toLinearMap)
        (tensorTensorTensorComm ℂ (V₁ ⊗[ℂ] F₁) (V₂ ⊗[ℂ] F₂) (V₃ ⊗[ℂ] F₃) (V₄ ⊗[ℂ] F₄)
          (tensorTensorTensorComm ℂ V₁ V₂ F₁ F₂ (s₁ ⊗ₜ s₁') ⊗ₜ tensorTensorTensorComm ℂ V₃ V₄ F₃ F₄ (s₂ ⊗ₜ s₂')))))
      = f (TensorProduct.map g₁₃ g₂₄ (tensorTensorTensorComm ℂ V₁ V₂ V₃ V₄ (s₁ ⊗ₜ s₂))) ⊗ₜ
        f' (TensorProduct.map g₁₃' g₂₄' (tensorTensorTensorComm ℂ F₁ F₂ F₃ F₄ (s₁' ⊗ₜ s₂'))) := by
  induction s₁ using TensorProduct.inductionOn with
  | add x y hx hy => simp only [add_tmul, map_add, hx, hy]
  | tmul a₁ a₂ =>
  induction s₂ using TensorProduct.inductionOn with
  | add x y hx hy => simp only [add_tmul, tmul_add, map_add, hx, hy]
  | tmul a₃ a₄ =>
  induction s₁' using TensorProduct.inductionOn with
  | add x y hx hy => simp only [add_tmul, tmul_add, map_add, hx, hy]
  | tmul b₁ b₂ =>
  induction s₂' using TensorProduct.inductionOn with
  | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
  | tmul b₃ b₄ => simp

/-! ### The 9-Γ of a product -/

section NineOuter

variable {G₀ H₀ : Type*} [Group G₀] [Group H₀]
variable {C C' : Type*} [DecidableEq C] [DecidableEq C']
variable {X : C → Type*} [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)]
  {Y : C' → Type*} [∀ s, AddCommGroup (Y s)] [∀ s, Module ℂ (Y s)]
  {τ : ∀ x, Cor (antiT (G₀ := G₀)) (X x)} {σ : ∀ s, Cor (antiT (G₀ := H₀)) (Y s)}
variable {V₁ V₂ V₃ V₄ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  [AddCommGroup V₃] [Module ℂ V₃] [AddCommGroup V₄] [Module ℂ V₄]
  {ρ₁ : Cor (antiT (G₀ := G₀)) V₁} {ρ₂ : Cor (antiT (G₀ := G₀)) V₂} {ρ₃ : Cor (antiT (G₀ := G₀)) V₃}
  {ρ₄ : Cor (antiT (G₀ := G₀)) V₄}
variable {F₁ F₂ F₃ F₄ : Type*} [AddCommGroup F₁] [Module ℂ F₁] [AddCommGroup F₂] [Module ℂ F₂]
  [AddCommGroup F₃] [Module ℂ F₃] [AddCommGroup F₄] [Module ℂ F₄]
  {σ₁ : Cor (antiT (G₀ := H₀)) F₁} {σ₂ : Cor (antiT (G₀ := H₀)) F₂} {σ₃ : Cor (antiT (G₀ := H₀)) F₃}
  {σ₄ : Cor (antiT (G₀ := H₀)) F₄}
variable {R₁₂ R₃₄ R₁₃ R₂₄ : C → Type*}
  [∀ x, Fintype (R₁₂ x)] [∀ x, DecidableEq (R₁₂ x)] [∀ x, Fintype (R₃₄ x)] [∀ x, DecidableEq (R₃₄ x)]
  [∀ x, Fintype (R₁₃ x)] [∀ x, DecidableEq (R₁₃ x)] [∀ x, Fintype (R₂₄ x)] [∀ x, DecidableEq (R₂₄ x)]
  [Fintype (Σ x, R₁₂ x)] [Fintype (Σ x, R₃₄ x)] [Fintype (Σ x, R₁₃ x)] [Fintype (Σ x, R₂₄ x)]
  {S S' : C → C → C → Type*} [∀ x z y, Fintype (S x z y)] [∀ x z y, DecidableEq (S x z y)]
  [∀ x z y, Fintype (S' x z y)] [∀ x z y, DecidableEq (S' x z y)]
  [∀ x z, Fintype (Σ y, S x z y)] [∀ x z, Fintype (Σ y, S' x z y)]
variable {Q₁₂ Q₃₄ Q₁₃ Q₂₄ : C' → Type*}
  [∀ x, Fintype (Q₁₂ x)] [∀ x, DecidableEq (Q₁₂ x)] [∀ x, Fintype (Q₃₄ x)] [∀ x, DecidableEq (Q₃₄ x)]
  [∀ x, Fintype (Q₁₃ x)] [∀ x, DecidableEq (Q₁₃ x)] [∀ x, Fintype (Q₂₄ x)] [∀ x, DecidableEq (Q₂₄ x)]
  [Fintype (Σ x, Q₁₂ x)] [Fintype (Σ x, Q₃₄ x)] [Fintype (Σ x, Q₁₃ x)] [Fintype (Σ x, Q₂₄ x)]
  {T T' : C' → C' → C' → Type*} [∀ x z y, Fintype (T x z y)] [∀ x z y, DecidableEq (T x z y)]
  [∀ x z y, Fintype (T' x z y)] [∀ x z y, DecidableEq (T' x z y)]
  [∀ x z, Fintype (Σ y, T x z y)] [∀ x z, Fintype (Σ y, T' x z y)]

/-- **The couplings of the two trees of four outer products**: products of the couplings of the factors,
transported by the middle exchange. -/
noncomputable def Data9.outer (Z : Data9 τ ρ₁ ρ₂ ρ₃ ρ₄ R₁₂ R₃₄ R₁₃ R₂₄ S S')
    (Z' : Data9 σ σ₁ σ₂ σ₃ σ₄ Q₁₂ Q₃₄ Q₁₃ Q₂₄ T T') :
    Data9 (fun p : C × C' => (τ p.1).outer (σ p.2)) (ρ₁.outer σ₁) (ρ₂.outer σ₂) (ρ₃.outer σ₃) (ρ₄.outer σ₄)
      (PL R₁₂ Q₁₂) (PL R₃₄ Q₃₄) (PL R₁₃ Q₁₃) (PL R₂₄ Q₂₄)
      (fun x z => PL (S x.1 z.1) (T x.2 z.2)) (fun x z => PL (S' x.1 z.1) (T' x.2 z.2)) where
  A₁₂ := (Z.A₁₂.outer Z'.A₁₂).pull (tensorTensorTensorComm ℂ V₁ F₁ V₂ F₂) (comm_mid ρ₁ σ₁ ρ₂ σ₂)
  A₃₄ := (Z.A₃₄.outer Z'.A₃₄).pull (tensorTensorTensorComm ℂ V₃ F₃ V₄ F₄) (comm_mid ρ₃ σ₃ ρ₄ σ₄)
  A₁₃ := (Z.A₁₃.outer Z'.A₁₃).pull (tensorTensorTensorComm ℂ V₁ F₁ V₃ F₃) (comm_mid ρ₁ σ₁ ρ₃ σ₃)
  A₂₄ := (Z.A₂₄.outer Z'.A₂₄).pull (tensorTensorTensorComm ℂ V₂ F₂ V₄ F₄) (comm_mid ρ₂ σ₂ ρ₄ σ₄)
  B x z := ((Z.B x.1 z.1).outer (Z'.B x.2 z.2)).pull (tensorTensorTensorComm ℂ (X x.1) (Y x.2) (X z.1) (Y z.2))
    (comm_mid (τ x.1) (σ x.2) (τ z.1) (σ z.2))
  B' x z := ((Z.B' x.1 z.1).outer (Z'.B' x.2 z.2)).pull (tensorTensorTensorComm ℂ (X x.1) (Y x.2) (X z.1) (Y z.2))
    (comm_mid (τ x.1) (σ x.2) (τ z.1) (σ z.2))

/-- **The 9-Γ of the product is the product of the 9-Γ of the factors.** -/
theorem nine_outer (hτ : Distinct τ) (hσ : Distinct σ) (hP : Distinct (fun p : C × C' => (τ p.1).outer (σ p.2)))
    (Z : Data9 τ ρ₁ ρ₂ ρ₃ ρ₄ R₁₂ R₃₄ R₁₃ R₂₄ S S') (Z' : Data9 σ σ₁ σ₂ σ₃ σ₄ Q₁₂ Q₃₄ Q₁₃ Q₂₄ T T')
    (u x z x' z' : C × C') (r : PL R₁₂ Q₁₂ x) (s : PL R₃₄ Q₃₄ z) (t : PL (S x.1 z.1) (T x.2 z.2) u)
    (r' : PL R₁₃ Q₁₃ x') (s' : PL R₂₄ Q₂₄ z') (t' : PL (S' x'.1 z'.1) (T' x'.2 z'.2) u) :
    (nine hP (Z.outer Z') u ⟨x', r', z', s', t'⟩ ⟨x, r, z, s, t⟩).1 =
      TensorProduct.map (nine hτ Z u.1 ⟨x'.1, r'.1, z'.1, s'.1, t'.1⟩ ⟨x.1, r.1, z.1, s.1, t.1⟩).1
        (nine hσ Z' u.2 ⟨x'.2, r'.2, z'.2, s'.2, t'.2⟩ ⟨x.2, r.2, z.2, s.2, t.2⟩).1 := by
  refine TensorProduct.ext' fun v v' => ?_
  rw [nine_apply, map_tmul, nine_apply, nine_apply, exch_eq, exch_eq, exch_eq]
  simp only [Data9.outer, Decomp.pull, Decomp.outer, LinearMap.comp_apply, LinearEquiv.coe_coe, map_tmul,
    tensorTensorTensorComm_symm]
  generalize (Z.B x.1 z.1).b u.1 t.1 v = y
  generalize (Z'.B x.2 z.2).b u.2 t.2 v' = y'
  induction y using TensorProduct.inductionOn with
  | add y₁ y₂ h₁ h₂ => simp only [add_tmul, map_add, h₁, h₂]
  | tmul a b =>
  induction y' using TensorProduct.inductionOn with
  | add y₁ y₂ h₁ h₂ => simp only [tmul_add, map_add, h₁, h₂]
  | tmul a' b' =>
    simp only [tensorTensorTensorComm_tmul, map_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe]
    exact mid8 _ _ _ _ _ _ _ _ _ _

/-- With real entries (`D = ℝ`), **the entry of the 9-Γ of the product is the product of the entries.** -/
theorem nine_outer_real (hτ : Distinct τ) (hσ : Distinct σ)
    (hP : Distinct (fun p : C × C' => (τ p.1).outer (σ p.2)))
    (Z : Data9 τ ρ₁ ρ₂ ρ₃ ρ₄ R₁₂ R₃₄ R₁₃ R₂₄ S S') (Z' : Data9 σ σ₁ σ₂ σ₃ σ₄ Q₁₂ Q₃₄ Q₁₃ Q₂₄ T T')
    (u x z x' z' : C × C') (r : PL R₁₂ Q₁₂ x) (s : PL R₃₄ Q₃₄ z) (t : PL (S x.1 z.1) (T x.2 z.2) u)
    (r' : PL R₁₃ Q₁₃ x') (s' : PL R₂₄ Q₂₄ z') (t' : PL (S' x'.1 z'.1) (T' x'.2 z'.2) u) {c c' : ℝ}
    (hc : ∀ v, (nine hτ Z u.1 ⟨x'.1, r'.1, z'.1, s'.1, t'.1⟩ ⟨x.1, r.1, z.1, s.1, t.1⟩).1 v = (c : ℂ) • v)
    (hc' : ∀ v, (nine hσ Z' u.2 ⟨x'.2, r'.2, z'.2, s'.2, t'.2⟩ ⟨x.2, r.2, z.2, s.2, t.2⟩).1 v = (c' : ℂ) • v)
    (w : X u.1 ⊗[ℂ] Y u.2) :
    (nine hP (Z.outer Z') u ⟨x', r', z', s', t'⟩ ⟨x, r, z, s, t⟩).1 w = ((c * c' : ℝ) : ℂ) • w := by
  rw [nine_outer hτ hσ hP]
  exact map_real hc hc' w

end NineOuter

end Corep

/-! ### Products of multiplicity-free systems -/

namespace Sys

open Corep

variable {G₀ H₀ : Type*} [Group G₀] [Group H₀]
variable {C C' : Type*} [DecidableEq C] [DecidableEq C']
variable {X : C → Type*} [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)]
  {Y : C' → Type*} [∀ s, AddCommGroup (Y s)] [∀ s, Module ℂ (Y s)]
  {τ : ∀ x, Cor (antiT (G₀ := G₀)) (X x)} {σ : ∀ s, Cor (antiT (G₀ := H₀)) (Y s)}
variable {L : C → C → C → Type*} [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)]
  [∀ x y, Fintype (Σ z, L x y z)]
  {L' : C' → C' → C' → Type*} [∀ x y z, Fintype (L' x y z)] [∀ x y z, DecidableEq (L' x y z)]
  [∀ x y, Fintype (Σ z, L' x y z)]

/-- **The product of two multiplicity-free systems with `D = ℝ`** is again one, when the channels are irreducible
already on the linear elements and `T²` is one number on the first family (`1` for a spatial group). -/
noncomputable def outer (S : Sys τ L) (S' : Sys σ L') (hτl : ∀ x, IrrLin (τ x)) (hσl : ∀ s, IrrLin (σ s))
    (c : ℂ) (hc0 : c ≠ 0) (hcτ : ∀ x v, (τ x).op trT ((τ x).op trT v) = c • v)
    (ε : C' → ℂ) (hε0 : ∀ s, ε s ≠ 0) (hεσ : ∀ s w, (σ s).op trT ((σ s).op trT w) = ε s • w) :
    Sys (fun p : C × C' => (τ p.1).outer (σ p.2)) (fun x y => PL (L x.1 y.1) (L' x.2 y.2)) where
  distinct := by
    have := S.fin
    have := S'.fin
    exact distinct_outer τ σ S.distinct S'.distinct hτl hσl c hc0 hcτ ε hε0 hεσ
  real {x} f hf := by
    have := S.fin x.1
    have := S'.fin x.2
    exact endo_real_outer (hτl x.1) (hσl x.2) hf
  coup x y := ((S.coup x.1 y.1).outer (S'.coup x.2 y.2)).pull
    (tensorTensorTensorComm ℂ (X x.1) (Y x.2) (X y.1) (Y y.2)) (comm_mid (τ x.1) (σ x.2) (τ y.1) (σ y.2))
  uniq p q := Prod.ext (S.uniq _ _) (S'.uniq _ _)
  o := (S.o, S'.o)
  lab0 x := (S.lab0 x.1, S'.lab0 x.2)
  eq_of_lab p := Prod.ext (S.eq_of_lab p.1) (S'.eq_of_lab p.2)
  fin x := by
    have := S.fin x.1
    have := S'.fin x.2
    infer_instance

end Sys
