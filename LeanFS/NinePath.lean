import LeanFS.NineSys
import LeanFS.PairCreate

/-!
# The 9-Γ as a sum of recoupling numbers (stage B2)

For multiplicity free couplings with `D = ℝ` (`Sys`), the 9-Γ of four channels `e₁ e₂ e₃ e₄` is a sum of
products of the recoupling numbers already in the library, along the path of trees
`(12)(34) → ((12)3)4 → (1(23))4 → ((13)2)4 → (13)(24)`:
* `exchange`, `exch_sum` : the inner exchange `(12)3 → (13)2` of three channels is
  `Σ_w κ_L · s · κ_W` (`IsRecW`, then `IsSwap` and `IsRecL`), with `w` the channel of `(23)`.
* `nine_sum` : **the entry of the 9-Γ** is `Σ_y Σ_w κ_W · κ_L · s · κ_W · κ_L`, with `y` the channel of `(12)3`
  (and of `(13)2`).
-/

open TensorProduct Corep

namespace Corep

variable {V₁ V₂ V₃ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
variable [AddCommGroup V₃] [Module ℂ V₃]

/-- The inner exchange `(1 ⊗ 2) ⊗ 3 ≃ (1 ⊗ 3) ⊗ 2`; `midSwap` is `inSwap ⊗ 1`. -/
noncomputable def inSwap (V₁ V₂ V₃ : Type*) [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    [AddCommGroup V₃] [Module ℂ V₃] : ((V₁ ⊗[ℂ] V₂) ⊗[ℂ] V₃) ≃ₗ[ℂ] ((V₁ ⊗[ℂ] V₃) ⊗[ℂ] V₂) :=
  (TensorProduct.assoc ℂ V₁ V₂ V₃).trans
    ((LinearEquiv.lTensor V₁ (TensorProduct.comm ℂ V₂ V₃)).trans (TensorProduct.assoc ℂ V₁ V₃ V₂).symm)

lemma midSwap_eq_inSwap (V₄ : Type*) [AddCommGroup V₄] [Module ℂ V₄] :
    midSwap V₁ V₂ V₃ V₄ = LinearEquiv.rTensor V₄ (inSwap V₁ V₂ V₃) := rfl

lemma inSwap_eq : (inSwap V₁ V₂ V₃).toLinearMap = (TensorProduct.assoc ℂ V₁ V₃ V₂).symm.toLinearMap ∘ₗ
    (TensorProduct.comm ℂ V₂ V₃).toLinearMap.lTensor V₁ ∘ₗ (TensorProduct.assoc ℂ V₁ V₂ V₃).toLinearMap := by
  refine TensorProduct.ext_threefold fun a b c => ?_
  simp [inSwap]

variable {G : Type*} [Group G] {anti : G → Bool}

theorem comm_inSwap (ρ₁ : Cor anti V₁) (ρ₂ : Cor anti V₂) (ρ₃ : Cor anti V₃) :
    Comm ((ρ₁.tprod ρ₂).tprod ρ₃) ((ρ₁.tprod ρ₃).tprod ρ₂) (inSwap V₁ V₂ V₃).toLinearMap := by
  rw [inSwap_eq]
  exact Comm.comp (Comm.symm (comm_assoc ρ₁ ρ₃ ρ₂))
    (Comm.comp (comm_lTensor ρ₁ (comm_tcomm ρ₂ ρ₃)) (comm_assoc ρ₁ ρ₂ ρ₃))

/-- `inSwap` after `assoc⁻¹` is `assoc⁻¹` after the exchange of the last two factors. -/
lemma inSwap_assoc_symm (w : V₁ ⊗[ℂ] (V₂ ⊗[ℂ] V₃)) :
    inSwap V₁ V₂ V₃ ((TensorProduct.assoc ℂ V₁ V₂ V₃).symm w)
      = (TensorProduct.assoc ℂ V₁ V₃ V₂).symm ((TensorProduct.comm ℂ V₂ V₃).toLinearMap.lTensor V₁ w) := by
  simp [inSwap]
  rfl

lemma lTensor_fsum {M N P ι : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    [AddCommGroup P] [Module ℂ P] [Fintype ι] (f : ι → N →ₗ[ℂ] P) :
    (∑ i, f i).lTensor M = ∑ i, (f i).lTensor M :=
  TensorProduct.ext' fun a b => by simp [LinearMap.sum_apply, TensorProduct.tmul_sum]

/-- An entry of a matrix product over `endo`, applied to a vector. -/
lemma endo_mul_apply {E : Type*} [AddCommGroup E] [Module ℂ E] {ρ : Cor anti E} {ι κ μ : Type*} [Fintype κ]
    (M : Matrix ι κ (endo ρ)) (N : Matrix κ μ (endo ρ)) (j : ι) (i : μ) (v : E) :
    ((M * N) j i).1 v = ∑ k, (M j k).1 ((N k i).1 v) := by
  rw [Matrix.mul_apply]
  simp only [AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply]
  rfl
section Core9

variable {V₄ P Q Q' Y : Type*} [AddCommGroup V₄] [Module ℂ V₄] [AddCommGroup P] [Module ℂ P]
variable [AddCommGroup Q] [Module ℂ Q] [AddCommGroup Q'] [Module ℂ Q'] [AddCommGroup Y] [Module ℂ Y]

lemma core9a (g : V₁ ⊗[ℂ] V₂ →ₗ[ℂ] P) (f : Q →ₗ[ℂ] V₁ ⊗[ℂ] V₂) (h : Q' →ₗ[ℂ] V₃ ⊗[ℂ] V₄) (w : Q ⊗[ℂ] Q') :
    (g.rTensor V₃).rTensor V₄ ((TensorProduct.assoc ℂ (V₁ ⊗[ℂ] V₂) V₃ V₄).symm (TensorProduct.map f h w))
      = (TensorProduct.assoc ℂ P V₃ V₄).symm ((g ∘ₗ f).rTensor (V₃ ⊗[ℂ] V₄) (h.lTensor Q w)) := by
  induction w using TensorProduct.inductionOn with
  | add w w' hw hw' => simp only [map_add, hw, hw']
  | tmul a c =>
    rw [TensorProduct.map_tmul, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, LinearMap.comp_apply]
    generalize f a = α
    generalize h c = β
    induction β using TensorProduct.inductionOn with
    | add β β' hβ hβ' => simp only [TensorProduct.tmul_add, map_add, hβ, hβ']
    | tmul b₃ b₄ =>
      induction α using TensorProduct.inductionOn with
      | add α α' hα hα' => simp only [TensorProduct.add_tmul, map_add, hα, hα']
      | tmul b₁ b₂ => simp

lemma core9b (g : V₁ ⊗[ℂ] V₃ →ₗ[ℂ] P) (h : V₂ ⊗[ℂ] V₄ →ₗ[ℂ] Q') (f₁ : Q →ₗ[ℂ] V₁ ⊗[ℂ] V₃)
    (f₂ : Y →ₗ[ℂ] Q ⊗[ℂ] V₂) (w : Y ⊗[ℂ] V₄) :
    TensorProduct.map g h (TensorProduct.assoc ℂ (V₁ ⊗[ℂ] V₃) V₂ V₄ ((f₁.rTensor V₂ ∘ₗ f₂).rTensor V₄ w))
      = h.lTensor P (TensorProduct.assoc ℂ P V₂ V₄ (((g ∘ₗ f₁).rTensor V₂ ∘ₗ f₂).rTensor V₄ w)) := by
  induction w using TensorProduct.inductionOn with
  | add w w' hw hw' => simp only [map_add, hw, hw']
  | tmul a d =>
    simp only [LinearMap.rTensor_tmul, LinearMap.comp_apply]
    generalize f₂ a = β
    induction β using TensorProduct.inductionOn with
    | add β β' hβ hβ' => simp only [map_add, TensorProduct.add_tmul, hβ, hβ']
    | tmul q b => simp

lemma midSwap_rTensor (f : Y →ₗ[ℂ] (V₁ ⊗[ℂ] V₃) ⊗[ℂ] V₂) (w : Y ⊗[ℂ] V₄) :
    midSwap V₁ V₂ V₃ V₄ (((inSwap V₁ V₂ V₃).symm.toLinearMap ∘ₗ f).rTensor V₄ w) = f.rTensor V₄ w := by
  induction w using TensorProduct.inductionOn with
  | add w w' hw hw' => simp only [map_add, hw, hw']
  | tmul a d => rw [midSwap_eq_inSwap]; simp

end Core9

end Corep
namespace Sys

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} [DecidableEq C] {X : C → Type*}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {L : C → C → C → Type*} [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)]
variable [∀ x y, Fintype (Σ z, L x y z)] (S : Sys τ L)

/-! ### The recoupling numbers on all vectors -/

variable {S} in
lemma IsRecL.map {e x y x' z₀ z : C} {p₁ : L e x x'} {q : L x' y z} {p₀ : L x y z₀} {p : L e z₀ z} {κ : ℝ}
    (h : S.IsRecL p₁ q p₀ p κ) (t : X e ⊗[ℂ] X z₀) :
    (S.coup x' y).a z q (((S.coup e x).a x' p₁).rTensor (X y) ((TensorProduct.assoc ℂ (X e) (X x) (X y)).symm
      (((S.coup x y).b z₀ p₀).lTensor (X e) t))) = (κ : ℂ) • (S.coup e z₀).a z p t := by
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb, map_add, smul_add]
  | tmul v u =>
    rw [← h v u, LinearMap.lTensor_tmul]
    congr 1
    generalize (S.coup x y).b z₀ p₀ u = t
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => rw [TensorProduct.tmul_add, map_add, map_add, ha, hb, map_add]
    | tmul a b => rfl

variable {S} in
lemma IsRecW.map {e₁ e₂ π z₀ z₁ z : C} {l : L e₁ e₂ π} {p' : L e₂ z₀ z₁} {p : L e₁ z₁ z} {q : L π z₀ z}
    {w : ℝ} (h : S.IsRecW l p' p q w) (t : X π ⊗[ℂ] X z₀) :
    (S.coup e₁ z₁).a z p (((S.coup e₂ z₀).a z₁ p').lTensor (X e₁)
      (TensorProduct.assoc ℂ _ _ _ (((S.coup e₁ e₂).b π l).rTensor (X z₀) t)))
      = (w : ℂ) • (S.coup π z₀).a z q t := by
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb, map_add, smul_add]
  | tmul v u => exact h v u

variable {S} in
/-- The exchange of a coupling, as a combination of the exchanged couplings. -/
lemma IsSwap.comm_b {x y z : C} {p : L x y z} {s : L y x z → ℝ} (h : ∀ q, S.IsSwap p q (s q)) (v : X z) :
    TensorProduct.comm ℂ (X x) (X y) ((S.coup x y).b z p v) = ∑ q, (s q : ℂ) • (S.coup y x).b z q v := by
  conv_lhs => rw [← (S.coup y x).complete (TensorProduct.comm ℂ (X x) (X y) ((S.coup x y).b z p v))]
  rw [sum_channel z]
  · refine Finset.sum_congr rfl fun q _ => ?_
    change (S.coup y x).b z q ((S.coup y x).a z q (TensorProduct.comm ℂ (X x) (X y) ((S.coup x y).b z p v))) = _
    rw [h q, map_smul]
  · rintro ⟨z', q⟩ hz
    have hc : Comm (τ z) (τ z') ((S.coup y x).a z' q ∘ₗ (TensorProduct.comm ℂ (X x) (X y)).toLinearMap ∘ₗ
        (S.coup x y).b z p) :=
      Comm.comp ((S.coup y x).ha z' q) (Comm.comp (comm_tcomm (τ x) (τ y)) ((S.coup x y).hb z p))
    have h0 := (schur (S.distinct.1 z) (S.distinct.1 z') _ hc).resolve_right
      (S.distinct.2 z z' (Ne.symm hz) _ hc)
    change (S.coup y x).b z' q (((S.coup y x).a z' q ∘ₗ (TensorProduct.comm ℂ (X x) (X y)).toLinearMap ∘ₗ
      (S.coup x y).b z p) v) = 0
    rw [h0, LinearMap.zero_apply, map_zero]

/-! ### The exchange of three channels -/

section Exchange

variable (e₁ e₂ e₃ : C)

/-- `(12)3`. -/
noncomputable def P₁ : Decomp (((τ e₁).tprod (τ e₂)).tprod (τ e₃)) τ (fun y => Σ x, L e₁ e₂ x × L x e₃ y) :=
  (S.coup e₁ e₂).tree S.distinct fun x => S.coup x e₃

/-- `1(23)`, on the space of `(12)3`. -/
noncomputable def Q₂ : Decomp (((τ e₁).tprod (τ e₂)).tprod (τ e₃)) τ (fun y => Σ w, L e₂ e₃ w × L e₁ w y) :=
  ((S.coup e₂ e₃).rtree S.distinct fun w => S.coup e₁ w).pull _ (comm_assoc (τ e₁) (τ e₂) (τ e₃))

/-- `(13)2`, on the space of `(12)3` through the inner exchange. -/
noncomputable def P₁' : Decomp (((τ e₁).tprod (τ e₂)).tprod (τ e₃)) τ (fun y => Σ x, L e₁ e₃ x × L x e₂ y) :=
  ((S.coup e₁ e₃).tree S.distinct fun x => S.coup x e₂).pull _ (comm_inSwap (τ e₁) (τ e₂) (τ e₃))

/-- **The exchange `(12)3 → (13)2`**: the gauge matrix of three channels. -/
noncomputable def exchange (y : C) := gaugeMat (S.P₁ e₁ e₂ e₃) (S.P₁' e₁ e₂ e₃) y

variable {e₁ e₂ e₃}

/-- `(12)3 → 1(23)`: the number `κ_W`. -/
lemma edgeW {x y w : C} {r : L e₁ e₂ x} {q : L x e₃ y} {l : L e₂ e₃ w} {m : L e₁ w y} {W : ℝ}
    (h : S.IsRecW r l m q W) (v : X y) :
    (gaugeMat (S.P₁ e₁ e₂ e₃) (S.Q₂ e₁ e₂ e₃) y ⟨w, l, m⟩ ⟨x, r, q⟩).1 v = (W : ℂ) • v := by
  change (S.coup e₁ w).a y m (((S.coup e₂ e₃).a w l).lTensor (X e₁)
    (TensorProduct.assoc ℂ _ _ _ (((S.coup e₁ e₂).b x r).rTensor (X e₃) ((S.coup x e₃).b y q v)))) = _
  rw [h.map, (S.coup x e₃).orth, ite_eq_left rfl]

/-- `1(23) → (13)2`: the exchange `s` of `(23)`, then the number `κ_L`. -/
lemma edgeSL {x y w : C} {r' : L e₁ e₃ x} {q' : L x e₂ y} {l : L e₂ e₃ w} {m : L e₁ w y}
    {s : L e₃ e₂ w → ℝ} (hs : ∀ l', S.IsSwap l l' (s l')) {κ : L e₃ e₂ w → ℝ}
    (hκ : ∀ l', S.IsRecL r' q' l' m (κ l')) (v : X y) :
    (gaugeMat (S.Q₂ e₁ e₂ e₃) (S.P₁' e₁ e₂ e₃) y ⟨x, r', q'⟩ ⟨w, l, m⟩).1 v
      = (∑ l', (κ l' * s l' : ℝ) : ℂ) • v := by
  change (S.coup x e₂).a y q' (((S.coup e₁ e₃).a x r').rTensor (X e₂) (inSwap _ _ _
    ((TensorProduct.assoc ℂ _ _ _).symm (((S.coup e₂ e₃).b w l).lTensor (X e₁) ((S.coup e₁ w).b y m v))))) = _
  rw [inSwap_assoc_symm, ← LinearMap.lTensor_comp_apply]
  have e : (TensorProduct.comm ℂ (X e₂) (X e₃)).toLinearMap ∘ₗ (S.coup e₂ e₃).b w l
      = ∑ l', (s l' : ℂ) • (S.coup e₃ e₂).b w l' :=
    LinearMap.ext fun u => by
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe, IsSwap.comm_b hs, LinearMap.sum_apply]
      rfl
  rw [e, lTensor_fsum, LinearMap.sum_apply]
  simp only [LinearMap.lTensor_smul, LinearMap.smul_apply, map_sum, map_smul, IsRecL.map (hκ _),
    (S.coup e₁ w).orth, ↓reduceIte, Complex.ofReal_mul, Finset.sum_smul, smul_smul]
  exact Finset.sum_congr rfl fun l' _ => by rw [mul_comm]

/-- **The exchange of three channels as a sum**: `Σ_w Σ κ_L · s · κ_W`, `w` the channel of `(23)`. -/
theorem exch_sum {x x' y : C} (r : L e₁ e₂ x) (q : L x e₃ y) (r' : L e₁ e₃ x') (q' : L x' e₂ y)
    {W : ∀ w, L e₂ e₃ w → L e₁ w y → ℝ} (hW : ∀ w l m, S.IsRecW r l m q (W w l m))
    {s : ∀ w, L e₂ e₃ w → L e₃ e₂ w → ℝ} (hs : ∀ w l l', S.IsSwap l l' (s w l l'))
    {κ : ∀ w, L e₃ e₂ w → L e₁ w y → ℝ} (hκ : ∀ w l' m, S.IsRecL r' q' l' m (κ w l' m)) (v : X y) :
    (S.exchange e₁ e₂ e₃ y ⟨x', r', q'⟩ ⟨x, r, q⟩).1 v = ((∑ j : Σ w, L e₂ e₃ w, ∑ m : L e₁ j.1 y,
      ∑ l' : L e₃ e₂ j.1, κ j.1 l' m * s j.1 j.2 l' * W j.1 j.2 m : ℝ) : ℂ) • v := by
  rw [exchange, gaugeMat_trans S.distinct _ (S.Q₂ e₁ e₂ e₃), endo_mul_apply, sum_lab]
  simp only [edgeW S (hW _ _ _), edgeSL S (hs _ _) (fun l' => hκ _ l' _), smul_smul,
    Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_smul, Finset.sum_mul]

end Exchange

/-! ### The 9-Γ -/

section Nine

variable (e₁ e₂ e₃ e₄ : C)

/-- The data of the 9-Γ from the couplings of `S`. -/
noncomputable def data9 : Data9 τ (τ e₁) (τ e₂) (τ e₃) (τ e₄) (L e₁ e₂) (L e₃ e₄) (L e₁ e₃) (L e₂ e₄) L L :=
  ⟨S.coup e₁ e₂, S.coup e₃ e₄, S.coup e₁ e₃, S.coup e₂ e₄, S.coup, S.coup⟩

/-- `((12)3)4`. -/
noncomputable def tr₁ : Decomp ((((τ e₁).tprod (τ e₂)).tprod (τ e₃)).tprod (τ e₄)) τ
    (fun u => Σ y, (Σ x, L e₁ e₂ x × L x e₃ y) × L y e₄ u) :=
  (S.P₁ e₁ e₂ e₃).tree S.distinct fun y => S.coup y e₄

/-- `((13)2)4`, on the space of `((12)3)4`. -/
noncomputable def tr₁' : Decomp ((((τ e₁).tprod (τ e₂)).tprod (τ e₃)).tprod (τ e₄)) τ
    (fun u => Σ y, (Σ x, L e₁ e₃ x × L x e₂ y) × L y e₄ u) :=
  (S.P₁' e₁ e₂ e₃).tree S.distinct fun y => S.coup y e₄

variable {e₁ e₂ e₃ e₄}

lemma edge1_entry (u : C) {x z x₁ y : C} (r : L e₁ e₂ x) (s : L e₃ e₄ z) (t : L x z u) (r₁ : L e₁ e₂ x₁)
    (q : L x₁ e₃ y) (p : L y e₄ u) (v : X u) :
    (gaugeMat (Ta S.distinct (S.data9 e₁ e₂ e₃ e₄)) (S.tr₁ e₁ e₂ e₃ e₄) u ⟨y, ⟨x₁, r₁, q⟩, p⟩
      ⟨x, r, z, s, t⟩).1 v
      = (S.coup y e₄).a u p (((S.coup x₁ e₃).a y q).rTensor (X e₄) ((TensorProduct.assoc ℂ _ _ _).symm
          (((S.coup e₁ e₂).a x₁ r₁ ∘ₗ (S.coup e₁ e₂).b x r).rTensor (X e₃ ⊗[ℂ] X e₄)
            (((S.coup e₃ e₄).b z s).lTensor (X x) ((S.coup x z).b u t v))))) := by
  rw [gaugeMat_apply, Ta_b]
  change (S.coup y e₄).a u p (((S.coup x₁ e₃).a y q ∘ₗ ((S.coup e₁ e₂).a x₁ r₁).rTensor (X e₃)).rTensor (X e₄)
    ((TensorProduct.assoc ℂ _ _ _).symm (TensorProduct.map ((S.coup e₁ e₂).b x r) ((S.coup e₃ e₄).b z s)
      ((S.coup x z).b u t v)))) = _
  rw [LinearMap.rTensor_comp_apply, core9a]

/-- `(12)(34) → ((12)3)4`: the number `κ_L` of `x, 3, 4`. -/
lemma edge1 (u : C) {x z y : C} (r : L e₁ e₂ x) (s : L e₃ e₄ z) (t : L x z u) (q : L x e₃ y) (p : L y e₄ u)
    {κ : ℝ} (h : S.IsRecL q p s t κ) (v : X u) :
    (gaugeMat (Ta S.distinct (S.data9 e₁ e₂ e₃ e₄)) (S.tr₁ e₁ e₂ e₃ e₄) u ⟨y, ⟨x, r, q⟩, p⟩
      ⟨x, r, z, s, t⟩).1 v = (κ : ℂ) • v := by
  rw [edge1_entry, Decomp.ab_same, LinearMap.rTensor_id, LinearMap.id_apply, h.map, (S.coup x z).orth,
    ite_eq_left rfl]

lemma edge1_zero (u : C) {x z x₁ y : C} (r : L e₁ e₂ x) (s : L e₃ e₄ z) (t : L x z u) (r₁ : L e₁ e₂ x₁)
    (q : L x₁ e₃ y) (p : L y e₄ u) (h : (⟨x₁, r₁⟩ : Σ x, L e₁ e₂ x) ≠ ⟨x, r⟩) (v : X u) :
    (gaugeMat (Ta S.distinct (S.data9 e₁ e₂ e₃ e₄)) (S.tr₁ e₁ e₂ e₃ e₄) u ⟨y, ⟨x₁, r₁, q⟩, p⟩
      ⟨x, r, z, s, t⟩).1 v = 0 := by
  have h0 : (S.coup e₁ e₂).a x₁ r₁ ∘ₗ (S.coup e₁ e₂).b x r = 0 := (S.coup e₁ e₂).ab_zero S.distinct h
  rw [edge1_entry, h0]
  simp

/-- `((12)3)4 → ((13)2)4`: the exchange of three channels, in the channel `y`. -/
lemma edge2 (u y : C) (i' : Σ x, L e₁ e₃ x × L x e₂ y) (i : Σ x, L e₁ e₂ x × L x e₃ y) (p' p : L y e₄ u)
    {c : ℝ} (hc : ∀ v, (S.exchange e₁ e₂ e₃ y i' i).1 v = (c : ℂ) • v) (v : X u) :
    (gaugeMat (S.tr₁ e₁ e₂ e₃ e₄) (S.tr₁' e₁ e₂ e₃ e₄) u ⟨y, i', p'⟩ ⟨y, i, p⟩).1 v = (c : ℂ) • v := by
  obtain rfl := S.uniq p' p
  have e : (gaugeMat (S.P₁ e₁ e₂ e₃) (S.P₁' e₁ e₂ e₃) y i' i).1 = (c : ℂ) • LinearMap.id := LinearMap.ext hc
  rw [tr₁, tr₁', edge_inner, e, LinearMap.rTensor_smul, LinearMap.rTensor_id, LinearMap.smul_apply,
    LinearMap.id_apply, map_smul, (S.coup y e₄).orth, ite_eq_left rfl]

lemma edge2_zero (u : C) {y y' : C} (h : y' ≠ y) (i' : Σ x, L e₁ e₃ x × L x e₂ y')
    (i : Σ x, L e₁ e₂ x × L x e₃ y) (p' : L y' e₄ u) (p : L y e₄ u) (v : X u) :
    (gaugeMat (S.tr₁ e₁ e₂ e₃ e₄) (S.tr₁' e₁ e₂ e₃ e₄) u ⟨y', i', p'⟩ ⟨y, i, p⟩).1 v = 0 := by
  rw [tr₁, tr₁', edge_inner_zero S.distinct _ _ _ u h]
  rfl

lemma edge3_entry (u : C) {x' z' x'' y : C} (r' : L e₁ e₃ x') (s' : L e₂ e₄ z') (t' : L x' z' u)
    (r'' : L e₁ e₃ x'') (q : L x'' e₂ y) (p : L y e₄ u) (v : X u) :
    (gaugeMat (S.tr₁' e₁ e₂ e₃ e₄) (Tb S.distinct (S.data9 e₁ e₂ e₃ e₄)) u ⟨x', r', z', s', t'⟩
      ⟨y, ⟨x'', r'', q⟩, p⟩).1 v
      = (S.coup x' z').a u t' (((S.coup e₂ e₄).a z' s').lTensor (X x') (TensorProduct.assoc ℂ _ _ _
          ((((S.coup e₁ e₃).a x' r' ∘ₗ (S.coup e₁ e₃).b x'' r'').rTensor (X e₂) ∘ₗ
            (S.coup x'' e₂).b y q).rTensor (X e₄) ((S.coup y e₄).b u p v)))) := by
  rw [gaugeMat_apply, Tb_a]
  change (S.coup x' z').a u t' (TensorProduct.map ((S.coup e₁ e₃).a x' r') ((S.coup e₂ e₄).a z' s')
    (TensorProduct.assoc ℂ _ _ _ (midSwap _ _ _ _ (((inSwap _ _ _).symm.toLinearMap ∘ₗ
      (((S.coup e₁ e₃).b x'' r'').rTensor (X e₂) ∘ₗ (S.coup x'' e₂).b y q)).rTensor (X e₄)
        ((S.coup y e₄).b u p v))))) = _
  rw [midSwap_rTensor, core9b]

/-- `((13)2)4 → (13)(24)`: the number `κ_W` of `x', 2, 4`. -/
lemma edge3 (u : C) {x' z' y : C} (r' : L e₁ e₃ x') (s' : L e₂ e₄ z') (t' : L x' z' u) (q : L x' e₂ y)
    (p : L y e₄ u) {W : ℝ} (h : S.IsRecW q s' t' p W) (v : X u) :
    (gaugeMat (S.tr₁' e₁ e₂ e₃ e₄) (Tb S.distinct (S.data9 e₁ e₂ e₃ e₄)) u ⟨x', r', z', s', t'⟩
      ⟨y, ⟨x', r', q⟩, p⟩).1 v = (W : ℂ) • v := by
  rw [edge3_entry, Decomp.ab_same, LinearMap.rTensor_id, LinearMap.id_comp, h.map, (S.coup y e₄).orth,
    ite_eq_left rfl]

lemma edge3_zero (u : C) {x' z' x'' y : C} (r' : L e₁ e₃ x') (s' : L e₂ e₄ z') (t' : L x' z' u)
    (r'' : L e₁ e₃ x'') (q : L x'' e₂ y) (p : L y e₄ u) (h : (⟨x'', r''⟩ : Σ x, L e₁ e₃ x) ≠ ⟨x', r'⟩)
    (v : X u) :
    (gaugeMat (S.tr₁' e₁ e₂ e₃ e₄) (Tb S.distinct (S.data9 e₁ e₂ e₃ e₄)) u ⟨x', r', z', s', t'⟩
      ⟨y, ⟨x'', r'', q⟩, p⟩).1 v = 0 := by
  have h0 : (S.coup e₁ e₃).a x' r' ∘ₗ (S.coup e₁ e₃).b x'' r'' = 0 := (S.coup e₁ e₃).ab_zero S.distinct h.symm
  rw [edge3_entry, h0]
  simp

/-- The first two edges together: `(12)(34) → ((13)2)4`. -/
theorem col12 (u : C) {x z x' y : C} (r : L e₁ e₂ x) (s : L e₃ e₄ z) (t : L x z u) (r' : L e₁ e₃ x')
    (q' : L x' e₂ y) (p : L y e₄ u)
    {κ₁ : L x e₃ y → L y e₄ u → ℝ} (h₁ : ∀ q p, S.IsRecL q p s t (κ₁ q p))
    {W : L x e₃ y → ∀ w, L e₂ e₃ w → L e₁ w y → ℝ} (hW : ∀ q w l m, S.IsRecW r l m q (W q w l m))
    {sw : ∀ w, L e₂ e₃ w → L e₃ e₂ w → ℝ} (hs : ∀ w l l', S.IsSwap l l' (sw w l l'))
    {κ : ∀ w, L e₃ e₂ w → L e₁ w y → ℝ} (hκ : ∀ w l' m, S.IsRecL r' q' l' m (κ w l' m)) (v : X u) :
    ((gaugeMat (S.tr₁ e₁ e₂ e₃ e₄) (S.tr₁' e₁ e₂ e₃ e₄) u * gaugeMat (Ta S.distinct (S.data9 e₁ e₂ e₃ e₄))
      (S.tr₁ e₁ e₂ e₃ e₄) u) ⟨y, ⟨x', r', q'⟩, p⟩ ⟨x, r, z, s, t⟩).1 v
      = ((∑ q : L x e₃ y, (∑ j : Σ w, L e₂ e₃ w, ∑ m : L e₁ j.1 y, ∑ l' : L e₃ e₂ j.1,
          κ j.1 l' m * sw j.1 j.2 l' * W q j.1 j.2 m) * κ₁ q p : ℝ) : ℂ) • v := by
  rw [endo_mul_apply, sum_lab, sum_lab₂, Finset.sum_eq_single ⟨x, r⟩]
  · dsimp only
    rw [sum_channel y]
    · simp only [edge1 S u r s t _ _ (h₁ _ _),
        edge2 S u y _ _ _ _ (exch_sum S r _ r' q' (hW _) hs hκ), smul_smul]
      rw [Complex.ofReal_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_eq_single p (fun b _ hb => absurd (S.uniq b p) hb) (by simp), Complex.ofReal_mul]
    · rintro ⟨y₁, q⟩ hy
      exact Finset.sum_eq_zero fun p₁ _ => by rw [edge2_zero S u (Ne.symm hy)]
  · intro a _ ha
    exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun p₁ _ => by
      rw [edge1_zero S u r s t a.2 b.2 p₁ ha, map_zero]
  · simp

/-- **The 9-Γ as a sum of recoupling numbers.** Along `(12)(34) → ((12)3)4 → (1(23))4 → ((13)2)4 → (13)(24)`,
the entry is `Σ_y Σ_w κ_W' · κ_L · s · κ_W · κ_L₁`: `y` the channel of `(12)3` and of `(13)2`, `w` that of `(23)`;
`κ_L₁` recouples `x, 3, 4` (`x` the channel of `(12)`), `κ_W` adds `1, 2` to `3`, `s` exchanges `(23)`,
`κ_L` recouples `1, 3, 2`, and `κ_W'` adds `x', 2` to `4` (`x'` the channel of `(13)`). -/
theorem nine_sum (u : C) {x z x' z' : C} (r : L e₁ e₂ x) (s : L e₃ e₄ z) (t : L x z u) (r' : L e₁ e₃ x')
    (s' : L e₂ e₄ z') (t' : L x' z' u)
    {κ₁ : ∀ y, L x e₃ y → L y e₄ u → ℝ} (h₁ : ∀ y q p, S.IsRecL q p s t (κ₁ y q p))
    {W : ∀ y, L x e₃ y → ∀ w, L e₂ e₃ w → L e₁ w y → ℝ} (hW : ∀ y q w l m, S.IsRecW r l m q (W y q w l m))
    {sw : ∀ w, L e₂ e₃ w → L e₃ e₂ w → ℝ} (hs : ∀ w l l', S.IsSwap l l' (sw w l l'))
    {κ : ∀ y, L x' e₂ y → ∀ w, L e₃ e₂ w → L e₁ w y → ℝ}
    (hκ : ∀ y q' w l' m, S.IsRecL r' q' l' m (κ y q' w l' m))
    {W' : ∀ y, L x' e₂ y → L y e₄ u → ℝ} (hW' : ∀ y q' p, S.IsRecW q' s' t' p (W' y q' p)) (v : X u) :
    (nine S.distinct (S.data9 e₁ e₂ e₃ e₄) u ⟨x', r', z', s', t'⟩ ⟨x, r, z, s, t⟩).1 v
      = ((∑ b : Σ y, L x' e₂ y, ∑ p : L b.1 e₄ u, ∑ q : L x e₃ b.1, ∑ j : Σ w, L e₂ e₃ w,
          ∑ m : L e₁ j.1 b.1, ∑ l' : L e₃ e₂ j.1,
            W' b.1 b.2 p * κ b.1 b.2 j.1 l' m * sw j.1 j.2 l' * W b.1 q j.1 j.2 m * κ₁ b.1 q p : ℝ) : ℂ) • v := by
  rw [nine, gaugeMat_trans S.distinct _ (S.tr₁' e₁ e₂ e₃ e₄),
    gaugeMat_trans S.distinct _ (S.tr₁ e₁ e₂ e₃ e₄) (S.tr₁' e₁ e₂ e₃ e₄), endo_mul_apply, sum_lab, sum_lab₂,
    Finset.sum_eq_single ⟨x', r'⟩]
  · dsimp only
    simp only [col12 S u r s t r' _ _ (h₁ _) (hW _) hs (hκ _ _), edge3 S u r' s' t' _ _ (hW' _ _ _),
      Finset.smul_sum, smul_smul, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_smul, Finset.sum_mul, mul_assoc]
  · intro a _ ha
    exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun p _ =>
      edge3_zero S u r' s' t' a.2 b.2 p ha _
  · simp

end Nine

end Sys
