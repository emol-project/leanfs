import LeanFS.NineSU2
import LeanFS.HexprNorm
import LeanFS.YSixJ

/-!
# The 9-Γ as a single sum (Edmonds' form)

Along the path of trees `(12)(34) → 1(2(34)) → 1(3(24)) → (13)(24)` every edge is one recoupling number
(`IsRecW`, then `IsRecR` inside, then `IsRecL`), and the only sum is over the channel `k` of `2(34)` (and of
`3(24)`): for SU(2) this is Edmonds' formula of the 9j as a single sum of three 6j symbols.
* `In₄`, `In₆` : `2(34)` and `3(24)` on `X e₂ ⊗ (X e₃ ⊗ X e₄)`; `T₄`, `T₆` : `1(2(34))`, `1(3(24))` on the space of
  `((12)3)4`.
* `IsRecR.map` : the relation `IsRecR` on all vectors.
* `nine_single` : **the entry of the 9-Γ is `Σ_k κ_L κ_R κ_W`**.
* `sixj_swap12`, `sixj_flip13`, `sixj_flip12`, `sixj_cyc` : symmetries of the 6j (with `sixj_swap23`, `sixj_flip23`).
* `ninej` : Edmonds' 9j `Σ_k (-1)^(2k) [k] {a b c; f i k} {d e f; b k h} {g h i; k a d}`; `nine_edmonds` : **the 9-Γ
  of four spins is the ratio of the norms `μ` × `√((x+1)(z+1)(x'+1)(z'+1))` × the 9j** `{e₁ e₂ x; e₃ e₄ z; x' z' u}`.
* `nineSum_eq` : **the double sum of four 6j of `nine_sixj` is the 9j**; `nineU_ninej` : the 9-Γ of the unitary
  couplings is `√([θ][Φ_k][g][Ψ'])` × hexpr's 9j `{h Θ θ; f Φ Φ_k; g Ψ' Ψ_k}`.
-/

open TensorProduct Corep

namespace Corep

variable {V₁ V₂ V₃ V₄ P Q₁ Q₂ Y : Type*} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup V₁] [Module ℂ V₁]
variable [AddCommGroup V₂] [Module ℂ V₂]
variable [AddCommGroup V₃] [Module ℂ V₃] [AddCommGroup V₄] [Module ℂ V₄] [AddCommGroup P] [Module ℂ P]
variable [AddCommGroup Q₁] [Module ℂ Q₁] [AddCommGroup Q₂] [Module ℂ Q₂]

/-- `((12)3)4 ≃ 1(2(34))`. -/
noncomputable def assoc₄R (V₁ V₂ V₃ V₄ : Type*) [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    [AddCommGroup V₃] [Module ℂ V₃] [AddCommGroup V₄] [Module ℂ V₄] :
    (((V₁ ⊗[ℂ] V₂) ⊗[ℂ] V₃) ⊗[ℂ] V₄) ≃ₗ[ℂ] (V₁ ⊗[ℂ] (V₂ ⊗[ℂ] (V₃ ⊗[ℂ] V₄))) :=
  (TensorProduct.assoc ℂ (V₁ ⊗[ℂ] V₂) V₃ V₄).trans (TensorProduct.assoc ℂ V₁ V₂ (V₃ ⊗[ℂ] V₄))

lemma assoc₄R_tmul (a : V₁) (b : V₂) (c : V₃) (d : V₄) :
    assoc₄R V₁ V₂ V₃ V₄ (((a ⊗ₜ b) ⊗ₜ c) ⊗ₜ d) = a ⊗ₜ (b ⊗ₜ (c ⊗ₜ d)) := rfl

variable {G : Type*} [Group G] {anti : G → Bool}

theorem comm_assoc₄R (ρ₁ : Cor anti V₁) (ρ₂ : Cor anti V₂) (ρ₃ : Cor anti V₃) (ρ₄ : Cor anti V₄) :
    Comm (((ρ₁.tprod ρ₂).tprod ρ₃).tprod ρ₄) (ρ₁.tprod (ρ₂.tprod (ρ₃.tprod ρ₄))) (assoc₄R V₁ V₂ V₃ V₄).toLinearMap := by
  rw [assoc₄R, LinearEquiv.coe_trans]
  exact Comm.comp (comm_assoc ρ₁ ρ₂ (ρ₃.tprod ρ₄)) (comm_assoc (ρ₁.tprod ρ₂) ρ₃ ρ₄)

/-- From `(12)(34)` to `1(2(34))`. -/
lemma coreA (A : V₂ ⊗[ℂ] P →ₗ[ℂ] Y) (g : V₃ ⊗[ℂ] V₄ →ₗ[ℂ] P) (f : Q₂ →ₗ[ℂ] V₁ ⊗[ℂ] V₂)
    (h : Q₁ →ₗ[ℂ] V₃ ⊗[ℂ] V₄) (w : Q₂ ⊗[ℂ] Q₁) :
    (A ∘ₗ g.lTensor V₂).lTensor V₁ (assoc₄R V₁ V₂ V₃ V₄ ((TensorProduct.assoc ℂ (V₁ ⊗[ℂ] V₂) V₃ V₄).symm
      (TensorProduct.map f h w)))
      = A.lTensor V₁ (TensorProduct.assoc ℂ V₁ V₂ P (f.rTensor P ((g ∘ₗ h).lTensor Q₂ w))) := by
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
      | tmul b₁ b₂ => simp [assoc₄R]

/-- From `1(3(24))` to `(13)(24)`. -/
lemma coreB (g : V₁ ⊗[ℂ] V₃ →ₗ[ℂ] Q₁) (h : V₂ ⊗[ℂ] V₄ →ₗ[ℂ] Q₂) (w : V₁ ⊗[ℂ] (V₃ ⊗[ℂ] (V₂ ⊗[ℂ] V₄))) :
    TensorProduct.map g h (TensorProduct.assoc ℂ (V₁ ⊗[ℂ] V₃) V₂ V₄ (midSwap V₁ V₂ V₃ V₄
      ((assoc₄R V₁ V₂ V₃ V₄).symm ((TensorProduct.leftComm ℂ V₂ V₃ V₄).symm.toLinearMap.lTensor V₁ w))))
      = TensorProduct.map g h ((TensorProduct.assoc ℂ V₁ V₃ (V₂ ⊗[ℂ] V₄)).symm w) := by
  induction w using TensorProduct.inductionOn with
  | add w w' hw hw' => simp only [map_add, hw, hw']
  | tmul a c =>
    induction c using TensorProduct.inductionOn with
    | add c c' hc hc' => simp only [TensorProduct.tmul_add, map_add, hc, hc']
    | tmul b₃ e =>
      induction e using TensorProduct.inductionOn with
      | add e e' he he' => simp only [TensorProduct.tmul_add, map_add, he, he']
      | tmul b₂ b₄ =>
        rw [LinearMap.lTensor_tmul, LinearEquiv.coe_coe, TensorProduct.leftComm_symm_tmul,
          show (assoc₄R V₁ V₂ V₃ V₄).symm (a ⊗ₜ (b₂ ⊗ₜ (b₃ ⊗ₜ b₄))) = ((a ⊗ₜ b₂) ⊗ₜ b₃) ⊗ₜ b₄ by
            rw [LinearEquiv.symm_apply_eq]; rfl, midSwap_tmul]
        simp

end Corep

namespace Sys

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} [DecidableEq C] {X : C → Type*}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {L : C → C → C → Type*} [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)]
variable [∀ x y, Fintype (Σ z, L x y z)] (S : Sys τ L)

variable {S} in
lemma IsRecR.map {e x y y' z₀ z : C} {p₁ : L e y y'} {q : L x y' z} {p₀ : L x y z₀} {p : L e z₀ z} {κ : ℝ}
    (h : S.IsRecR p₁ q p₀ p κ) (t : X e ⊗[ℂ] X z₀) :
    (S.coup x y').a z q (((S.coup e y).a y' p₁).lTensor (X x) (TensorProduct.leftComm ℂ _ _ _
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

section Edmonds

variable (e₁ e₂ e₃ e₄ : C)

/-- `2(34)`. -/
noncomputable def In₄ : Decomp ((τ e₂).tprod ((τ e₃).tprod (τ e₄))) τ (fun k => Σ z, L e₃ e₄ z × L e₂ z k) :=
  (S.coup e₃ e₄).rtree S.distinct fun z => S.coup e₂ z

/-- `3(24)`, on the space of `2(34)`. -/
noncomputable def In₆ : Decomp ((τ e₂).tprod ((τ e₃).tprod (τ e₄))) τ (fun k => Σ z, L e₂ e₄ z × L e₃ z k) :=
  ((S.coup e₂ e₄).rtree S.distinct fun z => S.coup e₃ z).pull _ (Su2Corep.comm_leftComm (τ e₂) (τ e₃) (τ e₄))

/-- `1(2(34))`, on the space of `((12)3)4`. -/
noncomputable def T₄ : Decomp ((((τ e₁).tprod (τ e₂)).tprod (τ e₃)).tprod (τ e₄)) τ
    (fun u => Σ k, (Σ z, L e₃ e₄ z × L e₂ z k) × L e₁ k u) :=
  ((S.In₄ e₂ e₃ e₄).rtree S.distinct fun k => S.coup e₁ k).pull _ (comm_assoc₄R (τ e₁) (τ e₂) (τ e₃) (τ e₄))

/-- `1(3(24))`, on the space of `((12)3)4`. -/
noncomputable def T₆ : Decomp ((((τ e₁).tprod (τ e₂)).tprod (τ e₃)).tprod (τ e₄)) τ
    (fun u => Σ k, (Σ z, L e₂ e₄ z × L e₃ z k) × L e₁ k u) :=
  ((S.In₆ e₂ e₃ e₄).rtree S.distinct fun k => S.coup e₁ k).pull _ (comm_assoc₄R (τ e₁) (τ e₂) (τ e₃) (τ e₄))

variable {e₁ e₂ e₃ e₄}

/-- `(12)(34) → 1(2(34))`: the number `κ_W` of `1, 2` and `z`. -/
lemma edgeA (u : C) {x z z₁ k : C} (r : L e₁ e₂ x) (s : L e₃ e₄ z) (t : L x z u) (s₁ : L e₃ e₄ z₁)
    (p : L e₂ z₁ k) (m : L e₁ k u) (v : X u) :
    (gaugeMat (Ta S.distinct (S.data9 e₁ e₂ e₃ e₄)) (S.T₄ e₁ e₂ e₃ e₄) u ⟨k, ⟨z₁, s₁, p⟩, m⟩
      ⟨x, r, z, s, t⟩).1 v
      = (S.coup e₁ k).a u m (((S.coup e₂ z₁).a k p).lTensor (X e₁) (TensorProduct.assoc ℂ _ _ _
          (((S.coup e₁ e₂).b x r).rTensor (X z₁) ((((S.coup e₃ e₄).a z₁ s₁ ∘ₗ (S.coup e₃ e₄).b z s)).lTensor (X x)
            ((S.coup x z).b u t v))))) := by
  rw [gaugeMat_apply, Ta_b]
  change (S.coup e₁ k).a u m ((((S.coup e₂ z₁).a k p ∘ₗ ((S.coup e₃ e₄).a z₁ s₁).lTensor (X e₂))).lTensor (X e₁)
    (assoc₄R _ _ _ _ ((TensorProduct.assoc ℂ _ _ _).symm (TensorProduct.map ((S.coup e₁ e₂).b x r)
      ((S.coup e₃ e₄).b z s) ((S.coup x z).b u t v))))) = _
  rw [coreA]

lemma edgeW₄ (u : C) {x z k : C} (r : L e₁ e₂ x) (s : L e₃ e₄ z) (t : L x z u) (p : L e₂ z k) (m : L e₁ k u)
    {W : ℝ} (h : S.IsRecW r p m t W) (v : X u) :
    (gaugeMat (Ta S.distinct (S.data9 e₁ e₂ e₃ e₄)) (S.T₄ e₁ e₂ e₃ e₄) u ⟨k, ⟨z, s, p⟩, m⟩
      ⟨x, r, z, s, t⟩).1 v = (W : ℂ) • v := by
  rw [edgeA, Decomp.ab_same, LinearMap.lTensor_id, LinearMap.id_apply, h.map, (S.coup x z).orth, ite_eq_left rfl]

lemma edgeW₄_zero (u : C) {x z z₁ k : C} (r : L e₁ e₂ x) (s : L e₃ e₄ z) (t : L x z u) (s₁ : L e₃ e₄ z₁)
    (p : L e₂ z₁ k) (m : L e₁ k u) (h : (⟨z₁, s₁⟩ : Σ z, L e₃ e₄ z) ≠ ⟨z, s⟩) (v : X u) :
    (gaugeMat (Ta S.distinct (S.data9 e₁ e₂ e₃ e₄)) (S.T₄ e₁ e₂ e₃ e₄) u ⟨k, ⟨z₁, s₁, p⟩, m⟩
      ⟨x, r, z, s, t⟩).1 v = 0 := by
  rw [edgeA, (S.coup e₃ e₄).ab_zero S.distinct h]
  simp

/-- `2(34) → 3(24)`: the number `κ_R`. -/
lemma edgeR_in {z z' k : C} (s : L e₃ e₄ z) (p : L e₂ z k) (s' : L e₂ e₄ z') (q : L e₃ z' k) {κ : ℝ}
    (h : S.IsRecR s' q s p κ) (v : X k) :
    (gaugeMat (S.In₄ e₂ e₃ e₄) (S.In₆ e₂ e₃ e₄) k ⟨z', s', q⟩ ⟨z, s, p⟩).1 v = (κ : ℂ) • v := by
  change (S.coup e₃ z').a k q (((S.coup e₂ e₄).a z' s').lTensor (X e₃) (TensorProduct.leftComm ℂ _ _ _
    (((S.coup e₃ e₄).b z s).lTensor (X e₂) ((S.coup e₂ z).b k p v)))) = _
  rw [h.map, (S.coup e₂ z).orth, ite_eq_left rfl]

/-- `1(2(34)) → 1(3(24))`, in the channel `k`. -/
lemma edgeR (u k : C) (i' : Σ z, L e₂ e₄ z × L e₃ z k) (i : Σ z, L e₃ e₄ z × L e₂ z k) (m' m : L e₁ k u)
    {c : ℝ} (hc : ∀ v, (gaugeMat (S.In₄ e₂ e₃ e₄) (S.In₆ e₂ e₃ e₄) k i' i).1 v = (c : ℂ) • v) (v : X u) :
    (gaugeMat (S.T₄ e₁ e₂ e₃ e₄) (S.T₆ e₁ e₂ e₃ e₄) u ⟨k, i', m'⟩ ⟨k, i, m⟩).1 v = (c : ℂ) • v := by
  obtain rfl := S.uniq m' m
  have e : (gaugeMat (S.In₄ e₂ e₃ e₄) (S.In₆ e₂ e₃ e₄) k i' i).1 = (c : ℂ) • LinearMap.id := LinearMap.ext hc
  rw [T₄, T₆, gaugeMat_pull, edge_inner_right, e, LinearMap.lTensor_smul, LinearMap.lTensor_id, LinearMap.smul_apply,
    LinearMap.id_apply, map_smul, (S.coup e₁ k).orth, ite_eq_left rfl]

lemma edgeR_zero (u : C) {k k' : C} (h : k' ≠ k) (i' : Σ z, L e₂ e₄ z × L e₃ z k')
    (i : Σ z, L e₃ e₄ z × L e₂ z k) (m' : L e₁ k' u) (m : L e₁ k u) (v : X u) :
    (gaugeMat (S.T₄ e₁ e₂ e₃ e₄) (S.T₆ e₁ e₂ e₃ e₄) u ⟨k', i', m'⟩ ⟨k, i, m⟩).1 v = 0 := by
  rw [T₄, T₆, gaugeMat_pull]
  change (S.coup e₁ k').a u m' (((S.In₆ e₂ e₃ e₄).a k' i').lTensor (X e₁) (((S.In₄ e₂ e₃ e₄).b k i).lTensor (X e₁)
    ((S.coup e₁ k).b u m v))) = 0
  have hc : Comm (τ k) (τ k') ((S.In₆ e₂ e₃ e₄).a k' i' ∘ₗ (S.In₄ e₂ e₃ e₄).b k i) :=
    Comm.comp ((S.In₆ e₂ e₃ e₄).ha k' i') ((S.In₄ e₂ e₃ e₄).hb k i)
  have h0 := (schur (S.distinct.1 k) (S.distinct.1 k') _ hc).resolve_right (S.distinct.2 k k' (Ne.symm h) _ hc)
  rw [← LinearMap.lTensor_comp_apply, h0]
  simp

/-- `1(3(24)) → (13)(24)`. -/
lemma edgeL_entry (u : C) {x' z' z₁ k : C} (r' : L e₁ e₃ x') (s' : L e₂ e₄ z') (t' : L x' z' u)
    (s₁ : L e₂ e₄ z₁) (q : L e₃ z₁ k) (m : L e₁ k u) (v : X u) :
    (gaugeMat (S.T₆ e₁ e₂ e₃ e₄) (Tb S.distinct (S.data9 e₁ e₂ e₃ e₄)) u ⟨x', r', z', s', t'⟩
      ⟨k, ⟨z₁, s₁, q⟩, m⟩).1 v
      = (S.coup x' z').a u t' (TensorProduct.map ((S.coup e₁ e₃).a x' r')
          ((S.coup e₂ e₄).a z' s' ∘ₗ (S.coup e₂ e₄).b z₁ s₁) ((TensorProduct.assoc ℂ _ _ _).symm
            ((((S.coup e₃ z₁).b k q)).lTensor (X e₁) ((S.coup e₁ k).b u m v)))) := by
  rw [gaugeMat_apply, Tb_a]
  change (S.coup x' z').a u t' (TensorProduct.map ((S.coup e₁ e₃).a x' r') ((S.coup e₂ e₄).a z' s')
    (TensorProduct.assoc ℂ _ _ _ (midSwap _ _ _ _ ((assoc₄R _ _ _ _).symm
      (((TensorProduct.leftComm ℂ _ _ _).symm.toLinearMap ∘ₗ
        (((S.coup e₂ e₄).b z₁ s₁).lTensor (X e₃) ∘ₗ (S.coup e₃ z₁).b k q)).lTensor (X e₁)
          ((S.coup e₁ k).b u m v)))))) = _
  rw [LinearMap.lTensor_comp_apply, coreB]
  congr 1
  generalize (S.coup e₁ k).b u m v = w
  induction w using TensorProduct.inductionOn with
  | add w w' hw hw' => simp only [map_add, hw, hw']
  | tmul a c =>
    simp only [LinearMap.lTensor_tmul, LinearMap.comp_apply]
    generalize (S.coup e₃ z₁).b k q c = β
    induction β using TensorProduct.inductionOn with
    | add β β' hβ hβ' => simp only [TensorProduct.tmul_add, map_add, hβ, hβ']
    | tmul b₃ b => simp

lemma edgeL (u : C) {x' z' k : C} (r' : L e₁ e₃ x') (s' : L e₂ e₄ z') (t' : L x' z' u) (q : L e₃ z' k)
    (m : L e₁ k u) {κ : ℝ} (h : S.IsRecL r' t' q m κ) (v : X u) :
    (gaugeMat (S.T₆ e₁ e₂ e₃ e₄) (Tb S.distinct (S.data9 e₁ e₂ e₃ e₄)) u ⟨x', r', z', s', t'⟩
      ⟨k, ⟨z', s', q⟩, m⟩).1 v = (κ : ℂ) • v := by
  rw [edgeL_entry, Decomp.ab_same, ← LinearMap.rTensor_def, h.map, (S.coup e₁ k).orth, ite_eq_left rfl]

lemma edgeL_zero (u : C) {x' z' z₁ k : C} (r' : L e₁ e₃ x') (s' : L e₂ e₄ z') (t' : L x' z' u)
    (s₁ : L e₂ e₄ z₁) (q : L e₃ z₁ k) (m : L e₁ k u) (h : (⟨z₁, s₁⟩ : Σ z, L e₂ e₄ z) ≠ ⟨z', s'⟩) (v : X u) :
    (gaugeMat (S.T₆ e₁ e₂ e₃ e₄) (Tb S.distinct (S.data9 e₁ e₂ e₃ e₄)) u ⟨x', r', z', s', t'⟩
      ⟨k, ⟨z₁, s₁, q⟩, m⟩).1 v = 0 := by
  rw [edgeL_entry, (S.coup e₂ e₄).ab_zero S.distinct h.symm]
  simp

/-- The last two edges together: 1(2(34)) → (13)(24) after (12)(34) → 1(2(34)). -/
lemma col_W (u : C) {x z k : C} (r : L e₁ e₂ x) (s : L e₃ e₄ z) (t : L x z u) (i' : Σ z, L e₂ e₄ z × L e₃ z k)
    (m' : L e₁ k u) {W : ∀ k, L e₂ z k → L e₁ k u → ℝ} (hW : ∀ k p m, S.IsRecW r p m t (W k p m))
    {R : L e₂ z k → ℝ} (hR : ∀ p v, (gaugeMat (S.In₄ e₂ e₃ e₄) (S.In₆ e₂ e₃ e₄) k i' ⟨z, s, p⟩).1 v = (R p : ℂ) • v)
    (v : X u) :
    ((gaugeMat (S.T₄ e₁ e₂ e₃ e₄) (S.T₆ e₁ e₂ e₃ e₄) u * gaugeMat (Ta S.distinct (S.data9 e₁ e₂ e₃ e₄))
      (S.T₄ e₁ e₂ e₃ e₄) u) ⟨k, i', m'⟩ ⟨x, r, z, s, t⟩).1 v
      = ((∑ p : L e₂ z k, R p * W k p m' : ℝ) : ℂ) • v := by
  rw [endo_mul_apply, sum_lab, sum_lab₂, Finset.sum_eq_single ⟨z, s⟩]
  · dsimp only
    rw [sum_channel k]
    · rw [Complex.ofReal_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_eq_single m' (fun b _ hb => absurd (S.uniq b m') hb) (by simp), edgeW₄ S u r s t p m' (hW _ _ _),
        map_smul, edgeR S u k i' _ m' m' (hR p), smul_smul, Complex.ofReal_mul, mul_comm]
    · rintro ⟨k₂, p⟩ hk
      exact Finset.sum_eq_zero fun m₂ _ => by rw [edgeR_zero S u (Ne.symm hk)]
  · intro a _ ha
    exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun m₂ _ => by
      rw [edgeW₄_zero S u r s t a.2 b.2 m₂ ha, map_zero]
  · simp

/-- **The 9-Γ as a single sum**: along (12)(34) → 1(2(34)) → 1(3(24)) → (13)(24) the entry is
Σ_k κ_L κ_R κ_W, k the channel of 2(34) and of 3(24). -/
theorem nine_single (u : C) {x z x' z' : C} (r : L e₁ e₂ x) (s : L e₃ e₄ z) (t : L x z u) (r' : L e₁ e₃ x')
    (s' : L e₂ e₄ z') (t' : L x' z' u)
    {W : ∀ k, L e₂ z k → L e₁ k u → ℝ} (hW : ∀ k p m, S.IsRecW r p m t (W k p m))
    {R : ∀ k, L e₂ z k → L e₃ z' k → ℝ} (hR : ∀ k p q, S.IsRecR s' q s p (R k p q))
    {K : ∀ k, L e₃ z' k → L e₁ k u → ℝ} (hK : ∀ k q m, S.IsRecL r' t' q m (K k q m)) (v : X u) :
    (nine S.distinct (S.data9 e₁ e₂ e₃ e₄) u ⟨x', r', z', s', t'⟩ ⟨x, r, z, s, t⟩).1 v
      = ((∑ b : Σ k, L e₃ z' k, ∑ m : L e₁ b.1 u, ∑ p : L e₂ z b.1,
          K b.1 b.2 m * R b.1 p b.2 * W b.1 p m : ℝ) : ℂ) • v := by
  rw [nine, gaugeMat_trans S.distinct _ (S.T₆ e₁ e₂ e₃ e₄),
    gaugeMat_trans S.distinct _ (S.T₄ e₁ e₂ e₃ e₄) (S.T₆ e₁ e₂ e₃ e₄), endo_mul_apply, sum_lab, sum_lab₂,
    Finset.sum_eq_single ⟨z', s'⟩]
  · dsimp only
    simp only [col_W S u r s t _ _ hW (fun p => edgeR_in S s p s' _ (hR _ p _)), edgeL S u r' s' t' _ _ (hK _ _ _),
      Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_smul, Finset.smul_sum, smul_smul, mul_assoc]
  · intro a _ ha
    exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun m _ =>
      edgeL_zero S u r' s' t' a.2 b.2 m ha _
  · simp

end Edmonds
end Sys

namespace RacahGeneral

open Su2Corep Su2Coupling Finset

lemma tri_swap12 (x y z : ℕ) : tri y x z = tri x y z := by
  rw [tri, tri, show (y + x - z) / 2 = (x + y - z) / 2 by omega, show (y + x + z) / 2 = (x + y + z) / 2 by omega]
  ring

/-- Exchanging the first two columns of the 6j. -/
theorem sixj_swap12 (a b c d e f : ℕ) : sixj b a c e d f = sixj a b c d e f := by
  unfold sixj
  rw [tri_swap12 a b c, tri_swap12 d e c, tri_swap12 a e f, tri_swap12 d b f,
    racah6_ext b a c e d f (a + b + c + d + e + f) (by omega), racah6_ext a b c d e f (a + b + c + d + e + f)
        (by omega)]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [show (b + a + c) / 2 = (a + b + c) / 2 by omega, show (b + d + f) / 2 = (d + b + f) / 2 by omega,
      show (e + a + f) / 2 = (a + e + f) / 2 by omega, show (e + d + c) / 2 = (d + e + c) / 2 by omega,
      show (b + a + e + d) / 2 = (a + b + d + e) / 2 by omega, show (a + c + d + f) / 2 = (c + a + f + d) / 2 by omega,
      show (c + b + f + e) / 2 = (b + c + e + f) / 2 by omega]
    by_cases h : (a + b + c) / 2 ≤ t ∧ (d + b + f) / 2 ≤ t ∧ (a + e + f) / 2 ≤ t ∧ (d + e + c) / 2 ≤ t ∧
        t ≤ (a + b + d + e) / 2 ∧ t ≤ (c + a + f + d) / 2 ∧ t ≤ (b + c + e + f) / 2
    · rw [ite_eq_left h, ite_eq_left ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2, h.2.2.2.2.2.1⟩]
      ring
    · rw [ite_eq_right h, ite_eq_right fun h' =>
        h ⟨h'.1, h'.2.2.1, h'.2.1, h'.2.2.2.1, h'.2.2.2.2.1, h'.2.2.2.2.2.2, h'.2.2.2.2.2.1⟩]
  · congr 2; ring

/-- Exchanging the upper and lower entries of the first and the third column. -/
theorem sixj_flip13 (a b c d e f : ℕ) : sixj d b f a e c = sixj a b c d e f := by
  rw [sixj_swap12 b d f e a c, sixj_flip23 b a c e d f, sixj_swap12]

/-- Exchanging the upper and lower entries of the first two columns. -/
theorem sixj_flip12 (a b c d e f : ℕ) : sixj d e c a b f = sixj a b c d e f := by
  rw [sixj_swap23 d c e a f b, sixj_flip13 a c b d f e, sixj_swap23]

/-- A cyclic permutation of the columns, with two of them flipped. -/
theorem sixj_cyc (a b c d e f : ℕ) : sixj c d e f a b = sixj a b c d e f := by
  rw [sixj_swap12 d c e a f b, sixj_swap23 d e c a b f, sixj_flip12]

/-- **The 9j symbol**, Edmonds' formula Σ_k (-1)^(2k) [k] {a b c; f i k} {d e f; b k h} {g h i; k a d} (doubled
angular momenta), the sum over the k allowed by the triangles (d h k), (a k i), (b f k). -/
noncomputable def ninej (a b c d e f g h i : ℕ) : ℝ :=
  ∑ bk : Σ k, Lab d h k, ∑ _m : Lab a bk.1 i, ∑ _p : Lab b f bk.1,
    (-1) ^ bk.1 * ((bk.1 + 1 : ℕ) : ℝ) * sixj a b c f i bk.1 * sixj d e f b bk.1 h * sixj g h i bk.1 a d

lemma chan_eq {a b c : ℕ} (p : Lab a b c) : (p.1 : ℕ) ≤ a ∧ (p.1 : ℕ) ≤ b ∧ c + 2 * p.1 = a + b := by
  obtain ⟨h1, h2, -⟩ := lab_le p
  have hc := p.2
  simp only [chan] at hc
  omega

lemma sqrt_three (x z x' z' k : ℕ) :
    √(((x' + 1) * (k + 1) : ℕ) : ℝ) * √(((z' + 1) * (z + 1) : ℕ) : ℝ) * √(((x + 1) * (k + 1) : ℕ) : ℝ) =
      ((k + 1 : ℕ) : ℝ) * √(((x + 1) * (z + 1) * (x' + 1) * (z' + 1) : ℕ) : ℝ) := by
  rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← Real.sqrt_mul (by positivity),
    show ((((x' + 1) * (k + 1) : ℕ) : ℝ) * (((z' + 1) * (z + 1) : ℕ) : ℝ)) * (((x + 1) * (k + 1) : ℕ) : ℝ) =
      ((k + 1 : ℕ) : ℝ) ^ 2 * (((x + 1) * (z + 1) * (x' + 1) * (z' + 1) : ℕ) : ℝ) by push_cast; ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]

/-- One term of Edmonds' sum: the three recoupling numbers of 
ine_single for SU(2). -/
lemma edm_term {e₁ e₂ e₃ e₄ u x z x' z' k : ℕ} (r : Lab e₁ e₂ x) (s : Lab e₃ e₄ z) (t : Lab x z u)
    (r' : Lab e₁ e₃ x') (s' : Lab e₂ e₄ z') (t' : Lab x' z' u) (q : Lab e₃ z' k) (m : Lab e₁ k u) (p : Lab e₂ z k) :
    (xL r' t' q m : ℝ) * (xR s' q s p : ℝ) * (wVal r p m t : ℝ) =
      mu e₁ e₂ r.1 * mu e₃ e₄ s.1 * mu x z t.1 / (mu e₁ e₃ r'.1 * mu e₂ e₄ s'.1 * mu x' z' t'.1) *
        √(((x + 1) * (z + 1) * (x' + 1) * (z' + 1) : ℕ) : ℝ) *
          ((-1) ^ k * ((k + 1 : ℕ) : ℝ) * sixj e₁ e₂ x z u k * sixj e₃ e₄ z e₂ k z' * sixj x' z' u k e₁ e₃) := by
  rw [xL_sixj, xR_sixj, wVal_sixj, ← sixj_cyc e₁ e₃ x' z' u k, ← sixj_flip13 e₃ e₄ z e₂ k z']
  obtain ⟨q1, q2, q3⟩ := chan_eq q
  obtain ⟨m1, m2, m3⟩ := chan_eq m
  obtain ⟨p1, p2, p3⟩ := chan_eq p
  have hE : (e₁ + e₃ + z' + u) / 2 + (e₂ + e₃ + z' + z) / 2 + (e₁ + e₂ + z + u) / 2 =
      k + 2 * (e₁ + k + q.1 + p.1 - m.1) := by omega
  have hs : ((-1 : ℝ) ^ ((e₁ + e₃ + z' + u) / 2) * (-1) ^ ((e₂ + e₃ + z' + z) / 2) * (-1) ^ ((e₁ + e₂ + z + u) / 2))
      = (-1) ^ k := by
    rw [← pow_add, ← pow_add, hE, pow_add, pow_mul]
    norm_num
  have h3 := sqrt_three x z x' z' k
  have := mu_pos e₁ e₂ r.1; have := mu_pos e₃ e₄ s.1; have := mu_pos x z t.1
  have := mu_pos e₁ e₃ r'.1; have := mu_pos e₂ e₄ s'.1; have := mu_pos x' z' t'.1
  have := mu_pos e₃ z' q.1; have := mu_pos e₁ k m.1; have := mu_pos e₂ z p.1
  have hM : mu e₃ z' q.1 * mu e₁ k m.1 / (mu x' z' t'.1 * mu e₁ e₃ r'.1) *
      (mu e₃ e₄ s.1 * mu e₂ z p.1 / (mu e₃ z' q.1 * mu e₂ e₄ s'.1)) *
      (mu e₁ e₂ r.1 * mu x z t.1 / (mu e₁ k m.1 * mu e₂ z p.1)) =
      mu e₁ e₂ r.1 * mu e₃ e₄ s.1 * mu x z t.1 / (mu e₁ e₃ r'.1 * mu e₂ e₄ s'.1 * mu x' z' t'.1) := by
    field_simp
  rw [← hs]
  linear_combination ((-1 : ℝ) ^ ((e₁ + e₃ + z' + u) / 2) * (-1) ^ ((e₂ + e₃ + z' + z) / 2) *
      (-1) ^ ((e₁ + e₂ + z + u) / 2) * (sixj x' z' u k e₁ e₃ * sixj e₂ e₄ z' e₃ k z * sixj e₁ e₂ x z u k) *
      (mu e₃ z' q.1 * mu e₁ k m.1 / (mu x' z' t'.1 * mu e₁ e₃ r'.1) *
        (mu e₃ e₄ s.1 * mu e₂ z p.1 / (mu e₃ z' q.1 * mu e₂ e₄ s'.1)) *
        (mu e₁ e₂ r.1 * mu x z t.1 / (mu e₁ k m.1 * mu e₂ z p.1)))) * h3 +
    ((-1 : ℝ) ^ ((e₁ + e₃ + z' + u) / 2) * (-1) ^ ((e₂ + e₃ + z' + z) / 2) * (-1) ^ ((e₁ + e₂ + z + u) / 2) *
      (sixj x' z' u k e₁ e₃ * sixj e₂ e₄ z' e₃ k z * sixj e₁ e₂ x z u k) * ((k + 1 : ℕ) : ℝ) *
      √(((x + 1) * (z + 1) * (x' + 1) * (z' + 1) : ℕ) : ℝ)) * hM

/-- **The 9-Γ of four spins in Edmonds' form**: μ ratio × √((x+1)(z+1)(x'+1)(z'+1)) × the 9j
{e₁ e₂ x; e₃ e₄ z; x' z' u} (
inej). -/
theorem nine_edmonds (e₁ e₂ e₃ e₄ u : ℕ) {x z x' z' : ℕ} (r : Lab e₁ e₂ x) (s : Lab e₃ e₄ z) (t : Lab x z u)
    (r' : Lab e₁ e₃ x') (s' : Lab e₂ e₄ z') (t' : Lab x' z' u) (v : V u) :
    (nine sysSU2.distinct (sysSU2.data9 e₁ e₂ e₃ e₄) u ⟨x', r', z', s', t'⟩ ⟨x, r, z, s, t⟩).1 v
      = ((mu e₁ e₂ r.1 * mu e₃ e₄ s.1 * mu x z t.1 / (mu e₁ e₃ r'.1 * mu e₂ e₄ s'.1 * mu x' z' t'.1) *
          √(((x + 1) * (z + 1) * (x' + 1) * (z' + 1) : ℕ) : ℝ) * ninej e₁ e₂ x e₃ e₄ z x' z' u : ℝ) : ℂ) • v := by
  rw [sysSU2.nine_single u r s t r' s' t' (fun k p m => isRecW r p m t) (fun k p q => isRecR s' q s p)
    (fun k q m => isRecL r' t' q m)]
  congr 2
  rw [ninej, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => edm_term r s t r' s' t' b.2 m p

/-- **The double sum of four 6j symbols is the 9j**: 
ineSum (the 9-Γ along ((12)3)4) equals Edmonds' 
inej
{a b θ; f Φ Φk; g Ψ' u}, whenever the six couplings exist. -/
theorem nineSum_eq {a b f Φ u g Ψ' θ Φk : ℕ} (s : Lab a b θ) (tk : Lab f Φ Φk) (top : Lab θ Φk u) (ta : Lab a f g)
    (tb : Lab b Φ Ψ') (t' : Lab g Ψ' u) :
    nineSum a b f Φ u g Ψ' θ Φk = ninej a b θ f Φ Φk g Ψ' u := by
  have h1 := nine_sixj a b f Φ u s tk top ta tb t' (mono u 0)
  rw [nine_edmonds a b f Φ u s tk top ta tb t' (mono u 0)] at h1
  have h' := smul_left_injective ℂ ((Hexpr.mono_li₁ u).ne_zero 0) h1
  simp only [Complex.ofReal_inj] at h'
  have := mu_pos a b s.1; have := mu_pos f Φ tk.1; have := mu_pos θ Φk top.1
  have := mu_pos a f ta.1; have := mu_pos b Φ tb.1; have := mu_pos g Ψ' t'.1
  have hq : 0 < √(((θ + 1) * (Φk + 1) * (g + 1) * (Ψ' + 1) : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hc : 0 < mu a b s.1 * mu f Φ tk.1 * mu θ Φk top.1 / (mu a f ta.1 * mu b Φ tb.1 * mu g Ψ' t'.1) *
      √(((θ + 1) * (Φk + 1) * (g + 1) * (Ψ' + 1) : ℕ) : ℝ) := by positivity
  rw [nineSum]
  exact mul_left_cancel₀ hc.ne' h'.symm

/-- **The 9-Γ of the unitary couplings is √([θ][Φ_k][g][Ψ']) times the 9j** {a b θ; f Φ Φ_k; g Ψ' u}, hexpr's
{h_k Θ_{k-1} θ_k; f_k Φ_{k-1} Φ_k; g_k Ψ_{k-1} Ψ_k}. -/
theorem nineU_ninej (a b f Φ u g : ℕ) (ta : Lab a f g) (Ψ' : ℕ) (tb : Lab b Φ Ψ') (t' : Lab g Ψ' u) (θ : ℕ)
    (s : Lab a b θ) (Φk : ℕ) (tk : Lab f Φ Φk) (top : Lab θ Φk u) :
    sysU.nineR a b f Φ u g ta Ψ' tb t' θ s Φk tk top =
      √(((θ + 1) * (Φk + 1) * (g + 1) * (Ψ' + 1) : ℕ) : ℝ) * ninej a b θ f Φ Φk g Ψ' u := by
  rw [nineU, nineSum_eq s tk top ta tb t']

end RacahGeneral