import LeanFS.NinePath

/-!
# The 9-Γ with multiplicity (stage J)

`MSys` : couplings with `D = ℝ` that may have **multiplicity** (`L x y z` with more than one element), as for the
double groups `O*`, `I*` (`U′ ⊗ U′ = A₁ + A₂ + E + 2T₁ + 2T₂`, `I′ ⊗ I′ ∋ 3I′`, ...). The recoupling numbers of
`Sys` say that a map is a number times *the* coupling; with multiplicity there is no such number. Here each number
is the scalar of a composite `X z → X z` of one map `b` and the maps `a` (`D = ℝ`), that is **one entry of a gauge
matrix**:
* `IsRecL`, `IsRecW`, `IsSwap` and `exists_recL`, `exists_recW`, `exists_swap` : they always exist;
* `Sys.IsRecL.toM`, `Sys.IsRecW.toM`, `Sys.IsSwap.toM` : without multiplicity they are the numbers of `Sys`;
* `IsSwap.comm_b`, `exch_sum` : the exchange `(12)3 → (13)2` of three channels is `Σ_w Σ κ_L · s · κ_W`;
* **`nine_sum`** : the entry of the 9-Γ is `Σ_y Σ_w κ_W′ · κ_L · s · κ_W · κ_L₁`, the sums running over all
  channels and **all multiplicity labels**; the formula of `Sys.nine_sum`, now for `O*` and `I*`.
-/

open TensorProduct Corep

/-- Couplings with `D = ℝ`, possibly with multiplicity. -/
structure MSys {G : Type*} [Group G] {anti : G → Bool} {C : Type*} [DecidableEq C] {X : C → Type*}
    [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] (τ : ∀ x, Cor anti (X x)) (L : C → C → C → Type*)
    [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)] [∀ x y, Fintype (Σ z, L x y z)] where
  distinct : Distinct τ
  real : ∀ {x} {f : X x →ₗ[ℂ] X x}, Comm (τ x) (τ x) f → ∃ r : ℝ, ∀ v, f v = (r : ℂ) • v
  coup : ∀ x y, Decomp ((τ x).tprod (τ y)) τ (L x y)

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} [DecidableEq C] {X : C → Type*}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {L : C → C → C → Type*} [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)]
variable [∀ x y, Fintype (Σ z, L x y z)]

namespace MSys

variable (S : MSys τ L)

/-! ### The recoupling numbers as entries of gauge matrices -/

/-- `κ_L`: from `x, y → z₀` (`p₀`) and `e, z₀ → z` (`p`) to `e, x → x'` (`p₁`) and `x', y → z` (`q`). -/
def IsRecL {e x y x' z₀ z : C} (p₁ : L e x x') (q : L x' y z) (p₀ : L x y z₀) (p : L e z₀ z) (κ : ℝ) : Prop :=
  ∀ v, (S.coup x' y).a z q (((S.coup e x).a x' p₁).rTensor (X y) ((TensorProduct.assoc ℂ (X e) (X x) (X y)).symm
    (((S.coup x y).b z₀ p₀).lTensor (X e) ((S.coup e z₀).b z p v)))) = (κ : ℂ) • v

/-- `κ_W`: from `e₁, e₂ → π` (`l`) and `π, z₀ → z` (`q`) to `e₂, z₀ → z₁` (`p′`) and `e₁, z₁ → z` (`p`). -/
def IsRecW {e₁ e₂ π z₀ z₁ z : C} (l : L e₁ e₂ π) (p' : L e₂ z₀ z₁) (p : L e₁ z₁ z) (q : L π z₀ z) (w : ℝ) : Prop :=
  ∀ v, (S.coup e₁ z₁).a z p (((S.coup e₂ z₀).a z₁ p').lTensor (X e₁)
    (TensorProduct.assoc ℂ _ _ _ (((S.coup e₁ e₂).b π l).rTensor (X z₀) ((S.coup π z₀).b z q v)))) = (w : ℂ) • v

/-- The exchange: `x, y → z` (`p`) against `y, x → z` (`q`). -/
def IsSwap {x y z : C} (p : L x y z) (q : L y x z) (s : ℝ) : Prop :=
  ∀ v, (S.coup y x).a z q (TensorProduct.comm ℂ (X x) (X y) ((S.coup x y).b z p v)) = (s : ℂ) • v

theorem exists_recL {e x y x' z₀ z : C} (p₁ : L e x x') (q : L x' y z) (p₀ : L x y z₀) (p : L e z₀ z) :
    ∃ κ, S.IsRecL p₁ q p₀ p κ :=
  S.real (f := (S.coup x' y).a z q ∘ₗ ((S.coup e x).a x' p₁).rTensor (X y) ∘ₗ
    (TensorProduct.assoc ℂ _ _ _).symm.toLinearMap ∘ₗ ((S.coup x y).b z₀ p₀).lTensor (X e) ∘ₗ (S.coup e z₀).b z p)
    (Comm.comp ((S.coup x' y).ha z q) (Comm.comp (comm_rTensor _ ((S.coup e x).ha x' p₁))
      (Comm.comp (Comm.symm (comm_assoc _ _ _)) (Comm.comp (comm_lTensor _ ((S.coup x y).hb z₀ p₀))
        ((S.coup e z₀).hb z p)))))

theorem exists_recW {e₁ e₂ π z₀ z₁ z : C} (l : L e₁ e₂ π) (p' : L e₂ z₀ z₁) (p : L e₁ z₁ z) (q : L π z₀ z) :
    ∃ w, S.IsRecW l p' p q w :=
  S.real (f := (S.coup e₁ z₁).a z p ∘ₗ ((S.coup e₂ z₀).a z₁ p').lTensor (X e₁) ∘ₗ
    (TensorProduct.assoc ℂ _ _ _).toLinearMap ∘ₗ ((S.coup e₁ e₂).b π l).rTensor (X z₀) ∘ₗ (S.coup π z₀).b z q)
    (Comm.comp ((S.coup e₁ z₁).ha z p) (Comm.comp (comm_lTensor _ ((S.coup e₂ z₀).ha z₁ p'))
      (Comm.comp (comm_assoc _ _ _) (Comm.comp (comm_rTensor _ ((S.coup e₁ e₂).hb π l)) ((S.coup π z₀).hb z q)))))

theorem exists_swap {x y z : C} (p : L x y z) (q : L y x z) : ∃ s, S.IsSwap p q s :=
  S.real (Comm.comp ((S.coup y x).ha z q) (Comm.comp (comm_tcomm (τ x) (τ y)) ((S.coup x y).hb z p)))

end MSys

namespace Sys

variable (S : Sys τ L)

/-- A system without multiplicity is one with. -/
def toM : MSys τ L := ⟨S.distinct, S.real, S.coup⟩

variable {S}

/-- Without multiplicity, `κ_L` is that of `Sys`. -/
theorem IsRecL.toM {e x y x' z₀ z : C} {p₁ : L e x x'} {q : L x' y z} {p₀ : L x y z₀} {p : L e z₀ z} {κ : ℝ}
    (h : S.IsRecL p₁ q p₀ p κ) : S.toM.IsRecL p₁ q p₀ p κ := fun v =>
  (h.map ((S.coup e z₀).b z p v)).trans (by rw [(S.coup e z₀).orth, ite_eq_left rfl])

/-- Without multiplicity, `κ_W` is that of `Sys`. -/
theorem IsRecW.toM {e₁ e₂ π z₀ z₁ z : C} {l : L e₁ e₂ π} {p' : L e₂ z₀ z₁} {p : L e₁ z₁ z} {q : L π z₀ z}
    {w : ℝ} (h : S.IsRecW l p' p q w) : S.toM.IsRecW l p' p q w := fun v =>
  (h.map ((S.coup π z₀).b z q v)).trans (by rw [(S.coup π z₀).orth, ite_eq_left rfl])

/-- The exchange is that of `Sys`. -/
theorem IsSwap.toM {x y z : C} {p : L x y z} {q : L y x z} {s : ℝ} (h : S.IsSwap p q s) :
    S.toM.IsSwap p q s := h

end Sys

namespace MSys

variable (S : MSys τ L)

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

/-- `(12)3 → 1(23)`: the number `κ_W`, by definition. -/
lemma edgeW {x y w : C} {r : L e₁ e₂ x} {q : L x e₃ y} {l : L e₂ e₃ w} {m : L e₁ w y} {W : ℝ}
    (h : S.IsRecW r l m q W) (v : X y) :
    (gaugeMat (S.P₁ e₁ e₂ e₃) (S.Q₂ e₁ e₂ e₃) y ⟨w, l, m⟩ ⟨x, r, q⟩).1 v = (W : ℂ) • v :=
  h v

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
  simp only [IsRecL] at hκ
  rw [e, lTensor_fsum, LinearMap.sum_apply]
  simp only [LinearMap.lTensor_smul, LinearMap.smul_apply, map_sum, map_smul, hκ, Complex.ofReal_mul,
    Finset.sum_smul, smul_smul]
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
  rw [edge1_entry, Decomp.ab_same, LinearMap.rTensor_id, LinearMap.id_apply]
  exact h v

lemma edge1_zero (u : C) {x z x₁ y : C} (r : L e₁ e₂ x) (s : L e₃ e₄ z) (t : L x z u) (r₁ : L e₁ e₂ x₁)
    (q : L x₁ e₃ y) (p : L y e₄ u) (h : (⟨x₁, r₁⟩ : Σ x, L e₁ e₂ x) ≠ ⟨x, r⟩) (v : X u) :
    (gaugeMat (Ta S.distinct (S.data9 e₁ e₂ e₃ e₄)) (S.tr₁ e₁ e₂ e₃ e₄) u ⟨y, ⟨x₁, r₁, q⟩, p⟩
      ⟨x, r, z, s, t⟩).1 v = 0 := by
  have h0 : (S.coup e₁ e₂).a x₁ r₁ ∘ₗ (S.coup e₁ e₂).b x r = 0 := (S.coup e₁ e₂).ab_zero S.distinct h
  rw [edge1_entry, h0]
  simp

/-- `((12)3)4 → ((13)2)4`: the exchange of three channels in the channel `y`, diagonal in the label of `y, 4`. -/
lemma edge2 (u y : C) (i' : Σ x, L e₁ e₃ x × L x e₂ y) (i : Σ x, L e₁ e₂ x × L x e₃ y) (p' p : L y e₄ u)
    {c : ℝ} (hc : ∀ v, (S.exchange e₁ e₂ e₃ y i' i).1 v = (c : ℂ) • v) (v : X u) :
    (gaugeMat (S.tr₁ e₁ e₂ e₃ e₄) (S.tr₁' e₁ e₂ e₃ e₄) u ⟨y, i', p'⟩ ⟨y, i, p⟩).1 v
      = if p' = p then (c : ℂ) • v else 0 := by
  have e : (gaugeMat (S.P₁ e₁ e₂ e₃) (S.P₁' e₁ e₂ e₃) y i' i).1 = (c : ℂ) • LinearMap.id := LinearMap.ext hc
  rw [tr₁, tr₁', edge_inner, e, LinearMap.rTensor_smul, LinearMap.rTensor_id, LinearMap.smul_apply,
    LinearMap.id_apply, map_smul, (S.coup y e₄).orth, smul_ite, smul_zero]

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
  rw [edge3_entry, Decomp.ab_same, LinearMap.rTensor_id, LinearMap.id_comp]
  exact h v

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
        edge2 S u y _ _ _ _ (exch_sum S r _ r' q' (hW _) hs hκ), smul_smul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
      rw [Complex.ofReal_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Complex.ofReal_mul]
    · rintro ⟨y₁, q⟩ hy
      exact Finset.sum_eq_zero fun p₁ _ => by rw [edge2_zero S u (Ne.symm hy)]
  · intro a _ ha
    exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun p₁ _ => by
      rw [edge1_zero S u r s t a.2 b.2 p₁ ha, map_zero]
  · simp

/-- **The 9-Γ with multiplicity as a sum of recoupling numbers.** Along
`(12)(34) → ((12)3)4 → (1(23))4 → ((13)2)4 → (13)(24)`, the entry is `Σ_y Σ_w κ_W' · κ_L · s · κ_W · κ_L₁`, the
sums over the channels `y` of `(12)3` and of `(13)2`, `w` of `(23)`, and **over all multiplicity labels** `b, p, q,
j, m, l'`; `κ_L₁` recouples `x, 3, 4`, `κ_W` adds `1, 2` to `3`, `s` exchanges `(23)`, `κ_L` recouples `1, 3, 2`,
and `κ_W'` adds `x', 2` to `4`. -/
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

end MSys
