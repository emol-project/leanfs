import LeanFS.NineMult

/-!
# The 9-Γ of a complex system: no time reversal, `D = ℂ` (stage 175)

For the cores `T*` and `D_n*` with `n` odd some channels are pairs of complex conjugate representations that time
reversal joins into one corepresentation with `D = ℂ` (`GreyComplex`). `Sys` and `MSys` assume `D = ℝ` and real
recoupling numbers. Here the group has **no antilinear element** (`∀ g, anti g = false`): the channels are the
irreducible representations of the group, the self-intertwiners are complex numbers (Schur over `ℂ`), and the
recoupling numbers are complex. This is the form of the tables of Butler and of Griffith.
* `scalar_of_lin` : without antilinear elements a self-intertwiner of an irreducible finite-dimensional channel is a
  complex number;
* `CMSys` : couplings with complex numbers, possibly with multiplicity; `CMSys.ofLin` builds one from the
  couplings alone; `MSys.toC` : a real system is a complex one, with the same numbers (`IsRecL.toC`, …);
* `IsRecL`, `IsRecW`, `IsSwap` and `exists_recL`, `exists_recW`, `exists_swap` : complex entries of gauge matrices;
* `exch_sum` : the exchange `(12)3 → (13)2` is `Σ_w Σ κ_L · s · κ_W`;
* **`nine_sum`** : the entry of the 9-Γ is `Σ_y Σ_w κ_W′ · κ_L · s · κ_W · κ_L₁`, over all channels and multiplicity
  labels, now with complex numbers. The proofs are those of `NineMult` with `ℝ` replaced by `ℂ`.
-/

open TensorProduct Corep

namespace Corep

variable {G : Type*} [Group G] {anti : G → Bool} {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- Without antilinear elements, every complex multiple of an intertwiner is one. -/
lemma Comm.smul_lin (ha : ∀ g, anti g = false) {F : Type*} [AddCommGroup F] [Module ℂ F] {ρ : Cor anti E}
    {σ : Cor anti F} (c : ℂ) {f : E →ₗ[ℂ] F} (hf : Comm ρ σ f) : Comm ρ σ (c • f) := fun g v => by
  rw [LinearMap.smul_apply, LinearMap.smul_apply, hf, σ.semilinear, ha]
  rfl

/-- **Schur over `ℂ`**: without antilinear elements, a self-intertwiner of an irreducible finite-dimensional
channel is a complex number. -/
theorem scalar_of_lin (ha : ∀ g, anti g = false) [FiniteDimensional ℂ E] {ρ : Cor anti E} (h : Irreducible ρ)
    {f : E →ₗ[ℂ] E} (hf : Comm ρ ρ f) : ∃ μ : ℂ, ∀ v, f v = μ • v := by
  have := h.1
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue f
  obtain ⟨v₀, hv₀⟩ := hμ.exists_hasEigenvector
  have hK := h.2 (Module.End.eigenspace f μ) fun g v hv => by
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    rw [hf, hv, ρ.semilinear, ha]
    rfl
  rcases hK with hK | hK
  · exact absurd (hK ▸ hv₀.1 : v₀ ∈ (⊥ : Submodule ℂ E)) (by simpa using hv₀.2)
  · exact ⟨μ, fun v => Module.End.mem_eigenspace_iff.mp (hK ▸ Submodule.mem_top)⟩

end Corep

/-- Couplings with complex recoupling numbers (`D = ℂ`), possibly with multiplicity. -/
structure CMSys {G : Type*} [Group G] {anti : G → Bool} {C : Type*} [DecidableEq C] {X : C → Type*}
    [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] (τ : ∀ x, Cor anti (X x)) (L : C → C → C → Type*)
    [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)] [∀ x y, Fintype (Σ z, L x y z)] where
  distinct : Distinct τ
  scal : ∀ {x} {f : X x →ₗ[ℂ] X x}, Comm (τ x) (τ x) f → ∃ c : ℂ, ∀ v, f v = c • v
  coup : ∀ x y, Decomp ((τ x).tprod (τ y)) τ (L x y)

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} [DecidableEq C] {X : C → Type*}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {L : C → C → C → Type*} [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)]
variable [∀ x y, Fintype (Σ z, L x y z)]

/-- **A complex system from the couplings alone**: no antilinear elements and finite-dimensional channels. -/
def CMSys.ofLin (ha : ∀ g, anti g = false) [∀ x, FiniteDimensional ℂ (X x)] (hd : Distinct τ)
    (coup : ∀ x y, Decomp ((τ x).tprod (τ y)) τ (L x y)) : CMSys τ L :=
  ⟨hd, fun hf => scalar_of_lin ha (hd.1 _) hf, coup⟩

/-- A real system is a complex one. -/
def MSys.toC (S : MSys τ L) : CMSys τ L :=
  ⟨S.distinct, fun hf => (S.real hf).elim fun r h => ⟨r, h⟩, S.coup⟩

namespace CMSys

variable (S : CMSys τ L)

/-! ### The recoupling numbers as complex entries of gauge matrices -/

/-- `κ_L`: from `x, y → z₀` (`p₀`) and `e, z₀ → z` (`p`) to `e, x → x'` (`p₁`) and `x', y → z` (`q`). -/
def IsRecL {e x y x' z₀ z : C} (p₁ : L e x x') (q : L x' y z) (p₀ : L x y z₀) (p : L e z₀ z) (κ : ℂ) : Prop :=
  ∀ v, (S.coup x' y).a z q (((S.coup e x).a x' p₁).rTensor (X y) ((TensorProduct.assoc ℂ (X e) (X x) (X y)).symm
    (((S.coup x y).b z₀ p₀).lTensor (X e) ((S.coup e z₀).b z p v)))) = κ • v

/-- `κ_W`: from `e₁, e₂ → π` (`l`) and `π, z₀ → z` (`q`) to `e₂, z₀ → z₁` (`p′`) and `e₁, z₁ → z` (`p`). -/
def IsRecW {e₁ e₂ π z₀ z₁ z : C} (l : L e₁ e₂ π) (p' : L e₂ z₀ z₁) (p : L e₁ z₁ z) (q : L π z₀ z) (w : ℂ) : Prop :=
  ∀ v, (S.coup e₁ z₁).a z p (((S.coup e₂ z₀).a z₁ p').lTensor (X e₁)
    (TensorProduct.assoc ℂ _ _ _ (((S.coup e₁ e₂).b π l).rTensor (X z₀) ((S.coup π z₀).b z q v)))) = w • v

/-- The exchange: `x, y → z` (`p`) against `y, x → z` (`q`). -/
def IsSwap {x y z : C} (p : L x y z) (q : L y x z) (s : ℂ) : Prop :=
  ∀ v, (S.coup y x).a z q (TensorProduct.comm ℂ (X x) (X y) ((S.coup x y).b z p v)) = s • v

theorem exists_recL {e x y x' z₀ z : C} (p₁ : L e x x') (q : L x' y z) (p₀ : L x y z₀) (p : L e z₀ z) :
    ∃ κ, S.IsRecL p₁ q p₀ p κ :=
  S.scal (f := (S.coup x' y).a z q ∘ₗ ((S.coup e x).a x' p₁).rTensor (X y) ∘ₗ
    (TensorProduct.assoc ℂ _ _ _).symm.toLinearMap ∘ₗ ((S.coup x y).b z₀ p₀).lTensor (X e) ∘ₗ (S.coup e z₀).b z p)
    (Comm.comp ((S.coup x' y).ha z q) (Comm.comp (comm_rTensor _ ((S.coup e x).ha x' p₁))
      (Comm.comp (Comm.symm (comm_assoc _ _ _)) (Comm.comp (comm_lTensor _ ((S.coup x y).hb z₀ p₀))
        ((S.coup e z₀).hb z p)))))

theorem exists_recW {e₁ e₂ π z₀ z₁ z : C} (l : L e₁ e₂ π) (p' : L e₂ z₀ z₁) (p : L e₁ z₁ z) (q : L π z₀ z) :
    ∃ w, S.IsRecW l p' p q w :=
  S.scal (f := (S.coup e₁ z₁).a z p ∘ₗ ((S.coup e₂ z₀).a z₁ p').lTensor (X e₁) ∘ₗ
    (TensorProduct.assoc ℂ _ _ _).toLinearMap ∘ₗ ((S.coup e₁ e₂).b π l).rTensor (X z₀) ∘ₗ (S.coup π z₀).b z q)
    (Comm.comp ((S.coup e₁ z₁).ha z p) (Comm.comp (comm_lTensor _ ((S.coup e₂ z₀).ha z₁ p'))
      (Comm.comp (comm_assoc _ _ _) (Comm.comp (comm_rTensor _ ((S.coup e₁ e₂).hb π l)) ((S.coup π z₀).hb z q)))))

theorem exists_swap {x y z : C} (p : L x y z) (q : L y x z) : ∃ s, S.IsSwap p q s :=
  S.scal (Comm.comp ((S.coup y x).ha z q) (Comm.comp (comm_tcomm (τ x) (τ y)) ((S.coup x y).hb z p)))

end CMSys

namespace MSys

variable {S : MSys τ L}

/-- The real `κ_L` is the complex one. -/
theorem IsRecL.toC {e x y x' z₀ z : C} {p₁ : L e x x'} {q : L x' y z} {p₀ : L x y z₀} {p : L e z₀ z} {κ : ℝ}
    (h : S.IsRecL p₁ q p₀ p κ) : S.toC.IsRecL p₁ q p₀ p κ := h

/-- The real `κ_W` is the complex one. -/
theorem IsRecW.toC {e₁ e₂ π z₀ z₁ z : C} {l : L e₁ e₂ π} {p' : L e₂ z₀ z₁} {p : L e₁ z₁ z} {q : L π z₀ z}
    {w : ℝ} (h : S.IsRecW l p' p q w) : S.toC.IsRecW l p' p q w := h

/-- The real exchange is the complex one. -/
theorem IsSwap.toC {x y z : C} {p : L x y z} {q : L y x z} {s : ℝ} (h : S.IsSwap p q s) :
    S.toC.IsSwap p q s := h

end MSys

namespace CMSys

variable (S : CMSys τ L)

variable {S} in
/-- The exchange of a coupling, as a combination of the exchanged couplings. -/
lemma IsSwap.comm_b {x y z : C} {p : L x y z} {s : L y x z → ℂ} (h : ∀ q, S.IsSwap p q (s q)) (v : X z) :
    TensorProduct.comm ℂ (X x) (X y) ((S.coup x y).b z p v) = ∑ q, s q • (S.coup y x).b z q v := by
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
lemma edgeW {x y w : C} {r : L e₁ e₂ x} {q : L x e₃ y} {l : L e₂ e₃ w} {m : L e₁ w y} {W : ℂ}
    (h : S.IsRecW r l m q W) (v : X y) :
    (gaugeMat (S.P₁ e₁ e₂ e₃) (S.Q₂ e₁ e₂ e₃) y ⟨w, l, m⟩ ⟨x, r, q⟩).1 v = W • v :=
  h v

/-- `1(23) → (13)2`: the exchange `s` of `(23)`, then the number `κ_L`. -/
lemma edgeSL {x y w : C} {r' : L e₁ e₃ x} {q' : L x e₂ y} {l : L e₂ e₃ w} {m : L e₁ w y}
    {s : L e₃ e₂ w → ℂ} (hs : ∀ l', S.IsSwap l l' (s l')) {κ : L e₃ e₂ w → ℂ}
    (hκ : ∀ l', S.IsRecL r' q' l' m (κ l')) (v : X y) :
    (gaugeMat (S.Q₂ e₁ e₂ e₃) (S.P₁' e₁ e₂ e₃) y ⟨x, r', q'⟩ ⟨w, l, m⟩).1 v = (∑ l', κ l' * s l') • v := by
  change (S.coup x e₂).a y q' (((S.coup e₁ e₃).a x r').rTensor (X e₂) (inSwap _ _ _
    ((TensorProduct.assoc ℂ _ _ _).symm (((S.coup e₂ e₃).b w l).lTensor (X e₁) ((S.coup e₁ w).b y m v))))) = _
  rw [inSwap_assoc_symm, ← LinearMap.lTensor_comp_apply]
  have e : (TensorProduct.comm ℂ (X e₂) (X e₃)).toLinearMap ∘ₗ (S.coup e₂ e₃).b w l
      = ∑ l', s l' • (S.coup e₃ e₂).b w l' :=
    LinearMap.ext fun u => by
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe, IsSwap.comm_b hs, LinearMap.sum_apply]
      rfl
  simp only [IsRecL] at hκ
  rw [e, lTensor_fsum, LinearMap.sum_apply]
  simp only [LinearMap.lTensor_smul, LinearMap.smul_apply, map_sum, map_smul, hκ, Finset.sum_smul, smul_smul]
  exact Finset.sum_congr rfl fun l' _ => by rw [mul_comm]

/-- **The exchange of three channels as a sum**: `Σ_w Σ κ_L · s · κ_W`, `w` the channel of `(23)`. -/
theorem exch_sum {x x' y : C} (r : L e₁ e₂ x) (q : L x e₃ y) (r' : L e₁ e₃ x') (q' : L x' e₂ y)
    {W : ∀ w, L e₂ e₃ w → L e₁ w y → ℂ} (hW : ∀ w l m, S.IsRecW r l m q (W w l m))
    {s : ∀ w, L e₂ e₃ w → L e₃ e₂ w → ℂ} (hs : ∀ w l l', S.IsSwap l l' (s w l l'))
    {κ : ∀ w, L e₃ e₂ w → L e₁ w y → ℂ} (hκ : ∀ w l' m, S.IsRecL r' q' l' m (κ w l' m)) (v : X y) :
    (S.exchange e₁ e₂ e₃ y ⟨x', r', q'⟩ ⟨x, r, q⟩).1 v = (∑ j : Σ w, L e₂ e₃ w, ∑ m : L e₁ j.1 y,
      ∑ l' : L e₃ e₂ j.1, κ j.1 l' m * s j.1 j.2 l' * W j.1 j.2 m) • v := by
  rw [exchange, gaugeMat_trans S.distinct _ (S.Q₂ e₁ e₂ e₃), endo_mul_apply, sum_lab]
  simp only [edgeW S (hW _ _ _), edgeSL S (hs _ _) (fun l' => hκ _ l' _), smul_smul, Finset.sum_smul,
    Finset.sum_mul]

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
    {κ : ℂ} (h : S.IsRecL q p s t κ) (v : X u) :
    (gaugeMat (Ta S.distinct (S.data9 e₁ e₂ e₃ e₄)) (S.tr₁ e₁ e₂ e₃ e₄) u ⟨y, ⟨x, r, q⟩, p⟩
      ⟨x, r, z, s, t⟩).1 v = κ • v := by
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
    {c : ℂ} (hc : ∀ v, (S.exchange e₁ e₂ e₃ y i' i).1 v = c • v) (v : X u) :
    (gaugeMat (S.tr₁ e₁ e₂ e₃ e₄) (S.tr₁' e₁ e₂ e₃ e₄) u ⟨y, i', p'⟩ ⟨y, i, p⟩).1 v
      = if p' = p then c • v else 0 := by
  have e : (gaugeMat (S.P₁ e₁ e₂ e₃) (S.P₁' e₁ e₂ e₃) y i' i).1 = c • LinearMap.id := LinearMap.ext hc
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
    (p : L y e₄ u) {W : ℂ} (h : S.IsRecW q s' t' p W) (v : X u) :
    (gaugeMat (S.tr₁' e₁ e₂ e₃ e₄) (Tb S.distinct (S.data9 e₁ e₂ e₃ e₄)) u ⟨x', r', z', s', t'⟩
      ⟨y, ⟨x', r', q⟩, p⟩).1 v = W • v := by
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
    {κ₁ : L x e₃ y → L y e₄ u → ℂ} (h₁ : ∀ q p, S.IsRecL q p s t (κ₁ q p))
    {W : L x e₃ y → ∀ w, L e₂ e₃ w → L e₁ w y → ℂ} (hW : ∀ q w l m, S.IsRecW r l m q (W q w l m))
    {sw : ∀ w, L e₂ e₃ w → L e₃ e₂ w → ℂ} (hs : ∀ w l l', S.IsSwap l l' (sw w l l'))
    {κ : ∀ w, L e₃ e₂ w → L e₁ w y → ℂ} (hκ : ∀ w l' m, S.IsRecL r' q' l' m (κ w l' m)) (v : X u) :
    ((gaugeMat (S.tr₁ e₁ e₂ e₃ e₄) (S.tr₁' e₁ e₂ e₃ e₄) u * gaugeMat (Ta S.distinct (S.data9 e₁ e₂ e₃ e₄))
      (S.tr₁ e₁ e₂ e₃ e₄) u) ⟨y, ⟨x', r', q'⟩, p⟩ ⟨x, r, z, s, t⟩).1 v
      = (∑ q : L x e₃ y, (∑ j : Σ w, L e₂ e₃ w, ∑ m : L e₁ j.1 y, ∑ l' : L e₃ e₂ j.1,
          κ j.1 l' m * sw j.1 j.2 l' * W q j.1 j.2 m) * κ₁ q p) • v := by
  rw [endo_mul_apply, sum_lab, sum_lab₂, Finset.sum_eq_single ⟨x, r⟩]
  · dsimp only
    rw [sum_channel y]
    · simp only [edge1 S u r s t _ _ (h₁ _ _),
        edge2 S u y _ _ _ _ (exch_sum S r _ r' q' (hW _) hs hκ), smul_smul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
      rw [Finset.sum_smul]
    · rintro ⟨y₁, q⟩ hy
      exact Finset.sum_eq_zero fun p₁ _ => by rw [edge2_zero S u (Ne.symm hy)]
  · intro a _ ha
    exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun p₁ _ => by
      rw [edge1_zero S u r s t a.2 b.2 p₁ ha, map_zero]
  · simp

/-- **The 9-Γ of a complex system as a sum of complex recoupling numbers.** Along
`(12)(34) → ((12)3)4 → (1(23))4 → ((13)2)4 → (13)(24)`, the entry is `Σ_y Σ_w κ_W' · κ_L · s · κ_W · κ_L₁`, the
sums over the channels `y` of `(12)3` and of `(13)2`, `w` of `(23)`, and over all multiplicity labels; the formula
of `MSys.nine_sum` with complex numbers. -/
theorem nine_sum (u : C) {x z x' z' : C} (r : L e₁ e₂ x) (s : L e₃ e₄ z) (t : L x z u) (r' : L e₁ e₃ x')
    (s' : L e₂ e₄ z') (t' : L x' z' u)
    {κ₁ : ∀ y, L x e₃ y → L y e₄ u → ℂ} (h₁ : ∀ y q p, S.IsRecL q p s t (κ₁ y q p))
    {W : ∀ y, L x e₃ y → ∀ w, L e₂ e₃ w → L e₁ w y → ℂ} (hW : ∀ y q w l m, S.IsRecW r l m q (W y q w l m))
    {sw : ∀ w, L e₂ e₃ w → L e₃ e₂ w → ℂ} (hs : ∀ w l l', S.IsSwap l l' (sw w l l'))
    {κ : ∀ y, L x' e₂ y → ∀ w, L e₃ e₂ w → L e₁ w y → ℂ}
    (hκ : ∀ y q' w l' m, S.IsRecL r' q' l' m (κ y q' w l' m))
    {W' : ∀ y, L x' e₂ y → L y e₄ u → ℂ} (hW' : ∀ y q' p, S.IsRecW q' s' t' p (W' y q' p)) (v : X u) :
    (nine S.distinct (S.data9 e₁ e₂ e₃ e₄) u ⟨x', r', z', s', t'⟩ ⟨x, r, z, s, t⟩).1 v
      = (∑ b : Σ y, L x' e₂ y, ∑ p : L b.1 e₄ u, ∑ q : L x e₃ b.1, ∑ j : Σ w, L e₂ e₃ w,
          ∑ m : L e₁ j.1 b.1, ∑ l' : L e₃ e₂ j.1,
            W' b.1 b.2 p * κ b.1 b.2 j.1 l' m * sw j.1 j.2 l' * W b.1 q j.1 j.2 m * κ₁ b.1 q p) • v := by
  rw [nine, gaugeMat_trans S.distinct _ (S.tr₁' e₁ e₂ e₃ e₄),
    gaugeMat_trans S.distinct _ (S.tr₁ e₁ e₂ e₃ e₄) (S.tr₁' e₁ e₂ e₃ e₄), endo_mul_apply, sum_lab, sum_lab₂,
    Finset.sum_eq_single ⟨x', r'⟩]
  · dsimp only
    simp only [col12 S u r s t r' _ _ (h₁ _) (hW _) hs (hκ _ _), edge3 S u r' s' t' _ _ (hW' _ _ _),
      Finset.smul_sum, smul_smul, Finset.sum_smul, Finset.sum_mul, mul_assoc]
  · intro a _ ha
    exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun p _ =>
      edge3_zero S u r' s' t' a.2 b.2 p ha _
  · simp

end Nine

end CMSys
