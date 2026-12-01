import LeanFS.Csf

/-!
# One electron between two shells

Orbitals `E × F`, `E = X e₁`, `F = X e₂`, or any orbitals `Ω` with intertwiners `j : X e → Ω`, `π : Ω → X e`.
* `IsCreate`, `IsSplit₂` : the coefficients of `create` and `split`. `create_adjoint₂` : `Cᵀ M = ν M₀ A`.
* `one_body_element` : the matrix element of `t j π` is `t ∑ C A`, over all CSFs of `n` electrons in between.
* `IsRecL`, `IsRecR` : the recoupling numbers of three channels (real), `exists_recL`, `exists_recR`.
* `create_left` : for CSFs, `C = c X` in the first shell. `create_right` : **`C = (-1)ᵏ c X` in the second shell**,
  `k` the number of electrons of the first. `create_left_ne`, `create_right_ne` : zero if the other shell changes.
-/

open TensorProduct exteriorPower Corep

namespace Sys

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} [DecidableEq C] {X : C → Type*}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {L : C → C → C → Type*} [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)]
variable [∀ x y, Fintype (Σ z, L x y z)] (S : Sys τ L) {φ : X S.o →ₗ[ℂ] ℂ}

section General

variable {Ω : Type*} [AddCommGroup Ω] [Module ℂ Ω] {ρ : Cor anti Ω} {hg : IsGrading anti} {e : C} {n : ℕ}
variable {R R' : C → Type*} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]
variable [∀ x, Fintype (R' x)] [∀ x, DecidableEq (R' x)] [Fintype (Σ x, R' x)]
variable {D₀ : Decomp (extCor hg ρ n) τ R} {D : Decomp (extCor hg ρ (n + 1)) τ R'}

/-- `c` are the coefficients of `create` in the orbitals `j`. -/
def IsCreate (j : X e →ₗ[ℂ] Ω) (D₀ : Decomp (extCor hg ρ n) τ R) (D : Decomp (extCor hg ρ (n + 1)) τ R') (z₀ z : C)
    (p : L e z₀ z) (c : Matrix (R' z) (R z₀) ℝ) : Prop := ∀ t r v u,
  D.a z t (create Ω n (j v ⊗ₜ D₀.b z₀ r u)) = (c t r : ℂ) • (S.coup e z₀).a z p (v ⊗ₜ u)

/-- `a` are the coefficients of `split` in the orbitals `π`. -/
def IsSplit₂ (π : Ω →ₗ[ℂ] X e) (D₀ : Decomp (extCor hg ρ n) τ R) (D : Decomp (extCor hg ρ (n + 1)) τ R') (z₀ z : C)
    (p : L e z₀ z) (a : Matrix (R z₀) (R' z) ℝ) : Prop := ∀ r s w,
  (S.coup e z₀).a z p (TensorProduct.map π (D₀.a z₀ r) (split Ω n (D.b z s w))) = (a r s : ℂ) • w

theorem exists_create {j : X e →ₗ[ℂ] Ω} (hj : Comm (τ e) ρ j) (D₀ : Decomp (extCor hg ρ n) τ R)
    (D : Decomp (extCor hg ρ (n + 1)) τ R') (z₀ z : C) (p : L e z₀ z) : ∃ c, S.IsCreate j D₀ D z₀ z p c := by
  choose c hc using fun t r => S.coup_unique p (D.a z t ∘ₗ create Ω n ∘ₗ TensorProduct.map j (D₀.b z₀ r))
    (Comm.comp (D.ha z t) (Comm.comp (comm_create n) (comm_map hj (D₀.hb z₀ r))))
  exact ⟨c, fun t r v u => hc t r (v ⊗ₜ u)⟩

theorem exists_split₂ {π : Ω →ₗ[ℂ] X e} (hπ : Comm ρ (τ e) π) (D₀ : Decomp (extCor hg ρ n) τ R)
    (D : Decomp (extCor hg ρ (n + 1)) τ R') (z₀ z : C) (p : L e z₀ z) : ∃ a, S.IsSplit₂ π D₀ D z₀ z p a := by
  choose a ha using fun r s => S.real (Comm.comp ((S.coup e z₀).ha z p) (Comm.comp
    (comm_map hπ (D₀.ha z₀ r)) (Comm.comp (comm_split n) (D.hb z s))))
  exact ⟨a, ha⟩

variable {S}

lemma IsCreate.apply {j : X e →ₗ[ℂ] Ω} {z₀ z : C} {p : L e z₀ z} {c : Matrix (R' z) (R z₀) ℝ}
    (hc : S.IsCreate j D₀ D z₀ z p c) (t : R' z) (r : R z₀) (x : X e ⊗[ℂ] X z₀) :
    D.a z t (create Ω n (TensorProduct.map j (D₀.b z₀ r) x)) = (c t r : ℂ) • (S.coup e z₀).a z p x :=
  LinearMap.congr_fun (TensorProduct.ext' (g := D.a z t ∘ₗ create Ω n ∘ₗ TensorProduct.map j (D₀.b z₀ r))
    (h := (c t r : ℂ) • (S.coup e z₀).a z p) fun v u => hc t r v u) x

variable (S) {M₀ : ∀ J, Matrix (R J) (R J) ℝ} {M₁ : ∀ J, Matrix (R' J) (R' J) ℝ}

/-- **`create` and `split`**: `Cᵀ M = ν M₀ A`, if `π` is the adjoint of `j`. -/
theorem create_adjoint₂ (hφ : S.IsUnit₀ φ) {β : Bil Ω} {j : X e →ₗ[ℂ] Ω} {π : Ω →ₗ[ℂ] X e}
    (hjπ : ∀ v w, β (j v) w = S.bil φ e v (π w)) (hM₀ : S.IsGram φ (extForm β n) D₀ M₀)
    (hM₁ : S.IsGram φ (extForm β (n + 1)) D M₁) {z₀ z : C} (p : L e z₀ z) {N : ∀ J, Matrix (L e z₀ J) (L e z₀ J) ℝ}
    (hN : S.IsGram φ (tForm (S.bil φ e) (S.bil φ z₀)) (S.coup e z₀) N) {c : Matrix (R' z) (R z₀) ℝ}
    {a : Matrix (R z₀) (R' z) ℝ} (hc : S.IsCreate j D₀ D z₀ z p c) (ha : S.IsSplit₂ π D₀ D z₀ z p a) :
    c.transpose * M₁ z = N z p p • (M₀ z₀ * a) := by
  ext r s
  obtain ⟨u, w, hne⟩ : ∃ u w, S.bil φ z u w ≠ 0 := by
    by_contra! h
    exact S.form_ne z fun x w => hφ.2 _ (h x w)
  have hR : ∀ (x : X e ⊗[ℂ] X z₀) (y : Ω ⊗[ℂ] ⋀[ℂ]^n Ω),
      tForm β (extForm β n) (TensorProduct.map j (D₀.b z₀ r) x) y
        = ∑ t, (M₀ z₀ r t : ℂ) * tForm (S.bil φ e) (S.bil φ z₀) x (TensorProduct.map π (D₀.a z₀ t) y) := fun x y => by
    induction x using TensorProduct.inductionOn with
    | add x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz, mul_add, Finset.sum_add_distrib]
    | tmul v u =>
      induction y using TensorProduct.inductionOn with
      | add x z hx hz => simp only [map_add, hx, hz, mul_add, Finset.sum_add_distrib]
      | tmul v' z =>
        simp only [map_tmul, tForm_tmul, S.gram_right hM₀, hjπ, Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => by ring
  have key := create_adjoint β n (TensorProduct.map j (D₀.b z₀ r) ((S.coup e z₀).b z p u)) (D.b z s w)
  rw [S.gram_left hM₁, hR] at key
  simp only [hc.apply, (S.coup e z₀).orth, S.gram_right hN, S.sum_label p, ha _ _ _, map_smul,
    LinearMap.smul_apply, smul_eq_mul, ite_true] at key
  have e2 : (∑ t, (M₁ z t s : ℂ) * c t r) * S.bil φ z u w
      = (∑ t, (M₀ z₀ r t : ℂ) * (N z p p * a t s)) * S.bil φ z u w := by
    rw [Finset.sum_mul, Finset.sum_mul]
    simpa only [mul_assoc] using key
  have e3 := mul_right_cancel₀ hne e2
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
  have e4 : ∑ t, M₁ z t s * c t r = ∑ t, M₀ z₀ r t * (N z p p * a t s) := by exact_mod_cast e3
  simpa only [Matrix.transpose_apply, mul_comm, mul_left_comm] using e4

/-- **The matrix element of one electron** that goes from the orbitals `π` to the orbitals `j`. -/
theorem one_body_element {j : X e →ₗ[ℂ] Ω} (hj : Comm (τ e) ρ j) {π : Ω →ₗ[ℂ] X e} (b : ℝ) {z : C}
    {c : ∀ z₀, L e z₀ z → Matrix (R' z) (R z₀) ℝ} {a : ∀ z₀, L e z₀ z → Matrix (R z₀) (R' z) ℝ}
    (hc : ∀ z₀ p, S.IsCreate j D₀ D z₀ z p (c z₀ p)) (ha : ∀ z₀ p, S.IsSplit₂ π D₀ D z₀ z p (a z₀ p))
    (t s : R' z) (w : X z) : D.a z t (oneBody n ((b : ℂ) • j ∘ₗ π) (D.b z s w))
      = ((b * ∑ i : Σ x, R x, ∑ p : L e i.1 z, c i.1 p t i.2 * a i.1 p i.2 s : ℝ) : ℂ) • w := by
  have h0 : ∀ y : Ω ⊗[ℂ] ⋀[ℂ]^n Ω, TensorProduct.map (j ∘ₗ π) LinearMap.id y
      = ∑ i : Σ x, R x, TensorProduct.map j (D₀.b i.1 i.2) (TensorProduct.map π (D₀.a i.1 i.2) y) := fun y => by
    induction y using TensorProduct.inductionOn with
    | add x z hx hz => simp only [map_add, Finset.sum_add_distrib, hx, hz]
    | tmul v z => simp only [map_tmul, ← TensorProduct.tmul_sum, D₀.complete]; rfl
  have h1 : ∀ i : Σ x, R x, D.a z t (create Ω n (TensorProduct.map j (D₀.b i.1 i.2)
      (TensorProduct.map π (D₀.a i.1 i.2) (split Ω n (D.b z s w)))))
        = ((∑ p : L e i.1 z, c i.1 p t i.2 * a i.1 p i.2 s : ℝ) : ℂ) • w := fun i => by
    refine ((S.coup e i.1).expand S.distinct z (D.a z t ∘ₗ create Ω n ∘ₗ TensorProduct.map j (D₀.b i.1 i.2))
      (Comm.comp (D.ha z t) (Comm.comp (comm_create n) (comm_map hj (D₀.hb i.1 i.2)))) _).trans ?_
    rw [Complex.ofReal_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun p _ => ((hc i.1 p).apply t i.2 _).trans ?_
    rw [(S.coup e i.1).orth, ite_eq_left rfl, ha i.1 p, smul_smul, Complex.ofReal_mul]
  have h2 : (((b : ℂ) • j ∘ₗ π).rTensor (⋀[ℂ]^n Ω)) (split Ω n (D.b z s w))
      = (b : ℂ) • TensorProduct.map (j ∘ₗ π) LinearMap.id (split Ω n (D.b z s w)) := by
    rw [LinearMap.rTensor_smul]; rfl
  rw [oneBody, LinearMap.comp_apply, LinearMap.comp_apply, h2, map_smul, map_smul, h0, map_sum, map_sum,
    Finset.sum_congr rfl fun i _ => h1 i, ← Finset.sum_smul, smul_smul]
  push_cast
  rfl

end General

/-! ### Recoupling of three channels -/

/-- `e, x → x'`, then `x', y → z`; against `x, y → z₀`, then `e, z₀ → z`. -/
def IsRecL {e x y x' z₀ z : C} (p₁ : L e x x') (q : L x' y z) (p₀ : L x y z₀) (p : L e z₀ z) (κ : ℝ) : Prop := ∀ v u,
  (S.coup x' y).a z q ((((S.coup e x).a x' p₁ ∘ₗ TensorProduct.mk ℂ _ _ v).rTensor (X y)) ((S.coup x y).b z₀ p₀ u))
    = (κ : ℂ) • (S.coup e z₀).a z p (v ⊗ₜ u)

/-- `e, y → y'`, then `x, y' → z`; against `x, y → z₀`, then `e, z₀ → z`. -/
def IsRecR {e x y y' z₀ z : C} (p₁ : L e y y') (q : L x y' z) (p₀ : L x y z₀) (p : L e z₀ z) (κ : ℝ) : Prop := ∀ v u,
  (S.coup x y').a z q ((((S.coup e y).a y' p₁ ∘ₗ TensorProduct.mk ℂ _ _ v).lTensor (X x)) ((S.coup x y).b z₀ p₀ u))
    = (κ : ℂ) • (S.coup e z₀).a z p (v ⊗ₜ u)

theorem exists_recL {e x y x' z₀ z : C} (p₁ : L e x x') (q : L x' y z) (p₀ : L x y z₀) (p : L e z₀ z) :
    ∃ κ, S.IsRecL p₁ q p₀ p κ := by
  obtain ⟨κ, hκ⟩ := S.coup_unique p ((S.coup x' y).a z q ∘ₗ ((S.coup e x).a x' p₁).rTensor (X y) ∘ₗ
    (TensorProduct.assoc ℂ _ _ _).symm.toLinearMap ∘ₗ ((S.coup x y).b z₀ p₀).lTensor (X e))
    (Comm.comp ((S.coup x' y).ha z q) (Comm.comp (comm_rTensor _ ((S.coup e x).ha x' p₁))
      (Comm.comp (Comm.symm (comm_assoc _ _ _)) (comm_lTensor _ ((S.coup x y).hb z₀ p₀)))))
  refine ⟨κ, fun v u => (congrArg ((S.coup x' y).a z q) ?_).trans (hκ (v ⊗ₜ u))⟩
  change _ = ((S.coup e x).a x' p₁).rTensor (X y) ((TensorProduct.assoc ℂ _ _ _).symm (v ⊗ₜ (S.coup x y).b z₀ p₀ u))
  generalize (S.coup x y).b z₀ p₀ u = t
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, TensorProduct.tmul_add, map_add, map_add, ha, hb]
  | tmul a b => rfl

theorem exists_recR {e x y y' z₀ z : C} (p₁ : L e y y') (q : L x y' z) (p₀ : L x y z₀) (p : L e z₀ z) :
    ∃ κ, S.IsRecR p₁ q p₀ p κ := by
  obtain ⟨κ, hκ⟩ := S.coup_unique p ((S.coup x y').a z q ∘ₗ ((S.coup e y).a y' p₁).lTensor (X x) ∘ₗ
    (TensorProduct.leftComm ℂ _ _ _).toLinearMap ∘ₗ ((S.coup x y).b z₀ p₀).lTensor (X e))
    (Comm.comp ((S.coup x y').ha z q) (Comm.comp (comm_lTensor _ ((S.coup e y).ha y' p₁))
      (Comm.comp (Su2Corep.comm_leftComm _ _ _) (comm_lTensor _ ((S.coup x y).hb z₀ p₀)))))
  refine ⟨κ, fun v u => (congrArg ((S.coup x y').a z q) ?_).trans (hκ (v ⊗ₜ u))⟩
  change _ = ((S.coup e y).a y' p₁).lTensor (X x) ((TensorProduct.leftComm ℂ _ _ _) (v ⊗ₜ (S.coup x y).b z₀ p₀ u))
  generalize (S.coup x y).b z₀ p₀ u = t
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, TensorProduct.tmul_add, map_add, map_add, ha, hb]
  | tmul a b => rfl

/-! ### CSFs -/

/-- One more electron in the first shell. -/
def succL {n : ℕ} (i : Occ n) : Occ (n + 1) :=
  ⟨(i.1.1 + 1, i.1.2), Finset.mem_antidiagonal.mpr (by have := i.h; dsimp only; omega)⟩
/-- One more electron in the second shell. -/
def succR {n : ℕ} (i : Occ n) : Occ (n + 1) :=
  ⟨(i.1.1, i.1.2 + 1), Finset.mem_antidiagonal.mpr (by have := i.h; dsimp only; omega)⟩

variable {e₁ e₂ : C} {hg : IsGrading anti} [FiniteDimensional ℂ (X e₁)] [FiniteDimensional ℂ (X e₂)]
variable {RE RF : ℕ → C → Type*} [∀ k x, Fintype (RE k x)] [∀ k x, DecidableEq (RE k x)] [∀ k, Fintype (Σ x, RE k x)]
variable [∀ k x, Fintype (RF k x)] [∀ k x, DecidableEq (RF k x)] [∀ k, Fintype (Σ x, RF k x)]
variable {DE : ∀ k, Decomp (extCor hg (τ e₁) k) τ (RE k)} {DF : ∀ l, Decomp (extCor hg (τ e₂) l) τ (RF l)} {n : ℕ}

omit [DecidableEq C] [FiniteDimensional ℂ (X e₁)] [FiniteDimensional ℂ (X e₂)] in
/-- The vector `create v ⊗ 1` on a product. -/
lemma create_wed_left (i : Occ n) (v : X e₁) (t : ⋀[ℂ]^i.1.1 (X e₁) ⊗[ℂ] ⋀[ℂ]^i.1.2 (X e₂)) :
    create (X e₁ × X e₂) n ((v, 0) ⊗ₜ wed (X e₁) (X e₂) i.h t) = wed (X e₁) (X e₂) (k := i.1.1 + 1) (l := i.1.2)
      (succL i).h ((create (X e₁) i.1.1 ∘ₗ TensorProduct.mk ℂ _ _ v).rTensor (⋀[ℂ]^i.1.2 (X e₂)) t) := by
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, TensorProduct.tmul_add, ha, hb]
  | tmul a b => exact create_inl i.h (succL i).h v a b

omit [DecidableEq C] [FiniteDimensional ℂ (X e₁)] [FiniteDimensional ℂ (X e₂)] in
lemma create_wed_right (i : Occ n) (v : X e₂) (t : ⋀[ℂ]^i.1.1 (X e₁) ⊗[ℂ] ⋀[ℂ]^i.1.2 (X e₂)) :
    create (X e₁ × X e₂) n ((0, v) ⊗ₜ wed (X e₁) (X e₂) i.h t) = (-1 : ℂ) ^ i.1.1 • wed (X e₁) (X e₂) (k := i.1.1)
      (l := i.1.2 + 1) (succR i).h ((create (X e₂) i.1.2 ∘ₗ TensorProduct.mk ℂ _ _ v).lTensor
          (⋀[ℂ]^i.1.1 (X e₁)) t) := by
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, TensorProduct.tmul_add, ha, hb, smul_add]
  | tmul a b => exact create_inr i.h (succR i).h v a b

lemma csf_b (i : Occ n) {z x y : C} (r : RE i.1.1 x) (s : RF i.1.2 y) (p : L x y z) (u : X z) :
    (S.csf DE DF n).b z ⟨i, x, r, y, s, p⟩ u = wed (X e₁) (X e₂) i.h
      (TensorProduct.map ((DE i.1.1).b x r) ((DF i.1.2).b y s) ((S.coup x y).b z p u)) :=
  congrArg (wed (X e₁) (X e₂) i.h) (S.mul_b _ _ z r s p u)

lemma csf_a_wed (i : Occ n) {z x y : C} (r : RE i.1.1 x) (s : RF i.1.2 y) (p : L x y z) (t) :
    (S.csf DE DF n).a z ⟨i, x, r, y, s, p⟩ (wed (X e₁) (X e₂) i.h t) = (S.coup x y).a z p
      (TensorProduct.map ((DE i.1.1).a x r) ((DF i.1.2).a y s) t) :=
  (congrArg ((S.mul (DE i.1.1) (DF i.1.2)).a z ⟨x, r, y, s, p⟩) (wedPr_same i t)).trans (S.mul_a _ _ z r s p t)

/-- **An electron in the first shell**: the coefficient of fractional parentage times the recoupling number. -/
theorem create_left (i : Occ n) {x x' y z₀ z : C} {r : RE i.1.1 x} {r' : RE (i.1.1 + 1) x'} {s s' : RF i.1.2 y}
    {p₁ : L e₁ x x'} {q : L x' y z} {p₀ : L x y z₀} {p : L e₁ z₀ z} {c : Matrix (RE (i.1.1 + 1) x') (RE i.1.1 x) ℝ}
    {κ : ℝ} (hc : S.IsCfp (DE i.1.1) (DE (i.1.1 + 1)) x x' p₁ c) (hκ : S.IsRecL p₁ q p₀ p κ) (v : X e₁) (u : X z₀) :
    (S.csf DE DF (n + 1)).a z ⟨succL i, x', r', y, s', q⟩
      (create (X e₁ × X e₂) n ((v, 0) ⊗ₜ (S.csf DE DF n).b z₀ ⟨i, x, r, y, s, p₀⟩ u))
        = ((if s' = s then c r' r * κ else 0 : ℝ) : ℂ) • (S.coup e₁ z₀).a z p (v ⊗ₜ u) := by
  rw [S.csf_b, create_wed_left]
  refine (S.csf_a_wed (succL i) r' s' q _).trans ?_
  have h : ∀ t : X x ⊗[ℂ] X y, TensorProduct.map ((DE (i.1.1 + 1)).a x' r') ((DF i.1.2).a y s')
      ((create (X e₁) i.1.1 ∘ₗ TensorProduct.mk ℂ _ _ v).rTensor _
        (TensorProduct.map ((DE i.1.1).b x r) ((DF i.1.2).b y s) t))
      = ((if s' = s then c r' r else 0 : ℝ) : ℂ) • (((S.coup e₁ x).a x' p₁ ∘ₗ TensorProduct.mk ℂ _ _ v).rTensor
          (X y)) t :=
    fun t => by
      induction t using TensorProduct.inductionOn with
      | add a b ha hb => simp only [map_add, ha, hb, smul_add]
      | tmul a b =>
        rw [map_tmul, LinearMap.rTensor_tmul, map_tmul, LinearMap.rTensor_tmul, (DF i.1.2).orth]
        change (DE (i.1.1 + 1)).a x' r' (create (X e₁) i.1.1 (v ⊗ₜ _)) ⊗ₜ _ = _ • (S.coup e₁ x).a x' p₁ (v ⊗ₜ a) ⊗ₜ b
        rw [hc]
        by_cases hs : s' = s <;> simp [hs, TensorProduct.smul_tmul']
  refine (congrArg ((S.coup x' y).a z q) (h _)).trans ?_
  rw [map_smul, hκ, smul_smul]
  congr 1
  split_ifs <;> simp

/-- Other states of the second shell do not occur. -/
theorem create_left_ne (i : Occ n) {x x' y y' z₀ z : C} (hy : y' ≠ y) {r : RE i.1.1 x} {r' : RE (i.1.1 + 1) x'}
    {s : RF i.1.2 y} {s' : RF i.1.2 y'} {q : L x' y' z} {p₀ : L x y z₀} (v : X e₁) (u : X z₀) :
    (S.csf DE DF (n + 1)).a z ⟨succL i, x', r', y', s', q⟩
      (create (X e₁ × X e₂) n ((v, 0) ⊗ₜ (S.csf DE DF n).b z₀ ⟨i, x, r, y, s, p₀⟩ u)) = 0 := by
  rw [S.csf_b, create_wed_left]
  refine (S.csf_a_wed (succL i) r' s' q _).trans ?_
  have h : ∀ t : X x ⊗[ℂ] X y, TensorProduct.map ((DE (i.1.1 + 1)).a x' r') ((DF i.1.2).a y' s')
      ((create (X e₁) i.1.1 ∘ₗ TensorProduct.mk ℂ _ _ v).rTensor _
        (TensorProduct.map ((DE i.1.1).b x r) ((DF i.1.2).b y s) t)) = 0 := fun t => by
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, ha, hb, add_zero]
    | tmul a b =>
      rw [map_tmul, LinearMap.rTensor_tmul, map_tmul, (DF i.1.2).cross S.distinct hy, TensorProduct.tmul_zero]
  exact (congrArg ((S.coup x' y').a z q) (h _)).trans (map_zero _)

/-- **An electron in the second shell**: the same with the sign `(-1)ᵏ`. -/
theorem create_right (i : Occ n) {x y y' z₀ z : C} {r r' : RE i.1.1 x} {s : RF i.1.2 y} {s' : RF (i.1.2 + 1) y'}
    {p₁ : L e₂ y y'} {q : L x y' z} {p₀ : L x y z₀} {p : L e₂ z₀ z} {c : Matrix (RF (i.1.2 + 1) y') (RF i.1.2 y) ℝ}
    {κ : ℝ} (hc : S.IsCfp (DF i.1.2) (DF (i.1.2 + 1)) y y' p₁ c) (hκ : S.IsRecR p₁ q p₀ p κ) (v : X e₂) (u : X z₀) :
    (S.csf DE DF (n + 1)).a z ⟨succR i, x, r', y', s', q⟩
      (create (X e₁ × X e₂) n ((0, v) ⊗ₜ (S.csf DE DF n).b z₀ ⟨i, x, r, y, s, p₀⟩ u))
        = ((if r' = r then (-1) ^ i.1.1 * (c s' s * κ) else 0 : ℝ) : ℂ) • (S.coup e₂ z₀).a z p (v ⊗ₜ u) := by
  rw [S.csf_b, create_wed_right, map_smul]
  refine (congrArg _ (S.csf_a_wed (succR i) r' s' q _)).trans ?_
  have h : ∀ t : X x ⊗[ℂ] X y, TensorProduct.map ((DE i.1.1).a x r') ((DF (i.1.2 + 1)).a y' s')
      ((create (X e₂) i.1.2 ∘ₗ TensorProduct.mk ℂ _ _ v).lTensor _
        (TensorProduct.map ((DE i.1.1).b x r) ((DF i.1.2).b y s) t))
      = ((if r' = r then c s' s else 0 : ℝ) : ℂ) • (((S.coup e₂ y).a y' p₁ ∘ₗ TensorProduct.mk ℂ _ _ v).lTensor
          (X x)) t :=
    fun t => by
      induction t using TensorProduct.inductionOn with
      | add a b ha hb => simp only [map_add, ha, hb, smul_add]
      | tmul a b =>
        rw [map_tmul, LinearMap.lTensor_tmul, map_tmul, LinearMap.lTensor_tmul, (DE i.1.1).orth]
        change _ ⊗ₜ (DF (i.1.2 + 1)).a y' s' (create (X e₂) i.1.2 (v ⊗ₜ _)) = _ • a ⊗ₜ (S.coup e₂ y).a y' p₁ (v ⊗ₜ b)
        rw [hc]
        by_cases hs : r' = r
        · rw [ite_eq_left hs, ite_eq_left hs, TensorProduct.tmul_smul]
        · rw [ite_eq_right hs, ite_eq_right hs, TensorProduct.zero_tmul, Complex.ofReal_zero, zero_smul]
  refine (congrArg (fun t => (-1 : ℂ) ^ i.1.1 • (S.coup x y').a z q t) (h _)).trans ?_
  rw [map_smul, hκ, smul_smul, smul_smul]
  congr 1
  split_ifs <;> simp [mul_assoc]

theorem create_right_ne (i : Occ n) {x x' y y' z₀ z : C} (hx : x' ≠ x) {r : RE i.1.1 x} {r' : RE i.1.1 x'}
    {s : RF i.1.2 y} {s' : RF (i.1.2 + 1) y'} {q : L x' y' z} {p₀ : L x y z₀} (v : X e₂) (u : X z₀) :
    (S.csf DE DF (n + 1)).a z ⟨succR i, x', r', y', s', q⟩
      (create (X e₁ × X e₂) n ((0, v) ⊗ₜ (S.csf DE DF n).b z₀ ⟨i, x, r, y, s, p₀⟩ u)) = 0 := by
  rw [S.csf_b, create_wed_right, map_smul]
  refine (congrArg _ (S.csf_a_wed (succR i) r' s' q _)).trans ?_
  have h : ∀ t : X x ⊗[ℂ] X y, TensorProduct.map ((DE i.1.1).a x' r') ((DF (i.1.2 + 1)).a y' s')
      ((create (X e₂) i.1.2 ∘ₗ TensorProduct.mk ℂ _ _ v).lTensor _
        (TensorProduct.map ((DE i.1.1).b x r) ((DF i.1.2).b y s) t)) = 0 := fun t => by
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, ha, hb, add_zero]
    | tmul a b =>
      rw [map_tmul, LinearMap.lTensor_tmul, map_tmul, (DE i.1.1).cross S.distinct hx, TensorProduct.zero_tmul]
  refine (congrArg (fun t => (-1 : ℂ) ^ i.1.1 • (S.coup x' y').a z q t) (h _)).trans ?_
  rw [map_zero, smul_zero]

/-- Other occupations do not occur. -/
theorem create_occ_ne (i : Occ n) (i' : Occ (n + 1)) {z₀ z : C} (a) (b) (v : X e₁ × X e₂) (u : X z₀)
    (h₁ : i' ≠ succL i) (h₂ : i' ≠ succR i) : (S.csf DE DF (n + 1)).a z ⟨i', a⟩
      (create (X e₁ × X e₂) n (v ⊗ₜ (S.csf DE DF n).b z₀ ⟨i, b⟩ u)) = 0 := by
  obtain ⟨x, r, y, s, p⟩ := b
  have hv : v = (v.1, 0) + (0, v.2) := by simp
  rw [S.csf_b, hv, TensorProduct.add_tmul, map_add, map_add, create_wed_left, create_wed_right, map_smul]
  have e1 : ∀ (j : Occ (n + 1)) t, i' ≠ j → (S.csf DE DF (n + 1)).a z ⟨i', a⟩ (wed (X e₁) (X e₂) j.h t) = 0 :=
    fun j t hj => (congrArg ((S.mul (DE i'.1.1) (DF i'.1.2)).a z a) (wedPr_ne hj t)).trans (map_zero _)
  exact (congrArg₂ (· + ·) (e1 (succL i) _ h₁) ((congrArg _ (e1 (succR i) _ h₂)).trans (smul_zero _))).trans
      (add_zero _)

omit [FiniteDimensional ℂ (X e₁)] [FiniteDimensional ℂ (X e₂)] in
/-- `inl` and `fst`, `inr` and `snd` are adjoint, as needed in `create_adjoint₂`. -/
lemma adj_left (v : X e₁) (w : X e₁ × X e₂) : prodForm (S.bil φ e₁) (S.bil φ e₂) (LinearMap.inl ℂ _ _ v) w
    = S.bil φ e₁ v (LinearMap.fst ℂ _ _ w) := by simp [prodForm_apply]
omit [FiniteDimensional ℂ (X e₁)] [FiniteDimensional ℂ (X e₂)] in
lemma adj_right (v : X e₂) (w : X e₁ × X e₂) : prodForm (S.bil φ e₁) (S.bil φ e₂) (LinearMap.inr ℂ _ _ v) w
    = S.bil φ e₂ v (LinearMap.snd ℂ _ _ w) := by simp [prodForm_apply]

end Sys
