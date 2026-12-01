import LeanFS.WValue

/-!
# Any number of shells

`csf` couples conventions of any two spaces `E`, `F` (`Csf`). Here the coefficients of adding an electron are given
when `E` and `F` are any spaces with conventions, e.g. `E` the CSFs of several shells: a shell is added at a time.
* `create_left_gen` : an electron in `E` through `j : X e → E`: `C = c X_L`, with `c` its coefficient in `E`.
* `create_right_gen` : an electron in `F` through `j : X e → F`: **`C = (-1)ᵏ c X_R`, `k` the number of electrons in
  `E`**. `create_left_gen_ne`, `create_right_gen_ne` : zero if the other space changes.
* `entry_left`, `entry_right` : the coefficients of the CSFs of two shells as a space, read off `create_left`,
  `create_right`. So for three shells `((1, 2), 3)`: shell 1 `c₁ X_L X_L`, shell 2 `(-1)^k₁ c₂ X_R X_L`, shell 3
  `(-1)^(k₁ + k₂) c₃ X_R`, and so on for more shells.
-/

open TensorProduct exteriorPower Corep

namespace Sys

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} [DecidableEq C] {X : C → Type*}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {L : C → C → C → Type*} [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)]
variable [∀ x y, Fintype (Σ z, L x y z)] (S : Sys τ L)
variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] [AddCommGroup F] [Module ℂ F]
variable [FiniteDimensional ℂ F] {hg : IsGrading anti} {ρ : Cor anti E} {σ : Cor anti F}
variable {RE RF : ℕ → C → Type*} [∀ k x, Fintype (RE k x)] [∀ k x, DecidableEq (RE k x)] [∀ k, Fintype (Σ x, RE k x)]
variable [∀ k x, Fintype (RF k x)] [∀ k x, DecidableEq (RF k x)] [∀ k, Fintype (Σ x, RF k x)]
variable {DE : ∀ k, Decomp (extCor hg ρ k) τ (RE k)} {DF : ∀ l, Decomp (extCor hg σ l) τ (RF l)} {n : ℕ}

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
lemma gcreate_wed_left (i : Occ n) (v : E) (t : ⋀[ℂ]^i.1.1 E ⊗[ℂ] ⋀[ℂ]^i.1.2 F) :
    create (E × F) n ((v, 0) ⊗ₜ wed E F i.h t) = wed E F (k := i.1.1 + 1) (l := i.1.2)
      (succL i).h ((create E i.1.1 ∘ₗ TensorProduct.mk ℂ _ _ v).rTensor (⋀[ℂ]^i.1.2 F) t) := by
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, TensorProduct.tmul_add, ha, hb]
  | tmul a b => exact create_inl i.h (succL i).h v a b

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
lemma gcreate_wed_right (i : Occ n) (v : F) (t : ⋀[ℂ]^i.1.1 E ⊗[ℂ] ⋀[ℂ]^i.1.2 F) :
    create (E × F) n ((0, v) ⊗ₜ wed E F i.h t) = (-1 : ℂ) ^ i.1.1 • wed E F (k := i.1.1) (l := i.1.2 + 1)
      (succR i).h ((create F i.1.2 ∘ₗ TensorProduct.mk ℂ _ _ v).lTensor (⋀[ℂ]^i.1.1 E) t) := by
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, TensorProduct.tmul_add, ha, hb, smul_add]
  | tmul a b => exact create_inr i.h (succR i).h v a b

lemma gcsf_b (i : Occ n) {z x y : C} (r : RE i.1.1 x) (s : RF i.1.2 y) (p : L x y z) (u : X z) :
    (S.csf DE DF n).b z ⟨i, x, r, y, s, p⟩ u = wed E F i.h
      (TensorProduct.map ((DE i.1.1).b x r) ((DF i.1.2).b y s) ((S.coup x y).b z p u)) :=
  congrArg (wed E F i.h) (S.mul_b _ _ z r s p u)

lemma gcsf_a_wed (i : Occ n) {z x y : C} (r : RE i.1.1 x) (s : RF i.1.2 y) (p : L x y z) (t) :
    (S.csf DE DF n).a z ⟨i, x, r, y, s, p⟩ (wed E F i.h t) = (S.coup x y).a z p
      (TensorProduct.map ((DE i.1.1).a x r) ((DF i.1.2).a y s) t) :=
  (congrArg ((S.mul (DE i.1.1) (DF i.1.2)).a z ⟨x, r, y, s, p⟩) (wedPr_same i t)).trans (S.mul_a _ _ z r s p t)

/-- **An electron in the first space**, through `j`. -/
theorem create_left_gen (i : Occ n) {e x x' y z₀ z : C} {j : X e →ₗ[ℂ] E} {r : RE i.1.1 x} {r' : RE (i.1.1 + 1) x'}
    {s s' : RF i.1.2 y} {p₁ : L e x x'} {q : L x' y z} {p₀ : L x y z₀} {p : L e z₀ z}
    {c : Matrix (RE (i.1.1 + 1) x') (RE i.1.1 x) ℝ} {κ : ℝ} (hc : S.IsCreate j (DE i.1.1) (DE (i.1.1 + 1)) x x' p₁ c)
    (hκ : S.IsRecL p₁ q p₀ p κ) (v : X e) (u : X z₀) :
    (S.csf DE DF (n + 1)).a z ⟨succL i, x', r', y, s', q⟩
      (create (E × F) n ((j v, 0) ⊗ₜ (S.csf DE DF n).b z₀ ⟨i, x, r, y, s, p₀⟩ u))
        = ((if s' = s then c r' r * κ else 0 : ℝ) : ℂ) • (S.coup e z₀).a z p (v ⊗ₜ u) := by
  rw [S.gcsf_b, gcreate_wed_left]
  refine (S.gcsf_a_wed (succL i) r' s' q _).trans ?_
  have h : ∀ t : X x ⊗[ℂ] X y, TensorProduct.map ((DE (i.1.1 + 1)).a x' r') ((DF i.1.2).a y s')
      ((create E i.1.1 ∘ₗ TensorProduct.mk ℂ _ _ (j v)).rTensor _
        (TensorProduct.map ((DE i.1.1).b x r) ((DF i.1.2).b y s) t))
      = ((if s' = s then c r' r else 0 : ℝ) : ℂ) • (((S.coup e x).a x' p₁ ∘ₗ TensorProduct.mk ℂ _ _ v).rTensor
          (X y)) t :=
    fun t => by
      induction t using TensorProduct.inductionOn with
      | add a b ha hb => simp only [map_add, ha, hb, smul_add]
      | tmul a b =>
        rw [map_tmul, LinearMap.rTensor_tmul, map_tmul, LinearMap.rTensor_tmul, (DF i.1.2).orth]
        change (DE (i.1.1 + 1)).a x' r' (create E i.1.1 (j v ⊗ₜ _)) ⊗ₜ _ = _ • (S.coup e x).a x' p₁ (v ⊗ₜ a) ⊗ₜ b
        rw [hc]
        by_cases hs : s' = s <;> simp [hs, TensorProduct.smul_tmul']
  refine (congrArg ((S.coup x' y).a z q) (h _)).trans ?_
  rw [map_smul, hκ, smul_smul]
  congr 1
  split_ifs <;> simp

/-- **An electron in the second space**, through `j`: the sign `(-1)ᵏ`, `k` the electrons of the first. -/
theorem create_right_gen (i : Occ n) {e x y y' z₀ z : C} {j : X e →ₗ[ℂ] F} {r r' : RE i.1.1 x} {s : RF i.1.2 y}
    {s' : RF (i.1.2 + 1) y'} {p₁ : L e y y'} {q : L x y' z} {p₀ : L x y z₀} {p : L e z₀ z}
    {c : Matrix (RF (i.1.2 + 1) y') (RF i.1.2 y) ℝ} {κ : ℝ} (hc : S.IsCreate j (DF i.1.2) (DF (i.1.2 + 1)) y y' p₁ c)
    (hκ : S.IsRecR p₁ q p₀ p κ) (v : X e) (u : X z₀) :
    (S.csf DE DF (n + 1)).a z ⟨succR i, x, r', y', s', q⟩
      (create (E × F) n ((0, j v) ⊗ₜ (S.csf DE DF n).b z₀ ⟨i, x, r, y, s, p₀⟩ u))
        = ((if r' = r then (-1) ^ i.1.1 * (c s' s * κ) else 0 : ℝ) : ℂ) • (S.coup e z₀).a z p (v ⊗ₜ u) := by
  rw [S.gcsf_b, gcreate_wed_right, map_smul]
  refine (congrArg _ (S.gcsf_a_wed (succR i) r' s' q _)).trans ?_
  have h : ∀ t : X x ⊗[ℂ] X y, TensorProduct.map ((DE i.1.1).a x r') ((DF (i.1.2 + 1)).a y' s')
      ((create F i.1.2 ∘ₗ TensorProduct.mk ℂ _ _ (j v)).lTensor _
        (TensorProduct.map ((DE i.1.1).b x r) ((DF i.1.2).b y s) t))
      = ((if r' = r then c s' s else 0 : ℝ) : ℂ) • (((S.coup e y).a y' p₁ ∘ₗ TensorProduct.mk ℂ _ _ v).lTensor
          (X x)) t :=
    fun t => by
      induction t using TensorProduct.inductionOn with
      | add a b ha hb => simp only [map_add, ha, hb, smul_add]
      | tmul a b =>
        rw [map_tmul, LinearMap.lTensor_tmul, map_tmul, LinearMap.lTensor_tmul, (DE i.1.1).orth]
        change _ ⊗ₜ (DF (i.1.2 + 1)).a y' s' (create F i.1.2 (j v ⊗ₜ _)) = _ • a ⊗ₜ (S.coup e y).a y' p₁ (v ⊗ₜ b)
        rw [hc]
        by_cases hs : r' = r
        · rw [ite_eq_left hs, ite_eq_left hs, TensorProduct.tmul_smul]
        · rw [ite_eq_right hs, ite_eq_right hs, TensorProduct.zero_tmul, Complex.ofReal_zero, zero_smul]
  refine (congrArg (fun t => (-1 : ℂ) ^ i.1.1 • (S.coup x y').a z q t) (h _)).trans ?_
  rw [map_smul, hκ, smul_smul, smul_smul]
  congr 1
  split_ifs <;> simp [mul_assoc]

theorem create_left_gen_ne (i : Occ n) {x x' y y' z₀ z : C} (hy : y' ≠ y) {r : RE i.1.1 x} {r' : RE (i.1.1 + 1) x'}
    {s : RF i.1.2 y} {s' : RF i.1.2 y'} {q : L x' y' z} {p₀ : L x y z₀} (v : E) (u : X z₀) :
    (S.csf DE DF (n + 1)).a z ⟨succL i, x', r', y', s', q⟩
      (create (E × F) n ((v, 0) ⊗ₜ (S.csf DE DF n).b z₀ ⟨i, x, r, y, s, p₀⟩ u)) = 0 := by
  rw [S.gcsf_b, gcreate_wed_left]
  refine (S.gcsf_a_wed (succL i) r' s' q _).trans ?_
  have h : ∀ t : X x ⊗[ℂ] X y, TensorProduct.map ((DE (i.1.1 + 1)).a x' r') ((DF i.1.2).a y' s')
      ((create E i.1.1 ∘ₗ TensorProduct.mk ℂ _ _ v).rTensor _
        (TensorProduct.map ((DE i.1.1).b x r) ((DF i.1.2).b y s) t)) = 0 := fun t => by
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, ha, hb, add_zero]
    | tmul a b =>
      rw [map_tmul, LinearMap.rTensor_tmul, map_tmul, (DF i.1.2).cross S.distinct hy, TensorProduct.tmul_zero]
  exact (congrArg ((S.coup x' y').a z q) (h _)).trans (map_zero _)

theorem create_right_gen_ne (i : Occ n) {x x' y y' z₀ z : C} (hx : x' ≠ x) {r : RE i.1.1 x} {r' : RE i.1.1 x'}
    {s : RF i.1.2 y} {s' : RF (i.1.2 + 1) y'} {q : L x' y' z} {p₀ : L x y z₀} (v : F) (u : X z₀) :
    (S.csf DE DF (n + 1)).a z ⟨succR i, x', r', y', s', q⟩
      (create (E × F) n ((0, v) ⊗ₜ (S.csf DE DF n).b z₀ ⟨i, x, r, y, s, p₀⟩ u)) = 0 := by
  rw [S.gcsf_b, gcreate_wed_right, map_smul]
  refine (congrArg _ (S.gcsf_a_wed (succR i) r' s' q _)).trans ?_
  have h : ∀ t : X x ⊗[ℂ] X y, TensorProduct.map ((DE i.1.1).a x' r') ((DF (i.1.2 + 1)).a y' s')
      ((create F i.1.2 ∘ₗ TensorProduct.mk ℂ _ _ v).lTensor _
        (TensorProduct.map ((DE i.1.1).b x r) ((DF i.1.2).b y s) t)) = 0 := fun t => by
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, ha, hb, add_zero]
    | tmul a b =>
      rw [map_tmul, LinearMap.lTensor_tmul, map_tmul, (DE i.1.1).cross S.distinct hx, TensorProduct.zero_tmul]
  refine (congrArg (fun t => (-1 : ℂ) ^ i.1.1 • (S.coup x' y').a z q t) (h _)).trans ?_
  rw [map_zero, smul_zero]

/-- The coefficients of the identity: `IsCfp` is `IsCreate` with `j = id`. -/
lemma isCreate_of_cfp {e x x' : C} {k : ℕ} {R R' : C → Type*} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)]
    [Fintype (Σ x, R x)] [∀ x, Fintype (R' x)] [∀ x, DecidableEq (R' x)] [Fintype (Σ x, R' x)]
    {D₀ : Decomp (extCor hg (τ e) k) τ R} {D : Decomp (extCor hg (τ e) (k + 1)) τ R'} {p : L e x x'}
    {c : Matrix (R' x') (R x) ℝ} (h : S.IsCfp D₀ D x x' p c) : S.IsCreate LinearMap.id D₀ D x x' p c := h

section Entries

variable {e₁ e₂ : C} [FiniteDimensional ℂ (X e₁)] [FiniteDimensional ℂ (X e₂)]
variable {DE₁ : ∀ k, Decomp (extCor hg (τ e₁) k) τ (RE k)} {DF₂ : ∀ l, Decomp (extCor hg (τ e₂) l) τ (RF l)}

/-- **The coefficient of shell 1 in the CSFs of two shells**, as an entry of `IsCreate inl`. -/
theorem entry_left (i : Occ n) {x x' y z₀ z : C} {r : RE i.1.1 x} {r' : RE (i.1.1 + 1) x'} {s s' : RF i.1.2 y}
    {p₁ : L e₁ x x'} {q : L x' y z} {p₀ : L x y z₀} {p : L e₁ z₀ z} {c : Matrix (RE (i.1.1 + 1) x') (RE i.1.1 x) ℝ}
    {κ : ℝ} (hc : S.IsCfp (DE₁ i.1.1) (DE₁ (i.1.1 + 1)) x x' p₁ c) (hκ : S.IsRecL p₁ q p₀ p κ)
    {C₁ : Matrix (CsfLab L RE RF (n + 1) z) (CsfLab L RE RF n z₀) ℝ}
    (hC : S.IsCreate (LinearMap.inl ℂ _ _) (S.csf DE₁ DF₂ n) (S.csf DE₁ DF₂ (n + 1)) z₀ z p C₁) :
    C₁ ⟨succL i, x', r', y, s', q⟩ ⟨i, x, r, y, s, p₀⟩ = if s' = s then c r' r * κ else 0 := by
  have h := S.coef_eq p (a := (C₁ ⟨succL i, x', r', y, s', q⟩ ⟨i, x, r, y, s, p₀⟩ : ℂ))
    (b := ((if s' = s then c r' r * κ else 0 : ℝ) : ℂ)) fun v u =>
      (hC _ _ v u).symm.trans (S.create_left i hc hκ v u)
  exact_mod_cast h

/-- **The coefficient of shell 2 in the CSFs of two shells**, with its sign. -/
theorem entry_right (i : Occ n) {x y y' z₀ z : C} {r r' : RE i.1.1 x} {s : RF i.1.2 y} {s' : RF (i.1.2 + 1) y'}
    {p₁ : L e₂ y y'} {q : L x y' z} {p₀ : L x y z₀} {p : L e₂ z₀ z} {c : Matrix (RF (i.1.2 + 1) y') (RF i.1.2 y) ℝ}
    {κ : ℝ} (hc : S.IsCfp (DF₂ i.1.2) (DF₂ (i.1.2 + 1)) y y' p₁ c) (hκ : S.IsRecR p₁ q p₀ p κ)
    {C₂ : Matrix (CsfLab L RE RF (n + 1) z) (CsfLab L RE RF n z₀) ℝ}
    (hC : S.IsCreate (LinearMap.inr ℂ _ _) (S.csf DE₁ DF₂ n) (S.csf DE₁ DF₂ (n + 1)) z₀ z p C₂) :
    C₂ ⟨succR i, x, r', y', s', q⟩ ⟨i, x, r, y, s, p₀⟩ = if r' = r then (-1) ^ i.1.1 * (c s' s * κ) else 0 := by
  have h := S.coef_eq p (a := (C₂ ⟨succR i, x, r', y', s', q⟩ ⟨i, x, r, y, s, p₀⟩ : ℂ))
    (b := ((if r' = r then (-1) ^ i.1.1 * (c s' s * κ) else 0 : ℝ) : ℂ)) fun v u =>
      (hC _ _ v u).symm.trans (S.create_right i hc hκ v u)
  exact_mod_cast h

end Entries

end Sys
