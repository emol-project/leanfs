import LeanFS.Parity

/-!
# One electron between two shells, in one formula

* `ncsf` : the orthonormal CSFs, the CSFs of `csf` divided by `√ν`. `ncsf_gram`.
* `hop` : **the matrix element of `b a†_{e,1} a_{e,2}` between orthonormal CSFs**, `(k + 1, l)` against `(k, l + 1)`:
  `b (-1)ᵏ c c' √(ν ν') ∑ X_L X_R / (ν₀ ν₁)`, the sum over the intermediate couplings of the spectators.
-/

open TensorProduct exteriorPower Corep

namespace Sys

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} [DecidableEq C] {X : C → Type*}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {L : C → C → C → Type*} [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)]
variable [∀ x y, Fintype (Σ z, L x y z)] (S : Sys τ L) {φ : X S.o →ₗ[ℂ] ℂ}
variable {e₁ e₂ : C} {hg : IsGrading anti} [FiniteDimensional ℂ (X e₁)] [FiniteDimensional ℂ (X e₂)]
variable {RE RF : ℕ → C → Type*} [∀ k x, Fintype (RE k x)] [∀ k x, DecidableEq (RE k x)] [∀ k, Fintype (Σ x, RE k x)]
variable [∀ k x, Fintype (RF k x)] [∀ k x, DecidableEq (RF k x)] [∀ k, Fintype (Σ x, RF k x)]
variable {DE : ∀ k, Decomp (extCor hg (τ e₁) k) τ (RE k)} {DF : ∀ l, Decomp (extCor hg (τ e₂) l) τ (RF l)}
variable (N : ∀ x y J, Matrix (L x y J) (L x y J) ℝ)

/-- The number `ν` of a CSF. -/
def nuC {n : ℕ} {z : C} (i : CsfLab L RE RF n z) : ℝ := N i.2.1 i.2.2.2.1 z i.2.2.2.2.2 i.2.2.2.2.2

/-- **The orthonormal CSFs.** -/
noncomputable def ncsf (DE : ∀ k, Decomp (extCor hg (τ e₁) k) τ (RE k)) (DF : ∀ l, Decomp (extCor hg (τ e₂) l) τ (RF l))
    (hν : ∀ (n : ℕ) z (i : CsfLab L RE RF n z), 0 < nuC N i) (n : ℕ) :
    Decomp (extCor hg (sumCor (τ e₁) (τ e₂)) n) τ (CsfLab L RE RF n) :=
  (S.csf DE DF n).gauge (fun z => Matrix.diagonal fun i => (√(nuC N i))⁻¹)
      (fun z => Matrix.diagonal fun i => √(nuC N i))
    fun z => by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      exact congrArg _ (funext fun i => inv_mul_cancel₀ (Real.sqrt_pos.mpr (hν n z i)).ne')

variable {N} (hν : ∀ (n : ℕ) z (i : CsfLab L RE RF n z), 0 < nuC N i)

lemma ncsf_b (n : ℕ) (z : C) (i : CsfLab L RE RF n z) (u : X z) :
    (S.ncsf N DE DF hν n).b z i u = (((√(nuC N i))⁻¹ : ℝ) : ℂ) • (S.csf DE DF n).b z i u := by
  simp only [ncsf, Decomp.gauge, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [Matrix.diagonal_apply_ne _ hj]; simp) (by simp),
    Matrix.diagonal_apply_eq]

lemma ncsf_a (n : ℕ) (z : C) (i : CsfLab L RE RF n z) (w) :
    (S.ncsf N DE DF hν n).a z i w = ((√(nuC N i) : ℝ) : ℂ) • (S.csf DE DF n).a z i w := by
  simp only [ncsf, Decomp.gauge, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [Matrix.diagonal_apply_ne _ hj.symm]; simp) (by simp),
    Matrix.diagonal_apply_eq]

theorem ncsf_gram {β : Bil (X e₁)} {γ : Bil (X e₂)} (hE : ∀ k, S.IsGram φ (extForm β k) (DE k) fun _ => 1)
    (hF : ∀ l, S.IsGram φ (extForm γ l) (DF l) fun _ => 1)
    (hN : ∀ x y, S.IsGram φ (tForm (S.bil φ x) (S.bil φ y)) (S.coup x y) (N x y)) (n : ℕ) :
    S.IsGram φ (extForm (prodForm β γ) n) (S.ncsf N DE DF hν n) fun _ => 1 :=
  IsGram.gauge S (S.csf_gram hE hF hN n) _ _ _ fun z => by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    refine congrArg _ (funext fun i => ?_)
    have e := Real.mul_self_sqrt (hν n z i).le
    have h0 := (Real.sqrt_pos.mpr (hν n z i)).ne'
    change (√(nuC N i))⁻¹ * nuC N i * (√(nuC N i))⁻¹ = 1
    field_simp
    linear_combination -e

/-- A coupling that is not zero. -/
lemma exists_ne_a {e z₀ z : C} (p : L e z₀ z) : ∃ v u, (S.coup e z₀).a z p (v ⊗ₜ u) ≠ 0 := by
  by_contra! h
  obtain ⟨w, hw⟩ := S.exists_v z
  obtain ⟨t, rfl⟩ := a_surj (S.coup e z₀) z p w
  exact hw (LinearMap.congr_fun (TensorProduct.ext' (g := (S.coup e z₀).a z p) (h := 0) fun v u => h v u) t)

/-- The coefficient of `create`, read off. -/
lemma coef_eq {e z₀ z : C} (p : L e z₀ z) {a b : ℂ} (h : ∀ v u, a • (S.coup e z₀).a z p (v ⊗ₜ u)
    = b • (S.coup e z₀).a z p (v ⊗ₜ u)) : a = b := by
  obtain ⟨v, u, hne⟩ := S.exists_ne_a p
  exact smul_left_injective ℂ hne (h v u)

/-- Only the occupation `succL` is reached from the first shell. -/
lemma create_left_occ {n : ℕ} (i : Occ n) (i' : Occ (n + 1)) {z₀ z : C} (a) (b) (v : X e₁) (u : X z₀)
    (h : i' ≠ succL i) : (S.csf DE DF (n + 1)).a z ⟨i', a⟩
      (create (X e₁ × X e₂) n ((v, 0) ⊗ₜ (S.csf DE DF n).b z₀ ⟨i, b⟩ u)) = 0 := by
  obtain ⟨x, r, y, s, p⟩ := b
  rw [S.csf_b, create_wed_left]
  exact (congrArg ((S.mul (DE i'.1.1) (DF i'.1.2)).a z a) (wedPr_ne h _)).trans (map_zero _)

lemma create_right_occ {n : ℕ} (i : Occ n) (i' : Occ (n + 1)) {z₀ z : C} (a) (b) (v : X e₂) (u : X z₀)
    (h : i' ≠ succR i) : (S.csf DE DF (n + 1)).a z ⟨i', a⟩
      (create (X e₁ × X e₂) n ((0, v) ⊗ₜ (S.csf DE DF n).b z₀ ⟨i, b⟩ u)) = 0 := by
  obtain ⟨x, r, y, s, p⟩ := b
  rw [S.csf_b, create_wed_right, map_smul]
  exact (congrArg (_ • ·) ((congrArg ((S.mul (DE i'.1.1) (DF i'.1.2)).a z a) (wedPr_ne h _)).trans
    (map_zero _))).trans (smul_zero _)

lemma succL_inj {n : ℕ} {i j : Occ n} (h : succL i = succL j) : i = j :=
  Subtype.ext (Prod.ext (by have := congrArg (fun k : Occ (n + 1) => k.1.1) h; simpa [succL] using this)
    (by have := congrArg (fun k : Occ (n + 1) => k.1.2) h; simpa [succL] using this))
lemma succR_inj {n : ℕ} {i j : Occ n} (h : succR i = succR j) : i = j :=
  Subtype.ext (Prod.ext (by have := congrArg (fun k : Occ (n + 1) => k.1.1) h; simpa [succR] using this)
    (by have := congrArg (fun k : Occ (n + 1) => k.1.2) h; simpa [succR] using this))

/-- `ncsf` in terms of `csf`, for `create`. -/
lemma ncsf_create {n : ℕ} {z₀ z : C} (t : CsfLab L RE RF (n + 1) z) (m : CsfLab L RE RF n z₀) (v) (u : X z₀) :
    (S.ncsf N DE DF hν (n + 1)).a z t (create (X e₁ × X e₂) n (v ⊗ₜ (S.ncsf N DE DF hν n).b z₀ m u))
      = (((√(nuC N t) * (√(nuC N m))⁻¹ : ℝ)) : ℂ) • (S.csf DE DF (n + 1)).a z t
        (create (X e₁ × X e₂) n (v ⊗ₜ (S.csf DE DF n).b z₀ m u)) := by
  rw [S.ncsf_b, TensorProduct.tmul_smul, map_smul, map_smul, S.ncsf_a, smul_smul, Complex.ofReal_mul, mul_comm]

end Sys

namespace Sys

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} [DecidableEq C] {X : C → Type*}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {L : C → C → C → Type*} [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)]
variable [∀ x y, Fintype (Σ z, L x y z)] (S : Sys τ L) {φ : X S.o →ₗ[ℂ] ℂ}
variable {e : C} {hg : IsGrading anti} [FiniteDimensional ℂ (X e)]
variable {RE RF : ℕ → C → Type*} [∀ k x, Fintype (RE k x)] [∀ k x, DecidableEq (RE k x)] [∀ k, Fintype (Σ x, RE k x)]
variable [∀ k x, Fintype (RF k x)] [∀ k x, DecidableEq (RF k x)] [∀ k, Fintype (Σ x, RF k x)]
variable {DE : ∀ k, Decomp (extCor hg (τ e) k) τ (RE k)} {DF : ∀ l, Decomp (extCor hg (τ e) l) τ (RF l)}
variable {N : ∀ x y J, Matrix (L x y J) (L x y J) ℝ} (hν : ∀ (n : ℕ) z (i : CsfLab L RE RF n z), 0 < nuC N i)

/-- **One electron from the second shell to the first**, between orthonormal CSFs, in one formula. -/
theorem hop (hφ : S.IsUnit₀ φ) (hp : ∀ x, S.NuPos φ x) (hE : ∀ k, S.IsGram φ (extForm (S.bil φ e) k) (DE k) fun _ => 1)
    (hF : ∀ l, S.IsGram φ (extForm (S.bil φ e) l) (DF l) fun _ => 1)
    (hN : ∀ x y, S.IsGram φ (tForm (S.bil φ x) (S.bil φ y)) (S.coup x y) (N x y)) {n : ℕ} (i : Occ n)
    {x x' y y' z : C} (r : RE i.1.1 x) (r' : RE (i.1.1 + 1) x') (s : RF i.1.2 y) (s' : RF (i.1.2 + 1) y')
    (q : L x' y z) (q' : L x y' z) {p₁ : L e x x'} {p₂ : L e y y'} {c : Matrix (RE (i.1.1 + 1) x') (RE i.1.1 x) ℝ}
    {c' : Matrix (RF (i.1.2 + 1) y') (RF i.1.2 y) ℝ} (hc : S.IsCfp (DE i.1.1) (DE (i.1.1 + 1)) x x' p₁ c)
    (hc' : S.IsCfp (DF i.1.2) (DF (i.1.2 + 1)) y y' p₂ c') (XL XR : ∀ z₀, L x y z₀ → L e z₀ z → ℝ)
    (hL : ∀ z₀ p₀ p, S.IsRecL p₁ q p₀ p (XL z₀ p₀ p)) (hR : ∀ z₀ p₀ p, S.IsRecR p₂ q' p₀ p (XR z₀ p₀ p)) (b : ℝ)
    (w : X z) :
    (S.ncsf N DE DF hν (n + 1)).a z ⟨succL i, x', r', y, s, q⟩ (oneBody n ((b : ℂ) • LinearMap.inl ℂ _ _ ∘ₗ
      LinearMap.snd ℂ _ _) ((S.ncsf N DE DF hν (n + 1)).b z ⟨succR i, x, r, y', s', q'⟩ w))
      = ((b * (-1) ^ i.1.1 * c r' r * c' s' s * √(N x' y z q q) * √(N x y' z q' q') *
          ∑ j : Σ z₀, L x y z₀, ∑ p : L e j.1 z, XL j.1 j.2 p * XR j.1 j.2 p / (N x y j.1 j.2 j.2 * N e j.1 z p p) : ℝ)
            : ℂ) • w := by
  set A := S.ncsf N DE DF hν n
  set B := S.ncsf N DE DF hν (n + 1)
  have hA := S.ncsf_gram hν hE hF hN n
  have hB := S.ncsf_gram hν hE hF hN (n + 1)
  choose cL hcL using fun z₀ (p : L e z₀ z) => S.exists_create (comm_inl (τ e) (τ e)) A B z₀ z p
  choose cR hcR using fun z₀ (p : L e z₀ z) => S.exists_create (comm_inr (τ e) (τ e)) A B z₀ z p
  choose a ha using fun z₀ (p : L e z₀ z) => S.exists_split₂ (comm_snd (τ e) (τ e)) A B z₀ z p
  have hadj : ∀ z₀ (p : L e z₀ z) m s₀, a z₀ p m s₀ = (N e z₀ z p p)⁻¹ * cR z₀ p s₀ m := fun z₀ p m s₀ => by
    have h := congrFun (congrFun (S.create_adjoint₂ hφ (S.adj_right (e₁ := e) (e₂ := e)) hA hB p (hN e z₀) (hcR z₀ p)
      (ha z₀ p)) m) s₀
    rw [Matrix.mul_one, Matrix.one_mul, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul] at h
    have h0 : N e z₀ z p p ≠ 0 := (hp e z₀ _ (hN e z₀) z p).ne'
    rw [h, ← mul_assoc, inv_mul_cancel₀ h0, one_mul]
  have sq : ∀ {a : ℝ}, 0 < a → (√a)⁻¹ * (√a)⁻¹ = a⁻¹ := fun {a} h => by rw [← mul_inv, Real.mul_self_sqrt h.le]
  set t : CsfLab L RE RF (n + 1) z := ⟨succL i, x', r', y, s, q⟩
  set s₀ : CsfLab L RE RF (n + 1) z := ⟨succR i, x, r, y', s', q'⟩
  let m : (Σ z₀, L x y z₀) → Σ z₀, CsfLab L RE RF n z₀ := fun j => ⟨j.1, i, x, r, y, s, j.2⟩
  have hm : Function.Injective m := fun j j' h => by
    obtain ⟨z₀, p₀⟩ := j
    obtain ⟨z₀', p₀'⟩ := j'
    simp only [m, Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    simp_all
  -- the values
  have hvL : ∀ z₀ (p₀ : L x y z₀) (p : L e z₀ z), cL z₀ p t (m ⟨z₀, p₀⟩).2
      = √(nuC N t) * (√(N x y z₀ p₀ p₀))⁻¹ * (c r' r * XL z₀ p₀ p) := fun z₀ p₀ p => by
    have h := S.coef_eq p (a := (cL z₀ p t (m ⟨z₀, p₀⟩).2 : ℂ))
      (b := ((√(nuC N t) * (√(N x y z₀ p₀ p₀))⁻¹ * (c r' r * XL z₀ p₀ p) : ℝ) : ℂ)) fun v u => by
        refine (hcL z₀ p t _ v u).symm.trans ((S.ncsf_create hν t _ _ u).trans ?_)
        rw [LinearMap.inl_apply, S.create_left i hc (hL z₀ p₀ p), ite_eq_left rfl, smul_smul]
        push_cast; rfl
    exact_mod_cast h
  have hvR : ∀ z₀ (p₀ : L x y z₀) (p : L e z₀ z), cR z₀ p s₀ (m ⟨z₀, p₀⟩).2
      = √(nuC N s₀) * (√(N x y z₀ p₀ p₀))⁻¹ * ((-1) ^ i.1.1 * (c' s' s * XR z₀ p₀ p)) := fun z₀ p₀ p => by
    have h := S.coef_eq p (a := (cR z₀ p s₀ (m ⟨z₀, p₀⟩).2 : ℂ))
      (b := ((√(nuC N s₀) * (√(N x y z₀ p₀ p₀))⁻¹ * ((-1) ^ i.1.1 * (c' s' s * XR z₀ p₀ p)) : ℝ) : ℂ)) fun v u => by
        refine (hcR z₀ p s₀ _ v u).symm.trans ((S.ncsf_create hν s₀ _ _ u).trans ?_)
        rw [LinearMap.inr_apply, S.create_right i hc' (hR z₀ p₀ p), ite_eq_left rfl, smul_smul]
        push_cast; rfl
    exact_mod_cast h
  -- the zeros
  have zL : ∀ z₀ (p : L e z₀ z) (k : CsfLab L RE RF n z₀), (∀ v u, (S.csf DE DF (n + 1)).a z t
      (create _ n ((v, 0) ⊗ₜ (S.csf DE DF n).b z₀ k u)) = 0) → cL z₀ p t k = 0 := fun z₀ p k h => by
    have := S.coef_eq p (a := (cL z₀ p t k : ℂ)) (b := 0) fun v u => by
      rw [zero_smul, ← hcL z₀ p t k v u, S.ncsf_create, LinearMap.inl_apply, h, smul_zero]
    exact_mod_cast this
  have zR : ∀ z₀ (p : L e z₀ z) (k : CsfLab L RE RF n z₀), (∀ v u, (S.csf DE DF (n + 1)).a z s₀
      (create _ n ((0, v) ⊗ₜ (S.csf DE DF n).b z₀ k u)) = 0) → cR z₀ p s₀ k = 0 := fun z₀ p k h => by
    have := S.coef_eq p (a := (cR z₀ p s₀ k : ℂ)) (b := 0) fun v u => by
      rw [zero_smul, ← hcR z₀ p s₀ k v u, S.ncsf_create, LinearMap.inr_apply, h, smul_zero]
    exact_mod_cast this
  have hz : ∀ k ∉ Set.range m, ∀ p : L e k.1 z, cL k.1 p t k.2 * a k.1 p k.2 s₀ = 0 := by
    rintro ⟨z₀, i₂, x₂, r₂, y₂, s₂, p₀⟩ hk p
    rw [hadj]
    by_cases h1 : i₂ = i
    swap
    · rw [zL z₀ p _ fun v u => S.create_left_occ i₂ _ _ _ v u fun q => h1 (succL_inj q).symm, zero_mul]
    subst h1
    by_cases h2 : x₂ = x
    swap
    · rw [zR z₀ p _ fun v u => S.create_right_ne i₂ (Ne.symm h2) v u, mul_zero, mul_zero]
    subst h2
    by_cases h3 : y₂ = y
    swap
    · rw [zL z₀ p _ fun v u => S.create_left_ne i₂ (Ne.symm h3) v u, zero_mul]
    subst h3
    by_cases h4 : r₂ = r
    swap
    · rw [zR z₀ p _ fun v u => by rw [S.create_right i₂ hc' (hR z₀ p₀ p), ite_eq_right (Ne.symm h4),
        Complex.ofReal_zero, zero_smul], mul_zero, mul_zero]
    subst h4
    by_cases h5 : s₂ = s
    swap
    · rw [zL z₀ p _ fun v u => by rw [S.create_left i₂ hc (hL z₀ p₀ p), ite_eq_right (Ne.symm h5),
        Complex.ofReal_zero, zero_smul], zero_mul]
    subst h5
    exact absurd ⟨⟨z₀, p₀⟩, rfl⟩ hk
  rw [S.one_body_element (comm_inl (τ e) (τ e)) b hcL ha t s₀ w]
  refine congrArg (fun r : ℝ => (r : ℂ) • w) ?_
  rw [← Fintype.sum_of_injective m hm (fun j : Σ z₀, L x y z₀ => ∑ p : L e j.1 z, cL j.1 p t (m j).2 * a j.1 p
      (m j).2 s₀)
    (fun k : Σ z₀, CsfLab L RE RF n z₀ => ∑ p : L e k.1 z, cL k.1 p t k.2 * a k.1 p k.2 s₀)
    (fun k hk => Finset.sum_eq_zero fun p _ => hz k hk p) fun _ => rfl]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hadj, hvL, hvR]
  have h1 := sq (hp x y _ (hN x y) j.1 j.2)
  simp only [nuC, t, s₀] at h1 ⊢
  rw [div_eq_mul_inv, mul_inv, ← h1]
  ring

end Sys
