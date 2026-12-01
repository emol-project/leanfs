import LeanFS.CoulombShell

/-!
# Two-body operators between orthonormal states, pairs from orbitals

* `pairCoef` : the coefficient of adding a pair, `∑ c c W` over the states of `n + 1` electrons in between.
* `two_body_orbitals` : **for any orthonormal convention `A` of the orbitals and pairs `S.mul A A`, the two-body
  element is `∑ G C C / (N N)`, `C = pairCoef`**, with `c` the coefficients of adding one orbital `A.b x o`.
* `orb_left`, `orb_right` : the orbitals of `orbDecomp` are `inl`, `inr`.
* `ncsf_left`, `ncsf_right` and the zeros `ncsf_left_occ`, `ncsf_left_ne`, `ncsf_right_occ`, `ncsf_right_ne` :
  **the coefficients of adding one electron between orthonormal CSFs of two shells**: `√ν/√ν₀ c X_L`,
  `√ν/√ν₀ (-1)ᵏ c X_R`, and zero otherwise.
* `two_body_two_shell` : `two_body_orbitals` for two shells and orthonormal CSFs.
-/

open TensorProduct exteriorPower Corep

namespace Sys

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} [DecidableEq C] {X : C → Type*}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {L : C → C → C → Type*} [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)]
variable [∀ x y, Fintype (Σ z, L x y z)] (S : Sys τ L) {φ : X S.o →ₗ[ℂ] ℂ}
variable {Ω : Type*} [AddCommGroup Ω] [Module ℂ Ω] {ρ : Cor anti Ω} {hg : IsGrading anti} {n : ℕ}
variable {Q : C → Type*} [∀ x, Fintype (Q x)] [∀ x, DecidableEq (Q x)] [Fintype (Σ x, Q x)]
variable {R R₁ R' : C → Type*} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]
variable [∀ x, Fintype (R₁ x)] [∀ x, DecidableEq (R₁ x)] [Fintype (Σ x, R₁ x)]
variable [∀ x, Fintype (R' x)] [∀ x, DecidableEq (R' x)] [Fintype (Σ x, R' x)]

/-- **The coefficient of adding the pair `a = (x o, y o', l)`** to the state `m` of `n` electrons, coupled by
`q`, giving
the state `t`: `∑ c₁ c₂ W` over the states of `n + 1` electrons in between. -/
def pairCoef {z : C} (c₁ : ∀ x, Q x → ∀ z₁, L x z₁ z → Matrix (R' z) (R₁ z₁) ℝ)
    (c₂ : ∀ x, Q x → ∀ z₀ z₁, L x z₀ z₁ → Matrix (R₁ z₁) (R z₀) ℝ)
    (W : ∀ x y π z₀, L x y π → L π z₀ z → ∀ z₁, L y z₀ z₁ → L x z₁ z → ℝ) {π : C}
    (a : Σ x, Q x × Σ y, Q y × L x y π) (t : R' z) (m : Σ x, R x) (q : L π m.1 z) : ℝ :=
  ∑ j : Σ x, R₁ x, ∑ p' : L a.2.2.1 m.1 j.1, ∑ p : L a.1 j.1 z,
    c₁ a.1 a.2.1 j.1 p t j.2 * c₂ a.2.2.1 a.2.2.2.1 m.1 j.1 p' j.2 m.2 * W a.1 a.2.2.1 π m.1 a.2.2.2.2 q j.1 p' p

/-- **The two-body element for pairs of orbitals**, between orthonormal states of `n + 2` electrons, from
orthonormal states of `n` and any convention `D₁` of `n + 1`, for any orthonormal convention `A` of the orbitals,
any intertwiner `g` with matrix `G` in `S.mul A A`: `∑ G C C / (N N)`. -/
theorem two_body_orbitals (hφ : S.IsUnit₀ φ) (hp : ∀ x, S.NuPos φ x) {β : Bil Ω} {A : Decomp ρ τ Q}
    (hA : S.IsGram φ β A fun _ => 1) {D₀ : Decomp (extCor hg ρ n) τ R} {D₁ : Decomp (extCor hg ρ (n + 1)) τ R₁}
    {D : Decomp (extCor hg ρ (n + 2)) τ R'} (h₀ : S.IsGram φ (extForm β n) D₀ fun _ => 1)
    (h : S.IsGram φ (extForm β (n + 2)) D fun _ => 1) {g : Ω ⊗[ℂ] Ω →ₗ[ℂ] Ω ⊗[ℂ] Ω}
    (hg' : Comm (ρ.tprod ρ) (ρ.tprod ρ) g) {Gm : ∀ π, Matrix (Σ x, Q x × Σ y, Q y × L x y π)
      (Σ x, Q x × Σ y, Q y × L x y π) ℝ} (hG : IsPairMat (S.mul A A) g Gm)
    {N : ∀ x y J, Matrix (L x y J) (L x y J) ℝ}
    (hN : ∀ x y, S.IsGram φ (tForm (S.bil φ x) (S.bil φ y)) (S.coup x y) (N x y)) {z : C}
    {c₁ : ∀ x, Q x → ∀ z₁, L x z₁ z → Matrix (R' z) (R₁ z₁) ℝ}
    (hc₁ : ∀ x o z₁ p, S.IsCreate (A.b x o) D₁ D z₁ z p (c₁ x o z₁ p))
    {c₂ : ∀ x, Q x → ∀ z₀ z₁, L x z₀ z₁ → Matrix (R₁ z₁) (R z₀) ℝ}
    (hc₂ : ∀ x o z₀ z₁ p, S.IsCreate (A.b x o) D₀ D₁ z₀ z₁ p (c₂ x o z₀ z₁ p))
    {W : ∀ x y π z₀, L x y π → L π z₀ z → ∀ z₁, L y z₀ z₁ → L x z₁ z → ℝ}
    (hW : ∀ x y π z₀ l q z₁ p' p, S.IsRecW l p' p q (W x y π z₀ l q z₁ p' p)) (t s : R' z) (w : X z) :
    D.a z t (twoBody n g (D.b z s w)) = ((∑ i : Σ π, (Σ x, Q x × Σ y, Q y × L x y π), ∑ b, Gm i.1 i.2 b *
      ∑ m : Σ x, R x, ∑ q : L i.1 m.1 z, pairCoef c₁ c₂ W i.2 t m q * pairCoef c₁ c₂ W b s m q /
        (N i.1 m.1 z q q * N b.1 b.2.2.1 i.1 b.2.2.2.2 b.2.2.2.2) : ℝ) : ℂ) • w := by
  have hK := S.mul_gram hA hA hN
  have hν : ∀ π (b : Σ x, Q x × Σ y, Q y × L x y π), N b.1 b.2.2.1 π b.2.2.2.2 b.2.2.2.2 ≠ 0 :=
    fun π b => (hp b.1 b.2.2.1 _ (hN _ _) π b.2.2.2.2).ne'
  have hc : ∀ π (a : Σ x, Q x × Σ y, Q y × L x y π) z₀ (q : L π z₀ z),
      S.IsCreate₂ (S.mul A A) D₀ D a z₀ z q (fun t r => pairCoef c₁ c₂ W a t ⟨z₀, r⟩ q) := by
    rintro π ⟨x, o, y, o', l⟩ z₀ q t r v u
    rw [S.mul_b]
    exact S.create₂_value (A.hb x o) (A.hb y o') l q (hc₁ x o) (hc₂ y o' z₀) (hW x y π z₀ l q) t r v u
  exact S.two_body_orth hφ hp hν hK h₀ h hg' hG hN hc t s w


/-! ### Two shells -/

variable {e₁ e₂ : C}

lemma orb_left : (orbDecomp (τ := τ) e₁ e₂).b e₁ ⟨false, 0, rfl⟩ = LinearMap.inl ℂ (X e₁) (X e₂) := by
  ext v <;> rfl

lemma orb_right : (orbDecomp (τ := τ) e₁ e₂).b e₂ ⟨true, 0, rfl⟩ = LinearMap.inr ℂ (X e₁) (X e₂) := by
  ext v <;> rfl

variable [FiniteDimensional ℂ (X e₁)] [FiniteDimensional ℂ (X e₂)]
variable {RE RF : ℕ → C → Type*} [∀ k x, Fintype (RE k x)] [∀ k x, DecidableEq (RE k x)] [∀ k, Fintype (Σ x, RE k x)]
variable [∀ k x, Fintype (RF k x)] [∀ k x, DecidableEq (RF k x)] [∀ k, Fintype (Σ x, RF k x)]
variable {DE : ∀ k, Decomp (extCor hg (τ e₁) k) τ (RE k)} {DF : ∀ l, Decomp (extCor hg (τ e₂) l) τ (RF l)}
variable {N : ∀ x y J, Matrix (L x y J) (L x y J) ℝ} (hν : ∀ (n : ℕ) z (i : CsfLab L RE RF n z), 0 < nuC N i)

/-- A coefficient of adding one electron is zero when the CSF vector is. -/
lemma ncsf_zero {e z₀ z : C} {j₀ : X e →ₗ[ℂ] X e₁ × X e₂} {p : L e z₀ z}
    {c : Matrix (CsfLab L RE RF (n + 1) z) (CsfLab L RE RF n z₀) ℝ}
    (hc : S.IsCreate j₀ (S.ncsf N DE DF hν n) (S.ncsf N DE DF hν (n + 1)) z₀ z p c) (t : CsfLab L RE RF (n + 1) z)
    (m : CsfLab L RE RF n z₀) (h : ∀ v u, (S.csf DE DF (n + 1)).a z t
      (create (X e₁ × X e₂) n (j₀ v ⊗ₜ (S.csf DE DF n).b z₀ m u)) = 0) : c t m = 0 := by
  have := S.coef_eq p (a := (c t m : ℂ)) (b := 0) fun v u => by
    rw [zero_smul, ← hc t m v u, S.ncsf_create, h, smul_zero]
  exact_mod_cast this

/-- **An electron added to the first shell, between orthonormal CSFs.** -/
theorem ncsf_left (i : Occ n) {x x' y z₀ z : C} (r : RE i.1.1 x) (r' : RE (i.1.1 + 1) x') (s s' : RF i.1.2 y)
    (q : L x' y z) (p₀ : L x y z₀) {p₁ : L e₁ x x'} {p : L e₁ z₀ z} {c : Matrix (RE (i.1.1 + 1) x') (RE i.1.1 x) ℝ}
    (hc : S.IsCfp (DE i.1.1) (DE (i.1.1 + 1)) x x' p₁ c) {κ : ℝ} (hκ : S.IsRecL p₁ q p₀ p κ)
    {cL : Matrix (CsfLab L RE RF (n + 1) z) (CsfLab L RE RF n z₀) ℝ}
    (hcL : S.IsCreate (LinearMap.inl ℂ _ _) (S.ncsf N DE DF hν n) (S.ncsf N DE DF hν (n + 1)) z₀ z p cL) :
    cL ⟨succL i, x', r', y, s', q⟩ ⟨i, x, r, y, s, p₀⟩ = √(nuC N (⟨succL i, x', r', y, s', q⟩ : CsfLab L RE RF _ z)) *
      (√(nuC N (⟨i, x, r, y, s, p₀⟩ : CsfLab L RE RF _ z₀)))⁻¹ * (if s' = s then c r' r * κ else 0) := by
  have h := S.coef_eq p (a := (cL ⟨succL i, x', r', y, s', q⟩ ⟨i, x, r, y, s, p₀⟩ : ℂ))
    (b := ((√(nuC N (⟨succL i, x', r', y, s', q⟩ : CsfLab L RE RF _ z)) *
      (√(nuC N (⟨i, x, r, y, s, p₀⟩ : CsfLab L RE RF _ z₀)))⁻¹ * (if s' = s then c r' r * κ else 0) : ℝ) : ℂ))
    fun v u => by
      rw [← hcL, S.ncsf_create, LinearMap.inl_apply, S.create_left i hc hκ, smul_smul]
      push_cast; rfl
  exact_mod_cast h

/-- **An electron added to the second shell, between orthonormal CSFs**: the sign `(-1)ᵏ`. -/
theorem ncsf_right (i : Occ n) {x y y' z₀ z : C} (r r' : RE i.1.1 x) (s : RF i.1.2 y) (s' : RF (i.1.2 + 1) y')
    (q : L x y' z) (p₀ : L x y z₀) {p₁ : L e₂ y y'} {p : L e₂ z₀ z} {c : Matrix (RF (i.1.2 + 1) y') (RF i.1.2 y) ℝ}
    (hc : S.IsCfp (DF i.1.2) (DF (i.1.2 + 1)) y y' p₁ c) {κ : ℝ} (hκ : S.IsRecR p₁ q p₀ p κ)
    {cR : Matrix (CsfLab L RE RF (n + 1) z) (CsfLab L RE RF n z₀) ℝ}
    (hcR : S.IsCreate (LinearMap.inr ℂ _ _) (S.ncsf N DE DF hν n) (S.ncsf N DE DF hν (n + 1)) z₀ z p cR) :
    cR ⟨succR i, x, r', y', s', q⟩ ⟨i, x, r, y, s, p₀⟩ = √(nuC N (⟨succR i, x, r', y', s', q⟩ : CsfLab L RE RF _ z)) *
      (√(nuC N (⟨i, x, r, y, s, p₀⟩ : CsfLab L RE RF _ z₀)))⁻¹ *
        (if r' = r then (-1) ^ i.1.1 * (c s' s * κ) else 0) := by
  have h := S.coef_eq p (a := (cR ⟨succR i, x, r', y', s', q⟩ ⟨i, x, r, y, s, p₀⟩ : ℂ))
    (b := ((√(nuC N (⟨succR i, x, r', y', s', q⟩ : CsfLab L RE RF _ z)) *
      (√(nuC N (⟨i, x, r, y, s, p₀⟩ : CsfLab L RE RF _ z₀)))⁻¹ *
        (if r' = r then (-1) ^ i.1.1 * (c s' s * κ) else 0) : ℝ) : ℂ))
    fun v u => by
      rw [← hcR, S.ncsf_create, LinearMap.inr_apply, S.create_right i hc hκ, smul_smul]
      push_cast; rfl
  exact_mod_cast h

/-- Adding to the first shell, other occupations do not occur. -/
theorem ncsf_left_occ {z₀ z : C} {p : L e₁ z₀ z} {cL : Matrix (CsfLab L RE RF (n + 1) z) (CsfLab L RE RF n z₀) ℝ}
    (hcL : S.IsCreate (LinearMap.inl ℂ _ _) (S.ncsf N DE DF hν n) (S.ncsf N DE DF hν (n + 1)) z₀ z p cL)
    (i : Occ n) (i' : Occ (n + 1)) (a) (b) (h : i' ≠ succL i) : cL ⟨i', a⟩ ⟨i, b⟩ = 0 :=
  S.ncsf_zero hν hcL _ _ fun v u => S.create_left_occ i i' a b v u h

/-- Adding to the first shell, other states of the second shell do not occur. -/
theorem ncsf_left_ne (i : Occ n) {x x' y y' z₀ z : C} (hy : y' ≠ y) (r : RE i.1.1 x) (r' : RE (i.1.1 + 1) x')
    (s : RF i.1.2 y) (s' : RF i.1.2 y') (q : L x' y' z) (p₀ : L x y z₀) {p : L e₁ z₀ z}
    {cL : Matrix (CsfLab L RE RF (n + 1) z) (CsfLab L RE RF n z₀) ℝ}
    (hcL : S.IsCreate (LinearMap.inl ℂ _ _) (S.ncsf N DE DF hν n) (S.ncsf N DE DF hν (n + 1)) z₀ z p cL) :
    cL ⟨succL i, x', r', y', s', q⟩ ⟨i, x, r, y, s, p₀⟩ = 0 :=
  S.ncsf_zero hν hcL _ _ fun v u => S.create_left_ne i hy v u

/-- Adding to the second shell, other occupations do not occur. -/
theorem ncsf_right_occ {z₀ z : C} {p : L e₂ z₀ z} {cR : Matrix (CsfLab L RE RF (n + 1) z) (CsfLab L RE RF n z₀) ℝ}
    (hcR : S.IsCreate (LinearMap.inr ℂ _ _) (S.ncsf N DE DF hν n) (S.ncsf N DE DF hν (n + 1)) z₀ z p cR)
    (i : Occ n) (i' : Occ (n + 1)) (a) (b) (h : i' ≠ succR i) : cR ⟨i', a⟩ ⟨i, b⟩ = 0 :=
  S.ncsf_zero hν hcR _ _ fun v u => S.create_right_occ i i' a b v u h

/-- Adding to the second shell, other states of the first shell do not occur. -/
theorem ncsf_right_ne (i : Occ n) {x x' y y' z₀ z : C} (hx : x' ≠ x) (r : RE i.1.1 x) (r' : RE i.1.1 x')
    (s : RF i.1.2 y) (s' : RF (i.1.2 + 1) y') (q : L x' y' z) (p₀ : L x y z₀) {p : L e₂ z₀ z}
    {cR : Matrix (CsfLab L RE RF (n + 1) z) (CsfLab L RE RF n z₀) ℝ}
    (hcR : S.IsCreate (LinearMap.inr ℂ _ _) (S.ncsf N DE DF hν n) (S.ncsf N DE DF hν (n + 1)) z₀ z p cR) :
    cR ⟨succR i, x', r', y', s', q⟩ ⟨i, x, r, y, s, p₀⟩ = 0 :=
  S.ncsf_zero hν hcR _ _ fun v u => S.create_right_ne i hx v u


variable {φ : X S.o →ₗ[ℂ] ℂ}

/-- **The two-body element between orthonormal CSFs of two shells**: `two_body_orbitals` for `orbDecomp`, `ncsf`.
The coefficients `c` of adding one orbital are given by `orb_left`, `orb_right`, `ncsf_left`, `ncsf_right` and the
zeros. -/
theorem two_body_two_shell (hφ : S.IsUnit₀ φ) (hp : ∀ x, S.NuPos φ x)
    (hE : ∀ k, S.IsGram φ (extForm (S.bil φ e₁) k) (DE k) fun _ => 1)
    (hF : ∀ l, S.IsGram φ (extForm (S.bil φ e₂) l) (DF l) fun _ => 1)
    (hN : ∀ x y, S.IsGram φ (tForm (S.bil φ x) (S.bil φ y)) (S.coup x y) (N x y))
    {g : (X e₁ × X e₂) ⊗[ℂ] (X e₁ × X e₂) →ₗ[ℂ] (X e₁ × X e₂) ⊗[ℂ] (X e₁ × X e₂)}
    (hg' : Comm ((sumCor (τ e₁) (τ e₂)).tprod (sumCor (τ e₁) (τ e₂))) ((sumCor (τ e₁) (τ e₂)).tprod
      (sumCor (τ e₁) (τ e₂))) g) {Gm} (hG : IsPairMat (pairDecomp S e₁ e₂) g Gm) {z : C}
    {c₁ : ∀ x, (Σ b : Bool, {_j : Fin 1 // shellOf e₁ e₂ b = x}) → ∀ z₁, L x z₁ z →
      Matrix (CsfLab L RE RF (n + 2) z) (CsfLab L RE RF (n + 1) z₁) ℝ}
    (hc₁ : ∀ x o z₁ p, S.IsCreate ((orbDecomp (τ := τ) e₁ e₂).b x o) (S.ncsf N DE DF hν (n + 1))
      (S.ncsf N DE DF hν (n + 2)) z₁ z p (c₁ x o z₁ p))
    {c₂ : ∀ x, (Σ b : Bool, {_j : Fin 1 // shellOf e₁ e₂ b = x}) → ∀ z₀ z₁, L x z₀ z₁ →
      Matrix (CsfLab L RE RF (n + 1) z₁) (CsfLab L RE RF n z₀) ℝ}
    (hc₂ : ∀ x o z₀ z₁ p, S.IsCreate ((orbDecomp (τ := τ) e₁ e₂).b x o) (S.ncsf N DE DF hν n)
      (S.ncsf N DE DF hν (n + 1)) z₀ z₁ p (c₂ x o z₀ z₁ p))
    {W : ∀ x y π z₀, L x y π → L π z₀ z → ∀ z₁, L y z₀ z₁ → L x z₁ z → ℝ}
    (hW : ∀ x y π z₀ l q z₁ p' p, S.IsRecW l p' p q (W x y π z₀ l q z₁ p' p)) (t s : CsfLab L RE RF (n + 2) z)
    (w : X z) :
    (S.ncsf N DE DF hν (n + 2)).a z t (twoBody n g ((S.ncsf N DE DF hν (n + 2)).b z s w)) =
      ((∑ i : Σ π, (Σ x, (Σ b : Bool, {_j : Fin 1 // shellOf e₁ e₂ b = x}) ×
          Σ y, (Σ b : Bool, {_j : Fin 1 // shellOf e₁ e₂ b = y}) × L x y π), ∑ b, Gm i.1 i.2 b *
        ∑ m : Σ x, CsfLab L RE RF n x, ∑ q : L i.1 m.1 z, pairCoef c₁ c₂ W i.2 t m q * pairCoef c₁ c₂ W b s m q /
          (N i.1 m.1 z q q * N b.1 b.2.2.1 i.1 b.2.2.2.2 b.2.2.2.2) : ℝ) : ℂ) • w :=
  S.two_body_orbitals hφ hp S.orb_gram (S.ncsf_gram hν hE hF hN n) (S.ncsf_gram hν hE hF hN (n + 2)) hg' hG hN
    hc₁ hc₂ hW t s w

end Sys
