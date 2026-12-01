import LeanFS.TwoShellBody

/-!
# The Coulomb pair matrix of orbitals, and of two shells

`∑ₐ Rₐ t₁ₐ · t₂ₐ` with one-body tensor operators `tᵢₐ : X k ⊗ Ω → Ω` on the orbital space.
* `spΩ`, `comm_spΩ` : the scalar product of two tensor operators on `Ω`.
* `IsRed`, `exists_red` : the reduced matrix element `r` of `t` between two orbitals of a convention `A`.
* `pairMat_orbitals` : **the pair matrix of `∑ R t₁ · t₂` in `S.mul A A` is `∑ₐ R ∑ r₁ r₂ Y`**, for any orthonormal
  convention `A` of the orbitals, between all pairs (direct and exchange alike).
* `shellT`, `red_shellT` : a tensor operator of two shells from its reduced elements `r b b'`.
* `pairMat_two_shell`, `coulomb_two_shell` : the Coulomb pair matrix of two shells, and the element between
  orthonormal CSFs. For `1/r₁₂ = ∑ₖ Rᵏ(b₁b₂;b₃b₄) Cᵏ·Cᵏ`, take `a = (k, b₁, b₂, b₃, b₄)` (all sixteen
  `b₁ … b₄`), `Rₐ = Rᵏ(b₁b₂;b₃b₄) / 2`, `r₁ₐ b b' = [b = b₁, b' = b₃] ⟨‖Cᵏ‖⟩`,
  `r₂ₐ b b' = [b = b₂, b' = b₄] ⟨‖Cᵏ‖⟩`. The factor `1/2` is there because `twoBody` sums over ordered pairs
  (`∑_{i≠j}`, see `twoBody`): with `Rₐ = Rᵏ` the theorems give twice the energy `⟨∑_{i<j} 1/r_ij⟩`.
-/

open TensorProduct exteriorPower Corep

namespace Sys

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} [DecidableEq C] {X : C → Type*}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {L : C → C → C → Type*} [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)]
variable [∀ x y, Fintype (Σ z, L x y z)] (S : Sys τ L)
variable {Ω : Type*} [AddCommGroup Ω] [Module ℂ Ω] {ρ : Cor anti Ω}
variable {Q : C → Type*} [∀ x, Fintype (Q x)] [∀ x, DecidableEq (Q x)] [Fintype (Σ x, Q x)]

/-- **The scalar product of two tensor operators of rank `k` on the orbitals.** -/
noncomputable def spΩ (u₀ : X S.o) {k : C} (t₁ t₂ : X k ⊗[ℂ] Ω →ₗ[ℂ] Ω) : Ω ⊗[ℂ] Ω →ₗ[ℂ] Ω ⊗[ℂ] Ω :=
  TensorProduct.map t₁ t₂ ∘ₗ (TensorProduct.tensorTensorTensorComm ℂ _ _ _ _).toLinearMap ∘ₗ
    TensorProduct.mk ℂ _ _ (S.Ωk u₀ k)

theorem comm_spΩ {u₀ : X S.o} (hu : ∀ g, (τ S.o).op g u₀ = u₀) {k : C} {t₁ t₂ : X k ⊗[ℂ] Ω →ₗ[ℂ] Ω}
    (h₁ : Comm ((τ k).tprod ρ) ρ t₁) (h₂ : Comm ((τ k).tprod ρ) ρ t₂) :
    Comm (ρ.tprod ρ) (ρ.tprod ρ) (S.spΩ u₀ t₁ t₂) := by
  have hΩ : ∀ g, ((τ k).tprod (τ k)).op g (S.Ωk u₀ k) = S.Ωk u₀ k := fun g => by
    rw [Ωk, ← (S.coup k k).hb, hu]
  refine Comm.comp (comm_map h₁ h₂) (Comm.comp (comm_four _ _ _ _) fun g t => ?_)
  change S.Ωk u₀ k ⊗ₜ _ = (((τ k).tprod (τ k)).tprod (ρ.tprod ρ)).op g (S.Ωk u₀ k ⊗ₜ t)
  rw [tprod_tmul, hΩ]

/-- Between orbitals, `spΩ` is `sp` of the restricted operators. -/
lemma spΩ_comp (u₀ : X S.o) {k a b c d : C} (t₁ t₂ : X k ⊗[ℂ] Ω →ₗ[ℂ] Ω) (f₁ : Ω →ₗ[ℂ] X a) (f₂ : Ω →ₗ[ℂ] X b)
    (h₁ : X c →ₗ[ℂ] Ω) (h₂ : X d →ₗ[ℂ] Ω) (t : X c ⊗[ℂ] X d) :
    TensorProduct.map f₁ f₂ (S.spΩ u₀ t₁ t₂ (TensorProduct.map h₁ h₂ t)) =
      S.sp u₀ (f₁ ∘ₗ t₁ ∘ₗ LinearMap.lTensor (X k) h₁) (f₂ ∘ₗ t₂ ∘ₗ LinearMap.lTensor (X k) h₂) t := by
  simp only [spΩ, sp, LinearMap.comp_apply, TensorProduct.mk_apply, LinearEquiv.coe_coe]
  generalize S.Ωk u₀ k = w
  induction w using TensorProduct.inductionOn with
  | add w w' hw hw' => simp only [TensorProduct.add_tmul, map_add, hw, hw']
  | tmul w w' =>
    induction t using TensorProduct.inductionOn with
    | add t t' ht ht' => simp only [TensorProduct.tmul_add, map_add, ht, ht']
    | tmul u u' => simp

/-- `sp` is bilinear. -/
lemma sp_sum (u₀ : X S.o) {k a b c d : C} {P P' : Type*} [Fintype P] [Fintype P'] (α : P → ℂ)
    (f : P → X k ⊗[ℂ] X c →ₗ[ℂ] X a) (β : P' → ℂ) (g : P' → X k ⊗[ℂ] X d →ₗ[ℂ] X b) (t : X c ⊗[ℂ] X d) :
    S.sp u₀ (∑ p, α p • f p) (∑ q, β q • g q) t = ∑ p, ∑ q, (α p * β q) • S.sp u₀ (f p) (g q) t := by
  simp only [sp, LinearMap.comp_apply, ← TensorProduct.mapBilinear_apply, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [mul_comm]

/-- `r` is the reduced matrix element of `t` between the orbitals `A.b x' o'` and `A.b x o`, through `p`. -/
def IsRed (A : Decomp ρ τ Q) {k : C} (t : X k ⊗[ℂ] Ω →ₗ[ℂ] Ω) {x x' : C} (o : Q x) (o' : Q x') (p : L k x' x)
    (r : ℝ) : Prop :=
  ∀ v, A.a x o (t (LinearMap.lTensor (X k) (A.b x' o') ((S.coup k x').b x p v))) = (r : ℂ) • v

theorem exists_red (A : Decomp ρ τ Q) {k : C} {t : X k ⊗[ℂ] Ω →ₗ[ℂ] Ω} (ht : Comm ((τ k).tprod ρ) ρ t) {x x' : C}
    (o : Q x) (o' : Q x') (p : L k x' x) : ∃ r, S.IsRed A t o o' p r :=
  S.real (Comm.comp (A.ha x o) (Comm.comp ht (Comm.comp (comm_map Comm.id (A.hb x' o')) ((S.coup k x').hb x p))))

/-- Wigner–Eckart between two orbitals. -/
lemma red_expand (A : Decomp ρ τ Q) {k : C} {t : X k ⊗[ℂ] Ω →ₗ[ℂ] Ω} (ht : Comm ((τ k).tprod ρ) ρ t) {x x' : C}
    (o : Q x) (o' : Q x') {r : L k x' x → ℝ} (hr : ∀ p, S.IsRed A t o o' p (r p)) :
    A.a x o ∘ₗ t ∘ₗ LinearMap.lTensor (X k) (A.b x' o') = ∑ p, (r p : ℂ) • (S.coup k x').a x p := by
  refine LinearMap.ext fun w => ((S.coup k x').expand S.distinct x (A.a x o ∘ₗ t ∘ₗ LinearMap.lTensor (X k) (A.b x' o'))
    (Comm.comp (A.ha x o) (Comm.comp ht (comm_map Comm.id (A.hb x' o')))) w).trans ?_
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
  exact Finset.sum_congr rfl fun p _ => hr p _

variable {A : Type*} [Fintype A] {kk : A → C}

/-- **The pair matrix of `∑ₐ Rₐ t₁ₐ · t₂ₐ` for any orthonormal convention of the orbitals**: between the pairs
`(x₁ o₁, x₂ o₂; π)` and `(x₃ o₃, x₄ o₄; π)`, `∑ₐ Rₐ ∑ r₁ₐ(o₁, o₃) r₂ₐ(o₂, o₄) Y`. -/
theorem pairMat_orbitals {u₀ : X S.o} (Ab : Decomp ρ τ Q) (Rk : A → ℝ) {t₁ t₂ : ∀ a, X (kk a) ⊗[ℂ] Ω →ₗ[ℂ] Ω}
    (ht₁ : ∀ a, Comm ((τ (kk a)).tprod ρ) ρ (t₁ a)) (ht₂ : ∀ a, Comm ((τ (kk a)).tprod ρ) ρ (t₂ a))
    {r₁ r₂ : ∀ a {x x' : C}, Q x → Q x' → L (kk a) x' x → ℝ}
    (hr₁ : ∀ a x (o : Q x) x' (o' : Q x') p, S.IsRed Ab (t₁ a) o o' p (r₁ a o o' p))
    (hr₂ : ∀ a x (o : Q x) x' (o' : Q x') p, S.IsRed Ab (t₂ a) o o' p (r₂ a o o' p))
    {y : ∀ a {x₁ x₂ x₃ x₄ π : C}, L (kk a) x₃ x₁ → L (kk a) x₄ x₂ → L x₃ x₄ π → L x₁ x₂ π → ℝ}
    (hy : ∀ a x₁ x₂ x₃ x₄ π (p₁ : L (kk a) x₃ x₁) (p₂ : L (kk a) x₄ x₂) (q : L x₃ x₄ π) (p : L x₁ x₂ π),
      S.IsRecY u₀ p₁ p₂ q p (y a p₁ p₂ q p)) :
    IsPairMat (S.mul Ab Ab) (∑ a, (Rk a : ℂ) • S.spΩ u₀ (t₁ a) (t₂ a)) fun _ i j =>
      ∑ a, Rk a * ∑ p₁ : L (kk a) j.1 i.1, ∑ p₂ : L (kk a) j.2.2.1 i.2.2.1,
        r₁ a i.2.1 j.2.1 p₁ * r₂ a i.2.2.2.1 j.2.2.2.1 p₂ * y a p₁ p₂ j.2.2.2.2 i.2.2.2.2 := by
  rintro _ ⟨x₁, o₁, x₂, o₂, l⟩ ⟨x₃, o₃, x₄, o₄, l'⟩ v
  have hy' := fun a x₁ x₂ x₃ x₄ π p₁ p₂ q p v => hy a x₁ x₂ x₃ x₄ π p₁ p₂ q p v
  rw [S.mul_b, S.mul_a]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, S.spΩ_comp,
    S.red_expand Ab (ht₁ _) _ _ (hr₁ _ _ _ _ _), S.red_expand Ab (ht₂ _) _ _ (hr₂ _ _ _ _ _), S.sp_sum, hy']
  push_cast
  simp only [Finset.sum_smul, Finset.smul_sum, Finset.mul_sum, smul_smul]


/-! ### Two shells -/

variable {e₁ e₂ : C}

omit [DecidableEq C] in
lemma comm_orbIn (b : Bool) : Comm (τ (shellOf e₁ e₂ b)) (sumCor (τ e₁) (τ e₂)) (orbIn e₁ e₂ b) := by
  cases b
  exacts [comm_inl _ _, comm_inr _ _]

omit [DecidableEq C] in
lemma comm_orbPr (b : Bool) : Comm (sumCor (τ e₁) (τ e₂)) (τ (shellOf e₁ e₂ b)) (orbPr e₁ e₂ b) := by
  cases b
  exacts [comm_fst _ _, comm_snd _ _]

omit [DecidableEq C] in
lemma pr_in_ne {b c : Bool} (h : b ≠ c) : orbPr e₁ e₂ b ∘ₗ orbIn (X := X) e₁ e₂ c = 0 := by
  cases b <;> cases c <;> first | exact absurd rfl h | (ext v; rfl)

omit [DecidableEq C] in
lemma pr_in_self (b : Bool) : orbPr e₁ e₂ b ∘ₗ orbIn (X := X) e₁ e₂ b = LinearMap.id := by
  cases b <;> (ext v; rfl)

lemma orb_a (b : Bool) (j : Fin 1) : (orbDecomp (τ := τ) e₁ e₂).a _ ⟨b, j, rfl⟩ = orbPr e₁ e₂ b := by
  refine LinearMap.ext fun v => ?_
  have h := (Decomp.self τ (shellOf e₁ e₂ b)).orth _ ⟨j, rfl⟩ ⟨j, rfl⟩ (orbPr e₁ e₂ b v)
  exact h.trans (by simp)

lemma orb_b (b : Bool) (j : Fin 1) : (orbDecomp (τ := τ) e₁ e₂).b _ ⟨b, j, rfl⟩ = orbIn e₁ e₂ b := by
  obtain rfl := Subsingleton.elim j 0
  cases b <;> (ext v <;> rfl)

/-- **A tensor operator of rank `k` on two shells** with the reduced elements `r b b'` (shell `b'` to shell `b`). -/
noncomputable def shellT (k : C) (r : Bool → Bool → ℝ) : X k ⊗[ℂ] (X e₁ × X e₂) →ₗ[ℂ] X e₁ × X e₂ :=
  ∑ i : Σ bb : Bool × Bool, L k (shellOf e₁ e₂ bb.2) (shellOf e₁ e₂ bb.1), (r i.1.1 i.1.2 : ℂ) •
    (orbIn e₁ e₂ i.1.1 ∘ₗ (S.coup k _).a _ i.2 ∘ₗ LinearMap.lTensor (X k) (orbPr e₁ e₂ i.1.2))

theorem comm_shellT (k : C) (r : Bool → Bool → ℝ) :
    Comm ((τ k).tprod (sumCor (τ e₁) (τ e₂))) (sumCor (τ e₁) (τ e₂)) (S.shellT (e₁ := e₁) (e₂ := e₂) k r) := by
  unfold shellT
  exact comm_real_sum (fun i : Σ bb : Bool × Bool, L k (shellOf e₁ e₂ bb.2) (shellOf e₁ e₂ bb.1) =>
    orbIn e₁ e₂ i.1.1 ∘ₗ (S.coup k _).a _ i.2 ∘ₗ LinearMap.lTensor (X k) (orbPr e₁ e₂ i.1.2))
    (fun i => Comm.comp (comm_orbIn _) (Comm.comp ((S.coup k _).ha _ i.2) (comm_map Comm.id (comm_orbPr _))))
    fun i => r i.1.1 i.1.2

/-- The reduced elements of `shellT` are `r`. -/
theorem red_shellT (k : C) (r : Bool → Bool → ℝ) {x x' : C} (o : Σ b : Bool, {_j : Fin 1 // shellOf e₁ e₂ b = x})
    (o' : Σ b : Bool, {_j : Fin 1 // shellOf e₁ e₂ b = x'}) (p : L k x' x) :
    S.IsRed (orbDecomp (τ := τ) e₁ e₂) (S.shellT k r) o o' p (r o.1 o'.1) := by
  obtain ⟨b, j, rfl⟩ := o
  obtain ⟨b', j', rfl⟩ := o'
  intro v
  rw [orb_a, orb_b, shellT, Fintype.sum_sigma]
  simp only [LinearMap.sum_apply, map_sum]
  rw [Fintype.sum_eq_single (b, b')]
  · simp only [LinearMap.smul_apply, LinearMap.comp_apply, map_smul,
      ← LinearMap.comp_apply (orbPr e₁ e₂ b), pr_in_self, ← LinearMap.lTensor_comp_apply, LinearMap.lTensor_id,
      LinearMap.id_apply, (S.coup k _).orth]
    simp
  · rintro ⟨c, c'⟩ h
    refine Finset.sum_eq_zero fun q _ => ?_
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, map_smul, ← LinearMap.lTensor_comp_apply]
    by_cases hc : b = c
    · subst hc
      have hc' : c' ≠ b' := fun e => h (by rw [e])
      rw [pr_in_ne hc', LinearMap.lTensor_zero, LinearMap.zero_apply]
      simp
    · rw [← LinearMap.comp_apply (orbPr e₁ e₂ b), pr_in_ne hc, LinearMap.zero_apply, smul_zero]

/-- **The Coulomb pair matrix of two shells**: `pairMat_orbitals` for `shellT`, between all pairs of orbitals of
the two shells, direct and exchange. -/
theorem pairMat_two_shell {u₀ : X S.o} (Rk : A → ℝ) (r₁ r₂ : A → Bool → Bool → ℝ)
    {y : ∀ a {x₁ x₂ x₃ x₄ π : C}, L (kk a) x₃ x₁ → L (kk a) x₄ x₂ → L x₃ x₄ π → L x₁ x₂ π → ℝ}
    (hy : ∀ a x₁ x₂ x₃ x₄ π (p₁ : L (kk a) x₃ x₁) (p₂ : L (kk a) x₄ x₂) (q : L x₃ x₄ π) (p : L x₁ x₂ π),
      S.IsRecY u₀ p₁ p₂ q p (y a p₁ p₂ q p)) :
    IsPairMat (pairDecomp S e₁ e₂) (∑ a, (Rk a : ℂ) • S.spΩ u₀ (S.shellT (kk a) (r₁ a)) (S.shellT (kk a) (r₂ a)))
      fun _ i j => ∑ a, Rk a * ∑ p₁ : L (kk a) j.1 i.1, ∑ p₂ : L (kk a) j.2.2.1 i.2.2.1,
        r₁ a i.2.1.1 j.2.1.1 * r₂ a i.2.2.2.1.1 j.2.2.2.1.1 * y a p₁ p₂ j.2.2.2.2 i.2.2.2.2 :=
  S.pairMat_orbitals (orbDecomp e₁ e₂) Rk (fun _ => S.comm_shellT _ _) (fun _ => S.comm_shellT _ _)
    (fun a _ o _ o' p => S.red_shellT (kk a) (r₁ a) o o' p) (fun a _ o _ o' p => S.red_shellT (kk a) (r₂ a) o o' p) hy

variable [FiniteDimensional ℂ (X e₁)] [FiniteDimensional ℂ (X e₂)] {φ : X S.o →ₗ[ℂ] ℂ} {n : ℕ} {hg : IsGrading anti}
variable {RE RF : ℕ → C → Type*} [∀ k x, Fintype (RE k x)] [∀ k x, DecidableEq (RE k x)] [∀ k, Fintype (Σ x, RE k x)]
variable [∀ k x, Fintype (RF k x)] [∀ k x, DecidableEq (RF k x)] [∀ k, Fintype (Σ x, RF k x)]
variable {DE : ∀ k, Decomp (extCor hg (τ e₁) k) τ (RE k)} {DF : ∀ l, Decomp (extCor hg (τ e₂) l) τ (RF l)}
variable {N : ∀ x y J, Matrix (L x y J) (L x y J) ℝ} (hν : ∀ (n : ℕ) z (i : CsfLab L RE RF n z), 0 < nuC N i)

/-- **The Coulomb interaction between orthonormal CSFs of two shells**: `two_body_two_shell` with the pair matrix
of `pairMat_two_shell`. All the numbers are real; the conventions are any orthonormal ones, with time reversal. -/
theorem coulomb_two_shell (hφ : S.IsUnit₀ φ) (hp : ∀ x, S.NuPos φ x) {u₀ : X S.o} (hu : ∀ g, (τ S.o).op g u₀ = u₀)
    (hE : ∀ k, S.IsGram φ (extForm (S.bil φ e₁) k) (DE k) fun _ => 1)
    (hF : ∀ l, S.IsGram φ (extForm (S.bil φ e₂) l) (DF l) fun _ => 1)
    (hN : ∀ x y, S.IsGram φ (tForm (S.bil φ x) (S.bil φ y)) (S.coup x y) (N x y)) (Rk : A → ℝ)
    (r₁ r₂ : A → Bool → Bool → ℝ)
    {y : ∀ a {x₁ x₂ x₃ x₄ π : C}, L (kk a) x₃ x₁ → L (kk a) x₄ x₂ → L x₃ x₄ π → L x₁ x₂ π → ℝ}
    (hy : ∀ a x₁ x₂ x₃ x₄ π (p₁ : L (kk a) x₃ x₁) (p₂ : L (kk a) x₄ x₂) (q : L x₃ x₄ π) (p : L x₁ x₂ π),
      S.IsRecY u₀ p₁ p₂ q p (y a p₁ p₂ q p)) {z : C}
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
    (S.ncsf N DE DF hν (n + 2)).a z t (twoBody n (∑ a, (Rk a : ℂ) • S.spΩ u₀ (S.shellT (kk a) (r₁ a))
      (S.shellT (kk a) (r₂ a))) ((S.ncsf N DE DF hν (n + 2)).b z s w)) =
      ((∑ i : Σ π, (Σ x, (Σ b : Bool, {_j : Fin 1 // shellOf e₁ e₂ b = x}) ×
          Σ y, (Σ b : Bool, {_j : Fin 1 // shellOf e₁ e₂ b = y}) × L x y π), ∑ j,
        (∑ a, Rk a * ∑ p₁ : L (kk a) j.1 i.2.1, ∑ p₂ : L (kk a) j.2.2.1 i.2.2.2.1,
          r₁ a i.2.2.1.1 j.2.1.1 * r₂ a i.2.2.2.2.1.1 j.2.2.2.1.1 * y a p₁ p₂ j.2.2.2.2 i.2.2.2.2.2) *
        ∑ m : Σ x, CsfLab L RE RF n x, ∑ q : L i.1 m.1 z, pairCoef c₁ c₂ W i.2 t m q * pairCoef c₁ c₂ W j s m q /
          (N i.1 m.1 z q q * N j.1 j.2.2.1 i.1 j.2.2.2.2 j.2.2.2.2) : ℝ) : ℂ) • w :=
  S.two_body_two_shell hν hφ hp hE hF hN (comm_real_sum _ (fun _ => S.comm_spΩ hu (S.comm_shellT _ _)
    (S.comm_shellT _ _)) Rk) (S.pairMat_two_shell Rk r₁ r₂ hy) hc₁ hc₂ hW t s w

end Sys
