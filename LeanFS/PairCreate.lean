import LeanFS.TwoBody

/-!
# Two electrons added one after the other

Orbitals `Ω`, intertwiners `j₁ : X e₁ → Ω`, `j₂ : X e₂ → Ω`, a pair `(j₁ ⊗ j₂) (coup e₁ e₂).b π l`.
* `create_sum` : `create` in the couplings, with all coefficients.
* `IsRecW`, `exists_recW` : the recoupling number of `e₁ (e₂ z₀)` against `(e₁ e₂) z₀`.
* `create₂_value` : **the coefficient of adding a pair = ∑ (coefficient of `j₁`)(coefficient of `j₂`) W**, over all
  states of `n + 1` electrons in between, in any conventions. With `create_left`, `create_right` this gives the values
  and signs for two shells.
* `create₂_adjoint`, `pair_adjoint` : `create₂` and `split₂` are adjoint; `c = ν Σ M_K d`.
* `two_body_orth` : **the two-body element in orthonormal conventions, `∑ G c c / (ν ν_K)`**.
-/

open TensorProduct exteriorPower Corep

namespace Sys

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} [DecidableEq C] {X : C → Type*}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {L : C → C → C → Type*} [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)]
variable [∀ x y, Fintype (Σ z, L x y z)] (S : Sys τ L)
variable {Ω : Type*} [AddCommGroup Ω] [Module ℂ Ω] {ρ : Cor anti Ω} {hg : IsGrading anti} {n : ℕ}
variable {R R₁ R' : C → Type*} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]
variable [∀ x, Fintype (R₁ x)] [∀ x, DecidableEq (R₁ x)] [Fintype (Σ x, R₁ x)]
variable [∀ x, Fintype (R' x)] [∀ x, DecidableEq (R' x)] [Fintype (Σ x, R' x)]

/-- `create` with all couplings to `z`. -/
theorem create_sum {e : C} {j : X e →ₗ[ℂ] Ω} (hj : Comm (τ e) ρ j) {D₀ : Decomp (extCor hg ρ n) τ R}
    {D : Decomp (extCor hg ρ (n + 1)) τ R'} {z₀ z : C} {c : L e z₀ z → Matrix (R' z) (R z₀) ℝ}
    (hc : ∀ p, S.IsCreate j D₀ D z₀ z p (c p)) (t : R' z) (r : R z₀) (x : X e ⊗[ℂ] X z₀) :
    D.a z t (create Ω n (TensorProduct.map j (D₀.b z₀ r) x)) = ∑ p, (c p t r : ℂ) • (S.coup e z₀).a z p x := by
  refine ((S.coup e z₀).expand S.distinct z (D.a z t ∘ₗ create Ω n ∘ₗ TensorProduct.map j (D₀.b z₀ r))
    (Comm.comp (D.ha z t) (Comm.comp (comm_create n) (comm_map hj (D₀.hb z₀ r)))) x).trans ?_
  refine Finset.sum_congr rfl fun p _ => ((hc p).apply t r _).trans ?_
  rw [(S.coup e z₀).orth, ite_eq_left rfl]

/-- `W`: `e₁, (e₂, z₀ → z₁) → z` against `(e₁, e₂ → π), z₀ → z`. -/
def IsRecW {e₁ e₂ π z₀ z₁ z : C} (l : L e₁ e₂ π) (p' : L e₂ z₀ z₁) (p : L e₁ z₁ z) (q : L π z₀ z) (w : ℝ) : Prop :=
  ∀ v u, (S.coup e₁ z₁).a z p (((S.coup e₂ z₀).a z₁ p').lTensor (X e₁)
    (TensorProduct.assoc ℂ _ _ _ ((S.coup e₁ e₂).b π l v ⊗ₜ u))) = (w : ℂ) • (S.coup π z₀).a z q (v ⊗ₜ u)

theorem exists_recW {e₁ e₂ π z₀ z₁ z : C} (l : L e₁ e₂ π) (p' : L e₂ z₀ z₁) (p : L e₁ z₁ z) (q : L π z₀ z) :
    ∃ w, S.IsRecW l p' p q w := by
  obtain ⟨w, hw⟩ := S.coup_unique q ((S.coup e₁ z₁).a z p ∘ₗ ((S.coup e₂ z₀).a z₁ p').lTensor (X e₁) ∘ₗ
    (TensorProduct.assoc ℂ _ _ _).toLinearMap ∘ₗ ((S.coup e₁ e₂).b π l).rTensor (X z₀))
    (Comm.comp ((S.coup e₁ z₁).ha z p) (Comm.comp (comm_lTensor _ ((S.coup e₂ z₀).ha z₁ p'))
      (Comm.comp (comm_assoc _ _ _) (comm_rTensor _ ((S.coup e₁ e₂).hb π l)))))
  exact ⟨w, fun v u => hw (v ⊗ₜ u)⟩

/-- **A pair is added one electron after the other.** -/
theorem create₂_value {e₁ e₂ π : C} {j₁ : X e₁ →ₗ[ℂ] Ω} {j₂ : X e₂ →ₗ[ℂ] Ω} (hj₁ : Comm (τ e₁) ρ j₁)
    (hj₂ : Comm (τ e₂) ρ j₂) {D₀ : Decomp (extCor hg ρ n) τ R} {D₁ : Decomp (extCor hg ρ (n + 1)) τ R₁}
    {D : Decomp (extCor hg ρ (n + 2)) τ R'} {z₀ z : C} (l : L e₁ e₂ π) (q : L π z₀ z)
    {c₁ : ∀ z₁, L e₁ z₁ z → Matrix (R' z) (R₁ z₁) ℝ} {c₂ : ∀ z₁, L e₂ z₀ z₁ → Matrix (R₁ z₁) (R z₀) ℝ}
    (hc₁ : ∀ z₁ p, S.IsCreate j₁ D₁ D z₁ z p (c₁ z₁ p)) (hc₂ : ∀ z₁ p, S.IsCreate j₂ D₀ D₁ z₀ z₁ p (c₂ z₁ p))
    {W : ∀ z₁, L e₂ z₀ z₁ → L e₁ z₁ z → ℝ} (hW : ∀ z₁ p' p, S.IsRecW l p' p q (W z₁ p' p)) (t : R' z) (r : R z₀)
    (v : X π) (u : X z₀) :
    D.a z t (create₂ Ω n (TensorProduct.map j₁ j₂ ((S.coup e₁ e₂).b π l v) ⊗ₜ D₀.b z₀ r u))
      = ((∑ i : Σ x, R₁ x, ∑ p' : L e₂ z₀ i.1, ∑ p : L e₁ i.1 z,
          c₁ i.1 p t i.2 * c₂ i.1 p' i.2 r * W i.1 p' p : ℝ) : ℂ) •
        (S.coup π z₀).a z q (v ⊗ₜ u) := by
  have key : ∀ y : X e₁ ⊗[ℂ] X e₂, D.a z t (create₂ Ω n (TensorProduct.map j₁ j₂ y ⊗ₜ D₀.b z₀ r u))
      = ∑ i : Σ x, R₁ x, ∑ p' : L e₂ z₀ i.1, ∑ p : L e₁ i.1 z, ((c₁ i.1 p t i.2 * c₂ i.1 p' i.2 r : ℝ) : ℂ) •
        (S.coup e₁ i.1).a z p (((S.coup e₂ z₀).a i.1 p').lTensor (X e₁) (TensorProduct.assoc ℂ _ _ _ (y ⊗ₜ u))) := by
    intro y
    induction y using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, TensorProduct.add_tmul, ha, hb, ← Finset.sum_add_distrib, smul_add]
    | tmul a b =>
      change D.a z t (create Ω (n + 1) (j₁ a ⊗ₜ create Ω n (j₂ b ⊗ₜ D₀.b z₀ r u))) = _
      conv_lhs => rw [← D₁.complete (create Ω n (j₂ b ⊗ₜ D₀.b z₀ r u))]
      rw [TensorProduct.tmul_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e2 := S.create_sum hj₂ (hc₂ i.1) i.2 r (b ⊗ₜ u)
      rw [map_tmul] at e2
      rw [e2, map_sum, TensorProduct.tmul_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun p' _ => ?_
      rw [map_smul, TensorProduct.tmul_smul, map_smul, map_smul]
      have e1 := S.create_sum hj₁ (hc₁ i.1) t i.2 (a ⊗ₜ (S.coup e₂ z₀).a i.1 p' (b ⊗ₜ u))
      rw [map_tmul] at e1
      rw [e1, Finset.smul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [smul_smul, Complex.ofReal_mul, mul_comm (c₂ _ _ _ _ : ℂ)]
      rfl
  rw [key, Complex.ofReal_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun p' _ => ?_
  rw [Complex.ofReal_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hW, smul_smul]; push_cast; rfl

/-- **`create₂` and `split₂` are adjoint.** -/
theorem create₂_adjoint (β : Bil Ω) (n : ℕ) (x : (Ω ⊗[ℂ] Ω) ⊗[ℂ] ⋀[ℂ]^n Ω) (y : ⋀[ℂ]^(n + 2) Ω) :
    extForm β (n + 2) (create₂ Ω n x) y = tForm (tForm β β) (extForm β n) x (split₂ Ω n y) := by
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul ab w =>
    induction ab using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, TensorProduct.add_tmul, LinearMap.add_apply, ha, hb]
    | tmul a b =>
      change extForm β (n + 2) (create Ω (n + 1) (a ⊗ₜ create Ω n (b ⊗ₜ w))) y = _
      rw [create_adjoint]
      change _ = tForm (tForm β β) (extForm β n) ((a ⊗ₜ b) ⊗ₜ w)
        ((TensorProduct.assoc ℂ Ω Ω _).symm ((split Ω n).lTensor Ω (split Ω (n + 1) y)))
      generalize split Ω (n + 1) y = t
      induction t using TensorProduct.inductionOn with
      | add c d hc hd => simp only [map_add, hc, hd]
      | tmul a' z =>
        rw [tForm_tmul, create_adjoint, LinearMap.lTensor_tmul]
        generalize split Ω n z = t'
        induction t' using TensorProduct.inductionOn with
        | add c d hc hd => simp only [map_add, TensorProduct.tmul_add, hc, hd, mul_add]
        | tmul b' z' => rw [tForm_tmul, TensorProduct.assoc_symm_tmul, tForm_tmul, tForm_tmul]; ring

variable {P : C → Type*} [∀ x, Fintype (P x)] [∀ x, DecidableEq (P x)] [Fintype (Σ x, P x)]
variable {φ : X S.o →ₗ[ℂ] ℂ}

/-- **Pairs: `c = ν ∑ M_K d`**, for orthonormal conventions of `n` and `n + 2` electrons. -/
theorem pair_adjoint (hφ : S.IsUnit₀ φ) {β : Bil Ω} {K : Decomp (ρ.tprod ρ) τ P} {MK : ∀ π, Matrix (P π) (P π) ℝ}
    (hK : S.IsGram φ (tForm β β) K MK) {D₀ : Decomp (extCor hg ρ n) τ R} {D : Decomp (extCor hg ρ (n + 2)) τ R'}
    (h₀ : S.IsGram φ (extForm β n) D₀ fun _ => 1) (h : S.IsGram φ (extForm β (n + 2)) D fun _ => 1) {π z₀ z : C}
    (q : L π z₀ z) {N : ∀ J, Matrix (L π z₀ J) (L π z₀ J) ℝ}
    (hN : S.IsGram φ (tForm (S.bil φ π) (S.bil φ z₀)) (S.coup π z₀) N) {c : P π → Matrix (R' z) (R z₀) ℝ}
    {d : P π → Matrix (R z₀) (R' z) ℝ} (hc : ∀ a, S.IsCreate₂ K D₀ D a z₀ z q (c a))
    (hd : ∀ a, S.IsSplit₂' K D₀ D a z₀ z q (d a)) (a : P π) (r : R z₀) (s : R' z) :
    c a s r = N z q q * ∑ a', MK π a a' * d a' r s := by
  obtain ⟨u, w, hne⟩ : ∃ u w, S.bil φ z u w ≠ 0 := by
    by_contra! h
    exact S.form_ne z fun x w => hφ.2 _ (h x w)
  have hR : ∀ (x : X π ⊗[ℂ] X z₀) (y : (Ω ⊗[ℂ] Ω) ⊗[ℂ] ⋀[ℂ]^n Ω),
      tForm (tForm β β) (extForm β n) (TensorProduct.map (K.b π a) (D₀.b z₀ r) x) y
        = ∑ a', (MK π a a' : ℂ) * tForm (S.bil φ π) (S.bil φ z₀) x (TensorProduct.map (K.a π a') (D₀.a z₀ r) y) := by
    intro x y
    induction x using TensorProduct.inductionOn with
    | add x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz, mul_add, Finset.sum_add_distrib]
    | tmul v u =>
      induction y using TensorProduct.inductionOn with
      | add x z hx hz => simp only [map_add, hx, hz, mul_add, Finset.sum_add_distrib]
      | tmul p' z' =>
        simp only [map_tmul, tForm_tmul, S.gram_right hK, S.gram_right h₀, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_eq_single r (fun t' _ ht => Finset.sum_eq_zero fun i _ => by
          rw [Matrix.one_apply_ne (Ne.symm ht)]; simp) (by simp)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.one_apply_eq]; push_cast; ring
  have key := create₂_adjoint β n (TensorProduct.map (K.b π a) (D₀.b z₀ r) ((S.coup π z₀).b z q u)) (D.b z s w)
  rw [S.gram_left h, hR] at key
  simp only [(hc a).apply, (S.coup π z₀).orth, S.gram_right hN, S.sum_label q, hd _ _ _, map_smul,
    LinearMap.smul_apply, smul_eq_mul, ite_true] at key
  rw [Finset.sum_eq_single s (fun t' _ ht => by rw [Matrix.one_apply_ne ht]; simp) (by simp),
    Matrix.one_apply_eq] at key
  have e2 : (c a s r : ℂ) * S.bil φ z u w = ((N z q q * ∑ a', MK π a a' * d a' r s : ℝ) : ℂ) * S.bil φ z u w := by
    rw [Complex.ofReal_one, one_mul] at key
    rw [key]
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a' _ => by ring
  exact_mod_cast mul_right_cancel₀ hne e2

/-- **The two-body element in orthonormal conventions of `n`, `n + 2` electrons**, pairs with a diagonal Gram matrix
`νK` (as `pairDecomp`): `∑ G c c / (ν νK)`, with `c` the coefficients of `create₂` (values: `create₂_value`). -/
theorem two_body_orth (hφ : S.IsUnit₀ φ) (hp : ∀ x, S.NuPos φ x) {β : Bil Ω} {K : Decomp (ρ.tprod ρ) τ P}
    {νK : ∀ π, P π → ℝ} (hνK : ∀ π a, νK π a ≠ 0) (hK : S.IsGram φ (tForm β β) K fun π => Matrix.diagonal (νK π))
    {D₀ : Decomp (extCor hg ρ n) τ R} {D : Decomp (extCor hg ρ (n + 2)) τ R'}
    (h₀ : S.IsGram φ (extForm β n) D₀ fun _ => 1) (h : S.IsGram φ (extForm β (n + 2)) D fun _ => 1)
    {g : Ω ⊗[ℂ] Ω →ₗ[ℂ] Ω ⊗[ℂ] Ω} (hg' : Comm (ρ.tprod ρ) (ρ.tprod ρ) g) {Gm : ∀ π, Matrix (P π) (P π) ℝ}
    (hG : IsPairMat K g Gm) {N : ∀ x y J, Matrix (L x y J) (L x y J) ℝ}
    (hN : ∀ x y, S.IsGram φ (tForm (S.bil φ x) (S.bil φ y)) (S.coup x y) (N x y)) {z : C}
    {c : ∀ π, P π → ∀ z₀, L π z₀ z → Matrix (R' z) (R z₀) ℝ} (hc : ∀ π a z₀ p, S.IsCreate₂ K D₀ D a z₀ z p (c π a z₀ p))
    (t s : R' z) (w : X z) :
    D.a z t (twoBody n g (D.b z s w)) = ((∑ i : Σ π, P π, ∑ b, Gm i.1 i.2 b * ∑ m : Σ x, R x, ∑ p : L i.1 m.1 z,
      c i.1 i.2 m.1 p t m.2 * c i.1 b m.1 p s m.2 / (N i.1 m.1 z p p * νK i.1 b) : ℝ) : ℂ) • w := by
  choose d hd using fun π (a : P π) z₀ (p : L π z₀ z) => S.exists_split₂' K D₀ D a z₀ z p
  rw [S.two_body_element hg' hG hc hd t s w]
  refine congrArg (fun r : ℝ => (r : ℂ) • w) (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ =>
    congrArg _ (Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun p _ => ?_))
  have e := S.pair_adjoint hφ hK h₀ h p (hN i.1 m.1) (fun a => hc i.1 a m.1 p) (fun a => hd i.1 a m.1 p) b m.2 s
  rw [Finset.sum_eq_single b (fun a' _ ha => by rw [Matrix.diagonal_apply_ne _ (Ne.symm ha), zero_mul]) (by simp),
    Matrix.diagonal_apply_eq] at e
  have h1 := (hp i.1 m.1 _ (hN i.1 m.1) z p).ne'
  rw [e]
  field_simp [hνK i.1 b]

omit [DecidableEq C] in
lemma pf_ii {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F] (β : Bil E) (γ : Bil F) :
    (∀ u w, prodForm β γ (LinearMap.inl ℂ E F u) (LinearMap.inl ℂ E F w) = β u w) ∧
    (∀ u w, prodForm β γ (LinearMap.inl ℂ E F u) (LinearMap.inr ℂ E F w) = 0) ∧
    (∀ u w, prodForm β γ (LinearMap.inr ℂ E F u) (LinearMap.inl ℂ E F w) = 0) ∧
    (∀ u w, prodForm β γ (LinearMap.inr ℂ E F u) (LinearMap.inr ℂ E F w) = γ u w) :=
  ⟨fun u w => by simp [prodForm_apply], fun u w => by simp [prodForm_apply], fun u w => by simp [prodForm_apply],
    fun u w => by simp [prodForm_apply]⟩

/-- The orbitals of two shells are orthonormal. -/
theorem orb_gram {e₁ e₂ : C} : S.IsGram φ (prodForm (S.bil φ e₁) (S.bil φ e₂))
    (orbDecomp (τ := τ) e₁ e₂) fun _ => 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := pf_ii (S.bil φ e₁) (S.bil φ e₂)
  refine ⟨?_, ?_⟩
  · rintro x ⟨b, j, rfl⟩ ⟨b', j', h'⟩ u w
    obtain rfl : j = j' := Subsingleton.elim _ _
    cases b <;> cases b'
    · exact (h1 u w).trans (by simp; rfl)
    · change e₂ = e₁ at h'
      subst h'
      exact (h2 u w).trans (by simp)
    · change e₁ = e₂ at h'
      subst h'
      exact (h3 u w).trans (by simp)
    · exact (h4 u w).trans (by simp; rfl)
  · rintro x x' hx ⟨b, j, rfl⟩ ⟨b', j', rfl⟩ u w
    cases b <;> cases b'
    · exact absurd rfl hx
    · exact h2 u w
    · exact h3 u w
    · exact absurd rfl hx

end Sys
