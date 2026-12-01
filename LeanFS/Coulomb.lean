import LeanFS.SeniorityConv

/-!
# The Coulomb interaction, angular part

`1/r₁₂ = ∑ₖ Rᵏ Cᵏ(1)·Cᵏ(2)`: the radial integrals `Rᵏ` are numbers given from outside, the angular part is the scalar
product of two tensor operators of rank `k`, `t₁ : X k ⊗ X c → X a`, `t₂ : X k ⊗ X d → X b`.
* `Ωk`, `sp` : the invariant of `k ⊗ k`, and the scalar product `t₁ · t₂ : X c ⊗ X d → X a ⊗ X b`. `comm_sp`.
* `IsRecY`, `exists_recY` : its matrix between the pair couplings, for `t = coup.a`, is a real number `Y`.
* `pair_sp` : **for `tᵢ = rᵢ coup.a` (Wigner–Eckart), the matrix is `r₁ r₂ Y`**. With `two_body_orth` this gives the
  two-body element of `∑ₖ Rᵏ t₁ᵏ · t₂ᵏ`; for one shell `jⁿ` see `CoulombShell.coulomb_shell`, `coulomb_shell_sixj`.
* `yVal`, `recY_value` : `Y` of SU(2) as a finite sum. Its relation to the 6j symbol (proved in `YSixJ.yVal_sixj`) is
  checked numerically in
  `check_6j.py`: `Y = (-1)^((k+a+d+π)/2) √((a+1)(b+1)/(k+1)) {a b π; d c k} μ μ / (μ μ μ)`.
-/

open TensorProduct exteriorPower Corep

namespace Sys

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} [DecidableEq C] {X : C → Type*}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {L : C → C → C → Type*} [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)]
variable [∀ x y, Fintype (Σ z, L x y z)] (S : Sys τ L)

/-- The invariant of `k ⊗ k`, from an invariant vector `u₀` of the trivial channel. -/
noncomputable def Ωk (u₀ : X S.o) (k : C) : X k ⊗[ℂ] X k := (S.coup k k).b S.o (S.lab0 k) u₀

/-- **The scalar product of two tensor operators of rank `k`.** -/
noncomputable def sp (u₀ : X S.o) {k a b c d : C} (t₁ : X k ⊗[ℂ] X c →ₗ[ℂ] X a) (t₂ : X k ⊗[ℂ] X d →ₗ[ℂ] X b) :
    X c ⊗[ℂ] X d →ₗ[ℂ] X a ⊗[ℂ] X b :=
  TensorProduct.map t₁ t₂ ∘ₗ (TensorProduct.tensorTensorTensorComm ℂ _ _ _ _).toLinearMap ∘ₗ
    TensorProduct.mk ℂ _ _ (S.Ωk u₀ k)

lemma sp_tmul (u₀ : X S.o) {k a b c d : C} (t₁ : X k ⊗[ℂ] X c →ₗ[ℂ] X a) (t₂ : X k ⊗[ℂ] X d →ₗ[ℂ] X b) (t) :
    S.sp u₀ t₁ t₂ t = TensorProduct.map t₁ t₂ (TensorProduct.tensorTensorTensorComm ℂ _ _ _ _ (S.Ωk u₀ k ⊗ₜ t)) := rfl

theorem comm_sp {u₀ : X S.o} (hu : ∀ g, (τ S.o).op g u₀ = u₀) {k a b c d : C} {t₁ : X k ⊗[ℂ] X c →ₗ[ℂ] X a}
    {t₂ : X k ⊗[ℂ] X d →ₗ[ℂ] X b} (h₁ : Comm ((τ k).tprod (τ c)) (τ a) t₁) (h₂ : Comm ((τ k).tprod (τ d)) (τ b) t₂) :
    Comm ((τ c).tprod (τ d)) ((τ a).tprod (τ b)) (S.sp u₀ t₁ t₂) := by
  have hΩ : ∀ g, ((τ k).tprod (τ k)).op g (S.Ωk u₀ k) = S.Ωk u₀ k := fun g => by
    rw [Ωk, ← (S.coup k k).hb, hu]
  refine Comm.comp (comm_map h₁ h₂) (Comm.comp (comm_four _ _ _ _) fun g t => ?_)
  change S.Ωk u₀ k ⊗ₜ _ = (((τ k).tprod (τ k)).tprod ((τ c).tprod (τ d))).op g (S.Ωk u₀ k ⊗ₜ t)
  rw [tprod_tmul, hΩ]

/-- `Y`: the scalar product of the couplings, between the pair couplings. -/
def IsRecY (u₀ : X S.o) {k a b c d π : C} (p₁ : L k c a) (p₂ : L k d b) (q : L c d π) (p : L a b π) (y : ℝ) : Prop :=
  ∀ v, (S.coup a b).a π p (S.sp u₀ ((S.coup k c).a a p₁) ((S.coup k d).a b p₂) ((S.coup c d).b π q v)) = (y : ℂ) • v

theorem exists_recY {u₀ : X S.o} (hu : ∀ g, (τ S.o).op g u₀ = u₀) {k a b c d π : C} (p₁ : L k c a) (p₂ : L k d b)
    (q : L c d π) (p : L a b π) : ∃ y, S.IsRecY u₀ p₁ p₂ q p y :=
  S.real (Comm.comp ((S.coup a b).ha π p) (Comm.comp (S.comm_sp hu ((S.coup k c).ha a p₁) ((S.coup k d).ha b p₂))
    ((S.coup c d).hb π q)))

/-- **The pair matrix of `t₁ · t₂`** for `tᵢ = rᵢ coup.a`: `r₁ r₂ Y`. -/
theorem pair_sp {u₀ : X S.o} {k a b c d π : C} {p₁ : L k c a} {p₂ : L k d b} {q : L c d π} {p : L a b π} {y : ℝ}
    (hy : S.IsRecY u₀ p₁ p₂ q p y) {t₁ : X k ⊗[ℂ] X c →ₗ[ℂ] X a} {t₂ : X k ⊗[ℂ] X d →ₗ[ℂ] X b} {r₁ r₂ : ℝ}
    (h₁ : ∀ w, t₁ w = (r₁ : ℂ) • (S.coup k c).a a p₁ w) (h₂ : ∀ w, t₂ w = (r₂ : ℂ) • (S.coup k d).a b p₂ w) (v : X π) :
    (S.coup a b).a π p (S.sp u₀ t₁ t₂ ((S.coup c d).b π q v)) = ((r₁ * r₂ * y : ℝ) : ℂ) • v := by
  have e : t₁ = (r₁ : ℂ) • (S.coup k c).a a p₁ := LinearMap.ext h₁
  have e' : t₂ = (r₂ : ℂ) • (S.coup k d).a b p₂ := LinearMap.ext h₂
  have hs : S.sp u₀ t₁ t₂ = ((r₁ : ℂ) * r₂) • S.sp u₀ ((S.coup k c).a a p₁) ((S.coup k d).a b p₂) := by
    rw [e, e', sp, sp, TensorProduct.map_smul_left, TensorProduct.map_smul_right, smul_smul]
    rfl
  rw [hs, LinearMap.smul_apply, map_smul, hy, smul_smul]
  push_cast; ring_nf

end Sys

namespace Su2Corep

open Su2Coupling (racahV normK)

lemma co_a2 {n₁ n₂ N : ℕ} (p : Lab n₁ n₂ N) {q : ℕ} (hq : q ≤ N) (w₁ : V n₁) (w₂ : V n₂) :
    co q ((coup n₁ n₂).a N p (w₁ ⊗ₜ w₂)) = ∑ ε : Fin (n₁ + 1), ∑ ζ : Fin (n₂ + 1),
      co ε w₁ * (co ζ w₂ * ((racahV n₁ n₂ p.1 q (ε, ζ) / kn n₁ n₂ p.1 : ℚ) : ℂ)) := by
  conv_lhs => rw [mono_expand w₁]
  simp only [TensorProduct.sum_tmul, ← TensorProduct.smul_tmul', map_sum, map_smul, co_a' p hq, smul_eq_mul,
    Finset.mul_sum]
  rfl

lemma u₀_inv (g : Gr) : (spin 0).op g (mono 0 0) = mono 0 0 := by
  have h := co_spin g (mono 0 0)
  have h1 : co 0 (mono 0 0 : V 0) = 1 := by simp [co_mono]
  rw [h1, map_one] at h
  have h2 : co 0 ((spin 0).op g (mono 0 0) - mono 0 0) = 0 := by
    rw [map_sub, h, h1, sub_self]
  exact sub_eq_zero.mp (co_inj _ h2)

/-- The value of `Y`. -/
def yVal {k a b c d π : ℕ} (p₁ : Lab k c a) (p₂ : Lab k d b) (q : Lab c d π) (p : Lab a b π) : ℚ :=
  ∑ α : Fin (c + 1), ∑ β : Fin (d + 1), ∑ γ : Fin (k + 1), ∑ δ : Fin (k + 1), ∑ ε : Fin (a + 1), ∑ ζ : Fin (b + 1),
    kf c d q.1 * (racahV c d q.1 0 (α, β) * (c.choose α * d.choose β)) *
      (kf k k k * (racahV k k k 0 (γ, δ) * (k.choose γ * k.choose δ))) *
      ((racahV k c p₁.1 ε (γ, α) / kn k c p₁.1) * ((racahV k d p₂.1 ζ (δ, β) / kn k d p₂.1) *
        (racahV a b p.1 0 (ε, ζ) / kn a b p.1)))

/-- **`Y` of spins.** -/
theorem recY_value {k a b c d π : ℕ} {p₁ : Lab k c a} {p₂ : Lab k d b} {q : Lab c d π} {p : Lab a b π} {y : ℝ}
    (h : sysSU2.IsRecY (mono 0 0) p₁ p₂ q p y) : y = yVal p₁ p₂ q p := by
  have e1 := congrArg (co 0) (h (mono π 0))
  have h1 : co 0 (mono π 0 : V π) = 1 := by simp [co_mono]
  rw [map_smul, h1, smul_eq_mul, mul_one] at e1
  simp only [Sys.sp, LinearMap.comp_apply, TensorProduct.mk_apply, LinearEquiv.coe_coe] at e1
  have hΩ : sysSU2.Ωk (mono 0 0) k = (coup k k).b 0 (lab0 k) (mono 0 0) := rfl
  have hc : ∀ x y, sysSU2.coup x y = coup x y := fun _ _ => rfl
  rw [hΩ] at e1
  simp only [hc] at e1
  rw [b_top, b_top] at e1
  simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, TensorProduct.sum_tmul, TensorProduct.tmul_sum,
    map_sum, map_smul, TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.map_tmul, co_a2 p (Nat.zero_le _),
    smul_eq_mul] at e1
  simp only [co_coup p₁ (Nat.lt_succ_iff.mp (Fin.is_lt _)), co_coup p₂ (Nat.lt_succ_iff.mp (Fin.is_lt _))] at e1
  refine Complex.ofReal_injective ?_
  rw [Complex.ofReal_ratCast, ← e1, yVal]
  simp only [kn, lab0]
  push_cast
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun γ _ =>
    Finset.sum_congr rfl fun δ _ => Finset.sum_congr rfl fun ε _ => Finset.sum_congr rfl fun ζ _ => ?_
  ring

theorem isRecY {k a b c d π : ℕ} (p₁ : Lab k c a) (p₂ : Lab k d b) (q : Lab c d π) (p : Lab a b π) :
    sysSU2.IsRecY (mono 0 0) p₁ p₂ q p (yVal p₁ p₂ q p) := by
  obtain ⟨y, h⟩ := sysSU2.exists_recY u₀_inv p₁ p₂ q p
  exact recY_value h ▸ h

end Su2Corep
