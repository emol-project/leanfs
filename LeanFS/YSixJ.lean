import LeanFS.WSixJ
import LeanFS.Coulomb

/-!
# `Y` is a 6j symbol

* `Sys.b_unique` : an invariant map `X z → X x ⊗ X y` is a real multiple of the coupling `b` (Schur).
* `Sys.cross` : the first leg of the invariant `Ω` of `k ⊗ k` bent into `t : X k ⊗ X c → X a`,
  `c ↦ ∑ t(k₁ ⊗ c) ⊗ k₂ : X c → X a ⊗ X k`; it is invariant (`comm_cross`), so `λ b_r` (`exists_cross`).
* `Sys.recY_recW` : **`Y = λ W`**, any group with time reversal: the scalar product of the couplings is the crossing
  number times the `W` of `a, (k, d → b) → π` against `(a, k → c), d → π`.
* `lamY_eq` : the value of `λ` for spins, from one component; `sixj_swap23`, `sixj_flip23` : symmetries of the 6j.
* `yVal_sixj` : `Y = (-1)^((k+a+d+π)/2) √((a+1)(b+1)/(k+1)) {a b π; d c k} μ(c,d;π) μ(k,k;0) / (μ(k,c;a) μ(k,d;b)
  μ(a,b;π))`,
  the formula checked numerically in `check_6j.py`.
-/

open TensorProduct exteriorPower Corep

namespace Sys

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} [DecidableEq C] {X : C → Type*}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {L : C → C → C → Type*} [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)]
variable [∀ x y, Fintype (Σ z, L x y z)] (S : Sys τ L)

/-- **An invariant map into a product is a real multiple of the coupling**, by Schur. -/
theorem b_unique {x y z : C} (r : L x y z) (f : X z →ₗ[ℂ] X x ⊗[ℂ] X y) (hf : Comm (τ z) ((τ x).tprod (τ y)) f) :
    ∃ c : ℝ, ∀ v, f v = (c : ℂ) • (S.coup x y).b z r v := by
  obtain ⟨c, hc⟩ := S.real (Comm.comp ((S.coup x y).ha z r) hf)
  refine ⟨c, fun v => ?_⟩
  rw [← (S.coup x y).complete (f v), sum_channel z _ fun i hi => ?_, Fintype.sum_eq_single r fun t h =>
    absurd (S.uniq t r) h]
  · change (S.coup x y).b z r (((S.coup x y).a z r ∘ₗ f) v) = _
    rw [hc, map_smul]
  · rcases schur (S.distinct.1 z) (S.distinct.1 i.1) _ (Comm.comp ((S.coup x y).ha i.1 i.2) hf) with h | h
    · change (S.coup x y).b i.1 i.2 (((S.coup x y).a i.1 i.2 ∘ₗ f) v) = 0
      rw [h, LinearMap.zero_apply, map_zero]
    · exact absurd h (S.distinct.2 z i.1 (Ne.symm hi) _ (Comm.comp ((S.coup x y).ha i.1 i.2) hf))

omit [DecidableEq C] [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)] [∀ x y, Fintype (Σ z, L x y z)] in
/-- `c ↦ ∑ t(k₁ ⊗ c) ⊗ k₂` for `Ω = ∑ k₁ ⊗ k₂`. -/
noncomputable def cross {k a c : C} (Ω : X k ⊗[ℂ] X k) (t : X k ⊗[ℂ] X c →ₗ[ℂ] X a) : X c →ₗ[ℂ] X a ⊗[ℂ] X k :=
  t.rTensor (X k) ∘ₗ (TensorProduct.assoc ℂ _ _ _).symm.toLinearMap ∘ₗ
    (TensorProduct.comm ℂ (X k) (X c)).toLinearMap.lTensor (X k) ∘ₗ (TensorProduct.assoc ℂ _ _ _).toLinearMap ∘ₗ
      TensorProduct.mk ℂ _ _ Ω

omit [DecidableEq C] [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)] [∀ x y, Fintype (Σ z, L x y z)] in
lemma cross_tmul {k a c : C} (u w : X k) (t : X k ⊗[ℂ] X c →ₗ[ℂ] X a) (v : X c) :
    cross (u ⊗ₜ w) t v = t (u ⊗ₜ v) ⊗ₜ w := rfl

omit [DecidableEq C] [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)] [∀ x y, Fintype (Σ z, L x y z)] in
lemma cross_add {k a c : C} (Ω Ω' : X k ⊗[ℂ] X k) (t : X k ⊗[ℂ] X c →ₗ[ℂ] X a) (v : X c) :
    cross (Ω + Ω') t v = cross Ω t v + cross Ω' t v := by
  simp only [cross, LinearMap.coe_comp, Function.comp_apply, map_add, LinearMap.add_apply, TensorProduct.mk_apply]

omit [DecidableEq C] [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)] [∀ x y, Fintype (Σ z, L x y z)] in
lemma cross_smul_sum {k a c : C} {ι κ : Type*} [Fintype ι] [Fintype κ] (r : ℂ) (f : ι → κ → ℂ) (u : ι → X k)
    (w : κ → X k) (t : X k ⊗[ℂ] X c →ₗ[ℂ] X a) (v : X c) :
    cross (r • ∑ i, ∑ j, f i j • (u i ⊗ₜ w j)) t v = r • ∑ i, ∑ j, f i j • (t (u i ⊗ₜ v) ⊗ₜ w j) := by
  simp only [cross, LinearMap.coe_comp, Function.comp_apply, map_smul, map_sum, LinearMap.smul_apply,
    LinearMap.sum_apply, TensorProduct.mk_apply, LinearEquiv.coe_coe, TensorProduct.assoc_tmul,
    LinearMap.lTensor_tmul, TensorProduct.comm_tmul, TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul]

omit [DecidableEq C] [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)] [∀ x y, Fintype (Σ z, L x y z)] in
/-- **The scalar product through the crossing**: `t₁ · t₂ = (1 ⊗ t₂) ∘ assoc ∘ (cross t₁ ⊗ 1)`. -/
lemma sp_cross {k a b c d : C} (Ω : X k ⊗[ℂ] X k) (t₁ : X k ⊗[ℂ] X c →ₗ[ℂ] X a) (t₂ : X k ⊗[ℂ] X d →ₗ[ℂ] X b)
    (x : X c ⊗[ℂ] X d) :
    TensorProduct.map t₁ t₂ (TensorProduct.tensorTensorTensorComm ℂ _ _ _ _ (Ω ⊗ₜ x)) =
      t₂.lTensor _ (TensorProduct.assoc ℂ _ _ _ ((cross Ω t₁).rTensor _ x)) := by
  induction x using TensorProduct.inductionOn with
  | add x x' h h' => simp only [tmul_add, map_add, h, h']
  | tmul v s =>
    rw [LinearMap.rTensor_tmul]
    induction Ω using TensorProduct.inductionOn with
    | add Ω Ω' h h' => rw [add_tmul, map_add, map_add, cross_add, add_tmul, map_add, map_add, h, h']
    | tmul u w =>
      rw [cross_tmul, TensorProduct.tensorTensorTensorComm_tmul, map_tmul, TensorProduct.assoc_tmul,
        LinearMap.lTensor_tmul]

omit [DecidableEq C] [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)] [∀ x y, Fintype (Σ z, L x y z)] in
lemma comm_swap {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F] (ρ : Cor anti E)
    (σ : Cor anti F) : Comm (ρ.tprod σ) (σ.tprod ρ) (TensorProduct.comm ℂ E F).toLinearMap :=
  comm_of_tmul fun g v w => by simp only [LinearEquiv.coe_coe, TensorProduct.comm_tmul, tprod_tmul]

omit [DecidableEq C] [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)] [∀ x y, Fintype (Σ z, L x y z)] in
lemma comm_cross {k a c : C} {Ω : X k ⊗[ℂ] X k} (hΩ : ∀ g, ((τ k).tprod (τ k)).op g Ω = Ω)
    {t : X k ⊗[ℂ] X c →ₗ[ℂ] X a} (ht : Comm ((τ k).tprod (τ c)) (τ a) t) :
    Comm (τ c) ((τ a).tprod (τ k)) (cross Ω t) := by
  refine Comm.comp (comm_rTensor _ ht) (Comm.comp (Comm.symm (comm_assoc _ _ _))
    (Comm.comp (comm_lTensor _ (comm_swap _ _)) (Comm.comp (comm_assoc _ _ _) fun g v => ?_)))
  change Ω ⊗ₜ (τ c).op g v = (((τ k).tprod (τ k)).tprod (τ c)).op g (Ω ⊗ₜ v)
  rw [tprod_tmul, hΩ]

/-- The crossing of a coupling is a real multiple `λ` of a coupling. -/
theorem exists_cross {u₀ : X S.o} (hu : ∀ g, (τ S.o).op g u₀ = u₀) {k a c : C} (p₁ : L k c a) (r : L a k c) :
    ∃ lam : ℝ, ∀ v, cross (S.Ωk u₀ k) ((S.coup k c).a a p₁) v = (lam : ℂ) • (S.coup a k).b c r v := by
  have hΩ : ∀ g, ((τ k).tprod (τ k)).op g (S.Ωk u₀ k) = S.Ωk u₀ k := fun g => by
    rw [Ωk, ← (S.coup k k).hb, hu]
  exact S.b_unique r _ (comm_cross hΩ ((S.coup k c).ha a p₁))

/-- **`Y = λ W`**: the scalar product of the couplings is the crossing number `λ` times the `W` of
`a, (k, d → b) → π` against `(a, k → c), d → π`. Any group, with time reversal. -/
theorem recY_recW {u₀ : X S.o} {k a b c d π : C} {p₁ : L k c a} {p₂ : L k d b} {q : L c d π} {p : L a b π}
    {r : L a k c} {lam y w : ℝ} (hc : ∀ v, cross (S.Ωk u₀ k) ((S.coup k c).a a p₁) v = (lam : ℂ) • (S.coup a k).b c r v)
    (hY : S.IsRecY u₀ p₁ p₂ q p y) (hW : S.IsRecW r p₂ p q w) : y = lam * w := by
  obtain ⟨v, hv⟩ := S.exists_v π
  have hW' : ∀ x, (S.coup a b).a π p (((S.coup k d).a b p₂).lTensor _
      (TensorProduct.assoc ℂ _ _ _ (((S.coup a k).b c r).rTensor _ x))) = (w : ℂ) • (S.coup c d).a π q x := by
    intro x
    induction x using TensorProduct.inductionOn with
    | add x x' h h' => simp only [map_add, h, h', smul_add]
    | tmul v' u' => rw [LinearMap.rTensor_tmul]; exact hW v' u'
  have hr : (cross (S.Ωk u₀ k) ((S.coup k c).a a p₁)).rTensor (X d) = (lam : ℂ) • ((S.coup a k).b c r).rTensor
      (X d) := by
    rw [← LinearMap.rTensor_smul]; congr 1; exact LinearMap.ext hc
  have e := hY v
  rw [sp_tmul, sp_cross, hr, LinearMap.smul_apply, map_smul, map_smul, map_smul, hW', (S.coup c d).orth,
    ite_eq_left rfl, smul_smul] at e
  have := smul_left_injective ℂ hv e
  exact_mod_cast this.symm

end Sys

namespace RacahGeneral

open Finset Su2Coupling Su2Corep

/-- The label of `a, k → c` for `p₁ : Lab k c a`. -/
def labCross {k a c : ℕ} (p₁ : Lab k c a) : Lab a k c :=
  ⟨⟨k - p₁.1, by have := lab_le p₁; exact Nat.lt_succ_of_le (le_min (by omega) (by omega))⟩,
    by have := lab_le p₁; simp only [chan]; omega⟩

/-- The crossing number of spins, from one component. -/
def lamY {k a c : ℕ} (p₁ : Lab k c a) : ℚ :=
  kf k k k * racahV k k k 0 (⟨p₁.1, by have := lab_le p₁; omega⟩, ⟨k - p₁.1, by omega⟩) *
      (k.choose p₁.1 * k.choose (k - p₁.1)) *
    (racahV k c p₁.1 0 (⟨p₁.1, by have := lab_le p₁; omega⟩, 0) / kn k c p₁.1) /
    (kf a k (k - p₁.1) * racahV a k (k - p₁.1) 0 (0, ⟨k - p₁.1, by omega⟩) * k.choose (k - p₁.1))

/-- The component `(i, j)` of a product. -/
noncomputable def co₂ {n₁ n₂ : ℕ} (i j : ℕ) : V n₁ ⊗[ℂ] V n₂ →ₗ[ℂ] ℂ :=
  LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map (co i) (co j)

lemma co₂_tmul {n₁ n₂ : ℕ} (i j : ℕ) (u : V n₁) (w : V n₂) : co₂ i j (u ⊗ₜ w) = co i u * co j w := by
  simp [co₂]

/-- **The crossing of spins**: `cross (a_p₁) = λ b`, `λ = lamY`. -/
theorem lamY_eq {k a c : ℕ} (p₁ : Lab k c a) (v : V c) :
    Sys.cross (X := fun n : ℕ => ↥(V n)) (sysSU2.Ωk (mono 0 0) k) ((coup k c).a a p₁) v = ((lamY p₁ : ℚ) : ℂ) •
        (coup a k).b c (labCross p₁) v := by
  obtain ⟨h1, h2, h3⟩ := lab_le p₁
  obtain ⟨lam, hl⟩ := sysSU2.exists_cross u₀_inv p₁ (labCross p₁)
  have hc : ∀ x y, sysSU2.coup x y = coup x y := fun _ _ => rfl
  simp only [hc] at hl
  suffices h : (lam : ℂ) = ((lamY p₁ : ℚ) : ℂ) by rw [hl, h]
  have hΩ : sysSU2.Ωk (mono 0 0) k = (coup k k).b 0 (lab0 k) (mono 0 0) := rfl
  have e := congrArg (co₂ 0 (k - p₁.1)) (hl (mono c 0))
  rw [hΩ, b_top, Sys.cross_smul_sum, b_top] at e
  simp only [map_smul, map_sum, co₂_tmul, co_mono, co_coup p₁ (Nat.zero_le _), smul_eq_mul] at e
  have hP : p₁.1.1 < k + 1 := by omega
  have hQ : k - p₁.1.1 < k + 1 := by omega
  have hz : ∀ (x : Fin (k + 1)) (y : Fin (k + 1)), x ≠ ⟨p₁.1, hP⟩ → racahV k c p₁.1 0 (x, 0) = 0 := fun x y hx =>
    racahV_off _ fun h => hx (Fin.ext (by simp at h; omega))
  rw [Finset.sum_eq_single (⟨p₁.1, hP⟩ : Fin (k + 1)) (fun x _ hx => Finset.sum_eq_zero fun y _ => by
      rw [hz x y hx]; simp) (by simp),
    Finset.sum_eq_single (⟨k - p₁.1, hQ⟩ : Fin (k + 1)) (fun y _ hy => by
      rw [ite_eq_right fun h => hy (Fin.ext h)]; simp) (by simp),
    Finset.sum_eq_single (0 : Fin (a + 1)) (fun x _ hx => Finset.sum_eq_zero fun y _ => by
      rw [ite_eq_right fun h => hx (Fin.ext (by simpa using h))]; simp) (by simp),
    Finset.sum_eq_single (⟨k - p₁.1, hQ⟩ : Fin (k + 1)) (fun y _ hy => by
      rw [ite_eq_right fun h => hy (Fin.ext h)]; simp) (by simp)] at e
  simp only [Fin.val_zero, ite_true, mul_one] at e
  have hd : (kf a k (k - p₁.1) * racahV a k (k - p₁.1) 0 (0, ⟨k - p₁.1, hQ⟩) * k.choose (k - p₁.1) : ℚ) ≠ 0 := by
    rw [racahV_top (by omega) (by omega) _ (by simp)]
    have := kf_pos a k (k - p₁.1)
    have : 0 < k.choose (k - p₁.1) := Nat.choose_pos (by omega)
    simp only [fa, Fin.val_zero, pow_zero, Nat.choose_zero_right]
    positivity
  rw [lamY, Rat.cast_div, eq_div_iff (by exact_mod_cast hd)]
  have e1 : ((lab0 k).1 : ℕ) = k := rfl
  have e2 : ((labCross p₁).1 : ℕ) = k - p₁.1 := rfl
  simp only [e1, e2, Nat.choose_zero_right] at e
  simp only [kn]
  push_cast at e ⊢
  linear_combination -e

/-- `λ ≥ 0` and `λ² (c+1)(k+1) μ(a,k;c)² μ(k,c;a)² = (a+1) μ(k,k;0)²`, without square roots. -/
lemma lamY_facts {k a c : ℕ} (p₁ : Lab k c a) : 0 ≤ lamY p₁ ∧
    lamY p₁ ^ 2 * ((c + 1 : ℕ) * (k + 1 : ℕ)) * ((kf a k (k - p₁.1) ^ 2 * normK a k (k - p₁.1)) *
      (kf k c p₁.1 ^ 2 * normK k c p₁.1)) = (a + 1 : ℕ) * (kf k k k ^ 2 * normK k k k) := by
  obtain ⟨h1, h2, h3⟩ := lab_le p₁
  rw [lamY, racahV_top le_rfl le_rfl _ (by simp; omega), racahV_top h1 h2 _ (by simp),
    racahV_top (by omega) (by omega) _ (by simp)]
  simp only [fa, kn, kf, normK, Fin.val_zero, pow_zero, Nat.choose_zero_right, Nat.choose_self]
  rw [show k + k - 2 * k = 0 by omega, show k - k = 0 by omega, show k - (k - (p₁.1 : ℕ)) = p₁.1 by omega,
    show a - (k - (p₁.1 : ℕ)) = c - p₁.1 by omega, show a + k - 2 * (k - (p₁.1 : ℕ)) = c by omega,
    show k + c - 2 * (p₁.1 : ℕ) = a by omega, show k + k - k + 1 = k + 1 by omega,
    show a + k - (k - (p₁.1 : ℕ)) + 1 = k + c - p₁.1 + 1 by omega, show c - 0 = c by omega, show a - 0 = a by omega]
  have hc : (k.choose (k - p₁.1) : ℚ) = k.choose p₁.1 := by rw [Nat.choose_symm h1]
  rw [hc, Nat.cast_choose ℚ h1, Nat.factorial_succ k]
  rcases Nat.even_or_odd (p₁.1 : ℕ) with he | ho
  · simp only [he.neg_one_pow, one_mul]
    constructor
    · positivity
    · push_cast; field_simp; ring
  · simp only [ho.neg_one_pow]
    constructor
    · ring_nf
      positivity
    · push_cast; field_simp; ring

/-- `λ √(c+1) μ(a,k;c) μ(k,c;a) √(k+1) = √(a+1) μ(k,k;0)`. -/
lemma lamY_val {k a c : ℕ} (p₁ : Lab k c a) :
    (lamY p₁ : ℝ) * √((c + 1 : ℕ) : ℝ) * mu a k (k - p₁.1) * mu k c p₁.1 * √((k + 1 : ℕ) : ℝ) =
      √((a + 1 : ℕ) : ℝ) * mu k k k := by
  obtain ⟨h0, hsq⟩ := lamY_facts p₁
  have := mu_pos a k (k - p₁.1); have := mu_pos k c p₁.1; have := mu_pos k k k
  have h0' : (0 : ℝ) ≤ (lamY p₁ : ℝ) := by exact_mod_cast h0
  refine (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp ?_
  simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), mu_sq]
  have := congrArg (fun r : ℚ => (r : ℝ)) hsq
  push_cast at this ⊢
  linear_combination this

lemma racah6_ext (a b c d e f M : ℕ) (hM : (c + a + f + d) / 2 ≤ M) :
    racah6 a b c d e f = ∑ t ∈ range (M + 1),
      if (a + b + c) / 2 ≤ t ∧ (a + e + f) / 2 ≤ t ∧ (d + b + f) / 2 ≤ t ∧ (d + e + c) / 2 ≤ t ∧
          t ≤ (a + b + d + e) / 2 ∧ t ≤ (b + c + e + f) / 2 ∧ t ≤ (c + a + f + d) / 2 then
        (-1) ^ t * ((t + 1).factorial : ℚ) /
          ((t - (a + b + c) / 2).factorial * (t - (a + e + f) / 2).factorial * (t - (d + b + f) / 2).factorial *
            (t - (d + e + c) / 2).factorial * ((a + b + d + e) / 2 - t).factorial *
            ((b + c + e + f) / 2 - t).factorial * ((c + a + f + d) / 2 - t).factorial)
      else 0 := by
  rw [racah6, ← sum_range_eq_of_zero _ ((c + a + f + d) / 2) M
    (fun t ht => ite_eq_right fun h => absurd h.2.2.2.2.2.2 (by omega))
    (fun t ht => ite_eq_right fun h => absurd h.2.2.2.2.2.2 (by omega))]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  by_cases h : (a + b + c) / 2 ≤ t ∧ (a + e + f) / 2 ≤ t ∧ (d + b + f) / 2 ≤ t ∧ (d + e + c) / 2 ≤ t ∧
    t ≤ (a + b + d + e) / 2 ∧ t ≤ (b + c + e + f) / 2
  · rw [ite_eq_left h, ite_eq_left ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, ht⟩]
  · rw [ite_eq_right h, ite_eq_right fun h' => h ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2.1, h'.2.2.2.2.2.1⟩]

lemma tri_swap (x y z : ℕ) : tri x z y = tri x y z := by
  rw [tri, tri, show (z + y - x) / 2 = (y + z - x) / 2 by omega, show (x + z + y) / 2 = (x + y + z) / 2 by omega]
  ring

/-- Exchanging two columns of the 6j. -/
theorem sixj_swap23 (a b c d e f : ℕ) : sixj a c b d f e = sixj a b c d e f := by
  unfold sixj
  rw [tri_swap a b c, tri_swap a e f, tri_swap d e c, tri_swap d b f,
    racah6_ext a c b d f e (a + b + c + d + e + f) (by omega), racah6_ext a b c d e f (a + b + c + d + e + f)
        (by omega)]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [show (a + c + b) / 2 = (a + b + c) / 2 by omega, show (a + f + e) / 2 = (a + e + f) / 2 by omega,
      show (d + c + e) / 2 = (d + e + c) / 2 by omega, show (d + f + b) / 2 = (d + b + f) / 2 by omega,
      show (a + c + d + f) / 2 = (c + a + f + d) / 2 by omega, show (c + b + f + e) / 2 = (b + c + e + f) / 2 by omega,
      show (b + a + e + d) / 2 = (a + b + d + e) / 2 by omega]
    by_cases h : (a + b + c) / 2 ≤ t ∧ (a + e + f) / 2 ≤ t ∧ (d + e + c) / 2 ≤ t ∧ (d + b + f) / 2 ≤ t ∧
        t ≤ (c + a + f + d) / 2 ∧ t ≤ (b + c + e + f) / 2 ∧ t ≤ (a + b + d + e) / 2
    · rw [ite_eq_left h, ite_eq_left ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.1, h.2.2.2.2.2.2, h.2.2.2.2.2.1, h.2.2.2.2.1⟩]
      ring
    · rw [ite_eq_right h, ite_eq_right fun h' =>
        h ⟨h'.1, h'.2.1, h'.2.2.2.1, h'.2.2.1, h'.2.2.2.2.2.2, h'.2.2.2.2.2.1, h'.2.2.2.2.1⟩]
  · congr 2; ring

/-- Exchanging the upper and lower entries of two columns of the 6j. -/
theorem sixj_flip23 (a b c d e f : ℕ) : sixj a e f d b c = sixj a b c d e f := by
  unfold sixj
  rw [racah6_ext a e f d b c (a + b + c + d + e + f) (by omega), racah6_ext a b c d e f (a + b + c + d + e + f)
      (by omega)]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [show (a + e + d + b) / 2 = (a + b + d + e) / 2 by omega, show (e + f + b + c) / 2 =
        (b + c + e + f) / 2 by omega,
      show (f + a + c + d) / 2 = (c + a + f + d) / 2 by omega]
    by_cases h : (a + e + f) / 2 ≤ t ∧ (a + b + c) / 2 ≤ t ∧ (d + e + c) / 2 ≤ t ∧ (d + b + f) / 2 ≤ t ∧
        t ≤ (a + b + d + e) / 2 ∧ t ≤ (b + c + e + f) / 2 ∧ t ≤ (c + a + f + d) / 2
    · rw [ite_eq_left h, ite_eq_left ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, h.2.2.2.2⟩]
      ring
    · rw [ite_eq_right h, ite_eq_right fun h' => h ⟨h'.2.1, h'.1, h'.2.2.2.1, h'.2.2.1, h'.2.2.2.2⟩]
  · congr 2; ring

/-- **`Y` is a 6j symbol**, for all spins:
`Y = (-1)^((k+a+d+π)/2) √((a+1)(b+1)/(k+1)) {a b π; d c k} μ(c,d;π) μ(k,k;0) / (μ(k,c;a) μ(k,d;b) μ(a,b;π))`. -/
theorem yVal_sixj {k a b c d π : ℕ} (p₁ : Lab k c a) (p₂ : Lab k d b) (q : Lab c d π) (p : Lab a b π) :
    (yVal p₁ p₂ q p : ℝ) = (-1) ^ ((k + a + d + π) / 2) * √((((a + 1) * (b + 1) : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) *
      sixj a b π d c k * (mu c d q.1 * mu k k k / (mu k c p₁.1 * mu k d p₂.1 * mu a b p.1)) := by
  have hy := sysSU2.recY_recW (lam := (lamY p₁ : ℝ)) (fun v => by rw [Complex.ofReal_ratCast]; exact lamY_eq p₁ v)
    (isRecY p₁ p₂ q p) (isRecW (labCross p₁) p₂ p q)
  rw [hy, wVal_sixj, ← sixj_swap23, sixj_flip23, add_comm a k]
  have hl := lamY_val p₁
  change (lamY p₁ : ℝ) * √((c + 1 : ℕ) : ℝ) * mu a k (labCross p₁).1 * mu k c p₁.1 * √((k + 1 : ℕ) : ℝ) = _ at hl
  have := mu_pos a k (labCross p₁).1; have := mu_pos k c p₁.1; have := mu_pos k d p₂.1; have := mu_pos a b p.1
  have := mu_pos c d q.1
  have hk : (0 : ℝ) < √((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), Nat.cast_mul, Real.sqrt_div' _ (Nat.cast_nonneg _),
    Real.sqrt_mul (Nat.cast_nonneg _)]
  field_simp
  linear_combination sixj a b π d c k * hl

end RacahGeneral
