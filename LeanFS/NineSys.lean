import LeanFS.NineGamma
import LeanFS.SixJClosed

/-!
# The 9-Γ through recoupling numbers (stage B2)

* `Sys.IsSwap` : the exchange of a coupling, `a_(y x) ∘ comm ∘ b_(x y) = s`; `exists_swap`.
* `swap_value` : **for SU(2), `s = (-1)^p`**, `p` the label of `x ⊗ y → z` (Condon–Shortley, `racahV_swap0`).
-/

open TensorProduct Corep

namespace Sys

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} [DecidableEq C] {X : C → Type*}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {L : C → C → C → Type*} [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)]
variable [∀ x y, Fintype (Σ z, L x y z)] (S : Sys τ L)

/-- **The exchange of a coupling**: `x, y → z` against `y, x → z`. -/
def IsSwap {x y z : C} (p : L x y z) (q : L y x z) (s : ℝ) : Prop :=
  ∀ v, (S.coup y x).a z q (TensorProduct.comm ℂ (X x) (X y) ((S.coup x y).b z p v)) = (s : ℂ) • v

theorem exists_swap {x y z : C} (p : L x y z) (q : L y x z) : ∃ s, S.IsSwap p q s :=
  S.real (Comm.comp ((S.coup y x).ha z q) (Comm.comp (comm_tcomm (τ x) (τ y)) ((S.coup x y).hb z p)))

/-- The exchange as a multiple of the coupling. -/
lemma swap_coup {x y z : C} (p : L x y z) (q : L y x z) {s : ℝ} (h : S.IsSwap p q s) (w : X x ⊗[ℂ] X y) :
    (S.coup y x).a z q (TensorProduct.comm ℂ (X x) (X y) w) = (s : ℂ) • (S.coup x y).a z p w := by
  obtain ⟨c, hc⟩ := S.coup_unique p ((S.coup y x).a z q ∘ₗ (TensorProduct.comm ℂ (X x) (X y)).toLinearMap)
    (Comm.comp ((S.coup y x).ha z q) (comm_tcomm (τ x) (τ y)))
  have hcs : (c : ℂ) = s := by
    obtain ⟨v, hv⟩ := S.exists_v z
    have e := hc ((S.coup x y).b z p v)
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, h, (S.coup x y).orth, ite_eq_left rfl] at e
    exact (smul_left_injective ℂ hv e).symm
  rw [show (S.coup y x).a z q (TensorProduct.comm ℂ (X x) (X y) w) =
    ((S.coup y x).a z q ∘ₗ (TensorProduct.comm ℂ (X x) (X y)).toLinearMap) w from rfl, hc, hcs]

end Sys

namespace RacahGeneral

open Su2Corep Su2Coupling

/-- **For SU(2) the exchange is `(-1)^p`.** -/
theorem swap_value {x y z : ℕ} (p : Lab x y z) (q : Lab y x z) {s : ℝ} (h : sysSU2.IsSwap p q s) :
    s = (-1) ^ (p.1 : ℕ) := by
  obtain ⟨h₁, h₂, -⟩ := lab_le p
  have hq : (q.1 : ℕ) = p.1 := by have := lab_le q; have := p.2; have := q.2; simp [chan] at *; omega
  have hpz : 0 ≤ z := Nat.zero_le _
  have key := sysSU2.swap_coup p q h (mono x ⟨p.1, by omega⟩ ⊗ₜ mono y 0)
  have e := congrArg (co 0) key
  rw [TensorProduct.comm_tmul, map_smul, smul_eq_mul] at e
  change co 0 ((coup y x).a z q (mono y 0 ⊗ₜ mono x ⟨p.1, by omega⟩)) =
    (s : ℂ) * co 0 ((coup x y).a z p (mono x ⟨p.1, by omega⟩ ⊗ₜ mono y 0)) at e
  rw [co_coup q hpz, co_coup p hpz, hq] at e
  have hsw := racahV_swap0 (n₁ := x) (n₂ := y) h₁ h₂ ⟨p.1, by omega⟩ 0
  have hfac : ((p.1 : ℕ).factorial * (x - p.1).factorial * (y - p.1).factorial : ℕ) ≠ 0 :=
    (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)).ne'
  have hne : racahV x y p.1 0 (⟨p.1, by omega⟩, 0) ≠ 0 := by
    rw [racahV_top h₁ h₂ _ (by simp)]
    have h1 : (0 : ℚ) < fa x p.1 := by unfold fa; positivity
    have h2 : (0 : ℚ) < fa y (0 : Fin (y + 1)) := by unfold fa; positivity
    have h3 : (0 : ℚ) < ((p.1 : ℕ).choose p.1 : ℕ) := by exact_mod_cast Nat.choose_pos le_rfl
    refine div_ne_zero (mul_ne_zero (mul_ne_zero h1.ne' h2.ne') (mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_)) ?_
    · simp
    · exact_mod_cast hfac
  have hK : ((kf x y p.1 : ℚ) : ℂ) * ((normK x y p.1 : ℚ) : ℂ) ≠ 0 := by
    exact mul_ne_zero (by exact_mod_cast (kf_pos x y p.1).ne') (by exact_mod_cast (normK_pos x y p.1).ne')
  rw [kf_comm y x, normK_comm y x] at e
  push_cast at e
  rw [mul_div_assoc'] at e
  have e' := (div_left_inj₀ hK).mp e
  have hswC : ((racahV x y p.1 0 (⟨p.1, by omega⟩, 0) : ℚ) : ℂ) =
      (-1) ^ (p.1 : ℕ) * ((racahV y x p.1 0 (0, ⟨p.1, by omega⟩) : ℚ) : ℂ) := by
    rw [hsw]; push_cast; ring
  have hne' : ((racahV y x p.1 0 (0, ⟨p.1, by omega⟩) : ℚ) : ℂ) ≠ 0 := by
    intro h0
    apply hne
    rw [hsw]
    have : racahV y x p.1 0 (0, ⟨p.1, by omega⟩) = 0 := by exact_mod_cast h0
    rw [this, mul_zero]
  have e2 : ((racahV y x p.1 0 (0, ⟨p.1, by omega⟩) : ℚ) : ℂ) * 1 =
      ((racahV y x p.1 0 (0, ⟨p.1, by omega⟩) : ℚ) : ℂ) * ((s : ℂ) * (-1) ^ (p.1 : ℕ)) := by
    rw [mul_one]; conv_lhs => rw [e']
    rw [hswC]; ring
  have h1 := mul_left_cancel₀ hne' e2
  have hs : (s : ℂ) = (-1) ^ (p.1 : ℕ) := by
    have hc : ((-1 : ℂ) ^ (p.1 : ℕ)) * (-1) ^ (p.1 : ℕ) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    calc (s : ℂ) = (s : ℂ) * ((-1) ^ (p.1 : ℕ) * (-1) ^ (p.1 : ℕ)) := by rw [hc, mul_one]
      _ = (-1) ^ (p.1 : ℕ) := by rw [← mul_assoc, ← h1, one_mul]
  exact_mod_cast hs

end RacahGeneral
