import LeanFS.RacahNorm
import LeanFS.HoleTop

/-!
# The recoupling number `κ` of SU(2)

* `ip_orth` : Racah's vectors of different `J` are orthogonal.
* `lam_coup` : the components of the coupling `coup` are scalar products with Racah's vectors.
* `kappa` : `κ = (-1)^(J + J₀ + q) (J₀! q!) / (J! p!)`, in doubled angular momenta, with
  `p = (m + J₀ - J)/2` and `q = (m + J - J₀)/2`.
-/

open Matrix TensorProduct Corep

namespace RacahGeneral

open Su2Coupling

variable {n₁ n₂ p : ℕ}

lemma ip_comm (u v : Idx n₁ n₂ → ℚ) : ip u v = ip v u := by
  rw [ip_eq, ip_eq]
  exact Finset.sum_congr rfl fun x _ => by ring

lemma E_zero (h₁ : p ≤ n₁) (h₂ : p ≤ n₂) : E n₁ n₂ *ᵥ racahV n₁ n₂ p 0 = 0 := by
  have e : racahV n₁ n₂ p 0
      = (1 / ((n₁ - p).factorial * (n₂ - p).factorial : ℕ) : ℚ) • hw n₁ n₂ p := by
    ext ⟨a, b⟩
    rw [racahV_eq h₁ h₂, Pi.smul_apply, smul_eq_mul, hw]
    by_cases h : (a : ℕ) + b = p
    · rw [ite_eq_left (by omega), ite_eq_left h, Y_zero h]
      push_cast
      rw [Nat.cast_choose ℚ (by omega : (a : ℕ) ≤ p), show p - (a : ℕ) = b by omega, fa, fa]
      field_simp
    · rw [ite_eq_right (by omega), ite_eq_right h, mul_zero]
  rw [e, mulVec_smul, E_hw n₁ n₂ p h₁ h₂, smul_zero]

/-- Lowering on the left is raising on the right. -/
lemma ip_step (h₁ : p ≤ n₁) (h₂ : p ≤ n₂) (q : ℕ) (v : Idx n₁ n₂ → ℚ) :
    ((q : ℚ) + 1) * ip (racahV n₁ n₂ p (q + 1)) v = ip (racahV n₁ n₂ p q) (E n₁ n₂ *ᵥ v) := by
  rw [ip_comm (racahV n₁ n₂ p q), E_adjoint, lower h₁ h₂, ip_comm v]
  simp only [ip, smul_dotProduct, smul_eq_mul]

/-- Different `J`, same `M`. -/
lemma ip_orth_lt (h₁ : p ≤ n₁) (h₂ : p ≤ n₂) (d : ℕ) (h₁' : p + (d + 1) ≤ n₁)
    (h₂' : p + (d + 1) ≤ n₂) (q : ℕ) :
    ip (racahV n₁ n₂ p (q + d + 1)) (racahV n₁ n₂ (p + (d + 1)) q) = 0 := by
  have hq : ((q + d : ℕ) : ℚ) + 1 ≠ 0 := by positivity
  refine (mul_eq_zero.mp ((ip_step h₁ h₂ _ _).trans ?_)).resolve_left hq
  induction q with
  | zero => rw [E_zero h₁' h₂', ip, mulVec_zero, dotProduct_zero]
  | succ q ih =>
    have h5 := (mul_eq_zero.mp ((ip_step h₁ h₂ _ _).trans (ih (by positivity)))).resolve_left
      (by positivity)
    rw [raise h₁' h₂', show q + 1 + d = q + d + 1 by ring]
    simp only [ip, mulVec_smul, dotProduct_smul, smul_eq_mul] at h5 ⊢
    rw [h5, mul_zero]

/-- **Racah's vectors of different `J` are orthogonal.** -/
theorem ip_orth {p p' : ℕ} (h : p ≠ p') (h₁ : p ≤ n₁) (h₂ : p ≤ n₂) (h₁' : p' ≤ n₁) (h₂' : p' ≤ n₂)
    (q q' : ℕ) : ip (racahV n₁ n₂ p q) (racahV n₁ n₂ p' q') = 0 := by
  by_cases hw : p + q = p' + q'
  · rcases lt_or_gt_of_ne h with hl | hl
    · obtain ⟨d, rfl⟩ : ∃ d, p' = p + (d + 1) := ⟨p' - p - 1, by omega⟩
      obtain rfl : q = q' + d + 1 := by omega
      exact ip_orth_lt h₁ h₂ d h₁' h₂' q'
    · obtain ⟨d, rfl⟩ : ∃ d, p = p' + (d + 1) := ⟨p - p' - 1, by omega⟩
      obtain rfl : q' = q + d + 1 := by omega
      rw [ip_comm]
      exact ip_orth_lt h₁' h₂' d h₁ h₂ q
  · rw [ip_eq]
    refine Finset.sum_eq_zero fun x _ => ?_
    simp only [racahV]
    split_ifs <;> first | omega | simp

end RacahGeneral

namespace Su2Corep

open Su2Coupling (racahV normK Idx)
open RacahGeneral (ip ip_eq ip_orth)

variable {n₁ n₂ : ℕ}

/-- The scalar product with a vector, on `V n₁ ⊗ V n₂`. -/
noncomputable def lam (r : Idx n₁ n₂ → ℚ) : V n₁ ⊗[ℂ] V n₂ →ₗ[ℂ] ℂ :=
  ∑ x : Idx n₁ n₂, (r x : ℂ) • (cf n₁ n₂ x.1 x.2 ∘ₗ incl₂ n₁ n₂)

/-- The coefficient of a monomial. -/
noncomputable def co {n : ℕ} (k : ℕ) : V n →ₗ[ℂ] ℂ :=
  MvPolynomial.lcoeff ℂ (ex (n - k) k) ∘ₗ (V n).subtype

lemma co_mono {n : ℕ} (k : ℕ) (j : Fin (n + 1)) : co k (mono n j) = if (j : ℕ) = k then 1 else 0 := by
  change (MvPolynomial.X 0 ^ (n - j) * MvPolynomial.X 1 ^ (j : ℕ) : P).coeff (ex (n - k) k) = _
  rw [coeff_xy]
  by_cases h : (j : ℕ) = k <;> simp [h]

lemma lam_mono (r : Idx n₁ n₂ → ℚ) (a : Fin (n₁ + 1)) (b : Fin (n₂ + 1)) :
    lam r (mono n₁ a ⊗ₜ mono n₂ b) = r (a, b) := by
  have e : ∀ x : Idx n₁ n₂, cf n₁ n₂ x.1 x.2 (incl₂ n₁ n₂ (mono n₁ a ⊗ₜ mono n₂ b))
      = if x = (a, b) then 1 else 0 := fun x => by
    change co (x.1 : ℕ) (mono n₁ a) * co (x.2 : ℕ) (mono n₂ b) = _
    rw [co_mono, co_mono]
    by_cases h1 : a = x.1 <;> by_cases h2 : b = x.2 <;>
      simp_all [Prod.ext_iff, Fin.ext_iff, eq_comm]
  simp [lam, e]

lemma lam_sum (r s : Idx n₁ n₂ → ℚ) : lam r (∑ a : Fin (n₁ + 1), ∑ b : Fin (n₂ + 1),
    (s (a, b) : ℂ) • (vk n₁ a ⊗ₜ[ℂ] vk n₂ b)) = (ip r s : ℚ) := by
  rw [ip_eq, Fintype.sum_prod_type, Rat.cast_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Rat.cast_sum, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, vk, vk, TensorProduct.smul_tmul_smul, map_smul, lam_mono, smul_eq_mul, smul_eq_mul]
  push_cast; ring

/-- The factor of `emb_racah`. -/
def kf (n₁ n₂ p : ℕ) : ℚ :=
  ((n₁ + n₂ - 2 * p).factorial * p.factorial : ℚ) / (n₁.factorial * n₂.factorial)

lemma lam_emb {p p' q : ℕ} (h₁ : p ≤ n₁) (h₂ : p ≤ n₂) (h₁' : p' ≤ n₁) (h₂' : p' ≤ n₂)
    (hq : q ≤ n₁ + n₂ - 2 * p) (y : V (n₁ + n₂ - 2 * p')) :
    lam (racahV n₁ n₂ p q) (emb n₁ n₂ p' _ y)
      = if p' = p then ((kf n₁ n₂ p * normK n₁ n₂ p : ℚ) : ℂ) * co q y else 0 := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (mono_span _ y)
  have e : ∀ j : Fin (n₁ + n₂ - 2 * p' + 1), lam (racahV n₁ n₂ p q) (emb n₁ n₂ p' _ (mono _ j))
      = if p' = p then ((kf n₁ n₂ p * normK n₁ n₂ p : ℚ) : ℂ) * co q (mono _ j) else 0 := fun j => by
    have hc : (((n₁ + n₂ - 2 * p').choose j : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    refine mul_left_cancel₀ hc ?_
    have h := congrArg (lam (racahV n₁ n₂ p q)) (emb_racah h₁' h₂' j)
    rw [vk, map_smul, map_smul, map_smul, lam_sum, smul_eq_mul, smul_eq_mul] at h
    rw [h, co_mono]
    by_cases hp : p' = p
    · subst hp
      rw [ite_eq_left rfl]
      by_cases hj : (j : ℕ) = q
      · subst hj
        rw [RacahGeneral.norm_ratio h₁ h₂ j hq, RacahGeneral.norm_zero h₁ h₂, ite_eq_left rfl, kf]
        push_cast; ring
      · have h0 : ip (racahV n₁ n₂ p' q) (racahV n₁ n₂ p' j) = 0 := by
          rw [ip_eq]
          exact Finset.sum_eq_zero fun x _ => by
            rw [Su2Coupling.racah_orth n₁ n₂ p' q j (fun h => hj h.symm) x, mul_zero]
        rw [h0, ite_eq_right hj]; simp
    · rw [ip_orth (Ne.symm hp) h₁ h₂ h₁' h₂', ite_eq_right hp]; simp
  simp only [map_sum, map_smul, e, smul_eq_mul]
  split_ifs with hp
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · simp

/-- **The components of the coupling are scalar products with Racah's vectors.** -/
theorem lam_coup {N : ℕ} (p : Lab n₁ n₂ N) {q : ℕ} (hq : q ≤ N) (x : V n₁ ⊗[ℂ] V n₂) :
    lam (racahV n₁ n₂ p.1 q) x
      = ((kf n₁ n₂ p.1 * normK n₁ n₂ p.1 : ℚ) : ℂ) * co q ((coup n₁ n₂).a N p x) := by
  obtain ⟨p, rfl⟩ := p
  have hp := p.2
  conv_lhs => rw [← (coup n₁ n₂).complete x]
  rw [map_sum, Finset.sum_eq_single (⟨chan n₁ n₂ p, ⟨p, rfl⟩⟩ : Σ N, Lab n₁ n₂ N)]
  · exact (lam_emb (by omega) (by omega) (by omega) (by omega) hq _).trans (ite_eq_left rfl)
  · rintro ⟨_, ⟨p', rfl⟩⟩ _ hne
    refine (lam_emb (by omega) (by omega) (by have := p'.2; omega) (by have := p'.2; omega) hq _).trans
      (ite_eq_right fun h => hne ?_)
    obtain rfl := Fin.ext h
    rfl
  · simp

/-! ### `κ` -/

lemma sum_top (n₁ n₂ p : ℕ) (h₁ : p ≤ n₁) (h₂ : p ≤ n₂) : racahV n₁ n₂ p 0 (⟨p, by omega⟩, 0)
    = (-1) ^ p * n₂.factorial / (n₂ - p).factorial := by
  simp only [racahV, Su2Coupling.racahSum]
  rw [ite_eq_left (by simp), Finset.sum_eq_single p]
  · rw [ite_eq_left (by simp; omega)]
    simp
    field_simp
  · intro z hz hne
    have := Finset.mem_range.mp hz
    rw [ite_eq_right (by simp; omega)]
  · simp

lemma sum_bot (p q t : ℕ) : racahV (p + q) (p + t) p (q + t) (⟨q, by omega⟩, Fin.last _)
    = (p + t).factorial / t.factorial := by
  simp only [racahV, Su2Coupling.racahSum]
  rw [ite_eq_left (by simp; ring), Finset.sum_eq_single 0]
  · rw [ite_eq_left (by simp)]
    simp
    field_simp
  · intro z hz hne
    rw [ite_eq_right (by simp; omega)]
  · simp

lemma co_coup {N : ℕ} (p : Lab n₁ n₂ N) {q : ℕ} (hq : q ≤ N) (a : Fin (n₁ + 1)) (b : Fin (n₂ + 1)) :
    co q ((coup n₁ n₂).a N p (mono n₁ a ⊗ₜ mono n₂ b))
      = ((racahV n₁ n₂ p.1 q (a, b) / (kf n₁ n₂ p.1 * normK n₁ n₂ p.1) : ℚ) : ℂ) := by
  have h := lam_coup p hq (mono n₁ a ⊗ₜ mono n₂ b)
  have h0 : kf n₁ n₂ p.1 * normK n₁ n₂ p.1 ≠ 0 := by unfold kf normK; positivity
  rw [lam_mono] at h
  rw [Rat.cast_div, eq_div_iff (Rat.cast_ne_zero.mpr h0), h, mul_comm]

/-- The invariant form, as in `Sys`. -/
noncomputable abbrev form (J : ℕ) : V J ⊗[ℂ] V J →ₗ[ℂ] V 0 := (coup J J).a 0 (lab0 J)

lemma form_val {J : ℕ} (a b : Fin (J + 1)) (h : (a : ℕ) = J ∨ (b : ℕ) = 0) :
    co 0 (form J (mono J a ⊗ₜ mono J b))
      = if (a : ℕ) = J ∧ (b : ℕ) = 0 then (-1) ^ J / ((J : ℂ) + 1) else 0 := by
  refine (co_coup (lab0 J) (Nat.zero_le _) a b).trans ?_
  change ((racahV J J J 0 (a, b) / (kf J J J * normK J J J) : ℚ) : ℂ) = _
  split_ifs with hab
  · rw [show a = ⟨J, by omega⟩ from Fin.ext hab.1, show b = 0 from Fin.ext hab.2]
    rw [sum_top J J J le_rfl le_rfl, kf, normK, show J + J - 2 * J = 0 by omega,
      show J + J - J + 1 = J + 1 by omega, Nat.factorial_succ]
    simp
    field_simp
    exact div_self (Nat.cast_ne_zero.mpr J.factorial_ne_zero)
  · have : racahV J J J 0 (a, b) = 0 := ite_eq_right (by simp; omega)
    rw [this]; simp

lemma form_left {J : ℕ} (z : V J) :
    co 0 (form J (z ⊗ₜ mono J 0)) = co J z * ((-1) ^ J / ((J : ℂ) + 1)) := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (mono_span _ z)
  simp only [TensorProduct.sum_tmul, ← TensorProduct.smul_tmul', map_sum, map_smul, co_mono, smul_eq_mul,
    form_val _ _ (Or.inr (Fin.val_zero _)), Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by by_cases h : (j : ℕ) = J <;> simp [h]

lemma form_right {J : ℕ} (z : V J) :
    co 0 (form J (mono J (Fin.last J) ⊗ₜ z)) = co 0 z * ((-1) ^ J / ((J : ℂ) + 1)) := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (mono_span _ z)
  simp only [TensorProduct.tmul_sum, TensorProduct.tmul_smul, map_sum, map_smul, co_mono, smul_eq_mul,
    form_val _ _ (Or.inl (Fin.val_last J)), Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by by_cases h : (j : ℕ) = 0 <;> simp [h]

lemma factor (p q t : ℕ) : kf (p + q) (p + t) p * normK (p + q) (p + t) p
    = (p + q + t + 1).factorial / (q.factorial * t.factorial * (q + t + 1)) := by
  rw [kf, normK, show p + q + (p + t) - 2 * p = q + t by omega, show p + q + (p + t) - p = p + q + t by omega,
    Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  push_cast
  field_simp

/-- **The value of `κ`**, for all spins. -/
theorem kappa {m J₀ J : ℕ} (p : Lab m J₀ J) (q : Lab m J J₀) {κ : ℝ}
    (hκ : ∀ v u w, form J ((coup m J₀).a J p (v ⊗ₜ u) ⊗ₜ w)
      = (κ : ℂ) • form J₀ (u ⊗ₜ (coup m J).a J₀ q (v ⊗ₜ w))) :
    κ = (-1) ^ (J + J₀ + q.1) * (J₀.factorial * (q.1 : ℕ).factorial) /
      (J.factorial * (p.1 : ℕ).factorial) := by
  obtain ⟨⟨p, hp⟩, hp'⟩ := p
  obtain ⟨⟨q, hq⟩, hq'⟩ := q
  simp only [chan] at hp' hq'
  obtain ⟨t, rfl⟩ : ∃ t, J₀ = p + t := ⟨J₀ - p, by omega⟩
  obtain rfl : J = q + t := by omega
  obtain rfl : m = p + q := by omega
  have e := congrArg (co 0) (hκ (mono _ ⟨q, by omega⟩) (mono _ (Fin.last _)) (mono _ 0))
  rw [form_left, map_smul, form_right, co_coup _ le_rfl, co_coup _ (Nat.zero_le _), sum_bot, factor] at e
  have e3 := factor q p t
  rw [Nat.add_comm q p] at e3
  rw [sum_top _ _ q (by omega) (by omega), e3] at e
  rw [smul_eq_mul, Nat.add_sub_cancel_left] at e
  have e4 : κ * ((-1) ^ q * (-1) ^ (p + t)) * ((q + t).factorial * p.factorial)
      = (-1) ^ (q + t) * ((p + t).factorial * q.factorial) := by
    have h1 : (p : ℂ) + t + 1 ≠ 0 := by exact_mod_cast (p + t).succ_ne_zero
    have h2 : (q : ℂ) + t + 1 ≠ 0 := by exact_mod_cast (q + t).succ_ne_zero
    have hf : ∀ n : ℕ, (n.factorial : ℂ) ≠ 0 := fun n => Nat.cast_ne_zero.mpr n.factorial_ne_zero
    push_cast at e
    field_simp at e
    rw [div_left_inj₀ (mul_ne_zero (hf _) (hf _))] at e
    have e5 := mul_left_cancel₀ (hf t) (show (t.factorial : ℂ) * (κ * ((-1) ^ q * (-1) ^ (p + t)) *
      ((q + t).factorial * p.factorial)) = t.factorial * ((-1) ^ (q + t) *
        ((p + t).factorial * q.factorial)) by linear_combination -e)
    exact_mod_cast e5
  have hs : ∀ n : ℕ, ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := fun n => by rw [← mul_pow]; norm_num
  rw [eq_div_iff (by positivity), pow_add, pow_add]
  linear_combination ((-1) ^ q * (-1) ^ (p + t)) * e4 -
    κ * ((q + t).factorial * p.factorial) * (hs q * (-1) ^ (p + t) * (-1) ^ (p + t) + hs (p + t))

end Su2Corep
