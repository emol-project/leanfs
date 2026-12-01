import LeanFS.Gram

/-!
# The norm `ν` of the coupling, for SU(2)

`ν` is the Gram number of the embedding `(coup m J₀).b` in the forms `Sys.bil` (see `Gram`).
* `bil_mono` : the form of a spin on monomials.
* `nu_SU2` : `ν = J! p! (m + J₀ - p + 1)! / ((m + 1)! (J₀ + 1)! (m - p)! (J₀ - p)!)`, doubled angular momenta,
  `p = (m + J₀ - J)/2`. `nuJ_eq` : this is `kf² normK (J + 1) / ((m + 1) (J₀ + 1))`. `nuJ_pos` : positive.
-/

open TensorProduct exteriorPower Corep

namespace Su2Corep

open Su2Coupling (racahV normK Idx)

/-- The form of a spin. -/
noncomputable abbrev bl (J : ℕ) : Bil (V J) := sysSU2.bil (co 0) J

lemma racah_zero {J : ℕ} (a b : Fin (J + 1)) (h : (a : ℕ) + b = J) :
    racahV J J J 0 (a, b) = (-1) ^ (a : ℕ) * ((a : ℕ).factorial * (b : ℕ).factorial) := by
  simp only [racahV, Su2Coupling.racahSum]
  rw [ite_eq_left (by simpa using h), Finset.sum_eq_single (a : ℕ)]
  · rw [ite_eq_left (by omega), show J - (a : ℕ) = b by omega, show J - (b : ℕ) = a by omega,
      show J + (a : ℕ) - J - a = 0 by omega, show (b : ℕ) + a - J = 0 by omega]
    simp
    field_simp
  · intro z hz hne
    exact ite_eq_right (by omega)
  · intro h'; exact absurd (Finset.mem_range.mpr a.2) h'

/-- **The form on monomials.** -/
theorem bil_mono {J : ℕ} (a b : Fin (J + 1)) : bl J (mono J a) (mono J b)
    = if (a : ℕ) + b = J then (-1) ^ (a : ℕ) * ((a : ℕ).factorial * (b : ℕ).factorial) /
      ((J + 1).factorial : ℂ) else 0 := by
  refine (co_coup (lab0 J) (Nat.zero_le _) a b).trans ?_
  change ((racahV J J J 0 (a, b) / (kf J J J * normK J J J) : ℚ) : ℂ) = _
  split_ifs with h
  · have e := factor J 0 0
    simp only [add_zero] at e
    rw [racah_zero a b h, e]
    simp
  · rw [show racahV J J J 0 (a, b) = 0 from ite_eq_right (by simpa using h)]; simp

/-- The value of `ν` for spins. -/
noncomputable def nuJ {m J₀ J : ℕ} (p : Lab m J₀ J) : ℝ :=
  (J.factorial * (p.1 : ℕ).factorial * (m + J₀ - p.1 + 1).factorial) /
    ((m + 1).factorial * (J₀ + 1).factorial * (m - p.1).factorial * (J₀ - p.1).factorial)

theorem nuJ_pos {m J₀ J : ℕ} (p : Lab m J₀ J) : 0 < nuJ p := by unfold nuJ; positivity

/-- The relation to Racah's norm. -/
theorem nuJ_eq {m J₀ J : ℕ} (p : Lab m J₀ J) :
    nuJ p = (kf m J₀ p.1 ^ 2 * normK m J₀ p.1 : ℚ) * (J + 1) / ((m + 1) * (J₀ + 1)) := by
  obtain ⟨⟨p, hp⟩, hp'⟩ := p
  simp only [chan] at hp'
  subst hp'
  simp only [nuJ, kf, normK]
  rw [Nat.factorial_succ m, Nat.factorial_succ J₀]
  push_cast
  field_simp

variable {m J₀ J : ℕ}

/-- A monomial `x ⊗ y^J₀` against the highest vector of the channel. -/
lemma high_val (p : Lab m J₀ J) (k : Fin (m + 1)) (hk : (k : ℕ) + p.1 = m) :
    tForm (bl m) (bl J₀) (mono m k ⊗ₜ mono J₀ (Fin.last J₀)) ((coup m J₀).b J p (mono J 0))
      = (kf m J₀ p.1 : ℂ) * ((-1) ^ (p.1 : ℕ) * J₀.factorial / (J₀ - p.1).factorial) *
        ((-1) ^ (k : ℕ) * (-1) ^ J₀ / ((m + 1) * (J₀ + 1))) := by
  obtain ⟨p, rfl⟩ := p
  have hp := p.2
  change (k : ℕ) + p = m at hk
  have h := emb_racah (n₁ := m) (n₂ := J₀) (p := p) (by omega) (by omega) 0
  rw [vk, Fin.val_zero, Nat.choose_zero_right, Nat.cast_one, one_smul] at h
  change tForm _ _ _ (emb m J₀ p _ (mono _ 0)) = _
  rw [h, map_smul, map_sum, Finset.sum_eq_single ⟨p, by omega⟩, map_sum, Finset.sum_eq_single 0]
  · rw [sum_top m J₀ p (by omega) (by omega), vk, vk, map_smul, tForm_tmul, map_smul, map_smul,
      bil_mono, bil_mono, ite_eq_left hk, ite_eq_left (by simp)]
    rw [Nat.factorial_succ m, Nat.factorial_succ J₀, Nat.cast_choose ℂ (by omega : (p : ℕ) ≤ m),
      show m - (p : ℕ) = k by omega, kf]
    have hf : ∀ n : ℕ, (n.factorial : ℂ) ≠ 0 := fun n => Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have h1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast m.succ_ne_zero
    have h2 : (J₀ : ℂ) + 1 ≠ 0 := by exact_mod_cast J₀.succ_ne_zero
    have := hf m; have := hf J₀; have := hf p; have := hf k; have := hf (J₀ - p)
    simp
    field_simp
  · intro b _ hb
    rw [vk, vk, map_smul, tForm_tmul, map_smul, map_smul, bil_mono (Fin.last J₀) b,
      ite_eq_right (fun h => hb (Fin.ext (by simpa using h)))]
    simp
  · simp
  · intro a _ ha
    rw [map_sum]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [vk, vk, map_smul, tForm_tmul, map_smul, map_smul, bil_mono k a,
      ite_eq_right (fun h => ha (Fin.ext (by change (a : ℕ) = p; omega)))]
    simp
  · simp

/-- **The value of `ν`**, for all spins. -/
theorem nu_SU2 {N : ∀ J, Matrix (Lab m J₀ J) (Lab m J₀ J) ℝ}
    (hN : sysSU2.IsGram (co 0) (tForm (bl m) (bl J₀)) (sysSU2.coup m J₀) N) (p : Lab m J₀ J) :
    N J p p = nuJ p := by
  have hp := p.1.2
  have hc : m + J₀ - 2 * p.1 = J := p.2
  have key := sysSU2.gram_left hN J p (mono m ⟨m - p.1, by omega⟩ ⊗ₜ mono J₀ (Fin.last J₀)) (mono J 0)
  rw [sysSU2.sum_label p] at key
  have hl : sysSU2.bil (co 0) J ((sysSU2.coup m J₀).a J p (mono m ⟨m - p.1, by omega⟩ ⊗ₜ mono J₀ (Fin.last J₀)))
      (mono J 0) = co J ((coup m J₀).a J p (mono m ⟨m - p.1, by omega⟩ ⊗ₜ mono J₀ (Fin.last J₀))) *
          ((-1) ^ J / ((J : ℂ) + 1)) :=
    form_left _
  rw [hl, co_coup p le_rfl] at key
  have key := (high_val p ⟨m - p.1, by omega⟩ (by simp; omega)).symm.trans key
  clear hl hN
  obtain ⟨⟨p, hp⟩, hp'⟩ := p
  simp only at hc key
  obtain ⟨t, rfl⟩ : ∃ t, J₀ = p + t := ⟨J₀ - p, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, m = p + q := ⟨m - p, by omega⟩
  obtain rfl : J = q + t := by omega
  simp only [nuJ, Nat.add_sub_cancel_left] at key ⊢
  rw [sum_bot, factor, kf, show p + q + (p + t) - 2 * p = q + t by omega] at key
  rw [show p + q + (p + t) - p + 1 = p + q + t + 1 by omega, Nat.factorial_succ (p + q), Nat.factorial_succ (p + t)]
  have hs : ((-1 : ℂ) ^ p) * (-1) ^ p = 1 := by rw [← mul_pow]; norm_num
  have e0 : ((-1 : ℂ) ^ p) * ((-1) ^ q * (-1) ^ (p + t)) = (-1) ^ (q + t) := by
    rw [pow_add, pow_add]; linear_combination (-1) ^ q * (-1) ^ t * hs
  have hf : ∀ n : ℕ, (n.factorial : ℂ) ≠ 0 := fun n => Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have h1 : (p : ℂ) + q + 1 ≠ 0 := by exact_mod_cast (p + q).succ_ne_zero
  have h2 : (p : ℂ) + t + 1 ≠ 0 := by exact_mod_cast (p + t).succ_ne_zero
  have h3 : (q : ℂ) + t + 1 ≠ 0 := by exact_mod_cast (q + t).succ_ne_zero
  have := hf (p + q); have := hf (p + t); have := hf (q + t); have := hf p; have := hf q; have := hf t
  have := hf (p + q + t + 1)
  generalize N (q + t) _ _ = ν at key ⊢
  refine Complex.ofReal_injective ?_
  push_cast at key ⊢
  rw [← e0] at key
  field_simp at key ⊢
  exact key.symm

end Su2Corep
