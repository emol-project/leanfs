import LeanFS.Su2Coupling2

/-!
# The division algebra of every spin is `ℝ`

Hence the coupling of two spins to a given channel is unique up to a real number (`coup_unique`).
-/

open ComplexConjugate TensorProduct Corep

namespace Su2Corep

/-- The monomials are independent. -/
lemma mono_li {n : ℕ} (c : Fin (n + 1) → ℂ) (h : ∑ k, c k • mono n k = 0) (k) : c k = 0 :=
  (smul_eq_zero.mp ((Submodule.mem_bot ℂ).mp (extract ⊥ (fun v hv => by
    rw [(Submodule.mem_bot ℂ).mp hv, map_zero]; exact Submodule.zero_mem _) Finset.univ c
      ((Submodule.mem_bot ℂ).mpr h) k (Finset.mem_univ k)))).resolve_right (mono_ne n k)

lemma tor_smul (n : ℕ) (c : ℂ) (v : V n) :
    (spin n).op (tor n) (c • v) = c • (spin n).op (tor n) v := (spin n).semilinear (tor n) c v

/-- An intertwiner keeps the weights. -/
lemma endo_mono {n : ℕ} {f : V n →ₗ[ℂ] V n} (hf : Comm (spin n) (spin n) f) (k : Fin (n + 1)) :
    ∃ c : ℂ, f (mono n k) = c • mono n k := by
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (mono_span n (f (mono n k)))
  have h := hf (tor n) (mono n k)
  rw [tor_mono, map_smul, ← hd, map_sum, Finset.smul_sum] at h
  have hz : ∑ j, (ev n k * d j - d j * ev n j) • mono n j = 0 := by
    rw [Finset.sum_congr rfl fun j _ => sub_smul _ _ (mono n j), Finset.sum_sub_distrib,
      sub_eq_zero]
    simpa only [tor_smul, tor_mono, smul_smul] using h
  refine ⟨d k, ?_⟩
  rw [← hd, Finset.sum_eq_single k]
  · intro j _ hj
    have h1 := mono_li _ hz j
    have hne : ev n k - ev n j ≠ 0 := sub_ne_zero.mpr fun q => hj (ev_inj n q).symm
    have : d j = 0 := (mul_eq_zero.mp
      (show (ev n k - ev n j) * d j = 0 by linear_combination h1)).resolve_left hne
    rw [this, zero_smul]
  · simp

/-- **`D = ℝ`**: an intertwiner of `spin n` with itself is a real number. -/
theorem endo_real {n : ℕ} {f : V n →ₗ[ℂ] V n} (hf : Comm (spin n) (spin n) f) :
    ∃ r : ℝ, ∀ v, f v = (r : ℂ) • v := by
  choose c hc using endo_mono hf
  have hrot := hf (rot, 1) (mono n 0)
  have hl : (spin n).op (rot, 1) (c 0 • mono n 0) = c 0 • (spin n).op (rot, 1) (mono n 0) :=
    (spin n).semilinear (rot, 1) (c 0) _
  rw [hc 0, hl, rot_top, map_sum, Finset.smul_sum] at hrot
  simp only [map_smul, hc, smul_smul] at hrot
  have hall : ∀ k, c k = c 0 := fun k => by
    set w : Fin (n + 1) → ℂ := fun k => (4 / 5 : ℂ) ^ (k : ℕ) * (3 / 5) ^ (n - k) * (n.choose k : ℂ)
    have h := mono_li (fun k => w k * c k - c 0 * w k) (by
      rw [Finset.sum_congr rfl fun j _ => sub_smul _ _ (mono n j), Finset.sum_sub_distrib,
        sub_eq_zero]
      exact hrot) k
    have hw : w k ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (pow_ne_zero _ (by norm_num))) (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')
    exact mul_left_cancel₀ hw (by linear_combination h)
  have hid : ∀ v, f v = c 0 • v := fun v => by
    obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (mono_span n v)
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, hc, hall, smul_comm]
  -- time reversal makes the number real
  have hT := hf tr (mono n 0)
  have hs : (spin n).op tr (c 0 • mono n 0) = conj (c 0) • (spin n).op tr (mono n 0) :=
    (spin n).semilinear tr (c 0) _
  rw [hid, hid, hs, ← sub_eq_zero] at hT
  have hne : (spin n).op tr (mono n 0) ≠ 0 := fun h => by
    have h2 := T_sq n (mono n 0)
    rw [h, map_zero] at h2
    exact (smul_ne_zero (pow_ne_zero n (by norm_num : (-1 : ℂ) ≠ 0)) (mono_ne n 0)) h2.symm
  obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.mp
    (sub_eq_zero.mp ((smul_eq_zero.mp ((sub_smul _ _ _).trans hT)).resolve_right hne)).symm
  exact ⟨r, fun v => by rw [hid, hr]⟩

/-- For two spins: any other coupling to the channel `N` is a **real multiple** of `coup`. -/
theorem coup_unique {n₁ n₂ N : ℕ} (p : Lab n₁ n₂ N) (f : V n₁ ⊗[ℂ] V n₂ →ₗ[ℂ] V N)
    (hf : Comm ((spin n₁).tprod (spin n₂)) (spin N) f) :
    ∃ c : ℝ, ∀ w, f w = (c : ℂ) • (coup n₁ n₂).a N p w := by
  obtain ⟨c, hc⟩ := endo_real (Comm.comp hf ((coup n₁ n₂).hb N p))
  refine ⟨c, fun w => ?_⟩
  have hsub : ∀ q : Lab n₁ n₂ N, q = p := fun q =>
    Subtype.ext (chan_inj n₁ n₂ (q.2.trans p.2.symm))
  rw [(coup n₁ n₂).expand distinct N f hf w, Finset.sum_eq_single p (fun q _ h => absurd (hsub q) h)
    (by simp), hc]

end Su2Corep
