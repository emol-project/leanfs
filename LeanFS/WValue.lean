import LeanFS.PairCreate

/-!
# The recoupling number `W` of SU(2), as a finite sum

* `b_mono` : `(coup n₁ n₂).b N p (mono N Q)` by Racah's vectors.
* `wVal`, `recW_value` : `W = wVal`, a finite sum of rationals. `isRecW`. Its 6j form is `WSixJ.wVal_sixj`.
-/

open TensorProduct exteriorPower Corep
open Su2Coupling (racahV normK Idx)

namespace Su2Corep

lemma b_mono {n₁ n₂ N : ℕ} (p : Lab n₁ n₂ N) (Q : Fin (N + 1)) : (coup n₁ n₂).b N p (mono N Q) =
    ((kf n₁ n₂ p.1 / N.choose Q : ℚ) : ℂ) • ∑ a : Fin (n₁ + 1), ∑ b : Fin (n₂ + 1),
      ((racahV n₁ n₂ p.1 Q (a, b) * (n₁.choose a * n₂.choose b) : ℚ) : ℂ) • (mono n₁ a ⊗ₜ mono n₂ b) := by
  obtain ⟨p, rfl⟩ := p
  have hp := p.2
  have h := emb_racah (n₁ := n₁) (n₂ := n₂) (p := p) (by omega) (by omega) Q
  have hc : ((n₁ + n₂ - 2 * p).choose Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Nat.choose_pos (by have := Q.2; simp only [chan] at this; omega)).ne'
  rw [vk, map_smul] at h
  have h' := congrArg (fun x => (((n₁ + n₂ - 2 * p).choose Q : ℂ))⁻¹ • x) h
  simp only [smul_smul, inv_mul_cancel₀ hc, one_smul] at h'
  change emb n₁ n₂ p _ (mono _ Q) = _
  rw [h', kf]
  simp only [vk, TensorProduct.smul_tmul_smul, smul_smul]
  push_cast
  congr 1
  rw [div_eq_inv_mul, mul_comm]
  rfl

/-- The value of `W`. -/
def wVal {e₁ e₂ π z₀ z₁ z : ℕ} (l : Lab e₁ e₂ π) (p' : Lab e₂ z₀ z₁) (p : Lab e₁ z₁ z) (q : Lab π z₀ z) : ℚ :=
  (∑ a : Fin (e₁ + 1), ∑ b : Fin (e₂ + 1), ∑ c : Fin (z₁ + 1), kf e₁ e₂ l.1 / π.choose q.1 *
    (racahV e₁ e₂ l.1 q.1 (a, b) * (e₁.choose a * e₂.choose b)) * (racahV e₂ z₀ p'.1 c (b, 0) / kn e₂ z₀ p'.1) *
      (racahV e₁ z₁ p.1 0 (a, c) / kn e₁ z₁ p.1)) /
  (racahV π z₀ q.1 0 (⟨q.1, by have := q.1.2; omega⟩, 0) / kn π z₀ q.1)

/-- **`W` of spins.** -/
theorem recW_value {e₁ e₂ π z₀ z₁ z : ℕ} {l : Lab e₁ e₂ π} {p' : Lab e₂ z₀ z₁} {p : Lab e₁ z₁ z} {q : Lab π z₀ z}
    {w : ℝ} (h : sysSU2.IsRecW l p' p q w) : w = wVal l p' p q := by
  have hQ : (q.1 : ℕ) < π + 1 := by have := q.1.2; omega
  have e1 := congrArg (co 0) (h (mono π ⟨q.1, hQ⟩) (mono z₀ 0))
  change co 0 ((coup e₁ z₁).a z p (((coup e₂ z₀).a z₁ p').lTensor _
    (TensorProduct.assoc ℂ _ _ _ ((coup e₁ e₂).b π l (mono π ⟨q.1, hQ⟩) ⊗ₜ mono z₀ 0))))
    = co 0 ((w : ℂ) • (coup π z₀).a z q _) at e1
  rw [map_smul, co_coup q (Nat.zero_le _), b_mono] at e1
  simp only [← TensorProduct.smul_tmul', TensorProduct.sum_tmul, map_sum, map_smul, TensorProduct.assoc_tmul,
    LinearMap.lTensor_tmul, co_a' p (Nat.zero_le _), smul_eq_mul] at e1
  simp only [co_coup p' (Nat.lt_succ_iff.mp (Fin.is_lt _))] at e1
  have hd : ((racahV π z₀ q.1 0 (⟨q.1, hQ⟩, 0) / kn π z₀ q.1 : ℚ) : ℂ) ≠ 0 := by
    exact_mod_cast div_ne_zero (den_ne q) (kn_ne _ _ _)
  refine Complex.ofReal_injective ?_
  rw [Complex.ofReal_ratCast, wVal, Rat.cast_div, eq_div_iff hd]
  simp only [kn] at e1 ⊢
  push_cast at e1 ⊢
  refine e1.symm.trans ?_
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  ring

theorem isRecW {e₁ e₂ π z₀ z₁ z : ℕ} (l : Lab e₁ e₂ π) (p' : Lab e₂ z₀ z₁) (p : Lab e₁ z₁ z) (q : Lab π z₀ z) :
    sysSU2.IsRecW l p' p q (wVal l p' p q) := by
  obtain ⟨w, h⟩ := sysSU2.exists_recW l p' p q
  exact recW_value h ▸ h

end Su2Corep
