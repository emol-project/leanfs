import LeanFS.CgRecouple
import LeanFS.ThreeJ

/-!
# Orthogonality and completeness of the Clebsch–Gordan coefficients, all spins

Doubled angular momenta, `RacahGeneral.cg` (Racah's formula); `Tri` is the triangle condition.

* **`cg_complete`** : `∑_N ∑_q ⟨a b|N q⟩ ⟨a' b'|N q⟩ = δ_aa' δ_bb'`, the sum over the triangles `N`.
* **`cg_orth`** : `∑_ab ⟨a b|N q⟩ ⟨a b|N' q'⟩ = δ_NN' δ_qq'`.
* `cg_flip` : `⟨n₁ a, n₂ b|N q⟩` against `⟨n₁ (n₁ - a), N q|n₂ b⟩`, the symmetry behind the tensor `ã`.

They follow from the completeness of the couplings (`Su2Corep.coup`) in the standard bases (`coupA_std`, `b_std`).
-/

open TensorProduct Corep

namespace RacahGeneral

open Su2Coupling Su2Corep

lemma stdCo_std {n : ℕ} (a b : Fin (n + 1)) : stdCo (a : ℕ) (std n b) = if a = b then 1 else 0 := by
  have hc : (0 : ℝ) < √(n.choose a : ℝ) :=
    Real.sqrt_pos.2 (by exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.1 a.2))
  have hc' : ((√(n.choose a : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  rw [std, stdCo, LinearMap.smul_apply, map_smul, co_mono, smul_eq_mul, smul_eq_mul]
  by_cases h : a = b
  · subst h
    simp only [ite_true, mul_one]
    push_cast
    exact one_div_mul_cancel hc'
  · rw [ite_eq_right (fun e => h (Fin.ext e.symm)), ite_eq_right h]
    simp

variable {n₁ n₂ : ℕ}

/-- The component along `|a⟩ ⊗ |b⟩`. -/
noncomputable def stdCo₂ (a b : ℕ) : V n₁ ⊗[ℂ] V n₂ →ₗ[ℂ] ℂ :=
  LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map (stdCo (n := n₁) a) (stdCo (n := n₂) b)

lemma stdCo₂_std (a a' : Fin (n₁ + 1)) (b b' : Fin (n₂ + 1)) :
    stdCo₂ (a' : ℕ) (b' : ℕ) (std n₁ a ⊗ₜ[ℂ] std n₂ b) = if a' = a ∧ b' = b then 1 else 0 := by
  simp only [stdCo₂, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply, stdCo_std]
  split_ifs <;> simp_all

/-- The components of the coupling after its partner. -/
lemma a_std {N : ℕ} (p : Lab n₁ n₂ N) (a : Fin (n₁ + 1)) (b : Fin (n₂ + 1)) :
    (coup n₁ n₂).a N p (std n₁ a ⊗ₜ std n₂ b) =
      ∑ q : Fin (N + 1), ((cg n₁ n₂ p.1 a b q / mu n₁ n₂ p.1 : ℝ) : ℂ) • std N q := by
  conv_lhs => rw [std_expand ((coup n₁ n₂).a N p (std n₁ a ⊗ₜ std n₂ b))]
  exact Finset.sum_congr rfl fun q _ => by rw [coupA_std p (Nat.lt_succ_iff.1 q.2)]

lemma lab_unique {a b c : ℕ} (p q : Lab a b c) : p = q := by
  have h1 := lab_le p
  have h2 := lab_le q
  exact Subtype.ext (Fin.ext (by omega))

/-- A sum over the labels of all channels is a sum over the triangles. -/
lemma sum_lab (g : ℕ → ℝ) : ∑ i : (Σ N, Lab n₁ n₂ N), g i.1 =
    ∑ N ∈ Finset.range (n₁ + n₂ + 1), if Tri n₁ n₂ N = true then g N else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij' (fun i _ => i.1) (fun N h => ⟨N, labOf (Finset.mem_filter.1 h).2⟩) ?_ ?_ ?_ ?_ ?_
  · intro i _
    have h := tri_of_lab i.2
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by have := (tri_iff.1 h).1; omega), h⟩
  · intro N _
    exact Finset.mem_univ _
  · rintro ⟨N, p⟩ _
    exact Sigma.ext rfl (heq_of_eq (lab_unique _ _))
  · intro N _
    rfl
  · intro i _
    rfl

/-- **Completeness of the Clebsch–Gordan coefficients.** -/
theorem cg_complete (a a' : Fin (n₁ + 1)) (b b' : Fin (n₂ + 1)) :
    ∑ N ∈ Finset.range (n₁ + n₂ + 1), (if Tri n₁ n₂ N = true then
      ∑ q : Fin (N + 1), cg n₁ n₂ ((n₁ + n₂ - N) / 2) a b q * cg n₁ n₂ ((n₁ + n₂ - N) / 2) a' b' q else 0) =
    if a' = a ∧ b' = b then 1 else 0 := by
  have h := congrArg (stdCo₂ (a' : ℕ) (b' : ℕ)) ((coup n₁ n₂).complete (std n₁ a ⊗ₜ std n₂ b))
  rw [stdCo₂_std, map_sum] at h
  have e : ∀ i : (Σ N, Lab n₁ n₂ N), stdCo₂ (a' : ℕ) (b' : ℕ) ((coup n₁ n₂).b i.1 i.2
      ((coup n₁ n₂).a i.1 i.2 (std n₁ a ⊗ₜ std n₂ b))) =
      ((∑ q : Fin (i.1 + 1), cg n₁ n₂ ((n₁ + n₂ - i.1) / 2) a b q * cg n₁ n₂ ((n₁ + n₂ - i.1) / 2) a' b' q : ℝ) : ℂ) := by
    rintro ⟨N, p⟩
    have hm := (mu_pos n₁ n₂ p.1).ne'
    simp only [lab_half p]
    rw [a_std, map_sum, map_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_smul, map_smul, b_std, map_sum, Finset.sum_eq_single a' (fun c _ hc => ?_) (by simp)]
    · rw [map_sum, Finset.sum_eq_single b' (fun c _ hc => ?_) (by simp)]
      · rw [map_smul, stdCo₂_std, ite_eq_left ⟨rfl, rfl⟩, smul_eq_mul, smul_eq_mul, mul_one, ← Complex.ofReal_mul]
        congr 1
        field_simp
      · rw [map_smul, stdCo₂_std, ite_eq_right fun h => hc h.2.symm, smul_zero]
    · rw [map_sum]
      refine Finset.sum_eq_zero fun d _ => ?_
      rw [map_smul, stdCo₂_std, ite_eq_right fun h => hc h.1.symm, smul_zero]
  simp only [e] at h
  rw [← Complex.ofReal_sum, sum_lab (fun N => ∑ q : Fin (N + 1), cg n₁ n₂ ((n₁ + n₂ - N) / 2) a b q *
    cg n₁ n₂ ((n₁ + n₂ - N) / 2) a' b' q)] at h
  refine Complex.ofReal_injective (h.trans ?_)
  split_ifs <;> simp

/-- **Orthogonality of the Clebsch–Gordan coefficients.** -/
theorem cg_orth {N N' : ℕ} (h : Tri n₁ n₂ N = true) (h' : Tri n₁ n₂ N' = true) {q q' : ℕ} (hq : q ≤ N) (hq' : q' ≤ N') :
    ∑ a : Fin (n₁ + 1), ∑ b : Fin (n₂ + 1), cg n₁ n₂ ((n₁ + n₂ - N) / 2) a b q * cg n₁ n₂ ((n₁ + n₂ - N') / 2) a b q' =
    if N = N' ∧ q = q' then 1 else 0 := by
  -- the element of `a_N' ∘ b_N`
  have key : stdCo q' ((coup n₁ n₂).a N' (labOf h') ((coup n₁ n₂).b N (labOf h) (std N ⟨q, by omega⟩))) =
      ((mu n₁ n₂ (labOf h).1 / mu n₁ n₂ (labOf h').1 * ∑ a : Fin (n₁ + 1), ∑ b : Fin (n₂ + 1),
        cg n₁ n₂ ((n₁ + n₂ - N) / 2) a b q * cg n₁ n₂ ((n₁ + n₂ - N') / 2) a b q' : ℝ) : ℂ) := by
    rw [b_std]
    simp only [map_sum, map_smul, coupA_std _ hq', smul_eq_mul]
    push_cast
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    change ((cg n₁ n₂ ((n₁ + n₂ - N) / 2) a b q : ℝ) : ℂ) * _ * (((cg n₁ n₂ ((n₁ + n₂ - N') / 2) a b q' : ℝ) : ℂ) / _) = _
    ring
  have m1 := mu_pos n₁ n₂ (labOf h).1
  have m2 := mu_pos n₁ n₂ (labOf h').1
  by_cases hN : N = N'
  · subst hN
    rw [(coup n₁ n₂).orth, ite_eq_left rfl, div_self m1.ne', one_mul] at key
    have := stdCo_std (n := N) ⟨q', by omega⟩ ⟨q, by omega⟩
    rw [this] at key
    refine (Complex.ofReal_injective (key.symm.trans ?_))
    by_cases hqq : q = q'
    · subst hqq; simp
    · rw [ite_eq_right (fun h => hqq (by simpa using (Fin.ext_iff.1 h).symm)), ite_eq_right (fun h => hqq h.2)]
      simp
  · have hc : Comm (spin N) (spin N') ((coup n₁ n₂).a N' (labOf h') ∘ₗ (coup n₁ n₂).b N (labOf h)) :=
      Comm.comp ((coup n₁ n₂).ha _ _) ((coup n₁ n₂).hb _ _)
    have h0 := (schur (distinct.1 N) (distinct.1 N') _ hc).resolve_right (distinct.2 N N' hN _ hc)
    have h1 : (coup n₁ n₂).a N' (labOf h') ((coup n₁ n₂).b N (labOf h) (std N ⟨q, by omega⟩)) = 0 :=
      LinearMap.congr_fun h0 _
    rw [h1, map_zero] at key
    have hk := Complex.ofReal_injective (Complex.ofReal_zero.trans key)
    rw [ite_eq_right fun h => hN h.1]
    exact (mul_eq_zero.1 hk.symm).resolve_left (div_pos m1 m2).ne'

/-- **The symmetry behind `ã`**: the coefficient of `n₁ n₂ → N` is one of `n₁ N → n₂` with the projection of `n₁`
reversed. -/
theorem cg_flip {N : ℕ} (h : Tri n₁ n₂ N = true) {a b q : ℕ} (ha : a ≤ n₁) (hb : b ≤ n₂) (hq : q ≤ N) :
    cg n₁ n₂ ((n₁ + n₂ - N) / 2) a b q * √((n₂ : ℝ) + 1) =
      (-1) ^ a * (-1) ^ ((n₁ + N - n₂) / 2) * √((N : ℝ) + 1) * cg n₁ N ((n₁ + N - n₂) / 2) (n₁ - a) q b := by
  have ht := tri_iff.1 h
  by_cases hs : a + b = (n₁ + n₂ - N) / 2 + q
  · have t1 : TJ n₁ n₂ N a b (N - q) := ⟨ht.1, ht.2.1, ht.2.2.1, ha, hb, Nat.sub_le _ _, by omega⟩
    have t2 : TJ n₁ N n₂ (n₁ - a) q (n₂ - b) :=
      ⟨ht.2.2.1, by omega, ht.1, Nat.sub_le _ _, hq, Nat.sub_le _ _, by omega⟩
    have e1 := threej_cg t1
    have e2 := threej_cg t2
    rw [Nat.sub_sub_self hq] at e1
    rw [Nat.sub_sub_self hb] at e2
    -- 3j(n₁ N n₂; a' q b') = ± 3j(N n₁ n₂; ..) = ± 3j(n₁ n₂ N; a' b' q) = 3j(n₁ n₂ N; a b q')
    have s1 := threej_swap12 N n₁ n₂ q (n₁ - a) (n₂ - b)
    have s2 := threej_cyc N n₁ n₂ q (n₁ - a) (n₂ - b)
    have s3 := threej_neg (n₁ := n₁) (n₂ := n₂) (n₃ := N) (a := a) (b := b) (c := N - q) ha hb (Nat.sub_le _ _)
    rw [Nat.sub_sub_self hq] at s3
    rw [← s2, s3, ← mul_assoc, ← pow_add, show (N + n₁ + n₂) / 2 + (n₁ + n₂ + N) / 2 = 2 * ((n₁ + n₂ + N) / 2) by omega,
      pow_mul, neg_one_sq, one_pow, one_mul, e1, e2] at s1
    have hN : (√((N : ℝ) + 1)) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    have hn : (√((n₂ : ℝ) + 1)) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    rw [div_eq_div_iff hn hN] at s1
    have hsg : (-1 : ℝ) ^ ((n₁ + n₂ + N) / 2 + n₂ + N + (N - q)) * (-1) ^ ((n₁ + N + n₂) / 2 + N + n₂ + (n₂ - b)) =
        (-1) ^ a * (-1) ^ ((n₁ + N - n₂) / 2) := by
      rw [← pow_add, ← pow_add]
      exact neg_one_pow_congr (by omega)
    have hsq : (-1 : ℝ) ^ ((n₁ + n₂ + N) / 2 + n₂ + N + (N - q)) * (-1) ^ ((n₁ + n₂ + N) / 2 + n₂ + N + (N - q)) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    rw [← hsg]
    linear_combination (-((-1 : ℝ) ^ ((n₁ + n₂ + N) / 2 + n₂ + N + (N - q)))) * s1 -
      cg n₁ n₂ ((n₁ + n₂ - N) / 2) a b q * √((n₂ : ℝ) + 1) * hsq
  · have hs' : ¬ (n₁ - a + q = (n₁ + N - n₂) / 2 + b) := by omega
    rw [cg, cg, ite_eq_right hs, ite_eq_right hs']
    ring

/-- The coupling with spin zero is the identity. -/
lemma cg_scalar_right {n a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) : cg n 0 0 a 0 b = if a = b then 1 else 0 := by
  unfold cg
  by_cases h : a = b
  · subst h
    rw [ite_eq_left (by omega), ite_eq_left rfl]
    have hs : racahSum n 0 0 a 0 = 1 / ((a.factorial : ℚ) * (n - a).factorial) := by
      simp [racahSum, ha]
    have hr : racahRad n 0 0 a 0 a = ((a.factorial : ℚ) * (n - a).factorial) ^ 2 := by
      have h1 : ((n + 1).factorial : ℚ) = (n + 1) * n.factorial := by rw [Nat.factorial_succ]; push_cast; ring
      have h2 : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
      have h3 : (n : ℚ) + 1 ≠ 0 := by positivity
      simp only [racahRad, Nat.add_zero, Nat.mul_zero, Nat.sub_zero, Nat.factorial_zero, Nat.mul_one]
      push_cast
      rw [h1]
      field_simp
    have hp : (0 : ℝ) < (a.factorial : ℝ) * (n - a).factorial := by positivity
    rw [hs, hr]
    push_cast
    rw [Real.sqrt_sq hp.le]
    exact one_div_mul_cancel hp.ne'
  · rw [ite_eq_right (by omega), ite_eq_right h]

/-- The coupling to the scalar: `⟨n a, n b|0 0⟩ = δ_(a+b, n) (-1)^a / √(n + 1)`. -/
theorem cg_zero {n a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) :
    cg n n n a b 0 * √((n : ℝ) + 1) = if a + b = n then (-1) ^ a else 0 := by
  have h : Tri n n 0 = true := tri_iff.2 ⟨by omega, by omega, by omega, by omega⟩
  have e := cg_flip h ha hb (le_refl 0)
  rw [show (n + n - 0) / 2 = n by omega, show (n + 0 - n) / 2 = 0 by omega] at e
  rw [e]
  have e0 : cg n 0 0 (n - a) 0 b = if a + b = n then 1 else 0 := by
    have o := cg_scalar_right (n := n) (a := n - a) (b := b) (Nat.sub_le _ _) hb
    rw [o]
    by_cases hab : a + b = n
    · rw [ite_eq_left hab, ite_eq_left (by omega)]
    · rw [ite_eq_right hab, ite_eq_right (by omega)]
  rw [e0]
  split_ifs <;> simp

end RacahGeneral
