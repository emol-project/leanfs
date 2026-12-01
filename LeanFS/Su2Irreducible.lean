import LeanFS.Su2Corep

/-!
# All spins of SU(2) with time reversal are irreducible and pairwise inequivalent
-/

open MvPolynomial Matrix ComplexConjugate

namespace Su2Corep

open Corep

/-- A rotation all of whose entries are nonzero. -/
noncomputable def rot : SU2 := mk (3 / 5) (4 / 5) (by
  rw [map_div₀, map_div₀]; simp only [map_ofNat]; norm_num)

/-- The rotated `x^n` contains every monomial. -/
lemma rot_top (n : ℕ) : (spin n).op (rot, 1) (mono n 0) = ∑ k : Fin (n + 1),
    ((4 / 5 : ℂ) ^ (k : ℕ) * (3 / 5) ^ (n - k) * (n.choose k : ℂ)) • mono n k := by
  apply Subtype.ext
  rw [spin_op, act_su2, AddSubmonoidClass.coe_finsetSum]
  have h1 : sub rot.1 (mono n 0).1 = (C (4 / 5) * X 1 + C (3 / 5) * X 0 : P) ^ n := by
    change sub rot.1 (X 0 ^ (n - 0) * X 1 ^ 0) = _
    rw [pow_zero, mul_one, Nat.sub_zero, map_pow, sub_X, Fin.sum_univ_two, add_comm]
    rfl
  rw [h1, add_pow, Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  change _ = ((4 / 5 : ℂ) ^ (k : ℕ) * (3 / 5) ^ (n - k) * (n.choose k : ℂ)) •
    (X 0 ^ (n - k) * X 1 ^ (k : ℕ) : P)
  rw [smul_eq_C_mul, map_mul, map_mul, map_pow, map_pow, mul_pow, mul_pow, map_natCast]
  ring

/-- If a coefficient is nonzero, the monomial lies in the invariant subspace. -/
lemma mono_mem {n : ℕ} {p : Submodule ℂ (V n)}
    (hp : ∀ g : SU2, ∀ v ∈ p, (spin n).op (g, 1) v ∈ p)
    (c : Fin (n + 1) → ℂ) (hc : ∑ k, c k • mono n k ∈ p) (k : Fin (n + 1)) (hk : c k ≠ 0) :
    mono n k ∈ p := by
  have := p.smul_mem (c k)⁻¹ (extract p (hp (tor n).1) Finset.univ c hc k (Finset.mem_univ k))
  rwa [smul_smul, inv_mul_cancel₀ hk, one_smul] at this

/-- Irreducibility without time reversal. -/
theorem irreducible_su2 (n : ℕ) (p : Submodule ℂ (V n))
    (hp : ∀ g : SU2, ∀ v ∈ p, (spin n).op (g, 1) v ∈ p) : p = ⊥ ∨ p = ⊤ := by
  refine or_iff_not_imp_left.mpr fun hbot => ?_
  -- some monomial lies in `p`
  obtain ⟨v, hv, hv0⟩ := p.ne_bot_iff.mp hbot
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (mono_span n v)
  obtain ⟨k, hk⟩ : ∃ k, c k ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv0 (by rw [← hc]; simp [hall])
  have hkp := mono_mem hp c (hc ▸ hv) k hk
  -- its rotation contains `x^n`
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
    (mono_span n ((spin n).op (rot, 1) (mono n k)))
  have h0 : mono n 0 ∈ p := by
    refine mono_mem hp d (hd ▸ hp _ _ hkp) 0 ?_
    have h1 := congrArg (fun q : V n => eval ![1, 0] q.1) hd
    simp only [spin_op, act_su2, AddSubmonoidClass.coe_finsetSum, map_sum] at h1
    rw [Finset.sum_eq_single 0 (fun j _ hj => by
      simp [mono, smul_eval, Fin.val_ne_zero_iff.mpr hj]) (by simp)] at h1
    simp [mono, smul_eval, sub_X, rot, mk, Fin.sum_univ_two] at h1
    rw [h1]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))
  -- and the rotation of `x^n` contains everything
  rw [eq_top_iff]
  refine fun w _ => Submodule.span_le.mpr ?_ (mono_span n w)
  rintro _ ⟨j, rfl⟩
  refine mono_mem hp _ (rot_top n ▸ hp rot _ h0) j ?_
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)))
    (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')

theorem irreducible (n : ℕ) : Irreducible (spin n) :=
  ⟨⟨mono n 0, 0, mono_ne n 0⟩, fun p hp => irreducible_su2 n p fun g => hp (g, 1)⟩

/-- **All spins**: an infinite list of irreducible, pairwise inequivalent channels. -/
theorem distinct : Distinct spin := ⟨irreducible, fun _ _ h f _ => inequivalent h f⟩

end Su2Corep
