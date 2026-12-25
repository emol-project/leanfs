import LeanFS.ThreeJ

/-!
# Real bases of the irreps of SO(3): the coupling is real (hexpr's request R36, item 1)

Integer angular momenta `l`, doubled `n = 2l` (even). Components are counted from the top, `q = l - m`, so that
`m ↦ -m` is `Fin.rev`. Time reversal is antilinear, `T|l m⟩ = (-1)^(l-m) |l -m⟩`; a vector `∑ u_q |q⟩` is fixed by
`T` when `conj (u q) (-1)^q = u (rev q)` (`TFix`). The real spherical harmonics times `i^l` are such vectors.

* **`coup_real`** : for vectors fixed by `T`, the coupling coefficient
  `B = ∑ conj(u₁ a) conj(u₂ b) ⟨n₁ a, n₂ b|N q⟩ u q` is real: the Clebsch–Gordan coupling commutes with `T`
  (`cg_neg`, `⟨-m₁ -m₂|-M⟩ = (-1)^(l₁+l₂-L) ⟨m₁ m₂|M⟩`, and the phases `(-1)^(l-m)` multiply to the same sign).
* **`tld_fix`** : for `n` even and `u` fixed by `T`, `∑_q u q (-1)^q a_(rev q) = ∑_q conj (u q) a_q`: the component `u` of the
  tensor `ã_m = (-1)^(l-m) a_(-m)` is the annihilation operator of the orbital `u` itself.
-/

open scoped ComplexConjugate

namespace RacahGeneral

/-- The vector `∑ u_q |n/2, n/2 - q⟩` is fixed by time reversal. -/
def TFix (n : ℕ) (u : Fin (n + 1) → ℂ) : Prop :=
  ∀ q : Fin (n + 1), conj (u q) * (-1) ^ (q : ℕ) = u (Fin.rev q)

lemma TFix.conj_rev {n : ℕ} {u : Fin (n + 1) → ℂ} (h : TFix n u) (q : Fin (n + 1)) :
    conj (u (Fin.rev q)) = (-1) ^ (q : ℕ) * u q := by
  rw [← h q, map_mul, Complex.conj_conj, map_pow, map_neg, map_one, mul_comm]

/-- The coupling coefficient of three vectors. -/
noncomputable def coupB (n₁ n₂ p : ℕ) (u₁ : Fin (n₁ + 1) → ℂ) (u₂ : Fin (n₂ + 1) → ℂ)
    (u : Fin (n₁ + n₂ - 2 * p + 1) → ℂ) : ℂ :=
  ∑ a : Fin (n₁ + 1), ∑ b : Fin (n₂ + 1), ∑ q : Fin (n₁ + n₂ - 2 * p + 1),
    conj (u₁ a) * conj (u₂ b) * (cg n₁ n₂ p a b q : ℂ) * u q

/-- The reflected coefficient with its phase is the coefficient. -/
lemma cg_rev_phase {n₁ n₂ p a b q : ℕ} (ha : a ≤ n₁) (hb : b ≤ n₂)
    (hp : 2 * p ≤ n₁ + n₂) (hq : q ≤ n₁ + n₂ - 2 * p) :
    (-1 : ℝ) ^ (a + b + q) * cg n₁ n₂ p (n₁ - a) (n₂ - b) (n₁ + n₂ - 2 * p - q) = cg n₁ n₂ p a b q := by
  rw [cg_neg ha hb hp hq, ← mul_assoc, ← pow_add]
  by_cases h : a + b = p + q
  · rw [neg_one_pow_congr (show (a + b + q + p) % 2 = 0 % 2 by omega), pow_zero, one_mul]
  · rw [show cg n₁ n₂ p a b q = 0 by unfold cg; rw [ite_eq_right h], mul_zero]

/-- **The coupling of vectors fixed by time reversal is real.** (For odd `n` only `0` is fixed: `T² = -1`.) -/
theorem coup_real {n₁ n₂ p : ℕ} (hp : 2 * p ≤ n₁ + n₂)
    {u₁ : Fin (n₁ + 1) → ℂ} {u₂ : Fin (n₂ + 1) → ℂ} {u : Fin (n₁ + n₂ - 2 * p + 1) → ℂ}
    (f₁ : TFix n₁ u₁) (f₂ : TFix n₂ u₂) (f : TFix _ u) :
    conj (coupB n₁ n₂ p u₁ u₂ u) = coupB n₁ n₂ p u₁ u₂ u := by
  unfold coupB
  simp only [map_sum, map_mul, Complex.conj_conj, Complex.conj_ofReal]
  -- reindex every sum by the reflection
  rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Fin.revPerm_apply]
  have e₁ : u₁ (Fin.rev a) = (-1) ^ (a : ℕ) * conj (u₁ a) := by
    rw [← f₁ a, mul_comm]
  have e₂ : u₂ (Fin.rev b) = (-1) ^ (b : ℕ) * conj (u₂ b) := by
    rw [← f₂ b, mul_comm]
  have e : conj (u (Fin.rev q)) = (-1) ^ (q : ℕ) * u q := f.conj_rev q
  have hc := cg_rev_phase (p := p) (Nat.lt_succ_iff.1 a.2) (Nat.lt_succ_iff.1 b.2) hp
    (Nat.lt_succ_iff.1 q.2)
  rw [e₁, e₂, e, Fin.val_rev, Fin.val_rev, Fin.val_rev, ← hc]
  rw [show n₁ + 1 - ((a : ℕ) + 1) = n₁ - a by omega, show n₂ + 1 - ((b : ℕ) + 1) = n₂ - b by omega,
    show n₁ + n₂ - 2 * p + 1 - ((q : ℕ) + 1) = n₁ + n₂ - 2 * p - q by omega]
  push_cast
  rw [pow_add, pow_add]
  ring

/-- **The component `u` of `ã` is the annihilation operator of `u`** when `u` is fixed by time reversal. -/
theorem tld_fix {F : Type*} [AddCommGroup F] [Module ℂ F] {n : ℕ} (hn : n % 2 = 0) {u : Fin (n + 1) → ℂ}
    (f : TFix n u) (a : Fin (n + 1) → F) :
    ∑ q, (u q * (-1) ^ (q : ℕ)) • a (Fin.rev q) = ∑ q, conj (u q) • a q := by
  rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Fin.revPerm_apply, Fin.rev_rev]
  congr 1
  rw [← f q, Fin.val_rev, mul_assoc, ← pow_add,
    neg_one_pow_congr (show ((q : ℕ) + (n + 1 - ((q : ℕ) + 1))) % 2 = 0 % 2 by omega), pow_zero, mul_one]

end RacahGeneral
