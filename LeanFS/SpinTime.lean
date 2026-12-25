import LeanFS.Su2Corep

/-!
# Time reversal on the weight basis of spin `n/2` (hexpr R33)

On `Su2Corep.spin n` time reversal is the complex conjugation of the coefficients followed by `x ↦ y, y ↦ -x`. On the
monomials `x^(n-k) y^k` (the weight `M = n/2 - k`, so `S - M = k`) it is

* **`tr_mono`** : `T (x^(n-k) y^k) = (-1)^k x^k y^(n-k)`, that is `Θ |S M⟩ = (-1)^(S-M) |S -M⟩`;
* `tr_mono_real` : the same for any real multiple of the monomial (time reversal is antilinear, so a real
  normalization does not change the sign; the Condon–Shortley vectors are `x^(n-k) y^k / √(k! (n-k)!)`, real
  multiples with the same factor for `k` and `n - k`).

So on spin `S` the phase of time reversal is `(-1)^(S-M)` with nothing else (no overall phase) in the weight basis
whose lowering coefficients are positive. The statement on the CSFs of the shells (the same law on every multiplet
of real orbitals, `Θ² = (-1)^N`, the operators that are even or odd) is checked numerically in
`checks/check_time_reversal.py` (`docs/SHELL_ENGINE.md` section 20).
-/

open MvPolynomial

namespace Su2Corep

/-- **Time reversal on the monomials**: `T (x^(n-k) y^k) = (-1)^k x^k y^(n-k)`. -/
theorem tr_mono (n : ℕ) (k : Fin (n + 1)) :
    (spin n).op tr (mono n k) = (-1 : ℂ) ^ (k : ℕ) • mono n k.rev := by
  apply Subtype.ext
  rw [spin_op, act_tr]
  have hk : (k : ℕ) ≤ n := Nat.lt_succ_iff.mp k.2
  have hr : ((k.rev : Fin (n + 1)) : ℕ) = n - k := by rw [Fin.val_rev]; omega
  change T (X 0 ^ (n - k) * X 1 ^ (k : ℕ)) = (-1 : ℂ) ^ (k : ℕ) • (X 0 ^ (n - k.rev) * X 1 ^ (k.rev : ℕ) : P)
  rw [hr, Nat.sub_sub_self hk]
  simp only [T, RingHom.comp_apply, kap, map_mul, map_pow, MvPolynomial.map_X, sub_X, Fin.sum_univ_two, eps,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one, map_zero, map_one, map_neg, zero_mul,
    one_mul, zero_add, add_zero, neg_mul, smul_eq_C_mul]
  ring

/-- The same for a real multiple of a monomial. -/
theorem tr_mono_real (n : ℕ) (k : Fin (n + 1)) (r : ℝ) :
    (spin n).op tr ((r : ℂ) • mono n k) = (-1 : ℂ) ^ (k : ℕ) • ((r : ℂ) • mono n k.rev) := by
  rw [(spin n).semilinear, tr_mono, smul_comm]
  congr 1

end Su2Corep
