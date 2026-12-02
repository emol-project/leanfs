import LeanFS.QuasiSpinWE

/-!
# Normalized quasi-spin multiplets: the doublet Clebsch–Gordan coefficients (stage 159, Q3)

For a primitive state `p` of `m` electrons in a shell with `N` spin-orbitals put `A = N - 2m` (four times the
quasi-spin). The states `f_k = Lᵏ p / √(P_A(k))`, `P_A(k) = ∏_{j<k} 2(j + 1)(A - 2j)`, are the standard quasi-spin
basis of the multiplet:

* `Lp_fst`, `Λp_fst` : **`L f_k = √(2(k + 1)(A - 2k)) f_{k+1}`, `Λ f_{k+1} = -√(2(k + 1)(A - 2k)) f_k`** (the
  ladder of `Q₊ = L/2`, `Q₋ = -Λ/2`).
* `tel_minus`, `tel_plus` : the telescoping products, `P_{A-2}(k) A = P_A(k)(A - 2k)` and
  `P_{A+2}(k)(A - 2k + 2) = P_A(k)(A + 2)`.
* `create_norm` : **`a†_v f_k(p) = √((A - 2k)/A) f_k(p₁) - √(2(k + 1)/(A + 2)) f_{k+1}(ã_v p)`**.
* `annihilate_norm` : **`ã_v f_{k+1}(p) = √((A - 2k)/(A + 2)) f_{k+1}(ã_v p) + √(2(k + 1)/A) f_k(p₁)`**.

Here `p₁ = a†_v p - c L ã_v p` (seniority `m + 1`, so `A - 2`) and `ã_v p` (seniority `m - 1`, so `A + 2`) are the
reduced parts (`dbl_split`); the square roots are the Clebsch–Gordan coefficients of quasi-spin `1/2` with the
quasi-spin `A/4` of the multiplet, below the middle of the multiplet (`2k < A`).
-/

open TensorProduct exteriorPower

namespace Corep

/-! ### The ladder products -/

/-- `P_A(k) = ∏_{j<k} 2(j + 1)(A - 2j)`. -/
noncomputable def ladP (A : ℝ) (k : ℕ) : ℝ := ∏ j ∈ Finset.range k, (2 * ((j : ℝ) + 1) * (A - 2 * j))

lemma ladP_succ (A : ℝ) (k : ℕ) : ladP A (k + 1) = ladP A k * (2 * ((k : ℝ) + 1) * (A - 2 * k)) :=
  Finset.prod_range_succ _ _

lemma ladP_pos {A : ℝ} {k : ℕ} (h : 2 * (k : ℝ) < A + 2) : 0 < ladP A k := by
  refine Finset.prod_pos fun j hj => mul_pos (by positivity) ?_
  have : (j : ℝ) + 1 ≤ k := by exact_mod_cast Finset.mem_range.mp hj
  linarith

/-- `P_{A-2}(k) A = P_A(k)(A - 2k)`. -/
lemma tel_minus (A : ℝ) (k : ℕ) : ladP (A - 2) k * A = ladP A k * (A - 2 * k) := by
  induction k with
  | zero => simp [ladP]
  | succ k ih =>
    rw [ladP_succ, ladP_succ]
    push_cast
    linear_combination (2 * ((k : ℝ) + 1) * (A - 2 - 2 * k)) * ih

/-- `P_{A+2}(k)(A - 2k + 2) = P_A(k)(A + 2)`. -/
lemma tel_plus (A : ℝ) (k : ℕ) : ladP (A + 2) k * (A - 2 * k + 2) = ladP A k * (A + 2) := by
  induction k with
  | zero => simp [ladP]
  | succ k ih =>
    rw [ladP_succ, ladP_succ]
    push_cast
    linear_combination (2 * ((k : ℝ) + 1) * (A - 2 * k)) * ih

/-- `a/√P = √r/√Q` from `a² Q = r P`. -/
lemma sqrt_ratio {a r P Q : ℝ} (ha : 0 ≤ a) (_hr : 0 ≤ r) (hP : 0 < P) (hQ : 0 < Q) (h : a ^ 2 * Q = r * P) :
    a * (Real.sqrt P)⁻¹ = Real.sqrt r * (Real.sqrt Q)⁻¹ := by
  have e1 : a * (Real.sqrt P)⁻¹ = Real.sqrt (a ^ 2 / P) := by
    rw [Real.sqrt_div' _ hP.le, Real.sqrt_sq ha, div_eq_mul_inv]
  have e2 : Real.sqrt r * (Real.sqrt Q)⁻¹ = Real.sqrt (r / Q) := by
    rw [Real.sqrt_div' _ hQ.le, div_eq_mul_inv]
  rw [e1, e2]
  congr 1
  rw [div_eq_div_iff hP.ne' hQ.ne']
  exact h

/-- The normalization. -/
noncomputable def nfac (A : ℝ) (k : ℕ) : ℂ := (((Real.sqrt (ladP A k))⁻¹ : ℝ) : ℂ)

/-! ### The normalized states -/

variable {E : Type*} [AddCommGroup E] [Module ℂ E] {β : Bil E} {N : ℕ} (e : Module.Basis (Fin N) ℂ E)
  (bs : Fin N → E)

/-- **The normalized state** `f_k = Lᵏ p / √(P_A(k))`. -/
noncomputable def fst (A : ℝ) (k : ℕ) (p : ExteriorAlgebra ℂ E) : ExteriorAlgebra ℂ E :=
  nfac A k • (Lp e bs)^[k] p

/-- **`L f_k = √(2(k + 1)(A - 2k)) f_{k+1}`.** -/
theorem Lp_fst (A : ℝ) (k : ℕ) (hk : 2 * (k : ℝ) < A) (p : ExteriorAlgebra ℂ E) :
    Lp e bs (fst e bs A k p) = ((Real.sqrt (2 * ((k : ℝ) + 1) * (A - 2 * k)) : ℝ) : ℂ) • fst e bs A (k + 1) p := by
  have hf : 0 < 2 * ((k : ℝ) + 1) * (A - 2 * k) := by
    have : (0 : ℝ) < A - 2 * k := by linarith
    positivity
  have hP : 0 < ladP A k := ladP_pos (by linarith)
  have h : (Real.sqrt (ladP A k))⁻¹ = Real.sqrt (2 * ((k : ℝ) + 1) * (A - 2 * k)) *
      (Real.sqrt (ladP A (k + 1)))⁻¹ := by
    rw [ladP_succ, Real.sqrt_mul hP.le, mul_inv, mul_left_comm, mul_inv_cancel₀ (Real.sqrt_pos.mpr hf).ne',
      mul_one]
  rw [fst, fst, ← LpL_apply, map_smul, LpL_apply, ← Function.iterate_succ_apply' (Lp e bs), smul_smul, nfac, nfac,
    h, Complex.ofReal_mul]

variable (hβ : ∀ u w, β w u = -β u w) (hn : Nondeg β) (hd : ∀ i j, β (bs i) (e j) = if i = j then 1 else 0)
include hβ hn hd

/-- **`Λ f_{k+1} = -√(2(k + 1)(A - 2k)) f_k`** for primitive `p` of `m` electrons, `A = N - 2m`. -/
theorem Λp_fst {m : ℕ} {p : ExteriorAlgebra ℂ E} (hpm : p ∈ ⋀[ℂ]^m E) (hp : Λp e bs β p = 0) (A : ℝ)
    (hA : A = N - 2 * m) (k : ℕ) (hk : 2 * (k : ℝ) < A) :
    Λp e bs β (fst e bs A (k + 1) p) =
      -(((Real.sqrt (2 * ((k : ℝ) + 1) * (A - 2 * k)) : ℝ) : ℂ) • fst e bs A k p) := by
  have hf : 0 < 2 * ((k : ℝ) + 1) * (A - 2 * k) := by
    have : (0 : ℝ) < A - 2 * k := by linarith
    positivity
  have hP : 0 < ladP A k := ladP_pos (by linarith)
  have hs := (Real.sqrt_pos.mpr hf).ne'
  have h : (Real.sqrt (ladP A (k + 1)))⁻¹ * (2 * ((k : ℝ) + 1) * (2 * m - N + 2 * k)) =
      -(Real.sqrt (2 * ((k : ℝ) + 1) * (A - 2 * k)) * (Real.sqrt (ladP A k))⁻¹) := by
    have e2 : 2 * ((k : ℝ) + 1) * (2 * m - N + 2 * k) =
        -(Real.sqrt (2 * ((k : ℝ) + 1) * (A - 2 * k)) * Real.sqrt (2 * ((k : ℝ) + 1) * (A - 2 * k))) := by
      rw [Real.mul_self_sqrt hf.le, hA]; ring
    rw [ladP_succ, Real.sqrt_mul hP.le, e2]
    field_simp
  rw [fst, fst, ← ΛpL_apply, map_smul, ΛpL_apply, Λ_Lpow e bs hβ hn hd hpm hp, smul_smul, nfac, nfac]
  have hc : ((((Real.sqrt (ladP A (k + 1)))⁻¹ : ℝ) : ℂ) * ((2 * (k + 1) : ℂ) * (2 * m - N + 2 * k))) =
      -(((Real.sqrt (2 * ((k : ℝ) + 1) * (A - 2 * k)) : ℝ) : ℂ) * (((Real.sqrt (ladP A k))⁻¹ : ℝ) : ℂ)) := by
    have := congrArg (fun r : ℝ => (r : ℂ)) h
    push_cast at this ⊢
    linear_combination this
  rw [hc, neg_smul, smul_smul]

omit hβ hn hd in
/-- **Creation in the normalized basis**: `a†_v f_k(p) = √((A - 2k)/A) f_k(p₁) - √(2(k + 1)/(A + 2))
f_{k+1}(ã_v p)`. -/
theorem create_norm {m : ℕ} (v : E) (p : ExteriorAlgebra ℂ E) (A : ℝ) (hA : A = N - 2 * m) (k : ℕ)
    (hk : 2 * (k : ℝ) < A) :
    ExteriorAlgebra.ι ℂ v * fst e bs A k p =
      ((Real.sqrt ((A - 2 * k) / A) : ℝ) : ℂ) •
          fst e bs (A - 2) k (ExteriorAlgebra.ι ℂ v * p - ((2 * m : ℂ) - 2 - N)⁻¹ • Lp e bs (iw β v p)) -
        ((Real.sqrt (2 * ((k : ℝ) + 1) / (A + 2)) : ℝ) : ℂ) • fst e bs (A + 2) (k + 1) (iw β v p) := by
  have hA0 : 0 < A := by have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith
  have hA2 : A + 2 ≠ 0 := by linarith
  have hP : 0 < ladP A k := ladP_pos (by linarith)
  have hPm : 0 < ladP (A - 2) k := ladP_pos (by linarith)
  have hPp : 0 < ladP (A + 2) (k + 1) := ladP_pos (by push_cast; linarith)
  have h1 : (1 : ℝ) * (Real.sqrt (ladP A k))⁻¹ = Real.sqrt ((A - 2 * k) / A) * (Real.sqrt (ladP (A - 2) k))⁻¹ :=
    sqrt_ratio zero_le_one (div_nonneg (by linarith) hA0.le) hP hPm (by
      rw [one_pow, one_mul, div_mul_eq_mul_div, eq_div_iff hA0.ne']
      linear_combination tel_minus A k)
  have h2 : (A + 2)⁻¹ * (Real.sqrt (ladP A k))⁻¹ =
      Real.sqrt (2 * ((k : ℝ) + 1) / (A + 2)) * (Real.sqrt (ladP (A + 2) (k + 1)))⁻¹ :=
    sqrt_ratio (by positivity) (by positivity) hP hPp (by
      have t := tel_plus A k
      rw [ladP_succ]
      calc ((A + 2)⁻¹) ^ 2 * (ladP (A + 2) k * (2 * ((k : ℝ) + 1) * (A + 2 - 2 * k)))
          = ((A + 2)⁻¹) ^ 2 * (2 * ((k : ℝ) + 1) * (ladP (A + 2) k * (A - 2 * k + 2))) := by ring
        _ = ((A + 2)⁻¹) ^ 2 * (2 * ((k : ℝ) + 1) * (ladP A k * (A + 2))) := by rw [t]
        _ = 2 * ((k : ℝ) + 1) / (A + 2) * ladP A k := by field_simp)
  have hc : ((2 * m : ℂ) - 2 - N)⁻¹ = ((-(A + 2)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_neg, Complex.ofReal_inv, ← inv_neg]
    congr 1
    rw [hA]; push_cast; ring
  have E1 : ((Real.sqrt ((A - 2 * k) / A) : ℝ) : ℂ) * nfac (A - 2) k = nfac A k := by
    rw [nfac, nfac, ← Complex.ofReal_mul, ← h1, one_mul]
  have E2 : ((Real.sqrt (2 * ((k : ℝ) + 1) / (A + 2)) : ℝ) : ℂ) * nfac (A + 2) (k + 1) =
      -(nfac A k * ((2 * m : ℂ) - 2 - N)⁻¹) := by
    rw [nfac, nfac, ← Complex.ofReal_mul, ← h2, hc]
    push_cast; ring
  rw [fst, fst, fst, mul_smul_comm, create_multiplet (β := β) e bs v p ((2 * m : ℂ) - 2 - N)⁻¹ k, smul_add, smul_smul, smul_smul, smul_smul, E1, E2,
    neg_smul, sub_neg_eq_add]

/-- **Annihilation in the normalized basis**: `ã_v f_{k+1}(p) = √((A - 2k)/(A + 2)) f_{k+1}(ã_v p) +
√(2(k + 1)/A) f_k(p₁)`. -/
theorem annihilate_norm {m : ℕ} (v : E) (p : ExteriorAlgebra ℂ E) (A : ℝ) (hA : A = N - 2 * m) (k : ℕ)
    (hk : 2 * (k : ℝ) < A) :
    iw β v (fst e bs A (k + 1) p) =
      ((Real.sqrt ((A - 2 * k) / (A + 2)) : ℝ) : ℂ) • fst e bs (A + 2) (k + 1) (iw β v p) +
        ((Real.sqrt (2 * ((k : ℝ) + 1) / A) : ℝ) : ℂ) •
          fst e bs (A - 2) k (ExteriorAlgebra.ι ℂ v * p - ((2 * m : ℂ) - 2 - N)⁻¹ • Lp e bs (iw β v p)) := by
  have hA0 : 0 < A := by have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith
  have hA2 : A + 2 ≠ 0 := by linarith
  have hAk : 0 < A - 2 * k := by linarith
  have hP1 : 0 < ladP A (k + 1) := ladP_pos (by push_cast; linarith)
  have hPm : 0 < ladP (A - 2) k := ladP_pos (by linarith)
  have hPp : 0 < ladP (A + 2) (k + 1) := ladP_pos (by push_cast; linarith)
  have h3 : ((A - 2 * k) / (A + 2)) * (Real.sqrt (ladP A (k + 1)))⁻¹ =
      Real.sqrt ((A - 2 * k) / (A + 2)) * (Real.sqrt (ladP (A + 2) (k + 1)))⁻¹ :=
    sqrt_ratio (div_nonneg hAk.le (by linarith)) (div_nonneg hAk.le (by linarith)) hP1 hPp (by
      have t := tel_plus A (k + 1)
      push_cast at t
      calc ((A - 2 * k) / (A + 2)) ^ 2 * ladP (A + 2) (k + 1)
          = (A - 2 * k) * ((A + 2)⁻¹) ^ 2 * (ladP (A + 2) (k + 1) * (A - 2 * ((k : ℝ) + 1) + 2)) := by ring
        _ = (A - 2 * k) * ((A + 2)⁻¹) ^ 2 * (ladP A (k + 1) * (A + 2)) := by rw [t]
        _ = (A - 2 * k) / (A + 2) * ladP A (k + 1) := by field_simp)
  have h4 : (2 * ((k : ℝ) + 1)) * (Real.sqrt (ladP A (k + 1)))⁻¹ =
      Real.sqrt (2 * ((k : ℝ) + 1) / A) * (Real.sqrt (ladP (A - 2) k))⁻¹ :=
    sqrt_ratio (by positivity) (by positivity) hP1 hPm (by
      have t := tel_minus A k
      rw [ladP_succ]
      calc (2 * ((k : ℝ) + 1)) ^ 2 * ladP (A - 2) k = 4 * ((k : ℝ) + 1) ^ 2 / A * (ladP (A - 2) k * A) := by
            field_simp; ring
        _ = 4 * ((k : ℝ) + 1) ^ 2 / A * (ladP A k * (A - 2 * k)) := by rw [t]
        _ = 2 * ((k : ℝ) + 1) / A * (ladP A k * (2 * ((k : ℝ) + 1) * (A - 2 * k))) := by ring)
  have hc1 : (1 + 2 * ((k : ℂ) + 1) * ((2 * m : ℂ) - 2 - N)⁻¹) = (((A - 2 * k) / (A + 2) : ℝ) : ℂ) := by
    have hm : ((2 * m : ℂ) - 2 - N) = ((-(A + 2) : ℝ) : ℂ) := by rw [hA]; push_cast; ring
    have hA2' : (A : ℂ) + 2 ≠ 0 := by exact_mod_cast hA2
    rw [hm]
    push_cast
    field_simp
    ring
  have E3 : ((Real.sqrt ((A - 2 * k) / (A + 2)) : ℝ) : ℂ) * nfac (A + 2) (k + 1) =
      nfac A (k + 1) * (1 + 2 * ((k : ℂ) + 1) * ((2 * m : ℂ) - 2 - N)⁻¹) := by
    rw [nfac, nfac, ← Complex.ofReal_mul, ← h3, hc1, ← Complex.ofReal_mul, mul_comm]
  have E4 : ((Real.sqrt (2 * ((k : ℝ) + 1) / A) : ℝ) : ℂ) * nfac (A - 2) k = nfac A (k + 1) * (2 * ((k : ℂ) + 1)) := by
    rw [nfac, nfac, ← Complex.ofReal_mul, ← h4]
    push_cast; ring
  rw [fst, fst, fst, map_smul, annihilate_multiplet e bs hβ hn hd v p ((2 * m : ℂ) - 2 - N)⁻¹ k, smul_add, smul_smul, smul_smul, smul_smul,
    smul_smul, E3, E4]

end Corep
