import LeanFS.IStarI
import LeanFS.OStarTwist

/-!
# The channels `T₂`, `G` (in spin `3`) and `E₂′` (in spin `7/2`) of `I*`

In Klein's coordinates the monomial `x^(n-k) y^k` has the `S5`-eigenvalue `ε^(3n + 4k)` (`S5_mn`). The bases, rational
combinations of monomials of one weight each (`tools/istar_probe.py`):
* `T₂ ⊂ V 6` : `x³y³`, `3x⁵y - y⁶`, `x⁶ + 3xy⁵` (weights `0, 2, 3`);
* `G ⊂ V 6` : `x⁴y²`, `x²y⁴`, `2x⁵y + y⁶`, `x⁶ - 2xy⁵` (weights `1, 4, 2, 3`);
* `E₂′ ⊂ V 7` : `x⁷ - 7x²y⁵`, `7x⁵y² + y⁷` (weights `1, 4`).

* `mem_closure_I` : a subspace invariant under `S5`, `T2` and time reversal is invariant under `I* × Z₄`.
* `comp_mem`, `li_span`, `noeig_span`, `irr_span` : **a general criterion**: if `S5` acts on a family `e` with distinct
  eigenvalues and Klein's `T` has no zero entry on `e`, the span of `e` is irreducible (already for the linear
  elements); `e` is linearly independent, and the span has no other `S5`-eigenvalue.
* `T_T2`, `T_G`, `T_E2` : **the matrices `mT2`, `mG`, `mE2` of `T`**, entries in `ℚ(ε)`, all nonzero (`mT2_ne`, …;
  Bézout identities with `1 + ε + ε² + ε³ + ε⁴`). The identities are polynomial identities in `x, y, ε`, closed by
  `linear_combination q * eps_sum` with `q` computed by `tools/i2_gen.py`. Time reversal permutes the bases up
  to sign (`TR_T2`, …).
* `cT2`, `cG`, `cE2` : **the channels**, irreducible (`irr_T2`, …) with `D = ℝ` (`endo_T2`, …), of dimensions
  `3, 4, 2` (`finrank_T2`, …).
-/

open ComplexConjugate MvPolynomial

namespace IStar

open Corep Su2Corep SpinRestrict

/-- **A subspace invariant under `S5`, `T2` and `T` is invariant under `I* × Z₄`.** -/
theorem mem_closure_I {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (ρ : Cor (antiT (G₀ := Istar)) E) (p : Submodule ℂ E)
    (h5 : ∀ v ∈ p, ρ.op (s5, 1) v ∈ p) (h2 : ∀ v ∈ p, ρ.op (t2, 1) v ∈ p)
    (hT : ∀ v ∈ p, ρ.op (1, Multiplicative.ofAdd 1) v ∈ p) : ∀ g, ∀ v ∈ p, ρ.op g v ∈ p :=
  inv_of_closure (s := {S5, T2}) ρ p (by
    rintro g (rfl | rfl)
    exacts [h5, h2]) hT

/-! ### Monomials, `S5` and time reversal -/

lemma mv6_0 : (mono 6 0).1 = X 0 ^ 6 * X 1 ^ 0 := rfl
lemma mv6_1 : (mono 6 1).1 = X 0 ^ 5 * X 1 ^ 1 := rfl
lemma mv6_2 : (mono 6 2).1 = X 0 ^ 4 * X 1 ^ 2 := rfl
lemma mv6_3 : (mono 6 3).1 = X 0 ^ 3 * X 1 ^ 3 := rfl
lemma mv6_4 : (mono 6 4).1 = X 0 ^ 2 * X 1 ^ 4 := rfl
lemma mv6_5 : (mono 6 5).1 = X 0 ^ 1 * X 1 ^ 5 := rfl
lemma mv6_6 : (mono 6 6).1 = X 0 ^ 0 * X 1 ^ 6 := rfl
lemma mv7_0 : (mono 7 0).1 = X 0 ^ 7 * X 1 ^ 0 := rfl
lemma mv7_2 : (mono 7 2).1 = X 0 ^ 5 * X 1 ^ 2 := rfl
lemma mv7_5 : (mono 7 5).1 = X 0 ^ 2 * X 1 ^ 5 := rfl
lemma mv7_7 : (mono 7 7).1 = X 0 ^ 0 * X 1 ^ 7 := rfl

lemma ab6_0 : aT ^ 6 = -3 / 25 + 4 / 25 * ε ^ 2 + 4 / 25 * ε ^ 3 := by
  rw [aT]
  linear_combination (3 / 25 - 3 / 25 * ε - 4 / 25 * ε ^ 2 + 4 / 25 * ε ^ 4 + 3 / 25 * ε ^ 5 - 1874 / 15625 * ε ^ 6
    - 2489 / 15625 * ε ^ 7 + 36 / 15625 * ε ^ 8 + 2486 / 15625 * ε ^ 9 + 1601 / 15625 * ε ^ 10 - 2102 / 15625 * ε
    ^ 11 - 1622 / 15625 * ε ^ 12 + 1053 / 15625 * ε ^ 13 + 878 / 15625 * ε ^ 14 - 227 / 15625 * ε ^ 15 - 274 /
    15625 * ε ^ 16 - 14 / 15625 * ε ^ 17 + 36 / 15625 * ε ^ 18 + 11 / 15625 * ε ^ 19 + 1 / 15625 * ε ^ 20) *
    eps_sum
lemma ab6_1 : aT ^ 5 * bT = 1 / 25 - 3 / 25 * ε ^ 2 - 3 / 25 * ε ^ 3 := by
  rw [aT, bT]
  linear_combination (-1 / 25 + 1 / 25 * ε + 3 / 25 * ε ^ 2 - 3 / 25 * ε ^ 4 - 1 / 25 * ε ^ 5 + 623 / 15625 * ε ^ 6
    + 1858 / 15625 * ε ^ 7 - 32 / 15625 * ε ^ 8 - 1792 / 15625 * ε ^ 9 - 352 / 15625 * ε ^ 10 + 479 / 15625 * ε ^
    11 + 1059 / 15625 * ε ^ 12 + 64 / 15625 * ε ^ 13 - 816 / 15625 * ε ^ 14 - 146 / 15625 * ε ^ 15 + 273 / 15625 *
    ε ^ 16 + 83 / 15625 * ε ^ 17 - 32 / 15625 * ε ^ 18 - 17 / 15625 * ε ^ 19 - 2 / 15625 * ε ^ 20) * eps_sum
lemma ab6_2 : aT ^ 4 * bT ^ 2 = -2 / 25 + 1 / 25 * ε ^ 2 + 1 / 25 * ε ^ 3 := by
  rw [aT, bT]
  linear_combination (2 / 25 - 2 / 25 * ε - 1 / 25 * ε ^ 2 + 1 / 25 * ε ^ 4 + 2 / 25 * ε ^ 5 - 1246 / 15625 * ε ^ 6
    - 601 / 15625 * ε ^ 7 + 9 / 15625 * ε ^ 8 + 474 / 15625 * ε ^ 9 + 1129 / 15625 * ε ^ 10 - 883 / 15625 * ε ^ 11
    - 373 / 15625 * ε ^ 12 - 143 / 15625 * ε ^ 13 + 252 / 15625 * ε ^ 14 + 367 / 15625 * ε ^ 15 - 121 / 15625 * ε
    ^ 16 - 151 / 15625 * ε ^ 17 + 9 / 15625 * ε ^ 18 + 24 / 15625 * ε ^ 19 + 4 / 15625 * ε ^ 20) * eps_sum
lemma ab6_3 : aT ^ 3 * bT ^ 3 = -1 / 25 - 2 / 25 * ε ^ 2 - 2 / 25 * ε ^ 3 := by
  rw [aT, bT]
  linear_combination (1 / 25 - 1 / 25 * ε + 2 / 25 * ε ^ 2 - 2 / 25 * ε ^ 4 + 1 / 25 * ε ^ 5 - 633 / 15625 * ε ^ 6 +
    1222 / 15625 * ε ^ 7 + 42 / 15625 * ε ^ 8 - 1103 / 15625 * ε ^ 9 + 517 / 15625 * ε ^ 10 - 759 / 15625 * ε ^ 11
    + 1131 / 15625 * ε ^ 12 - 209 / 15625 * ε ^ 13 - 119 / 15625 * ε ^ 14 - 134 / 15625 * ε ^ 15 - 108 / 15625 * ε
    ^ 16 + 147 / 15625 * ε ^ 17 + 42 / 15625 * ε ^ 18 - 28 / 15625 * ε ^ 19 - 8 / 15625 * ε ^ 20) * eps_sum
lemma ab6_4 : aT ^ 2 * bT ^ 4 = -3 / 25 - 1 / 25 * ε ^ 2 - 1 / 25 * ε ^ 3 := by
  rw [aT, bT]
  linear_combination (3 / 25 - 3 / 25 * ε + 1 / 25 * ε ^ 2 - 1 / 25 * ε ^ 4 + 3 / 25 * ε ^ 5 - 1859 / 15625 * ε ^ 6
    + 641 / 15625 * ε ^ 7 - 104 / 15625 * ε ^ 8 - 609 / 15625 * ε ^ 9 + 1916 / 15625 * ε ^ 10 - 1932 / 15625 * ε ^
    11 + 1343 / 15625 * ε ^ 12 - 1292 / 15625 * ε ^ 13 + 718 / 15625 * ε ^ 14 - 57 / 15625 * ε ^ 15 + 41 / 15625 *
    ε ^ 16 + 16 / 15625 * ε ^ 17 - 104 / 15625 * ε ^ 18 + 16 / 15625 * ε ^ 19 + 16 / 15625 * ε ^ 20) * eps_sum
lemma ab6_5 : aT * bT ^ 5 = -4 / 25 - 3 / 25 * ε ^ 2 - 3 / 25 * ε ^ 3 := by
  rw [aT, bT]
  linear_combination (4 / 25 - 4 / 25 * ε + 3 / 25 * ε ^ 2 - 3 / 25 * ε ^ 4 + 4 / 25 * ε ^ 5 - 2532 / 15625 * ε ^ 6
    + 1923 / 15625 * ε ^ 7 + 48 / 15625 * ε ^ 8 - 2027 / 15625 * ε ^ 9 + 3018 / 15625 * ε ^ 10 - 3861 / 15625 * ε
    ^ 11 + 3979 / 15625 * ε ^ 12 - 2971 / 15625 * ε ^ 13 + 2104 / 15625 * ε ^ 14 - 1361 / 15625 * ε ^ 15 + 518 /
    15625 * ε ^ 16 - 152 / 15625 * ε ^ 17 + 48 / 15625 * ε ^ 18 + 48 / 15625 * ε ^ 19 - 32 / 15625 * ε ^ 20) *
    eps_sum
lemma ab6_6 : bT ^ 6 = -7 / 25 - 4 / 25 * ε ^ 2 - 4 / 25 * ε ^ 3 := by
  rw [bT]
  linear_combination (7 / 25 - 7 / 25 * ε + 4 / 25 * ε ^ 2 - 4 / 25 * ε ^ 4 + 7 / 25 * ε ^ 5 - 4311 / 15625 * ε ^ 6
    + 2244 / 15625 * ε ^ 7 + 624 / 15625 * ε ^ 8 - 3956 / 15625 * ε ^ 9 + 7139 / 15625 * ε ^ 10 - 8703 / 15625 * ε
    ^ 11 + 8837 / 15625 * ε ^ 12 - 8123 / 15625 * ε ^ 13 + 6337 / 15625 * ε ^ 14 - 4328 / 15625 * ε ^ 15 + 2764 /
    15625 * ε ^ 16 - 1456 / 15625 * ε ^ 17 + 624 / 15625 * ε ^ 18 - 256 / 15625 * ε ^ 19 + 64 / 15625 * ε ^ 20) *
    eps_sum
lemma ab7_0 : aT ^ 7 = 3 / 25 + 6 / 25 * ε + 1 / 5 * ε ^ 2 + 1 / 25 * ε ^ 3 := by
  rw [aT]
  linear_combination (-3 / 25 - 3 / 25 * ε + 1 / 25 * ε ^ 2 + 4 / 25 * ε ^ 3 + 1 / 25 * ε ^ 4 - 3 / 25 * ε ^ 5 - 3 /
    25 * ε ^ 6 + 3124 / 78125 * ε ^ 7 + 12487 / 78125 * ε ^ 8 + 3069 / 78125 * ε ^ 9 - 1882 / 15625 * ε ^ 10 -
    1798 / 15625 * ε ^ 11 + 3908 / 78125 * ε ^ 12 + 11514 / 78125 * ε ^ 13 - 412 / 78125 * ε ^ 14 - 1666 / 15625 *
    ε ^ 15 - 209 / 15625 * ε ^ 16 + 3537 / 78125 * ε ^ 17 + 986 / 78125 * ε ^ 18 - 783 / 78125 * ε ^ 19 - 77 /
    15625 * ε ^ 20 + 7 / 15625 * ε ^ 21 + 56 / 78125 * ε ^ 22 + 13 / 78125 * ε ^ 23 + 1 / 78125 * ε ^ 24) *
    eps_sum
lemma ab7_1 : aT ^ 6 * bT = -2 / 25 - 4 / 25 * ε - 3 / 25 * ε ^ 2 - 1 / 25 * ε ^ 3 := by
  rw [aT, bT]
  linear_combination (2 / 25 + 2 / 25 * ε - 1 / 25 * ε ^ 2 - 2 / 25 * ε ^ 3 - 1 / 25 * ε ^ 4 + 2 / 25 * ε ^ 5 + 2 /
    25 * ε ^ 6 - 3123 / 78125 * ε ^ 7 - 6229 / 78125 * ε ^ 8 - 3063 / 78125 * ε ^ 9 + 1239 / 15625 * ε ^ 10 + 1146
    / 15625 * ε ^ 11 - 3391 / 78125 * ε ^ 12 - 4513 / 78125 * ε ^ 13 - 1576 / 78125 * ε ^ 14 + 657 / 15625 * ε ^
    15 + 593 / 15625 * ε ^ 16 - 1549 / 78125 * ε ^ 17 - 1737 / 78125 * ε ^ 18 + 266 / 78125 * ε ^ 19 + 104 / 15625
    * ε ^ 20 + 11 / 15625 * ε ^ 21 - 62 / 78125 * ε ^ 22 - 21 / 78125 * ε ^ 23 - 2 / 78125 * ε ^ 24) * eps_sum
lemma ab7_2 : aT ^ 5 * bT ^ 2 = 1 / 25 + 2 / 25 * ε + 2 / 25 * ε ^ 2 := by
  rw [aT, bT]
  linear_combination (-1 / 25 - 1 / 25 * ε + 2 / 25 * ε ^ 3 - 1 / 25 * ε ^ 5 - 1 / 25 * ε ^ 6 - 4 / 78125 * ε ^ 7 +
    6218 / 78125 * ε ^ 8 - 49 / 78125 * ε ^ 9 - 588 / 15625 * ε ^ 10 - 532 / 15625 * ε ^ 11 - 418 / 78125 * ε ^ 12
    + 4871 / 78125 * ε ^ 13 + 252 / 78125 * ε ^ 14 - 319 / 15625 * ε ^ 15 - 306 / 15625 * ε ^ 16 - 252 / 78125 * ε
    ^ 17 + 1379 / 78125 * ε ^ 18 + 418 / 78125 * ε ^ 19 - 93 / 15625 * ε ^ 20 - 37 / 15625 * ε ^ 21 + 49 / 78125 *
    ε ^ 22 + 32 / 78125 * ε ^ 23 + 4 / 78125 * ε ^ 24) * eps_sum
lemma ab7_3 : aT ^ 4 * bT ^ 3 = -1 / 25 - 2 / 25 * ε - 1 / 25 * ε ^ 2 - 1 / 25 * ε ^ 3 := by
  rw [aT, bT]
  linear_combination (1 / 25 + 1 / 25 * ε - 1 / 25 * ε ^ 2 - 1 / 25 * ε ^ 4 + 1 / 25 * ε ^ 5 + 1 / 25 * ε ^ 6 - 3117
    / 78125 * ε ^ 7 + 44 / 78125 * ε ^ 8 - 3127 / 78125 * ε ^ 9 + 566 / 15625 * ε ^ 10 + 599 / 15625 * ε ^ 11 -
    2439 / 78125 * ε ^ 12 + 318 / 78125 * ε ^ 13 - 3054 / 78125 * ε ^ 14 + 408 / 15625 * ε ^ 15 + 217 / 15625 * ε
    ^ 16 - 71 / 78125 * ε ^ 17 - 318 / 78125 * ε ^ 18 - 686 / 78125 * ε ^ 19 + 26 / 15625 * ε ^ 20 + 59 / 15625 *
    ε ^ 21 + 2 / 78125 * ε ^ 22 - 44 / 78125 * ε ^ 23 - 8 / 78125 * ε ^ 24) * eps_sum
lemma ab7_4 : aT ^ 3 * bT ^ 4 = 1 / 25 * ε ^ 2 - 1 / 25 * ε ^ 3 := by
  rw [aT, bT]
  linear_combination (-1 / 25 * ε ^ 2 + 2 / 25 * ε ^ 3 - 1 / 25 * ε ^ 4 - 3141 / 78125 * ε ^ 7 + 6202 / 78125 * ε ^
    8 - 3021 / 78125 * ε ^ 9 + 48 / 15625 * ε ^ 10 - 53 / 15625 * ε ^ 11 - 3222 / 78125 * ε ^ 12 + 5744 / 78125 *
    ε ^ 13 - 3342 / 78125 * ε ^ 14 + 524 / 15625 * ε ^ 15 - 524 / 15625 * ε ^ 16 + 217 / 78125 * ε ^ 17 + 506 /
    78125 * ε ^ 18 + 97 / 78125 * ε ^ 19 + 53 / 15625 * ε ^ 20 - 48 / 15625 * ε ^ 21 - 104 / 78125 * ε ^ 22 + 48 /
    78125 * ε ^ 23 + 16 / 78125 * ε ^ 24) * eps_sum
lemma ab7_5 : aT ^ 2 * bT ^ 5 = -1 / 25 - 2 / 25 * ε - 2 / 25 * ε ^ 3 := by
  rw [aT, bT]
  linear_combination (1 / 25 + 1 / 25 * ε - 2 / 25 * ε ^ 2 + 2 / 25 * ε ^ 3 - 2 / 25 * ε ^ 4 + 1 / 25 * ε ^ 5 + 1 /
    25 * ε ^ 6 - 6218 / 78125 * ε ^ 7 + 6266 / 78125 * ε ^ 8 - 6458 / 78125 * ε ^ 9 + 649 / 15625 * ε ^ 10 + 611 /
    15625 * ε ^ 11 - 6181 / 78125 * ε ^ 12 + 7752 / 78125 * ε ^ 13 - 9691 / 78125 * ε ^ 14 + 1587 / 15625 * ε ^ 15
    - 962 / 15625 * ε ^ 16 + 3441 / 78125 * ε ^ 17 - 1502 / 78125 * ε ^ 18 - 69 / 78125 * ε ^ 19 + 14 / 15625 * ε
    ^ 20 - 24 / 15625 * ε ^ 21 + 208 / 78125 * ε ^ 22 - 16 / 78125 * ε ^ 23 - 32 / 78125 * ε ^ 24) * eps_sum
lemma ab7_6 : aT * bT ^ 6 = -1 / 25 - 2 / 25 * ε + 1 / 25 * ε ^ 2 - 3 / 25 * ε ^ 3 := by
  rw [aT, bT]
  linear_combination (1 / 25 + 1 / 25 * ε - 3 / 25 * ε ^ 2 + 4 / 25 * ε ^ 3 - 3 / 25 * ε ^ 4 + 1 / 25 * ε ^ 5 + 1 /
    25 * ε ^ 6 - 9439 / 78125 * ε ^ 7 + 12628 / 78125 * ε ^ 8 - 9359 / 78125 * ε ^ 9 + 577 / 15625 * ε ^ 10 + 853
    / 15625 * ε ^ 11 - 12863 / 78125 * ε ^ 12 + 18891 / 78125 * ε ^ 13 - 19818 / 78125 * ε ^ 14 + 3776 / 15625 * ε
    ^ 15 - 3151 / 15625 * ε ^ 16 + 10443 / 78125 * ε ^ 17 - 6391 / 78125 * ε ^ 18 + 3488 / 78125 * ε ^ 19 - 228 /
    15625 * ε ^ 20 + 48 / 15625 * ε ^ 21 - 16 / 78125 * ε ^ 22 - 128 / 78125 * ε ^ 23 + 64 / 78125 * ε ^ 24) *
    eps_sum
lemma ab7_7 : bT ^ 7 = -2 / 25 - 4 / 25 * ε + 1 / 25 * ε ^ 2 - 1 / 5 * ε ^ 3 := by
  rw [bT]
  linear_combination (2 / 25 + 2 / 25 * ε - 1 / 5 * ε ^ 2 + 6 / 25 * ε ^ 3 - 1 / 5 * ε ^ 4 + 2 / 25 * ε ^ 5 + 2 / 25
    * ε ^ 6 - 15497 / 78125 * ε ^ 7 + 18174 / 78125 * ε ^ 8 - 14057 / 78125 * ε ^ 9 + 466 / 15625 * ε ^ 10 + 2874
    / 15625 * ε ^ 11 - 29749 / 78125 * ε ^ 12 + 41428 / 78125 * ε ^ 13 - 48064 / 78125 * ε ^ 14 + 9408 / 15625 * ε
    ^ 15 - 8158 / 15625 * ε ^ 16 + 32439 / 78125 * ε ^ 17 - 22678 / 78125 * ε ^ 18 + 14124 / 78125 * ε ^ 19 - 1624
    / 15625 * ε ^ 20 + 784 / 15625 * ε ^ 21 - 1568 / 78125 * ε ^ 22 + 576 / 78125 * ε ^ 23 - 128 / 78125 * ε ^ 24)
    * eps_sum

/-- `S5` on `d • x^(n-q) y^q`. -/
lemma S5_mn {n : ℕ} (q : Fin (n + 1)) (w : ℕ) (hw : (3 * (n - q) + 12 * (q : ℕ)) % 5 = w) (d : ℂ) :
    (spinH Istar n).op (s5, 1) (d • mono n q) = ε ^ w • d • mono n q := by
  rw [spinH_smul, op_diagH s5 q s5_01 s5_10, s5_00, s5_11, ← pow_mul, ← pow_mul, ← pow_add, eps_pow, hw, smul_comm]

lemma S5_m1 {n : ℕ} (q : Fin (n + 1)) (w : ℕ) (hw : (3 * (n - q) + 12 * (q : ℕ)) % 5 = w) :
    (spinH Istar n).op (s5, 1) (mono n q) = ε ^ w • mono n q := by
  simpa using S5_mn q w hw 1

lemma T_C (c : ℂ) : Su2Corep.T (C c) = C (conj c) := by simp [Su2Corep.T, kap, sub_C]

lemma ne_of_eval {n : ℕ} {v : V n} (h : eval ![1, 1] v.1 ≠ 0) : v ≠ 0 := fun h0 => h (by rw [h0]; simp)

/-- Nonvanishing in `ℚ(ε)` from a Bézout identity with `1 + ε + ε² + ε³ + ε⁴`. -/
lemma ne_of_bez {p : ℂ} (u v : ℂ) (h : u * p + v * (1 + ε + ε ^ 2 + ε ^ 3 + ε ^ 4) = 1) : p ≠ 0 := fun hp => by
  rw [hp, eps_sum] at h
  simp at h

/-! ### Spans of weight vectors -/

section Span

variable {n m : ℕ} (e : Fin m → V n)

/-- An element of `I* × Z₄` that keeps the family `e` in its span keeps the span. -/
lemma op_span (g : Istar × Multiplicative (ZMod 4))
    (h : ∀ i, (spinH Istar n).op g (e i) ∈ Submodule.span ℂ (Set.range e)) :
    ∀ v ∈ Submodule.span ℂ (Set.range e), (spinH Istar n).op g v ∈ Submodule.span ℂ (Set.range e) := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact h i
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [(spinH Istar n).semilinear]
    exact Submodule.smul_mem _ _ hx

/-- **Invariance of the span** from `S5`, the matrix of `T2`, and time reversal. -/
theorem span_inv (w : Fin m → Fin 5) (hS : ∀ i, (spinH Istar n).op (s5, 1) (e i) = ε ^ (w i : ℕ) • e i)
    (M : Fin m → Fin m → ℂ) (hT : ∀ i, (spinH Istar n).op (t2, 1) (e i) = ∑ j, M i j • e j)
    (hR : ∀ i, ∃ j, ∃ s : ℂ, (spinH Istar n).op (1, Multiplicative.ofAdd 1) (e i) = s • e j) :
    ∀ g, ∀ v ∈ Submodule.span ℂ (Set.range e), (spinH Istar n).op g v ∈ Submodule.span ℂ (Set.range e) :=
  mem_closure_I (spinH Istar n) _
    (op_span e _ fun i => by
      rw [hS]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    (op_span e _ fun i => by
      rw [hT]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
    (op_span e _ fun i => by
      obtain ⟨j, s, h⟩ := hR i
      rw [h]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))

lemma nontriv_span (hne : ∀ i, e i ≠ 0) (i : Fin m) : Nontrivial (Submodule.span ℂ (Set.range e)) :=
  ⟨⟨⟨e i, Submodule.subset_span ⟨i, rfl⟩⟩, 0, fun h => hne i (congrArg Subtype.val h)⟩⟩

variable (w : Fin m → Fin 5) (hw : Function.Injective w)
  (hS : ∀ i, (spinH Istar n).op (s5, 1) (e i) = ε ^ (w i : ℕ) • e i)
include hw hS

/-- **Components**: an `S5`-invariant subspace contains the components along `e` of its elements. -/
lemma comp_mem {q : Submodule ℂ (V n)} (hq : ∀ v ∈ q, (spinH Istar n).op (s5, 1) v ∈ q) (c : Fin m → ℂ)
    (h : ∑ i, c i • e i ∈ q) (i : Fin m) : c i • e i ∈ q :=
  LS.extract q _ hq (fun t x => map_sum _ x t) (eps_inj.comp hw) Finset.univ (fun i => c i • e i)
    (fun i d => by
      simp only [Function.comp_apply]
      rw [spinH_smul, spinH_smul, hS]
      module) h i (Finset.mem_univ _)

omit hw hS in
lemma bot_inv' : ∀ v ∈ (⊥ : Submodule ℂ (V n)), (spinH Istar n).op (s5, 1) v ∈ (⊥ : Submodule ℂ (V n)) :=
  fun v hv => by
    rw [(Submodule.mem_bot ℂ).mp hv, map_zero]
    exact Submodule.zero_mem _

/-- **The family is linearly independent.** -/
lemma li_span (hne : ∀ i, e i ≠ 0) : LinearIndependent ℂ e := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have := comp_mem e w hw hS bot_inv' c (by rw [hc]; exact Submodule.zero_mem _) i
  exact (smul_eq_zero.mp ((Submodule.mem_bot ℂ).mp this)).resolve_right (hne i)

/-- **No other eigenvalue**: `S5 u = ε^k u` on the span with `ε^k` not an eigenvalue on `e` forces `u = 0`. -/
lemma noeig_span (hne : ∀ i, e i ≠ 0) (k : ℕ) (hk : ∀ i, ε ^ (w i : ℕ) ≠ ε ^ k) {u : V n}
    (hu : u ∈ Submodule.span ℂ (Set.range e)) (hSu : (spinH Istar n).op (s5, 1) u = ε ^ k • u) : u = 0 := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hu
  have hsum : ∑ i, (c i * (ε ^ (w i : ℕ) - ε ^ k)) • e i = 0 := by
    have h0 : (spinH Istar n).op (s5, 1) (∑ i, c i • e i) - ε ^ k • ∑ i, c i • e i = 0 := by rw [hSu, sub_self]
    rw [← h0, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [spinH_smul, hS]
    module
  have hc : ∀ i, c i = 0 := fun i => by
    have := comp_mem e w hw hS bot_inv' _ (by rw [hsum]; exact Submodule.zero_mem _) i
    have h1 := (smul_eq_zero.mp ((Submodule.mem_bot ℂ).mp this)).resolve_right (hne i)
    exact (mul_eq_zero.mp h1).resolve_right (sub_ne_zero.mpr (hk i))
  simp [hc]

variable (M : Fin m → Fin m → ℂ) (hM : ∀ i j, M i j ≠ 0)
  (hT : ∀ i, (spinH Istar n).op (t2, 1) (e i) = ∑ j, M i j • e j)
include hM hT

/-- From one vector of the family to all of them. -/
lemma all_mem {q : Submodule ℂ (V n)} (hq : ∀ h : Istar, ∀ v ∈ q, (spinH Istar n).op (h, 1) v ∈ q) {i : Fin m}
    (hi : e i ∈ q) (j : Fin m) : e j ∈ q :=
  (Submodule.smul_mem_iff q (hM i j)).mp (comp_mem e w hw hS (hq s5) (M i) (hT i ▸ hq t2 _ hi) j)

/-- **One nonzero vector of the family makes all of them nonzero.** -/
lemma ne_all {j : Fin m} (hj : e j ≠ 0) (i : Fin m) : e i ≠ 0 := fun hi => hj (by
  have h := hT i
  rw [hi, map_zero] at h
  have := comp_mem e w hw hS bot_inv' (M i) (by rw [← h]; exact Submodule.zero_mem _) j
  exact (smul_eq_zero.mp ((Submodule.mem_bot ℂ).mp this)).resolve_left (hM i j))

/-- **The span is irreducible**, already for the linear elements. -/
theorem irr_span
    (hinv : ∀ g, ∀ v ∈ Submodule.span ℂ (Set.range e), (spinH Istar n).op g v ∈ Submodule.span ℂ (Set.range e))
    (q : Submodule ℂ (Submodule.span ℂ (Set.range e)))
    (hq : ∀ h : Istar, ∀ v ∈ q, (subCor (spinH Istar n) _ hinv).op (h, 1) v ∈ q) : q = ⊥ ∨ q = ⊤ := by
  refine or_iff_not_imp_left.mpr fun hbot => ?_
  set q' := q.map (Submodule.span ℂ (Set.range e)).subtype
  have hq' : ∀ h : Istar, ∀ v ∈ q', (spinH Istar n).op (h, 1) v ∈ q' := by
    rintro h _ ⟨u, hu, rfl⟩
    exact ⟨_, hq h u hu, rfl⟩
  obtain ⟨u, hu, hu0⟩ := q.ne_bot_iff.mp hbot
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp u.2
  have hmem : ∑ i, c i • e i ∈ q' := by
    rw [hc]
    exact ⟨u, hu, rfl⟩
  obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
    by_contra! h0
    exact hu0 (Subtype.ext (by rw [← hc]; simp [h0]))
  have hall := all_mem e w hw hS M hM hT hq' ((Submodule.smul_mem_iff q' hi).mp (comp_mem e w hw hS (hq' s5) c hmem i))
  rw [eq_top_iff]
  intro v _
  have hv : v.1 ∈ q' := by
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp v.2
    rw [← hd]
    exact q'.sum_mem fun j _ => q'.smul_mem _ (hall j)
  obtain ⟨v', hv', e'⟩ := hv
  rwa [← Subtype.ext e']

end Span

/-! ### The channel `T₂`: `x³y³`, `3x⁵y - y⁶`, `x⁶ + 3xy⁵` in spin `3` -/

/-- The basis of `T₂`. -/
noncomputable def eT2 : Fin 3 → V 6 :=
  ![mono 6 3,
    (3 : ℂ) • mono 6 1 + (-1 : ℂ) • mono 6 6,
    mono 6 0 + (3 : ℂ) • mono 6 5]

/-- The `S5`-weights of the basis of `T₂`. -/
def wT2 : Fin 3 → Fin 5 := ![0, 2, 3]

/-- **The matrix of `T` on `T₂`**: `T (eT2 i) = ∑ j, mT2 i j • eT2 j`. -/
noncomputable def mT2 : Fin 3 → Fin 3 → ℂ :=
  ![![1 / 5 + 2 / 5 * ε ^ 2 + 2 / 5 * ε ^ 3, -1 / 25 - 2 / 25 * ε ^ 2 - 2 / 25 * ε ^ 3, -1 / 25 - 2 / 25 * ε ^ 2 - 2 /
      25 * ε ^ 3],
    ![-2 - 4 * ε ^ 2 - 4 * ε ^ 3, -3 / 5 - 1 / 5 * ε ^ 2 - 1 / 5 * ε ^ 3, 2 / 5 - 1 / 5 * ε ^ 2 - 1 / 5 * ε ^ 3],
    ![-2 - 4 * ε ^ 2 - 4 * ε ^ 3, 2 / 5 - 1 / 5 * ε ^ 2 - 1 / 5 * ε ^ 3, -3 / 5 - 1 / 5 * ε ^ 2 - 1 / 5 * ε ^ 3]]

lemma S_T2 : ∀ i, (spinH Istar 6).op (s5, 1) (eT2 i) = ε ^ (wT2 i : ℕ) • eT2 i := by
  intro i
  fin_cases i
  · exact S5_m1 (n := 6) 3 0 rfl
  · show (spinH Istar 6).op (s5, 1) ((3 : ℂ) • mono 6 1 + (-1 : ℂ) • mono 6 6) = ε ^ 2 • ((3 : ℂ) • mono 6 1 + (-1 :
      ℂ) • mono 6 6)
    rw [map_add, S5_mn (n := 6) 1 2 rfl, S5_mn (n := 6) 6 2 rfl, smul_add]
  · show (spinH Istar 6).op (s5, 1) (mono 6 0 + (3 : ℂ) • mono 6 5) = ε ^ 3 • (mono 6 0 + (3 : ℂ) • mono 6 5)
    rw [map_add, S5_m1 (n := 6) 0 3 rfl, S5_mn (n := 6) 5 3 rfl, smul_add]

/-- Time reversal on the basis of `T₂`: `eT2 i ↦ sT2 i • eT2 (rT2 i)`. -/
def rT2 : Fin 3 → Fin 3 := ![0, 2, 1]
noncomputable def sT2 : Fin 3 → ℂ := ![-1, -1, -1]

lemma TR_T2_0 : (spinH Istar 6).op (1, Multiplicative.ofAdd 1) (eT2 0) = (-1 : ℂ) • eT2 0 := by
  apply Subtype.ext
  rw [spinH_T, spin_op, act_tr]
  simp only [eT2, Fin.isValue, Matrix.cons_val_zero, mv6_3, map_mul, map_pow, OStar.T_X0, OStar.T_X1,
    SetLike.val_smul, neg_smul, one_smul]
  ring

lemma TR_T2_1 : (spinH Istar 6).op (1, Multiplicative.ofAdd 1) (eT2 1) = (-1 : ℂ) • eT2 2 := by
  apply Subtype.ext
  rw [spinH_T, spin_op, act_tr]
  simp only [eT2, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, Submodule.coe_add, SetLike.val_smul, mv6_1,
    pow_one, smul_eq_C_mul, map_ofNat, mv6_6, pow_zero, one_mul, neg_smul, one_smul, map_add, map_mul, map_pow,
    OStar.T_X0, OStar.T_X1, mul_neg, map_neg, Matrix.cons_val, smul_add, NegMemClass.coe_neg, mv6_0, mul_one, mv6_5]
  ring

lemma TR_T2_2 : (spinH Istar 6).op (1, Multiplicative.ofAdd 1) (eT2 2) = (-1 : ℂ) • eT2 1 := by
  apply Subtype.ext
  rw [spinH_T, spin_op, act_tr]
  simp only [eT2, Fin.isValue, Matrix.cons_val, Submodule.coe_add, mv6_0, pow_zero, mul_one, SetLike.val_smul, mv6_5,
    pow_one, smul_eq_C_mul, map_ofNat, map_add, map_pow, OStar.T_X0, map_mul, OStar.T_X1, Matrix.cons_val_one,
    Matrix.cons_val_zero, smul_add, neg_smul, one_smul, NegMemClass.coe_neg, mv6_1, mv6_6, one_mul, neg_neg]
  ring

lemma TR_T2 : ∀ i, (spinH Istar 6).op (1, Multiplicative.ofAdd 1) (eT2 i) = sT2 i • eT2 (rT2 i) := by
  intro i
  fin_cases i
  exacts [TR_T2_0, TR_T2_1, TR_T2_2]

lemma T_T2_0 : (spinH Istar 6).op (t2, 1) (eT2 0) = ∑ j, mT2 0 j • eT2 j := by
  apply Subtype.ext
  rw [spinH_lin]
  simp only [eT2, Fin.isValue, Matrix.cons_val_zero, mv6_3, map_mul, map_pow, mT2, one_div, Matrix.cons_val',
    Matrix.cons_val_fin_one, Fin.sum_univ_three, Matrix.cons_val_one, smul_add, Matrix.cons_val_two,
    Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.tail_cons, Matrix.head_cons, Submodule.coe_add, SetLike.val_smul,
    smul_eq_C_mul, C_add, mv6_1, pow_one, C_sub, mv6_6, pow_zero, one_mul, neg_smul, one_smul, smul_neg,
    mv6_0, mul_one, mv6_5]
  apply MvPolynomial.funext
  intro x
  simp only [Fin.isValue, map_mul, map_pow, OStar.eval_sub0, t2_00, t2_10, OStar.eval_sub1, t2_01, t2_11, neg_mul,
    map_ofNat, map_add, eval_C, eval_X, map_sub, map_neg]
  linear_combination (-x 0 ^ 3 * x 1 ^ 3) * ab6_0 + (3 * x 0 ^ 4 * x 1 ^ 2 - 3 * x 0 ^ 2 * x 1 ^ 4) * ab6_1 + (-3 *
    x 0 ^ 5 * x 1 + 9 * x 0 ^ 3 * x 1 ^ 3 - 3 * x 0 * x 1 ^ 5) * ab6_2 + (x 0 ^ 6 - 9 * x 0 ^ 4 * x 1 ^ 2 + 9 * x
    0 ^ 2 * x 1 ^ 4 - x 1 ^ 6) * ab6_3 + (3 * x 0 ^ 5 * x 1 - 9 * x 0 ^ 3 * x 1 ^ 3 + 3 * x 0 * x 1 ^ 5) * ab6_4 +
    (3 * x 0 ^ 4 * x 1 ^ 2 - 3 * x 0 ^ 2 * x 1 ^ 4) * ab6_5 + (x 0 ^ 3 * x 1 ^ 3) * ab6_6

lemma T_T2_1 : (spinH Istar 6).op (t2, 1) (eT2 1) = ∑ j, mT2 1 j • eT2 j := by
  apply Subtype.ext
  rw [spinH_lin]
  simp only [eT2, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, Submodule.coe_add, SetLike.val_smul, mv6_1,
    pow_one, smul_eq_C_mul, mv6_6, pow_zero, one_mul, neg_smul, one_smul, map_add, map_mul, map_pow, map_neg, mT2,
    one_div, Matrix.cons_val', Matrix.cons_val_fin_one, Fin.sum_univ_three, smul_add, Matrix.cons_val_two,
    Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.tail_cons, Matrix.head_cons, mv6_3, C_sub, 
    smul_neg, mv6_0, mul_one, mv6_5]
  apply MvPolynomial.funext
  intro x
  simp only [map_ofNat, Fin.isValue, map_add, map_mul, map_pow, OStar.eval_sub0, t2_00, t2_10, OStar.eval_sub1, t2_01,
    t2_11, neg_mul, map_neg, map_sub, eval_C, eval_X]
  linear_combination (-3 * x 0 ^ 5 * x 1 - x 1 ^ 6) * ab6_0 + (3 * x 0 ^ 6 - 15 * x 0 ^ 4 * x 1 ^ 2 + 6 * x 0 * x 1
    ^ 5) * ab6_1 + (15 * x 0 ^ 5 * x 1 - 30 * x 0 ^ 3 * x 1 ^ 3 - 15 * x 0 ^ 2 * x 1 ^ 4) * ab6_2 + (30 * x 0 ^ 4
    * x 1 ^ 2 + 20 * x 0 ^ 3 * x 1 ^ 3 - 30 * x 0 ^ 2 * x 1 ^ 4) * ab6_3 + (-15 * x 0 ^ 4 * x 1 ^ 2 + 30 * x 0 ^ 3
    * x 1 ^ 3 - 15 * x 0 * x 1 ^ 5) * ab6_4 + (6 * x 0 ^ 5 * x 1 + 15 * x 0 ^ 2 * x 1 ^ 4 - 3 * x 1 ^ 6) * ab6_5 +
    (-x 0 ^ 6 + 3 * x 0 * x 1 ^ 5) * ab6_6

lemma T_T2_2 : (spinH Istar 6).op (t2, 1) (eT2 2) = ∑ j, mT2 2 j • eT2 j := by
  apply Subtype.ext
  rw [spinH_lin]
  simp only [eT2, Fin.isValue, Matrix.cons_val_two, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.tail_cons,
    Matrix.head_cons, Submodule.coe_add, mv6_0, pow_zero, mul_one, SetLike.val_smul, mv6_5, pow_one, smul_eq_C_mul,
    map_add, map_pow, map_mul, mT2, one_div, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.head_fin_const,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, smul_add, mv6_3, C_sub, C_neg, mv6_1,
    mv6_6, one_mul, neg_smul, one_smul, smul_neg]
  apply MvPolynomial.funext
  intro x
  simp only [Fin.isValue, map_ofNat, map_add, map_pow, OStar.eval_sub0, t2_00, t2_10, map_mul, OStar.eval_sub1, t2_01,
    t2_11, neg_mul, map_sub, map_neg, eval_C, eval_X]
  linear_combination (x 0 ^ 6 - 3 * x 0 * x 1 ^ 5) * ab6_0 + (6 * x 0 ^ 5 * x 1 + 15 * x 0 ^ 2 * x 1 ^ 4 - 3 * x 1 ^
    6) * ab6_1 + (15 * x 0 ^ 4 * x 1 ^ 2 - 30 * x 0 ^ 3 * x 1 ^ 3 + 15 * x 0 * x 1 ^ 5) * ab6_2 + (30 * x 0 ^ 4 *
    x 1 ^ 2 + 20 * x 0 ^ 3 * x 1 ^ 3 - 30 * x 0 ^ 2 * x 1 ^ 4) * ab6_3 + (-15 * x 0 ^ 5 * x 1 + 30 * x 0 ^ 3 * x 1
    ^ 3 + 15 * x 0 ^ 2 * x 1 ^ 4) * ab6_4 + (3 * x 0 ^ 6 - 15 * x 0 ^ 4 * x 1 ^ 2 + 6 * x 0 * x 1 ^ 5) * ab6_5 +
    (3 * x 0 ^ 5 * x 1 + x 1 ^ 6) * ab6_6

/-- **`T` on the basis of `T₂`.** -/
lemma T_T2 : ∀ i, (spinH Istar 6).op (t2, 1) (eT2 i) = ∑ j, mT2 i j • eT2 j := by
  intro i
  fin_cases i
  exacts [T_T2_0, T_T2_1, T_T2_2]

lemma mT2_ne : ∀ i j, mT2 i j ≠ 0 := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact ne_of_bez (p := 1 / 5 + 2 / 5 * ε ^ 2 + 2 / 5 * ε ^ 3) (1 + 2 * ε ^ 2 + 2 * ε ^ 3) (4 / 5 - 4 / 5 * ε - 4
      / 5 * ε ^ 2) (by ring)
  · exact ne_of_bez (p := -1 / 25 - 2 / 25 * ε ^ 2 - 2 / 25 * ε ^ 3) (-5 - 10 * ε ^ 2 - 10 * ε ^ 3) (4 / 5 - 4 / 5 *
      ε - 4 / 5 * ε ^ 2) (by ring)
  · exact ne_of_bez (p := -1 / 25 - 2 / 25 * ε ^ 2 - 2 / 25 * ε ^ 3) (-5 - 10 * ε ^ 2 - 10 * ε ^ 3) (4 / 5 - 4 / 5 *
      ε - 4 / 5 * ε ^ 2) (by ring)
  · exact ne_of_bez (p := -2 - 4 * ε ^ 2 - 4 * ε ^ 3) (-1 / 10 - 1 / 5 * ε ^ 2 - 1 / 5 * ε ^ 3) (4 / 5 - 4 / 5 * ε -
      4 / 5 * ε ^ 2) (by ring)
  · exact ne_of_bez (p := -3 / 5 - 1 / 5 * ε ^ 2 - 1 / 5 * ε ^ 3) (-2 + ε ^ 2 + ε ^ 3) (-1 / 5 + 1 / 5 * ε + 1 / 5 *
      ε ^ 2) (by ring)
  · exact ne_of_bez (p := 2 / 5 - 1 / 5 * ε ^ 2 - 1 / 5 * ε ^ 3) (3 + ε ^ 2 + ε ^ 3) (-1 / 5 + 1 / 5 * ε + 1 / 5 * ε
      ^ 2) (by ring)
  · exact ne_of_bez (p := -2 - 4 * ε ^ 2 - 4 * ε ^ 3) (-1 / 10 - 1 / 5 * ε ^ 2 - 1 / 5 * ε ^ 3) (4 / 5 - 4 / 5 * ε -
      4 / 5 * ε ^ 2) (by ring)
  · exact ne_of_bez (p := 2 / 5 - 1 / 5 * ε ^ 2 - 1 / 5 * ε ^ 3) (3 + ε ^ 2 + ε ^ 3) (-1 / 5 + 1 / 5 * ε + 1 / 5 * ε
      ^ 2) (by ring)
  · exact ne_of_bez (p := -3 / 5 - 1 / 5 * ε ^ 2 - 1 / 5 * ε ^ 3) (-2 + ε ^ 2 + ε ^ 3) (-1 / 5 + 1 / 5 * ε + 1 / 5 *
      ε ^ 2) (by ring)

lemma wT2_inj : Function.Injective wT2 := by decide

lemma eT2_ne : ∀ i, eT2 i ≠ 0 :=
  ne_all eT2 wT2 wT2_inj S_T2 mT2 mT2_ne T_T2 (j := 0) (mono_ne 6 3)

/-- **The space of `T₂`.** -/
noncomputable abbrev pT2 : Submodule ℂ (V 6) := Submodule.span ℂ (Set.range eT2)

theorem inv_T2 : ∀ g, ∀ v ∈ pT2, (spinH Istar 6).op g v ∈ pT2 :=
  span_inv eT2 wT2 S_T2 mT2 T_T2 fun i => ⟨_, _, TR_T2 i⟩

/-- **The channel `T₂`.** -/
noncomputable def cT2 : Cor (antiT (G₀ := Istar)) pT2 := subCor (spinH Istar 6) pT2 inv_T2

instance : Nontrivial pT2 := nontriv_span eT2 eT2_ne 0

theorem irr_lin_T2 (q : Submodule ℂ pT2) (hq : ∀ h : Istar, ∀ v ∈ q, cT2.op (h, 1) v ∈ q) :
    q = ⊥ ∨ q = ⊤ :=
  irr_span eT2 wT2 wT2_inj S_T2 mT2 mT2_ne T_T2 inv_T2 q hq

/-- **`T₂` is irreducible.** -/
theorem irr_T2 : Irreducible cT2 := ⟨inferInstance, fun q hq => irr_lin_T2 q fun h => hq (h, 1)⟩

/-- **`D = ℝ` for `T₂`.** -/
theorem endo_T2 {f : pT2 →ₗ[ℂ] pT2} (hf : Comm cT2 cT2 f) : ∃ x : ℝ, ∀ v, f v = (x : ℂ) • v :=
  endo_real_of_lin irr_lin_T2 hf

/-- **`T₂` has dimension `3`.** -/
theorem finrank_T2 : Module.finrank ℂ pT2 = 3 := by
  rw [pT2, finrank_span_eq_card (li_span eT2 wT2 wT2_inj S_T2 eT2_ne), Fintype.card_fin]

/-! ### The channel `G`: `x⁴y²`, `x²y⁴`, `2x⁵y + y⁶`, `x⁶ - 2xy⁵` in spin `3` -/

/-- The basis of `G`. -/
noncomputable def eG : Fin 4 → V 6 :=
  ![mono 6 2,
    mono 6 4,
    (2 : ℂ) • mono 6 1 + mono 6 6,
    mono 6 0 + (-2 : ℂ) • mono 6 5]

/-- The `S5`-weights of the basis of `G`. -/
def wG : Fin 4 → Fin 5 := ![1, 4, 2, 3]

/-- **The matrix of `T` on `G`**: `T (eG i) = ∑ j, mG i j • eG j`. -/
noncomputable def mG : Fin 4 → Fin 4 → ℂ :=
  ![![-1 / 5 - 2 / 5 * ε ^ 2 - 2 / 5 * ε ^ 3, 1 / 5 + 2 / 5 * ε ^ 2 + 2 / 5 * ε ^ 3, -3 / 25 - 1 / 25 * ε ^ 2 - 1 / 25
      * ε ^ 3, -2 / 25 + 1 / 25 * ε ^ 2 + 1 / 25 * ε ^ 3],
    ![1 / 5 + 2 / 5 * ε ^ 2 + 2 / 5 * ε ^ 3, -1 / 5 - 2 / 5 * ε ^ 2 - 2 / 5 * ε ^ 3, -2 / 25 + 1 / 25 * ε ^ 2 + 1 / 25
      * ε ^ 3, -3 / 25 - 1 / 25 * ε ^ 2 - 1 / 25 * ε ^ 3],
    ![-3 - ε ^ 2 - ε ^ 3, -2 + ε ^ 2 + ε ^ 3, 1 / 5 + 2 / 5 * ε ^ 2 + 2 / 5 * ε ^ 3, -1 / 5 - 2 / 5 * ε ^ 2 - 2 / 5 *
      ε ^ 3],
    ![-2 + ε ^ 2 + ε ^ 3, -3 - ε ^ 2 - ε ^ 3, -1 / 5 - 2 / 5 * ε ^ 2 - 2 / 5 * ε ^ 3, 1 / 5 + 2 / 5 * ε ^ 2 + 2 / 5 *
      ε ^ 3]]

lemma S_G : ∀ i, (spinH Istar 6).op (s5, 1) (eG i) = ε ^ (wG i : ℕ) • eG i := by
  intro i
  fin_cases i
  · exact S5_m1 (n := 6) 2 1 rfl
  · exact S5_m1 (n := 6) 4 4 rfl
  · show (spinH Istar 6).op (s5, 1) ((2 : ℂ) • mono 6 1 + mono 6 6) = ε ^ 2 • ((2 : ℂ) • mono 6 1 + mono 6 6)
    rw [map_add, S5_mn (n := 6) 1 2 rfl, S5_m1 (n := 6) 6 2 rfl, smul_add]
  · show (spinH Istar 6).op (s5, 1) (mono 6 0 + (-2 : ℂ) • mono 6 5) = ε ^ 3 • (mono 6 0 + (-2 : ℂ) • mono 6 5)
    rw [map_add, S5_m1 (n := 6) 0 3 rfl, S5_mn (n := 6) 5 3 rfl, smul_add]

/-- Time reversal on the basis of `G`: `eG i ↦ sG i • eG (rG i)`. -/
def rG : Fin 4 → Fin 4 := ![1, 0, 3, 2]
noncomputable def sG : Fin 4 → ℂ := ![1, 1, 1, 1]

lemma TR_G_0 : (spinH Istar 6).op (1, Multiplicative.ofAdd 1) (eG 0) = (1 : ℂ) • eG 1 := by
  apply Subtype.ext
  rw [spinH_T, spin_op, act_tr]
  simp only [eG, Fin.isValue, Matrix.cons_val_zero, mv6_2, map_mul, map_pow, OStar.T_X0, OStar.T_X1, even_two,
    Even.neg_pow, Matrix.cons_val_one, one_smul, mv6_4]
  ring

lemma TR_G_1 : (spinH Istar 6).op (1, Multiplicative.ofAdd 1) (eG 1) = (1 : ℂ) • eG 0 := by
  apply Subtype.ext
  rw [spinH_T, spin_op, act_tr]
  simp only [eG, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, mv6_4, map_mul, map_pow, OStar.T_X0,
    OStar.T_X1, one_smul, mv6_2]
  ring

lemma TR_G_2 : (spinH Istar 6).op (1, Multiplicative.ofAdd 1) (eG 2) = (1 : ℂ) • eG 3 := by
  apply Subtype.ext
  rw [spinH_T, spin_op, act_tr]
  simp only [eG, Fin.isValue, Matrix.cons_val, Submodule.coe_add, SetLike.val_smul, mv6_1, pow_one, smul_eq_C_mul,
    map_ofNat, mv6_6, pow_zero, one_mul, map_add, map_mul, map_pow, OStar.T_X0, OStar.T_X1, mul_neg, smul_add,
    one_smul, mv6_0, mul_one, mv6_5, neg_smul]
  ring

lemma TR_G_3 : (spinH Istar 6).op (1, Multiplicative.ofAdd 1) (eG 3) = (1 : ℂ) • eG 2 := by
  apply Subtype.ext
  rw [spinH_T, spin_op, act_tr]
  simp only [eG, Fin.isValue, Matrix.cons_val, Submodule.coe_add, mv6_0, pow_zero, mul_one, SetLike.val_smul, mv6_5,
    pow_one, neg_smul, smul_eq_C_mul, map_ofNat, map_add, map_pow, OStar.T_X0, map_neg, map_mul, OStar.T_X1, smul_add,
    one_smul, mv6_1, mv6_6, one_mul]
  ring

lemma TR_G : ∀ i, (spinH Istar 6).op (1, Multiplicative.ofAdd 1) (eG i) = sG i • eG (rG i) := by
  intro i
  fin_cases i
  exacts [TR_G_0, TR_G_1, TR_G_2, TR_G_3]

lemma T_G_0 : (spinH Istar 6).op (t2, 1) (eG 0) = ∑ j, mG 0 j • eG j := by
  apply Subtype.ext
  rw [spinH_lin]
  simp only [eG, Fin.isValue, Matrix.cons_val_zero, mv6_2, map_mul, map_pow, mG, one_div, Matrix.cons_val',
    Matrix.cons_val_fin_one, Fin.sum_univ_four, Matrix.cons_val_one, Matrix.cons_val_two, Nat.succ_eq_add_one,
    Nat.reduceAdd, Matrix.tail_cons, Matrix.head_cons, smul_add, Matrix.cons_val_three, Submodule.coe_add,
    SetLike.val_smul, smul_eq_C_mul, C_sub, mv6_4, C_add, mv6_1, pow_one, mv6_6, pow_zero, one_mul,
    mv6_0, mul_one, mv6_5, neg_smul, smul_neg]
  apply MvPolynomial.funext
  intro x
  simp only [Fin.isValue, map_mul, map_pow, OStar.eval_sub0, t2_00, t2_10, OStar.eval_sub1, t2_01, t2_11, neg_mul,
    map_ofNat, map_add, map_sub, eval_C, eval_X, map_neg]
  linear_combination (x 0 ^ 4 * x 1 ^ 2) * ab6_0 + (-2 * x 0 ^ 5 * x 1 + 4 * x 0 ^ 3 * x 1 ^ 3) * ab6_1 + (x 0 ^ 6 -
    8 * x 0 ^ 4 * x 1 ^ 2 + 6 * x 0 ^ 2 * x 1 ^ 4) * ab6_2 + (4 * x 0 ^ 5 * x 1 - 12 * x 0 ^ 3 * x 1 ^ 3 + 4 * x 0
    * x 1 ^ 5) * ab6_3 + (6 * x 0 ^ 4 * x 1 ^ 2 - 8 * x 0 ^ 2 * x 1 ^ 4 + x 1 ^ 6) * ab6_4 + (4 * x 0 ^ 3 * x 1 ^
    3 - 2 * x 0 * x 1 ^ 5) * ab6_5 + (x 0 ^ 2 * x 1 ^ 4) * ab6_6

lemma T_G_1 : (spinH Istar 6).op (t2, 1) (eG 1) = ∑ j, mG 1 j • eG j := by
  apply Subtype.ext
  rw [spinH_lin]
  simp only [eG, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, mv6_4, map_mul, map_pow, mG, one_div,
    Matrix.cons_val', Matrix.cons_val_fin_one, Fin.sum_univ_four, Matrix.cons_val_two, Nat.succ_eq_add_one,
    Nat.reduceAdd, Matrix.tail_cons, Matrix.head_cons, smul_add, Matrix.cons_val_three, Submodule.coe_add,
    SetLike.val_smul, mv6_2, smul_eq_C_mul, C_add, C_sub, mv6_1, pow_one, mv6_6, pow_zero, one_mul,
    mv6_0, mul_one, mv6_5, neg_smul, smul_neg]
  apply MvPolynomial.funext
  intro x
  simp only [Fin.isValue, map_mul, map_pow, OStar.eval_sub0, t2_00, t2_10, OStar.eval_sub1, t2_01, t2_11, neg_mul,
    map_ofNat, map_add, eval_C, eval_X, map_sub, map_neg]
  linear_combination (x 0 ^ 2 * x 1 ^ 4) * ab6_0 + (-4 * x 0 ^ 3 * x 1 ^ 3 + 2 * x 0 * x 1 ^ 5) * ab6_1 + (6 * x 0 ^
    4 * x 1 ^ 2 - 8 * x 0 ^ 2 * x 1 ^ 4 + x 1 ^ 6) * ab6_2 + (-4 * x 0 ^ 5 * x 1 + 12 * x 0 ^ 3 * x 1 ^ 3 - 4 * x
    0 * x 1 ^ 5) * ab6_3 + (x 0 ^ 6 - 8 * x 0 ^ 4 * x 1 ^ 2 + 6 * x 0 ^ 2 * x 1 ^ 4) * ab6_4 + (2 * x 0 ^ 5 * x 1
    - 4 * x 0 ^ 3 * x 1 ^ 3) * ab6_5 + (x 0 ^ 4 * x 1 ^ 2) * ab6_6

lemma T_G_2 : (spinH Istar 6).op (t2, 1) (eG 2) = ∑ j, mG 2 j • eG j := by
  apply Subtype.ext
  rw [spinH_lin]
  simp only [eG, Fin.isValue, Matrix.cons_val_two, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.tail_cons,
    Matrix.head_cons, Submodule.coe_add, SetLike.val_smul, mv6_1, pow_one, smul_eq_C_mul, mv6_6, pow_zero, one_mul,
    map_add, map_mul, map_pow, mG, one_div, Matrix.cons_val', Matrix.cons_val_fin_one, Fin.sum_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, smul_add, Matrix.cons_val_three, mv6_2, C_sub, C_neg, mv6_4,
    mv6_0, mul_one, mv6_5, neg_smul, smul_neg]
  apply MvPolynomial.funext
  intro x
  simp only [map_ofNat, Fin.isValue, map_add, map_mul, map_pow, OStar.eval_sub0, t2_00, t2_10, OStar.eval_sub1, t2_01,
    t2_11, neg_mul, map_sub, map_neg, eval_C, eval_X]
  linear_combination (-2 * x 0 ^ 5 * x 1 + x 1 ^ 6) * ab6_0 + (2 * x 0 ^ 6 - 10 * x 0 ^ 4 * x 1 ^ 2 - 6 * x 0 * x 1
    ^ 5) * ab6_1 + (10 * x 0 ^ 5 * x 1 - 20 * x 0 ^ 3 * x 1 ^ 3 + 15 * x 0 ^ 2 * x 1 ^ 4) * ab6_2 + (20 * x 0 ^ 4
    * x 1 ^ 2 - 20 * x 0 ^ 3 * x 1 ^ 3 - 20 * x 0 ^ 2 * x 1 ^ 4) * ab6_3 + (15 * x 0 ^ 4 * x 1 ^ 2 + 20 * x 0 ^ 3
    * x 1 ^ 3 - 10 * x 0 * x 1 ^ 5) * ab6_4 + (-6 * x 0 ^ 5 * x 1 + 10 * x 0 ^ 2 * x 1 ^ 4 - 2 * x 1 ^ 6) * ab6_5
    + (x 0 ^ 6 + 2 * x 0 * x 1 ^ 5) * ab6_6

lemma T_G_3 : (spinH Istar 6).op (t2, 1) (eG 3) = ∑ j, mG 3 j • eG j := by
  apply Subtype.ext
  rw [spinH_lin]
  simp only [eG, Fin.isValue, Matrix.cons_val_three, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.tail_cons,
    Matrix.head_cons, Submodule.coe_add, mv6_0, pow_zero, mul_one, SetLike.val_smul, mv6_5, pow_one, neg_smul,
    smul_eq_C_mul, map_add, map_pow, map_neg, map_mul, mG, one_div, Matrix.cons_val', Matrix.cons_val_fin_one,
    Matrix.head_fin_const, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    smul_add, mv6_2, mv6_4, C_sub, mv6_1, mv6_6, one_mul, smul_neg]
  apply MvPolynomial.funext
  intro x
  simp only [Fin.isValue, map_ofNat, map_add, map_pow, OStar.eval_sub0, t2_00, t2_10, map_neg, map_mul,
    OStar.eval_sub1, t2_01, t2_11, neg_mul, eval_C, eval_X, map_sub]
  linear_combination (x 0 ^ 6 + 2 * x 0 * x 1 ^ 5) * ab6_0 + (6 * x 0 ^ 5 * x 1 - 10 * x 0 ^ 2 * x 1 ^ 4 + 2 * x 1 ^
    6) * ab6_1 + (15 * x 0 ^ 4 * x 1 ^ 2 + 20 * x 0 ^ 3 * x 1 ^ 3 - 10 * x 0 * x 1 ^ 5) * ab6_2 + (-20 * x 0 ^ 4 *
    x 1 ^ 2 + 20 * x 0 ^ 3 * x 1 ^ 3 + 20 * x 0 ^ 2 * x 1 ^ 4) * ab6_3 + (10 * x 0 ^ 5 * x 1 - 20 * x 0 ^ 3 * x 1
    ^ 3 + 15 * x 0 ^ 2 * x 1 ^ 4) * ab6_4 + (-2 * x 0 ^ 6 + 10 * x 0 ^ 4 * x 1 ^ 2 + 6 * x 0 * x 1 ^ 5) * ab6_5 +
    (-2 * x 0 ^ 5 * x 1 + x 1 ^ 6) * ab6_6

/-- **`T` on the basis of `G`.** -/
lemma T_G : ∀ i, (spinH Istar 6).op (t2, 1) (eG i) = ∑ j, mG i j • eG j := by
  intro i
  fin_cases i
  exacts [T_G_0, T_G_1, T_G_2, T_G_3]

lemma mG_ne : ∀ i j, mG i j ≠ 0 := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact ne_of_bez (p := -1 / 5 - 2 / 5 * ε ^ 2 - 2 / 5 * ε ^ 3) (-1 - 2 * ε ^ 2 - 2 * ε ^ 3) (4 / 5 - 4 / 5 * ε -
      4 / 5 * ε ^ 2) (by ring)
  · exact ne_of_bez (p := 1 / 5 + 2 / 5 * ε ^ 2 + 2 / 5 * ε ^ 3) (1 + 2 * ε ^ 2 + 2 * ε ^ 3) (4 / 5 - 4 / 5 * ε - 4
      / 5 * ε ^ 2) (by ring)
  · exact ne_of_bez (p := -3 / 25 - 1 / 25 * ε ^ 2 - 1 / 25 * ε ^ 3) (-10 + 5 * ε ^ 2 + 5 * ε ^ 3) (-1 / 5 + 1 / 5 *
      ε + 1 / 5 * ε ^ 2) (by ring)
  · exact ne_of_bez (p := -2 / 25 + 1 / 25 * ε ^ 2 + 1 / 25 * ε ^ 3) (-15 - 5 * ε ^ 2 - 5 * ε ^ 3) (-1 / 5 + 1 / 5 *
      ε + 1 / 5 * ε ^ 2) (by ring)
  · exact ne_of_bez (p := 1 / 5 + 2 / 5 * ε ^ 2 + 2 / 5 * ε ^ 3) (1 + 2 * ε ^ 2 + 2 * ε ^ 3) (4 / 5 - 4 / 5 * ε - 4
      / 5 * ε ^ 2) (by ring)
  · exact ne_of_bez (p := -1 / 5 - 2 / 5 * ε ^ 2 - 2 / 5 * ε ^ 3) (-1 - 2 * ε ^ 2 - 2 * ε ^ 3) (4 / 5 - 4 / 5 * ε -
      4 / 5 * ε ^ 2) (by ring)
  · exact ne_of_bez (p := -2 / 25 + 1 / 25 * ε ^ 2 + 1 / 25 * ε ^ 3) (-15 - 5 * ε ^ 2 - 5 * ε ^ 3) (-1 / 5 + 1 / 5 *
      ε + 1 / 5 * ε ^ 2) (by ring)
  · exact ne_of_bez (p := -3 / 25 - 1 / 25 * ε ^ 2 - 1 / 25 * ε ^ 3) (-10 + 5 * ε ^ 2 + 5 * ε ^ 3) (-1 / 5 + 1 / 5 *
      ε + 1 / 5 * ε ^ 2) (by ring)
  · exact ne_of_bez (p := -3 - ε ^ 2 - ε ^ 3) (-2 / 5 + 1 / 5 * ε ^ 2 + 1 / 5 * ε ^ 3) (-1 / 5 + 1 / 5 * ε + 1 / 5 *
      ε ^ 2) (by ring)
  · exact ne_of_bez (p := -2 + ε ^ 2 + ε ^ 3) (-3 / 5 - 1 / 5 * ε ^ 2 - 1 / 5 * ε ^ 3) (-1 / 5 + 1 / 5 * ε + 1 / 5 *
      ε ^ 2) (by ring)
  · exact ne_of_bez (p := 1 / 5 + 2 / 5 * ε ^ 2 + 2 / 5 * ε ^ 3) (1 + 2 * ε ^ 2 + 2 * ε ^ 3) (4 / 5 - 4 / 5 * ε - 4
      / 5 * ε ^ 2) (by ring)
  · exact ne_of_bez (p := -1 / 5 - 2 / 5 * ε ^ 2 - 2 / 5 * ε ^ 3) (-1 - 2 * ε ^ 2 - 2 * ε ^ 3) (4 / 5 - 4 / 5 * ε -
      4 / 5 * ε ^ 2) (by ring)
  · exact ne_of_bez (p := -2 + ε ^ 2 + ε ^ 3) (-3 / 5 - 1 / 5 * ε ^ 2 - 1 / 5 * ε ^ 3) (-1 / 5 + 1 / 5 * ε + 1 / 5 *
      ε ^ 2) (by ring)
  · exact ne_of_bez (p := -3 - ε ^ 2 - ε ^ 3) (-2 / 5 + 1 / 5 * ε ^ 2 + 1 / 5 * ε ^ 3) (-1 / 5 + 1 / 5 * ε + 1 / 5 *
      ε ^ 2) (by ring)
  · exact ne_of_bez (p := -1 / 5 - 2 / 5 * ε ^ 2 - 2 / 5 * ε ^ 3) (-1 - 2 * ε ^ 2 - 2 * ε ^ 3) (4 / 5 - 4 / 5 * ε -
      4 / 5 * ε ^ 2) (by ring)
  · exact ne_of_bez (p := 1 / 5 + 2 / 5 * ε ^ 2 + 2 / 5 * ε ^ 3) (1 + 2 * ε ^ 2 + 2 * ε ^ 3) (4 / 5 - 4 / 5 * ε - 4
      / 5 * ε ^ 2) (by ring)

lemma wG_inj : Function.Injective wG := by decide

lemma eG_ne : ∀ i, eG i ≠ 0 :=
  ne_all eG wG wG_inj S_G mG mG_ne T_G (j := 0) (mono_ne 6 2)

/-- **The space of `G`.** -/
noncomputable abbrev pG : Submodule ℂ (V 6) := Submodule.span ℂ (Set.range eG)

theorem inv_G : ∀ g, ∀ v ∈ pG, (spinH Istar 6).op g v ∈ pG :=
  span_inv eG wG S_G mG T_G fun i => ⟨_, _, TR_G i⟩

/-- **The channel `G`.** -/
noncomputable def cG : Cor (antiT (G₀ := Istar)) pG := subCor (spinH Istar 6) pG inv_G

instance : Nontrivial pG := nontriv_span eG eG_ne 0

theorem irr_lin_G (q : Submodule ℂ pG) (hq : ∀ h : Istar, ∀ v ∈ q, cG.op (h, 1) v ∈ q) :
    q = ⊥ ∨ q = ⊤ :=
  irr_span eG wG wG_inj S_G mG mG_ne T_G inv_G q hq

/-- **`G` is irreducible.** -/
theorem irr_G : Irreducible cG := ⟨inferInstance, fun q hq => irr_lin_G q fun h => hq (h, 1)⟩

/-- **`D = ℝ` for `G`.** -/
theorem endo_G {f : pG →ₗ[ℂ] pG} (hf : Comm cG cG f) : ∃ x : ℝ, ∀ v, f v = (x : ℂ) • v :=
  endo_real_of_lin irr_lin_G hf

/-- **`G` has dimension `4`.** -/
theorem finrank_G : Module.finrank ℂ pG = 4 := by
  rw [pG, finrank_span_eq_card (li_span eG wG wG_inj S_G eG_ne), Fintype.card_fin]

/-! ### The channel `E₂′`: `x⁷ - 7x²y⁵`, `7x⁵y² + y⁷` in spin `7/2` -/

/-- The basis of `E₂′`. -/
noncomputable def eE2 : Fin 2 → V 7 :=
  ![mono 7 0 + (-7 : ℂ) • mono 7 5,
    (7 : ℂ) • mono 7 2 + mono 7 7]

/-- The `S5`-weights of the basis of `E₂′`. -/
def wE2 : Fin 2 → Fin 5 := ![1, 4]

/-- **The matrix of `T` on `E₂′`**: `T (eE2 i) = ∑ j, mE2 i j • eE2 j`. -/
noncomputable def mE2 : Fin 2 → Fin 2 → ℂ :=
  ![![2 / 5 + 4 / 5 * ε + 1 / 5 * ε ^ 2 + 3 / 5 * ε ^ 3, 1 / 5 + 2 / 5 * ε + 3 / 5 * ε ^ 2 - 1 / 5 * ε ^ 3],
    ![1 / 5 + 2 / 5 * ε + 3 / 5 * ε ^ 2 - 1 / 5 * ε ^ 3, -2 / 5 - 4 / 5 * ε - 1 / 5 * ε ^ 2 - 3 / 5 * ε ^ 3]]

lemma S_E2 : ∀ i, (spinH Istar 7).op (s5, 1) (eE2 i) = ε ^ (wE2 i : ℕ) • eE2 i := by
  intro i
  fin_cases i
  · show (spinH Istar 7).op (s5, 1) (mono 7 0 + (-7 : ℂ) • mono 7 5) = ε ^ 1 • (mono 7 0 + (-7 : ℂ) • mono 7 5)
    rw [map_add, S5_m1 (n := 7) 0 1 rfl, S5_mn (n := 7) 5 1 rfl, smul_add]
  · show (spinH Istar 7).op (s5, 1) ((7 : ℂ) • mono 7 2 + mono 7 7) = ε ^ 4 • ((7 : ℂ) • mono 7 2 + mono 7 7)
    rw [map_add, S5_mn (n := 7) 2 4 rfl, S5_m1 (n := 7) 7 4 rfl, smul_add]

/-- Time reversal on the basis of `E₂′`: `eE2 i ↦ sE2 i • eE2 (rE2 i)`. -/
def rE2 : Fin 2 → Fin 2 := ![1, 0]
noncomputable def sE2 : Fin 2 → ℂ := ![1, -1]

lemma TR_E2_0 : (spinH Istar 7).op (1, Multiplicative.ofAdd 1) (eE2 0) = (1 : ℂ) • eE2 1 := by
  apply Subtype.ext
  rw [spinH_T, spin_op, act_tr]
  simp only [eE2, Fin.isValue, Matrix.cons_val_zero, Submodule.coe_add, mv7_0, pow_zero, mul_one, SetLike.val_smul,
    mv7_5, neg_smul, smul_eq_C_mul, map_ofNat, map_add, map_pow, OStar.T_X0, map_neg, map_mul, OStar.T_X1,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_add, one_smul, mv7_2, mv7_7, one_mul]
  ring

lemma TR_E2_1 : (spinH Istar 7).op (1, Multiplicative.ofAdd 1) (eE2 1) = (-1 : ℂ) • eE2 0 := by
  apply Subtype.ext
  rw [spinH_T, spin_op, act_tr]
  simp only [eE2, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one, Submodule.coe_add, SetLike.val_smul,
    mv7_2, smul_eq_C_mul, map_ofNat, mv7_7, pow_zero, one_mul, map_add, map_mul, map_pow, OStar.T_X0, OStar.T_X1,
    even_two, Even.neg_pow, Matrix.cons_val_zero, smul_add, neg_smul, one_smul, NegMemClass.coe_neg, mv7_0, mul_one,
    mv7_5, neg_neg]
  ring

lemma TR_E2 : ∀ i, (spinH Istar 7).op (1, Multiplicative.ofAdd 1) (eE2 i) = sE2 i • eE2 (rE2 i) := by
  intro i
  fin_cases i
  exacts [TR_E2_0, TR_E2_1]

lemma T_E2_0 : (spinH Istar 7).op (t2, 1) (eE2 0) = ∑ j, mE2 0 j • eE2 j := by
  apply Subtype.ext
  rw [spinH_lin]
  simp only [eE2, Fin.isValue, Matrix.cons_val_zero, Submodule.coe_add, mv7_0, pow_zero, mul_one, SetLike.val_smul,
    mv7_5, neg_smul, smul_eq_C_mul, map_add, map_pow, map_neg, map_mul, mE2, one_div, Matrix.cons_val',
    Matrix.cons_val_fin_one, Fin.sum_univ_two, smul_add, Matrix.cons_val_one, smul_neg, mv7_2,
    C_sub, mv7_7, one_mul]
  apply MvPolynomial.funext
  intro x
  simp only [Fin.isValue, map_ofNat, map_add, map_pow, OStar.eval_sub0, t2_00, t2_10, map_neg, map_mul,
    OStar.eval_sub1, t2_01, t2_11, neg_mul, eval_C, eval_X, map_sub]
  linear_combination (x 0 ^ 7 + 7 * x 0 ^ 2 * x 1 ^ 5) * ab7_0 + (7 * x 0 ^ 6 * x 1 - 35 * x 0 ^ 3 * x 1 ^ 4 + 14 *
    x 0 * x 1 ^ 6) * ab7_1 + (21 * x 0 ^ 5 * x 1 ^ 2 + 70 * x 0 ^ 4 * x 1 ^ 3 - 70 * x 0 ^ 2 * x 1 ^ 5 + 7 * x 1 ^
    7) * ab7_2 + (-70 * x 0 ^ 5 * x 1 ^ 2 + 35 * x 0 ^ 4 * x 1 ^ 3 + 140 * x 0 ^ 3 * x 1 ^ 4 - 35 * x 0 * x 1 ^ 6)
    * ab7_3 + (35 * x 0 ^ 6 * x 1 - 140 * x 0 ^ 4 * x 1 ^ 3 + 35 * x 0 ^ 3 * x 1 ^ 4 + 70 * x 0 ^ 2 * x 1 ^ 5) *
    ab7_4 + (-7 * x 0 ^ 7 + 70 * x 0 ^ 5 * x 1 ^ 2 - 70 * x 0 ^ 3 * x 1 ^ 4 + 21 * x 0 ^ 2 * x 1 ^ 5) * ab7_5 +
    (-14 * x 0 ^ 6 * x 1 + 35 * x 0 ^ 4 * x 1 ^ 3 + 7 * x 0 * x 1 ^ 6) * ab7_6 + (-7 * x 0 ^ 5 * x 1 ^ 2 + x 1 ^
    7) * ab7_7

lemma T_E2_1 : (spinH Istar 7).op (t2, 1) (eE2 1) = ∑ j, mE2 1 j • eE2 j := by
  apply Subtype.ext
  rw [spinH_lin]
  simp only [eE2, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one, Submodule.coe_add, SetLike.val_smul,
    mv7_2, smul_eq_C_mul, mv7_7, pow_zero, one_mul, map_add, map_mul, map_pow, mE2, one_div, Matrix.cons_val',
    Fin.sum_univ_two, Matrix.cons_val_zero, smul_add, mv7_0, mul_one, C_sub, mv7_5, neg_smul,
    smul_neg]
  apply MvPolynomial.funext
  intro x
  simp only [map_ofNat, Fin.isValue, map_add, map_mul, map_pow, OStar.eval_sub0, t2_00, t2_10, OStar.eval_sub1, t2_01,
    t2_11, neg_mul, map_sub, eval_C, eval_X, map_neg]
  linear_combination (7 * x 0 ^ 5 * x 1 ^ 2 - x 1 ^ 7) * ab7_0 + (-14 * x 0 ^ 6 * x 1 + 35 * x 0 ^ 4 * x 1 ^ 3 + 7 *
    x 0 * x 1 ^ 6) * ab7_1 + (7 * x 0 ^ 7 - 70 * x 0 ^ 5 * x 1 ^ 2 + 70 * x 0 ^ 3 * x 1 ^ 4 - 21 * x 0 ^ 2 * x 1 ^
    5) * ab7_2 + (35 * x 0 ^ 6 * x 1 - 140 * x 0 ^ 4 * x 1 ^ 3 + 35 * x 0 ^ 3 * x 1 ^ 4 + 70 * x 0 ^ 2 * x 1 ^ 5)
    * ab7_3 + (70 * x 0 ^ 5 * x 1 ^ 2 - 35 * x 0 ^ 4 * x 1 ^ 3 - 140 * x 0 ^ 3 * x 1 ^ 4 + 35 * x 0 * x 1 ^ 6) *
    ab7_4 + (21 * x 0 ^ 5 * x 1 ^ 2 + 70 * x 0 ^ 4 * x 1 ^ 3 - 70 * x 0 ^ 2 * x 1 ^ 5 + 7 * x 1 ^ 7) * ab7_5 + (-7
    * x 0 ^ 6 * x 1 + 35 * x 0 ^ 3 * x 1 ^ 4 - 14 * x 0 * x 1 ^ 6) * ab7_6 + (x 0 ^ 7 + 7 * x 0 ^ 2 * x 1 ^ 5) *
    ab7_7

/-- **`T` on the basis of `E₂′`.** -/
lemma T_E2 : ∀ i, (spinH Istar 7).op (t2, 1) (eE2 i) = ∑ j, mE2 i j • eE2 j := by
  intro i
  fin_cases i
  exacts [T_E2_0, T_E2_1]

lemma mE2_ne : ∀ i j, mE2 i j ≠ 0 := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact ne_of_bez (p := 2 / 5 + 4 / 5 * ε + 1 / 5 * ε ^ 2 + 3 / 5 * ε ^ 3) (-1 - 2 * ε - ε ^ 2 - ε ^ 3) (7 / 5 + 1
      / 5 * ε + 3 / 5 * ε ^ 2) (by ring)
  · exact ne_of_bez (p := 1 / 5 + 2 / 5 * ε + 3 / 5 * ε ^ 2 - 1 / 5 * ε ^ 3) (-ε ^ 2 + ε ^ 3) (1 - ε + 1 / 5 * ε ^
      2) (by ring)
  · exact ne_of_bez (p := 1 / 5 + 2 / 5 * ε + 3 / 5 * ε ^ 2 - 1 / 5 * ε ^ 3) (-ε ^ 2 + ε ^ 3) (1 - ε + 1 / 5 * ε ^
      2) (by ring)
  · exact ne_of_bez (p := -2 / 5 - 4 / 5 * ε - 1 / 5 * ε ^ 2 - 3 / 5 * ε ^ 3) (1 + 2 * ε + ε ^ 2 + ε ^ 3) (7 / 5 + 1
      / 5 * ε + 3 / 5 * ε ^ 2) (by ring)

lemma wE2_inj : Function.Injective wE2 := by decide

lemma eE2_ne0 : eE2 0 ≠ 0 := by
  apply ne_of_eval
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, eE2, Fin.isValue, Matrix.cons_val_zero, Submodule.coe_add, mv7_0,
    pow_zero, mul_one, SetLike.val_smul, mv7_5, neg_smul, smul_eq_C_mul, map_add, map_pow, eval_X, one_pow, map_neg,
    map_mul, eval_C, Matrix.cons_val_one, Matrix.cons_val_fin_one, ne_eq]
  norm_num

lemma eE2_ne : ∀ i, eE2 i ≠ 0 :=
  ne_all eE2 wE2 wE2_inj S_E2 mE2 mE2_ne T_E2 (j := 0) eE2_ne0

/-- **The space of `E₂′`.** -/
noncomputable abbrev pE2 : Submodule ℂ (V 7) := Submodule.span ℂ (Set.range eE2)

theorem inv_E2 : ∀ g, ∀ v ∈ pE2, (spinH Istar 7).op g v ∈ pE2 :=
  span_inv eE2 wE2 S_E2 mE2 T_E2 fun i => ⟨_, _, TR_E2 i⟩

/-- **The channel `E₂′`.** -/
noncomputable def cE2 : Cor (antiT (G₀ := Istar)) pE2 := subCor (spinH Istar 7) pE2 inv_E2

instance : Nontrivial pE2 := nontriv_span eE2 eE2_ne 0

theorem irr_lin_E2 (q : Submodule ℂ pE2) (hq : ∀ h : Istar, ∀ v ∈ q, cE2.op (h, 1) v ∈ q) :
    q = ⊥ ∨ q = ⊤ :=
  irr_span eE2 wE2 wE2_inj S_E2 mE2 mE2_ne T_E2 inv_E2 q hq

/-- **`E₂′` is irreducible.** -/
theorem irr_E2 : Irreducible cE2 := ⟨inferInstance, fun q hq => irr_lin_E2 q fun h => hq (h, 1)⟩

/-- **`D = ℝ` for `E₂′`.** -/
theorem endo_E2 {f : pE2 →ₗ[ℂ] pE2} (hf : Comm cE2 cE2 f) : ∃ x : ℝ, ∀ v, f v = (x : ℂ) • v :=
  endo_real_of_lin irr_lin_E2 hf

/-- **`E₂′` has dimension `2`.** -/
theorem finrank_E2 : Module.finrank ℂ pE2 = 2 := by
  rw [pE2, finrank_span_eq_card (li_span eE2 wE2 wE2_inj S_E2 eE2_ne), Fintype.card_fin]

end IStar
