import LeanFS.IStarCh
import LeanFS.OStarBranch

/-!
# The spins `0, …, 5` as sums of channels of `I*`

* `f12` : **Klein's invariant** `xy(x¹⁰ + 11x⁵y⁵ - y¹⁰)`, invariant under `I*` and `T` (`sub_f12`, `T_f12`). The
  invariance under `T2` is a polynomial identity over `ℚ(ε)`, closed with the reductions `ab12_j` of
  `aT^(12-j) bT^j` (products of the `ab6` lemmas).
* The intertwiners, all transvectants (`Trv.trvV`) with `f12`, on `V m` or on the subspaces `T₂`, `G`:
  `I′ → V 7` (`r = 5`), `H → V 8` (`4`), `G → V 8` (`5`), `G′ → V 9` (`3`), `I′ → V 9` (`4`), `T₁ → V 10` (`2`),
  `T₂ → V 10` (`4`), `H → V 10` (`3`); nonzero by the value at `x = y = 1` of the image of one basis vector.
* `brI N` : **spin `N/2`, `N ≤ 10`, as a sum of channels of `I*`**: `0, …, 5/2` = `A, E₁′, T₁, G′, H, I′`,
  `3 = T₂ + G`, `7/2 = I′ + E₂′`, `4 = H + G`, `9/2 = G′ + I′`, `5 = T₁ + T₂ + H` (each channel once, `cI N`).
-/

open MvPolynomial ComplexConjugate

namespace IStar

open Corep Su2Corep SpinRestrict Trv

/-! ### Klein's invariant `xy(x¹⁰ + 11x⁵y⁵ - y¹⁰)` -/

lemma ab12_0 : aT ^ 12 = 1 / 25 - 8 / 125 * ε ^ 2 - 8 / 125 * ε ^ 3 := by
  rw [show aT ^ 12 = (aT ^ 6) * (aT ^ 6) by ring, ab6_0]
  linear_combination (-16 / 625 + 16 / 625 * ε + 16 / 625 * ε ^ 2) * eps_sum
lemma ab12_1 : aT ^ 11 * bT = -3 / 125 + 1 / 25 * ε ^ 2 + 1 / 25 * ε ^ 3 := by
  rw [show aT ^ 11 * bT = (aT ^ 6) * (aT ^ 5 * bT) by ring, ab6_0, ab6_1]
  linear_combination (12 / 625 - 12 / 625 * ε - 12 / 625 * ε ^ 2) * eps_sum
lemma ab12_2 : aT ^ 10 * bT ^ 2 = 2 / 125 - 3 / 125 * ε ^ 2 - 3 / 125 * ε ^ 3 := by
  rw [show aT ^ 10 * bT ^ 2 = (aT ^ 6) * (aT ^ 4 * bT ^ 2) by ring, ab6_0, ab6_2]
  linear_combination (-4 / 625 + 4 / 625 * ε + 4 / 625 * ε ^ 2) * eps_sum
lemma ab12_3 : aT ^ 9 * bT ^ 3 = -1 / 125 + 2 / 125 * ε ^ 2 + 2 / 125 * ε ^ 3 := by
  rw [show aT ^ 9 * bT ^ 3 = (aT ^ 6) * (aT ^ 3 * bT ^ 3) by ring, ab6_0, ab6_3]
  linear_combination (8 / 625 - 8 / 625 * ε - 8 / 625 * ε ^ 2) * eps_sum
lemma ab12_4 : aT ^ 8 * bT ^ 4 = 1 / 125 - 1 / 125 * ε ^ 2 - 1 / 125 * ε ^ 3 := by
  rw [show aT ^ 8 * bT ^ 4 = (aT ^ 6) * (aT ^ 2 * bT ^ 4) by ring, ab6_0, ab6_4]
  linear_combination (4 / 625 - 4 / 625 * ε - 4 / 625 * ε ^ 2) * eps_sum
lemma ab12_5 : aT ^ 7 * bT ^ 5 = 1 / 125 * ε ^ 2 + 1 / 125 * ε ^ 3 := by
  rw [show aT ^ 7 * bT ^ 5 = (aT ^ 6) * (aT * bT ^ 5) by ring, ab6_0, ab6_5]
  linear_combination (12 / 625 - 12 / 625 * ε - 12 / 625 * ε ^ 2) * eps_sum
lemma ab12_6 : aT ^ 6 * bT ^ 6 = 1 / 125 := by
  rw [show aT ^ 6 * bT ^ 6 = (aT ^ 6) * (bT ^ 6) by ring, ab6_0, ab6_6]
  linear_combination (16 / 625 - 16 / 625 * ε - 16 / 625 * ε ^ 2) * eps_sum
lemma ab12_7 : aT ^ 5 * bT ^ 7 = 1 / 125 + 1 / 125 * ε ^ 2 + 1 / 125 * ε ^ 3 := by
  rw [show aT ^ 5 * bT ^ 7 = (aT ^ 5 * bT) * (bT ^ 6) by ring, ab6_1, ab6_6]
  linear_combination (-12 / 625 + 12 / 625 * ε + 12 / 625 * ε ^ 2) * eps_sum
lemma ab12_8 : aT ^ 4 * bT ^ 8 = 2 / 125 + 1 / 125 * ε ^ 2 + 1 / 125 * ε ^ 3 := by
  rw [show aT ^ 4 * bT ^ 8 = (aT ^ 4 * bT ^ 2) * (bT ^ 6) by ring, ab6_2, ab6_6]
  linear_combination (4 / 625 - 4 / 625 * ε - 4 / 625 * ε ^ 2) * eps_sum
lemma ab12_9 : aT ^ 3 * bT ^ 9 = 3 / 125 + 2 / 125 * ε ^ 2 + 2 / 125 * ε ^ 3 := by
  rw [show aT ^ 3 * bT ^ 9 = (aT ^ 3 * bT ^ 3) * (bT ^ 6) by ring, ab6_3, ab6_6]
  linear_combination (-8 / 625 + 8 / 625 * ε + 8 / 625 * ε ^ 2) * eps_sum
lemma ab12_10 : aT ^ 2 * bT ^ 10 = 1 / 25 + 3 / 125 * ε ^ 2 + 3 / 125 * ε ^ 3 := by
  rw [show aT ^ 2 * bT ^ 10 = (aT ^ 2 * bT ^ 4) * (bT ^ 6) by ring, ab6_4, ab6_6]
  linear_combination (-4 / 625 + 4 / 625 * ε + 4 / 625 * ε ^ 2) * eps_sum
lemma ab12_11 : aT * bT ^ 11 = 8 / 125 + 1 / 25 * ε ^ 2 + 1 / 25 * ε ^ 3 := by
  rw [show aT * bT ^ 11 = (aT * bT ^ 5) * (bT ^ 6) by ring, ab6_5, ab6_6]
  linear_combination (-12 / 625 + 12 / 625 * ε + 12 / 625 * ε ^ 2) * eps_sum
lemma ab12_12 : bT ^ 12 = 13 / 125 + 8 / 125 * ε ^ 2 + 8 / 125 * ε ^ 3 := by
  rw [show bT ^ 12 = (bT ^ 6) * (bT ^ 6) by ring, ab6_6]
  linear_combination (-16 / 625 + 16 / 625 * ε + 16 / 625 * ε ^ 2) * eps_sum

/-- **Klein's invariant** `xy(x¹⁰ + 11x⁵y⁵ - y¹⁰)`. -/
noncomputable def f12 : P := X 0 ^ 11 * X 1 + 11 * (X 0 ^ 6 * X 1 ^ 6) - X 0 * X 1 ^ 11

lemma f12_hom : f12.IsHomogeneous 12 := by
  have h := (isHomogeneous_C (Fin 2) (11 : ℂ)).mul
    ((isHomogeneous_X_pow (0 : Fin 2) 6).mul (isHomogeneous_X_pow (1 : Fin 2) 6))
  rw [map_ofNat] at h
  exact (((isHomogeneous_X_pow (0 : Fin 2) 11).mul (isHomogeneous_X ℂ (1 : Fin 2))).add h).sub
    ((isHomogeneous_X ℂ (0 : Fin 2)).mul (isHomogeneous_X_pow (1 : Fin 2) 11))

lemma sub_s5_f12 : sub s5.1.1 f12 = f12 := by
  apply MvPolynomial.funext
  intro x
  simp only [f12, map_add, map_sub, map_mul, map_pow, map_ofNat, OStar.eval_sub0, OStar.eval_sub1, eval_X, s5_00,
    s5_01, s5_10, s5_11]
  linear_combination x 0 ^ 11 * x 1 * (ε ^ 40 + ε ^ 35 + ε ^ 30 + ε ^ 25 + ε ^ 20 + ε ^ 15 + ε ^ 10 + ε ^ 5 + 1) * eps5
    + 11 * x 0 ^ 6 * x 1 ^ 6 * (ε ^ 85 + ε ^ 80 + ε ^ 75 + ε ^ 70 + ε ^ 65 + ε ^ 60 + ε ^ 55 + ε ^ 50 + ε ^ 45 + ε ^ 40
    + ε ^ 35 + ε ^ 30 + ε ^ 25 + ε ^ 20 + ε ^ 15 + ε ^ 10 + ε ^ 5 + 1) * eps5 - x 0 * x 1 ^ 11 * (ε ^ 130 + ε ^ 125 + ε
    ^ 120 + ε ^ 115 + ε ^ 110 + ε ^ 105 + ε ^ 100 + ε ^ 95 + ε ^ 90 + ε ^ 85 + ε ^ 80 + ε ^ 75 + ε ^ 70 + ε ^ 65 + ε ^
    60 + ε ^ 55 + ε ^ 50 + ε ^ 45 + ε ^ 40 + ε ^ 35 + ε ^ 30 + ε ^ 25 + ε ^ 20 + ε ^ 15 + ε ^ 10 + ε ^ 5 + 1) * eps5

lemma sub_t2_f12 : sub t2.1.1 f12 = f12 := by
  apply MvPolynomial.funext
  intro x
  simp only [f12, map_add, map_sub, map_mul, map_pow, map_ofNat, OStar.eval_sub0, OStar.eval_sub1, eval_X, t2_00,
    t2_01, t2_10, t2_11]
  linear_combination (-x 0 ^ 11 * x 1 + 11 * x 0 ^ 6 * x 1 ^ 6 + x 0 * x 1 ^ 11) * ab12_0 + (x 0 ^ 12 - 11 * x 0 ^ 10 *
    x 1 ^ 2 - 66 * x 0 ^ 7 * x 1 ^ 5 + 66 * x 0 ^ 5 * x 1 ^ 7 - 11 * x 0 ^ 2 * x 1 ^ 10 + x 1 ^ 12) * ab12_1 + (11 * x 0
    ^ 11 * x 1 - 55 * x 0 ^ 9 * x 1 ^ 3 + 165 * x 0 ^ 8 * x 1 ^ 4 - 396 * x 0 ^ 6 * x 1 ^ 6 + 165 * x 0 ^ 4 * x 1 ^ 8 +
    55 * x 0 ^ 3 * x 1 ^ 9 - 11 * x 0 * x 1 ^ 11) * ab12_2 + (55 * x 0 ^ 10 * x 1 ^ 2 - 220 * x 0 ^ 9 * x 1 ^ 3 - 165 *
    x 0 ^ 8 * x 1 ^ 4 + 990 * x 0 ^ 7 * x 1 ^ 5 - 990 * x 0 ^ 5 * x 1 ^ 7 - 165 * x 0 ^ 4 * x 1 ^ 8 + 220 * x 0 ^ 3 * x
    1 ^ 9 + 55 * x 0 ^ 2 * x 1 ^ 10) * ab12_3 + (165 * x 0 ^ 10 * x 1 ^ 2 + 165 * x 0 ^ 9 * x 1 ^ 3 - 1320 * x 0 ^ 8 * x
    1 ^ 4 - 330 * x 0 ^ 7 * x 1 ^ 5 + 2475 * x 0 ^ 6 * x 1 ^ 6 + 330 * x 0 ^ 5 * x 1 ^ 7 - 1320 * x 0 ^ 4 * x 1 ^ 8 -
    165 * x 0 ^ 3 * x 1 ^ 9 + 165 * x 0 ^ 2 * x 1 ^ 10) * ab12_4 + (-66 * x 0 ^ 11 * x 1 + 990 * x 0 ^ 9 * x 1 ^ 3 + 330
    * x 0 ^ 8 * x 1 ^ 4 - 3300 * x 0 ^ 7 * x 1 ^ 5 - 924 * x 0 ^ 6 * x 1 ^ 6 + 3300 * x 0 ^ 5 * x 1 ^ 7 + 330 * x 0 ^ 4
    * x 1 ^ 8 - 990 * x 0 ^ 3 * x 1 ^ 9 + 66 * x 0 * x 1 ^ 11) * ab12_5 + (11 * x 0 ^ 12 - 396 * x 0 ^ 10 * x 1 ^ 2 +
    2475 * x 0 ^ 8 * x 1 ^ 4 + 924 * x 0 ^ 7 * x 1 ^ 5 - 4400 * x 0 ^ 6 * x 1 ^ 6 - 924 * x 0 ^ 5 * x 1 ^ 7 + 2475 * x 0
    ^ 4 * x 1 ^ 8 - 396 * x 0 ^ 2 * x 1 ^ 10 + 11 * x 1 ^ 12) * ab12_6 + (66 * x 0 ^ 11 * x 1 - 990 * x 0 ^ 9 * x 1 ^ 3
    - 330 * x 0 ^ 8 * x 1 ^ 4 + 3300 * x 0 ^ 7 * x 1 ^ 5 + 924 * x 0 ^ 6 * x 1 ^ 6 - 3300 * x 0 ^ 5 * x 1 ^ 7 - 330 * x
    0 ^ 4 * x 1 ^ 8 + 990 * x 0 ^ 3 * x 1 ^ 9 - 66 * x 0 * x 1 ^ 11) * ab12_7 + (165 * x 0 ^ 10 * x 1 ^ 2 + 165 * x 0 ^
    9 * x 1 ^ 3 - 1320 * x 0 ^ 8 * x 1 ^ 4 - 330 * x 0 ^ 7 * x 1 ^ 5 + 2475 * x 0 ^ 6 * x 1 ^ 6 + 330 * x 0 ^ 5 * x 1 ^
    7 - 1320 * x 0 ^ 4 * x 1 ^ 8 - 165 * x 0 ^ 3 * x 1 ^ 9 + 165 * x 0 ^ 2 * x 1 ^ 10) * ab12_8 + (-55 * x 0 ^ 10 * x 1
    ^ 2 + 220 * x 0 ^ 9 * x 1 ^ 3 + 165 * x 0 ^ 8 * x 1 ^ 4 - 990 * x 0 ^ 7 * x 1 ^ 5 + 990 * x 0 ^ 5 * x 1 ^ 7 + 165 *
    x 0 ^ 4 * x 1 ^ 8 - 220 * x 0 ^ 3 * x 1 ^ 9 - 55 * x 0 ^ 2 * x 1 ^ 10) * ab12_9 + (11 * x 0 ^ 11 * x 1 - 55 * x 0 ^
    9 * x 1 ^ 3 + 165 * x 0 ^ 8 * x 1 ^ 4 - 396 * x 0 ^ 6 * x 1 ^ 6 + 165 * x 0 ^ 4 * x 1 ^ 8 + 55 * x 0 ^ 3 * x 1 ^ 9 -
    11 * x 0 * x 1 ^ 11) * ab12_10 + (-x 0 ^ 12 + 11 * x 0 ^ 10 * x 1 ^ 2 + 66 * x 0 ^ 7 * x 1 ^ 5 - 66 * x 0 ^ 5 * x 1
    ^ 7 + 11 * x 0 ^ 2 * x 1 ^ 10 - x 1 ^ 12) * ab12_11 + (-x 0 ^ 11 * x 1 + 11 * x 0 ^ 6 * x 1 ^ 6 + x 0 * x 1 ^ 11) *
    ab12_12

lemma T_f12 : Su2Corep.T f12 = f12 := by
  simp only [f12, map_add, map_sub, map_mul, map_pow, map_ofNat, OStar.T_X0, OStar.T_X1]
  ring

/-- **Klein's invariant is invariant under `I*`.** -/
lemma sub_f12 {x : SU2} (hx : x ∈ Istar) : sub x.1 f12 = f12 := by
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact sub_s5_f12
    · exact sub_t2_f12
  | one =>
    change sub 1 f12 = f12
    rw [sub_one]
    rfl
  | mul x y _ _ hx hy =>
    change sub (x.1 * y.1) f12 = f12
    rw [Su2Corep.sub_mul, RingHom.comp_apply, hy, hx]
  | inv x _ hx =>
    have key := OStar.sub_inv_sub x f12
    rwa [hx] at key

/-! ### The intertwiners -/

lemma comm_f12 (r m N : ℕ) (hN : 12 + m - 2 * r = N) :
    Comm (spinH Istar m) (spinH Istar N) (trvV r f12_hom m N hN) :=
  comm_trv₀ r f12_hom (fun h => sub_f12 h.2) T_f12 m N hN

/-- `I′ → V 7`: `(v, f12)₅`. -/
noncomputable def bI₇ : V 5 →ₗ[ℂ] V 7 := trvV 5 f12_hom 5 7 rfl
/-- `H → V 8`: `(v, f12)₄`. -/
noncomputable def bH₈ : V 4 →ₗ[ℂ] V 8 := trvV 4 f12_hom 4 8 rfl
/-- `G → V 8`: `(v, f12)₅` on `G ⊂ V 6`. -/
noncomputable def bG₈ : pG →ₗ[ℂ] V 8 := trvV 5 f12_hom 6 8 rfl ∘ₗ pG.subtype
/-- `G′ → V 9`: `(v, f12)₃`. -/
noncomputable def bG'₉ : V 3 →ₗ[ℂ] V 9 := trvV 3 f12_hom 3 9 rfl
/-- `I′ → V 9`: `(v, f12)₄`. -/
noncomputable def bI₉ : V 5 →ₗ[ℂ] V 9 := trvV 4 f12_hom 5 9 rfl
/-- `T₁ → V 10`: `(v, f12)₂`. -/
noncomputable def bT1₁₀ : V 2 →ₗ[ℂ] V 10 := trvV 2 f12_hom 2 10 rfl
/-- `T₂ → V 10`: `(v, f12)₄` on `T₂ ⊂ V 6`. -/
noncomputable def bT2₁₀ : pT2 →ₗ[ℂ] V 10 := trvV 4 f12_hom 6 10 rfl ∘ₗ pT2.subtype
/-- `H → V 10`: `(v, f12)₃`. -/
noncomputable def bH₁₀ : V 4 →ₗ[ℂ] V 10 := trvV 3 f12_hom 4 10 rfl

lemma comm_bG₈ : Comm cG (spinH Istar 8) bG₈ := (comm_f12 5 6 8 rfl).comp fun _ _ => rfl
lemma comm_bT2₁₀ : Comm cT2 (spinH Istar 10) bT2₁₀ := (comm_f12 4 6 10 rfl).comp fun _ _ => rfl

lemma ne_of_val' {E : Type*} [AddCommGroup E] [Module ℂ E] {N : ℕ} (b : E →ₗ[ℂ] V N) (v : E)
    (h : eval ![1, 1] (b v).1 ≠ 0) : b ≠ 0 := fun h0 => h (by
  rw [h0, LinearMap.zero_apply, ZeroMemClass.coe_zero, map_zero])

lemma bI₇_ne : bI₇ ≠ 0 := ne_of_val' _ (mono 5 0) (by
  show eval ![1, 1] (trv 5 f12 (X 0 ^ 5 * X 1 ^ 0)) ≠ 0
  simp only [trv_succ, trv_zero]
  norm_num [f12, pderiv_X])

lemma bH₈_ne : bH₈ ≠ 0 := ne_of_val' _ (mono 4 0) (by
  show eval ![1, 1] (trv 4 f12 (X 0 ^ 4 * X 1 ^ 0)) ≠ 0
  simp only [trv_succ, trv_zero]
  norm_num [f12, pderiv_X])

lemma bG₈_ne : bG₈ ≠ 0 := ne_of_val' _ (⟨eG 0, Submodule.subset_span ⟨0, rfl⟩⟩ : pG) (by
  show eval ![1, 1] (trv 5 f12 (X 0 ^ 4 * X 1 ^ 2)) ≠ 0
  simp only [trv_succ, trv_zero]
  norm_num [f12, pderiv_X])

lemma bG'₉_ne : bG'₉ ≠ 0 := ne_of_val' _ (mono 3 0) (by
  show eval ![1, 1] (trv 3 f12 (X 0 ^ 3 * X 1 ^ 0)) ≠ 0
  simp only [trv_succ, trv_zero]
  norm_num [f12, pderiv_X])

lemma bI₉_ne : bI₉ ≠ 0 := ne_of_val' _ (mono 5 0) (by
  show eval ![1, 1] (trv 4 f12 (X 0 ^ 5 * X 1 ^ 0)) ≠ 0
  simp only [trv_succ, trv_zero]
  norm_num [f12, pderiv_X])

lemma bT1₁₀_ne : bT1₁₀ ≠ 0 := ne_of_val' _ (mono 2 0) (by
  show eval ![1, 1] (trv 2 f12 (X 0 ^ 2 * X 1 ^ 0)) ≠ 0
  simp only [trv_succ, trv_zero]
  norm_num [f12, pderiv_X])

lemma bT2₁₀_ne : bT2₁₀ ≠ 0 := ne_of_val' _ (⟨eT2 0, Submodule.subset_span ⟨0, rfl⟩⟩ : pT2) (by
  show eval ![1, 1] (trv 4 f12 (X 0 ^ 3 * X 1 ^ 3)) ≠ 0
  simp only [trv_succ, trv_zero]
  norm_num [f12, pderiv_X])

lemma bH₁₀_ne : bH₁₀ ≠ 0 := ne_of_val' _ (mono 4 0) (by
  show eval ![1, 1] (trv 3 f12 (X 0 ^ 4 * X 1 ^ 0)) ≠ 0
  simp only [trv_succ, trv_zero]
  norm_num [f12, pderiv_X])

lemma subtype_ne {n : ℕ} (p : Submodule ℂ (V n)) [Nontrivial p] : p.subtype ≠ 0 := fun h => by
  obtain ⟨v, hv⟩ := exists_ne (0 : p)
  exact hv (Subtype.ext (LinearMap.congr_fun h v))

/-! ### The spins `0, …, 5` -/

/-- The number of channels in spin `N/2`. -/
def kI : ℕ → ℕ
  | 6 | 7 | 8 | 9 => 2
  | 10 => 3
  | _ => 1

/-- **The channels in spin `N/2`**, `N ≤ 10`. -/
def cI : (N : ℕ) → Fin (kI N) → Ch
  | 0 => ![.a]
  | 1 => ![.e1]
  | 2 => ![.t1]
  | 3 => ![.g']
  | 4 => ![.h]
  | 5 => ![.i']
  | 6 => ![.t2, .g]
  | 7 => ![.i', .e2]
  | 8 => ![.h, .g]
  | 9 => ![.g', .i']
  | 10 => ![.t1, .t2, .h]
  | _ + 11 => ![.a]

/-- Couplings of spin `N/2` from nonzero intertwiners of the channels `cI N` (each once). -/
noncomputable def mkBrI (N : ℕ) (b : ∀ i, XI (cI N i) →ₗ[ℂ] V N) (hc : Function.Injective (cI N))
    (hb : ∀ i, Comm (τI (cI N i)) (spinH Istar N) (b i)) (h0 : ∀ i, b i ≠ 0) (hd : ∑ i, dimI (cI N i) = N + 1) :
    Decomp (spinH Istar N) τI (fun x => {i : Fin (kI N) // cI N i = x}) :=
  decompOf hc b hb (total_bijective distinct hc b hb h0 (by simp only [finrank_XI, finrank_V]; exact hd))

/-- **Spin `N/2`, `N ≤ 10`, as a sum of channels of `I*`.** -/
noncomputable def brI : (N : ℕ) → N ≤ 10 → Decomp (spinH Istar N) τI (fun x => {i : Fin (kI N) // cI N i = x})
  | 0, _ => mkBrI 0 (Fin.cases LinearMap.id finZeroElim) (by decide) (Fin.cases Comm.id finZeroElim)
      (Fin.cases (OStar.id_ne 0) finZeroElim) (by decide)
  | 1, _ => mkBrI 1 (Fin.cases LinearMap.id finZeroElim) (by decide) (Fin.cases Comm.id finZeroElim)
      (Fin.cases (OStar.id_ne 1) finZeroElim) (by decide)
  | 2, _ => mkBrI 2 (Fin.cases LinearMap.id finZeroElim) (by decide) (Fin.cases Comm.id finZeroElim)
      (Fin.cases (OStar.id_ne 2) finZeroElim) (by decide)
  | 3, _ => mkBrI 3 (Fin.cases LinearMap.id finZeroElim) (by decide) (Fin.cases Comm.id finZeroElim)
      (Fin.cases (OStar.id_ne 3) finZeroElim) (by decide)
  | 4, _ => mkBrI 4 (Fin.cases LinearMap.id finZeroElim) (by decide) (Fin.cases Comm.id finZeroElim)
      (Fin.cases (OStar.id_ne 4) finZeroElim) (by decide)
  | 5, _ => mkBrI 5 (Fin.cases LinearMap.id finZeroElim) (by decide) (Fin.cases Comm.id finZeroElim)
      (Fin.cases (OStar.id_ne 5) finZeroElim) (by decide)
  | 6, _ => mkBrI 6 (Fin.cases pT2.subtype (Fin.cases pG.subtype finZeroElim)) (by decide)
      (Fin.cases (fun _ _ => rfl) (Fin.cases (fun _ _ => rfl) finZeroElim))
      (Fin.cases (subtype_ne pT2) (Fin.cases (subtype_ne pG) finZeroElim)) (by decide)
  | 7, _ => mkBrI 7 (Fin.cases bI₇ (Fin.cases pE2.subtype finZeroElim)) (by decide)
      (Fin.cases (comm_f12 5 5 7 rfl) (Fin.cases (fun _ _ => rfl) finZeroElim))
      (Fin.cases bI₇_ne (Fin.cases (subtype_ne pE2) finZeroElim)) (by decide)
  | 8, _ => mkBrI 8 (Fin.cases bH₈ (Fin.cases bG₈ finZeroElim)) (by decide)
      (Fin.cases (comm_f12 4 4 8 rfl) (Fin.cases comm_bG₈ finZeroElim))
      (Fin.cases bH₈_ne (Fin.cases bG₈_ne finZeroElim)) (by decide)
  | 9, _ => mkBrI 9 (Fin.cases bG'₉ (Fin.cases bI₉ finZeroElim)) (by decide)
      (Fin.cases (comm_f12 3 3 9 rfl) (Fin.cases (comm_f12 4 5 9 rfl) finZeroElim))
      (Fin.cases bG'₉_ne (Fin.cases bI₉_ne finZeroElim)) (by decide)
  | 10, _ => mkBrI 10 (Fin.cases bT1₁₀ (Fin.cases bT2₁₀ (Fin.cases bH₁₀ finZeroElim))) (by decide)
      (Fin.cases (comm_f12 2 2 10 rfl) (Fin.cases comm_bT2₁₀ (Fin.cases (comm_f12 3 4 10 rfl) finZeroElim)))
      (Fin.cases bT1₁₀_ne (Fin.cases bT2₁₀_ne (Fin.cases bH₁₀_ne finZeroElim))) (by decide)
  | _ + 11, h => absurd h (by omega)

end IStar
