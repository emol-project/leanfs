import LeanFS.SoCasimirData
import Mathlib.Tactic.NoncommRing

/-!
# The Casimir of `so(7, B)` separates Racah's `W` (stage 246, step C4c-11)

Racah labels the `fⁿ` terms by `W`, an irreducible representation of `SO(7)`, and uses its Casimir
`G(W) = [w₁(w₁ + 5) + w₂(w₂ + 3) + w₃(w₃ + 1)] / 10` (Racah IV, 1949). Here `C = ∑_b w_b X_b X_{π b} / 168` with the
21 matrices `X_b` of `so(7, B)` (`cX`), the partner `π` (`pc21`) and `w_b / 168` the inverse of the trace form
(`wc21`, `checks/check_socas.py`); it is `5 G(W)`.

* **`casG_comm`**, **`casG_comm_lie`**: the argument of `G2Casimir.casE_comm` for any basis size `n`: in a
  representation that reverses brackets, `C` commutes with the basis, hence with its span.
* **`so7_casimir_branch`**: `C = 0` on `B`, `3` on `V₇` (`W = (100)`), `5` on `so(7, B) ≅ ⋀²V₇` (adjoint,
  `(110)`), `7` on `Sym²₀V₇` (`(200)`), `12` on `Sym³₀V₇` (`(300)`), five distinct values. The traceless parts are
  `so(7, B)`-stable (`W27s_stableB`, `W77_stableB`) and irreducible already under `g₂ ⊂ so(7, B)`, so Schur's lemma
  of `G2Schur` makes `C` a scalar there, read off at the top. (`⋀³V₇ = (111)`, where `C = 6`, needs its
  irreducibility under `so(7)`; numerically in `check_socas.py`.)
-/

namespace G2Phi

open Submodule Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### The Casimir for a basis of any size -/

section General

variable {M : Type*} [AddCommGroup M] [Module ℚ M] {n : ℕ}

/-- `C = ∑_b (w_b / D) ρ(X_b) ρ(X_{π b})`. -/
def casG (pc : Fin n → Fin n) (wc : Fin n → ℤ) (D : ℚ) (ρ : Fin n → Module.End ℚ M) : Module.End ℚ M :=
  ∑ b, ((wc b : ℚ) / D) • (ρ b * ρ (pc b))

lemma casG_apply (pc : Fin n → Fin n) (wc : Fin n → ℤ) (D : ℚ) (ρ : Fin n → Module.End ℚ M) (x : M) :
    casG pc wc D ρ x = ∑ b, ((wc b : ℚ) / D) • ρ b (ρ (pc b) x) := by
  simp [casG, LinearMap.sum_apply]

/-- **`C` commutes with the basis**, from the invariance `w_{π y} f_{a, π y, x} + w_x f_{a, π x, y} = 0`. -/
theorem casG_comm (pc : Fin n → Fin n) (wc : Fin n → ℤ) (D : ℚ) (fZ : Fin n → Fin n → Fin n → ℤ) (dF : ℚ)
    (hpc : ∀ b, pc (pc b) = b) (hinv : ∀ a x y, wc (pc y) * fZ a (pc y) x + wc x * fZ a (pc x) y = 0)
    (ρ : Fin n → Module.End ℚ M) (hbr : ∀ a b, ρ a * ρ b - ρ b * ρ a = -∑ d, ((fZ a b d : ℚ) / dF) • ρ d)
    (a : Fin n) : ρ a * casG pc wc D ρ = casG pc wc D ρ * ρ a := by
  rw [← sub_eq_zero]
  have key : ∀ b, ρ a * (ρ b * ρ (pc b)) - ρ b * ρ (pc b) * ρ a =
      (ρ a * ρ b - ρ b * ρ a) * ρ (pc b) + ρ b * (ρ a * ρ (pc b) - ρ (pc b) * ρ a) := fun b => by noncomm_ring
  have hE : ∀ b, ((wc b : ℚ) / D) • (ρ a * (ρ b * ρ (pc b)) - ρ b * ρ (pc b) * ρ a) =
      ∑ d, (-((wc b : ℚ) * fZ a b d / (D * dF))) • (ρ d * ρ (pc b)) +
        ∑ d, (-((wc b : ℚ) * fZ a (pc b) d / (D * dF))) • (ρ b * ρ d) := by
    intro b
    rw [key, hbr, hbr, neg_mul, mul_neg, Finset.sum_mul, Finset.mul_sum, smul_add, smul_neg, smul_neg,
      Finset.smul_sum, Finset.smul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun d _ => ?_
    · rw [smul_mul_assoc, smul_smul, ← neg_smul]
      congr 1
      ring
    · rw [mul_smul_comm, smul_smul, ← neg_smul]
      congr 1
      ring
  have e1 : ρ a * casG pc wc D ρ - casG pc wc D ρ * ρ a =
      ∑ b, ((wc b : ℚ) / D) • (ρ a * (ρ b * ρ (pc b)) - ρ b * ρ (pc b) * ρ a) := by
    simp only [casG, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, ← Finset.sum_sub_distrib,
      smul_sub]
  have hS1 : ∑ b, ∑ d, (-((wc b : ℚ) * fZ a b d / (D * dF))) • (ρ d * ρ (pc b)) =
      ∑ x, ∑ y, (-((wc (pc y) : ℚ) * fZ a (pc y) x / (D * dF))) • (ρ x * ρ y) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hinvo : Function.Involutive pc := hpc
    rw [← Equiv.sum_comp hinvo.toPerm]
    simp [hpc]
  rw [e1, Finset.sum_congr rfl fun b _ => hE b, Finset.sum_add_distrib, hS1, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [← add_smul]
  have h : ((wc (pc y) : ℚ) * fZ a (pc y) x + wc x * fZ a (pc x) y) = 0 := by exact_mod_cast hinv a x y
  have h' : -((wc (pc y) : ℚ) * fZ a (pc y) x / (D * dF)) + -((wc x : ℚ) * fZ a (pc x) y / (D * dF)) = 0 := by
    rw [← neg_add, ← add_div, h, zero_div, neg_zero]
  rw [h', zero_smul]

/-- **`C` commutes with the span of the basis** in a representation `ρL` that reverses brackets. -/
theorem casG_comm_lie (pc : Fin n → Fin n) (wc : Fin n → ℤ) (D : ℚ) (fZ : Fin n → Fin n → Fin n → ℤ) (dF : ℚ)
    (hpc : ∀ b, pc (pc b) = b) (hinv : ∀ a x y, wc (pc y) * fZ a (pc y) x + wc x * fZ a (pc x) y = 0)
    (Xs : Fin n → M7) (hXs : ∀ a b, Xs a * Xs b - Xs b * Xs a = ∑ d, ((fZ a b d : ℚ) / dF) • Xs d)
    (ρL : M7 →ₗ[ℚ] Module.End ℚ M) (hbr : ∀ X Y, ρL (X * Y - Y * X) = ρL Y * ρL X - ρL X * ρL Y)
    {X : M7} (hX : X ∈ span ℚ (Set.range Xs)) :
    ρL X * casG pc wc D (fun b => ρL (Xs b)) = casG pc wc D (fun b => ρL (Xs b)) * ρL X := by
  set C := casG pc wc D fun b => ρL (Xs b)
  have hb : ∀ a, ρL (Xs a) * C = C * ρL (Xs a) := casG_comm pc wc D fZ dF hpc hinv _ fun a b => by
    have := hbr (Xs a) (Xs b)
    rw [hXs, map_sum] at this
    simp only [map_smul] at this
    rw [this, neg_sub]
  let Lf : M7 →ₗ[ℚ] Module.End ℚ M := (LinearMap.mulRight ℚ C) ∘ₗ ρL - (LinearMap.mulLeft ℚ C) ∘ₗ ρL
  have hle : span ℚ (Set.range Xs) ≤ LinearMap.ker Lf :=
    span_le.mpr (Set.range_subset_iff.mpr fun a => by
      show ρL (Xs a) * C - C * ρL (Xs a) = 0
      rw [hb, sub_self])
  exact sub_eq_zero.mp (hle hX)

end General

/-! ### `so(7, B)` -/

lemma cX_mem (b : Fin 21) : q (cX b) ∈ soB := q_soB _ (cX_so b)

lemma mem_span_cX {X : M7} (hX : X ∈ soB) : X ∈ span ℚ (Set.range fun b => q (cX b)) := by
  have hle : span ℚ (Set.range cQ) ≤ span ℚ (Set.range fun b => q (cX b)) :=
    span_mono (Set.range_subset_iff.mpr fun s => ⟨cidx s, by simp [cX_cZ]⟩)
  apply hle
  rw [span_cQ]
  exact hX

lemma bracket21_q (a b : Fin 21) :
    q (cX a) * q (cX b) - q (cX b) * q (cX a) = ∑ d, ((fZ21 a b d : ℚ) / 28) • q (cX d) := by
  ext i j
  have h : (28 : ℚ) * ∑ k, ((cX a i k : ℚ) * cX b k j - (cX b i k : ℚ) * cX a k j) =
      ∑ d, (fZ21 a b d : ℚ) * cX d i j := by exact_mod_cast br21 a b i j
  rw [Finset.sum_sub_distrib] at h
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast]
  simp_rw [div_mul_eq_mul_div]
  rw [sum_div7]
  linear_combination h / 28

/-- The `so(7, B)` Casimir on 3-tensors and on matrices. -/
def casT : Module.End ℚ T3 := casG pc21 wc21 168 fun b => rhoQ (q (cX b))
def casM : Module.End ℚ M7 := casG pc21 wc21 168 fun b => rhoS (q (cX b))

lemma casT_apply (T : T3) :
    casT T = ∑ b, ((wc21 b : ℚ) / 168) • actQ (q (cX b)) (actQ (q (cX (pc21 b))) T) :=
  casG_apply _ _ _ _ T

lemma casM_apply (S : M7) :
    casM S = ∑ b, ((wc21 b : ℚ) / 168) • actS (q (cX b)) (actS (q (cX (pc21 b))) S) :=
  casG_apply _ _ _ _ S

lemma casT_comm {X : M7} (hX : X ∈ soB) (T : T3) : casT (actQ X T) = actQ X (casT T) := by
  have h := casG_comm_lie pc21 wc21 168 fZ21 28 pc21_pc inv21 _ bracket21_q rhoQ rhoQ_bracket (mem_span_cX hX)
  have h2 := LinearMap.congr_fun h T
  rw [mul_apply_eq_comp, mul_apply_eq_comp] at h2
  have e1 : ∀ Y : T3, rhoQ X Y = actQ X Y := fun _ => rfl
  rw [e1, e1] at h2
  rw [show casT = casG pc21 wc21 168 (fun b => rhoQ (q (cX b))) from rfl]
  convert h2.symm using 2

lemma casM_comm {X : M7} (hX : X ∈ soB) (S : M7) : casM (actS X S) = actS X (casM S) :=
  (LinearMap.congr_fun (casG_comm_lie pc21 wc21 168 fZ21 28 pc21_pc inv21 _ bracket21_q rhoS rhoS_bracket
    (mem_span_cX hX)) S).symm

/-! ### The traceless parts are `so(7, B)`-stable -/

lemma tB_invB {X : M7} (hX : X ∈ soB) (S : M7) : tB (actS X S) = 0 := by
  have hX' : Xᵀ * q Bf = -(q Bf * X) := eq_neg_of_add_eq_zero_left hX
  have e : q Bf * Xᵀ = -(X * q Bf) := by
    calc q Bf * Xᵀ = q Bf * (Xᵀ * q Bf) * q Bf := by rw [Matrix.mul_assoc, Matrix.mul_assoc, BBq, Matrix.mul_one]
      _ = -(X * q Bf) := by
        rw [hX', Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, BBq, Matrix.one_mul]
  rw [tB_apply, actS_apply, Matrix.mul_add, Matrix.trace_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e,
    Matrix.trace_mul_cycle (q Bf) S X, Matrix.neg_mul, Matrix.trace_neg, neg_add_cancel]

lemma W27s_stableB {X : M7} (hX : X ∈ soB) {S : M7} (hS : S ∈ W27s) : actS X S ∈ W27s :=
  ⟨actS_sym X hS.1, tB_invB hX S⟩

lemma trL3_equivB {X : M7} (hX : X ∈ soB) (T : T3) : trL3 (actQ X T) = fun l => ∑ c, X c l * trL3 T c := by
  funext l
  rw [trL3_tB, slice3_act, map_add, tB_invB hX, zero_add, map_sum]
  simp only [map_smul, smul_eq_mul, trL3_tB]

lemma W77_stableB {X : M7} (hX : X ∈ soB) {T : T3} (hT : T ∈ W77) : actQ X T ∈ W77 := by
  refine ⟨actQ_sym3 X hT.1, ?_⟩
  show trL3 (actQ X T) = 0
  have h0 : trL3 T = 0 := hT.2
  rw [trL3_equivB hX, h0]
  funext l
  simp

/-! ### The values -/

lemma casT_tq (t : Fin 7 → Fin 7 → Fin 7 → ℤ) (i j k : Fin 7) :
    casT (tq t) i j k = ((∑ b, wc21 b * actZ (cX b) (actZ (cX (pc21 b)) t) i j k : ℤ) : ℚ) / 168 := by
  rw [casT_apply]
  simp only [act_tq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tq]
  push_cast
  rw [← sum_div7]
  exact Finset.sum_congr rfl fun b _ => by ring

lemma casT_vT0 : casT (vT 0) = (12 : ℚ) • vT 0 := by
  rw [vT0_eq]
  funext i j k
  rw [casT_tq, cas77S]
  simp only [Pi.smul_apply, smul_eq_mul, tq]
  push_cast
  ring

lemma casM_vS0 : casM (vS 0) = (7 : ℚ) • vS 0 := by
  have e : ∀ b, actS (q (cX b)) (actS (q (cX (pc21 b))) (vS 0)) = q (actSZ (cX b) (actSZ (cX (pc21 b)) (SZ 0))) := by
    intro b
    rw [q_actSZ, q_actSZ]
    rfl
  rw [casM_apply]
  simp only [e]
  ext i j
  have h' : ∑ b, (wc21 b : ℚ) * (actSZ (cX b) (actSZ (cX (pc21 b)) (SZ 0)) i j : ℚ) = 1176 * (SZ 0 i j : ℚ) := by
    exact_mod_cast cas27S i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, vS, RingHom.mapMatrix_apply, Matrix.map_apply,
    eq_intCast]
  refine (sum_div_mul7 _ _).trans ?_
  rw [h']
  ring

/-- **`C = 7` on `Sym²₀V₇`** (`W = (200)`). -/
theorem casM_W27s : ∀ S ∈ W27s, casM S = (7 : ℚ) • S := by
  have hst : ∀ X ∈ soB, ∀ S ∈ W27s, actS X S ∈ W27s := fun X hX S hS => W27s_stableB hX hS
  obtain ⟨c, hc⟩ := schur_W27s (f := casM) (fun S hS => by
      rw [casM_apply]
      exact W27s.sum_mem fun b _ => W27s.smul_mem _ (hst _ (cX_mem b) _ (hst _ (cX_mem (pc21 b)) _ hS)))
    fun X hX S _ => casM_comm (g2_le_soB hX) S
  have e : c = 7 := scalar_eq (vS_li.ne_zero 0) ((hc _ (vS_mem 0)).symm.trans casM_vS0)
  intro S hS
  rw [hc S hS, e]

/-- **`C = 12` on `Sym³₀V₇`** (`W = (300)`). -/
theorem casT_W77 : ∀ T ∈ W77, casT T = (12 : ℚ) • T := by
  have hst : ∀ X ∈ soB, ∀ T ∈ W77, actQ X T ∈ W77 := fun X hX T hT => W77_stableB hX hT
  obtain ⟨c, hc⟩ := schur_W77 (f := casT) (fun T hT => by
      rw [casT_apply]
      exact W77.sum_mem fun b _ => W77.smul_mem _ (hst _ (cX_mem b) _ (hst _ (cX_mem (pc21 b)) _ hT)))
    fun X hX T _ => casT_comm (g2_le_soB hX) T
  have e : c = 12 := scalar_eq (vT_li.ne_zero 0) ((hc _ (vT_mem 0)).symm.trans casT_vT0)
  intro T hT
  rw [hc T hT, e]

/-- **`C = 0` on `B`** (`W = (000)`). -/
theorem casM_B : casM (q Bf) = 0 := by
  rw [casM_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [show actS (q (cX (pc21 b))) (q Bf) = 0 from cX_mem (pc21 b), map_zero, smul_zero]

/-- **`C = 3` on `V₇`** (`W = (100)`). -/
theorem casS_V7 : ∑ b, ((wc21 b : ℚ) / 168) • (q (cX b) * q (cX (pc21 b))) = (3 : ℚ) • (1 : M7) := by
  ext i j
  have h : ∑ b, (wc21 b : ℚ) * ∑ k, (cX b i k : ℚ) * cX (pc21 b) k j = if i = j then 504 else 0 := by
    have := cas7S i j
    split_ifs at this ⊢ <;> exact_mod_cast this
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, RingHom.mapMatrix_apply,
    Matrix.map_apply, eq_intCast, Matrix.one_apply]
  refine (sum_div_mul7 _ _).trans ?_
  rw [h]
  split_ifs <;> norm_num

/-- **`C = 5` on `so(7, B) ≅ ⋀²V₇`** (the adjoint representation, `W = (110)`). -/
theorem casS_soB {X : M7} (hX : X ∈ soB) :
    ∑ b, ((wc21 b : ℚ) / 168) • adg (q (cX b)) (adg (q (cX (pc21 b))) X) = (5 : ℚ) • X := by
  let Lf : M7 →ₗ[ℚ] M7 :=
    ∑ b, ((wc21 b : ℚ) / 168) • (adg (q (cX b)) ∘ₗ adg (q (cX (pc21 b)))) - (5 : ℚ) • LinearMap.id
  have hb : ∀ a, Lf (q (cX a)) = 0 := fun a => by
    simp only [Lf, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.id_apply]
    rw [sub_eq_zero]
    have e : ∀ b, adg (q (cX b)) (adg (q (cX (pc21 b))) (q (cX a))) = q (adZ (cX b) (adZ (cX (pc21 b)) (cX a))) := by
      intro b
      rw [q_adZ, q_adZ]
      rfl
    simp only [e]
    ext i j
    have h : ∑ b, (wc21 b : ℚ) * (adZ (cX b) (adZ (cX (pc21 b)) (cX a)) i j : ℚ) = 840 * (cX a i j : ℚ) := by
      exact_mod_cast cas21 a i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, RingHom.mapMatrix_apply, Matrix.map_apply,
      eq_intCast]
    refine (sum_div_mul7 _ _).trans ?_
    rw [h]
    ring
  have hle : span ℚ (Set.range fun b => q (cX b)) ≤ LinearMap.ker Lf :=
    span_le.mpr (Set.range_subset_iff.mpr hb)
  have h2 : Lf X = 0 := hle (mem_span_cX hX)
  simp only [Lf, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.id_apply] at h2
  exact sub_eq_zero.mp h2

/-- **The `so(7, B)` Casimir tells Racah's `W` apart**: `0` on `B` (`(000)`), `3` on `V₇` (`(100)`), `5` on
`so(7, B) ≅ ⋀²V₇` (`(110)`), `7` on `Sym²₀V₇` (`(200)`), `12` on `Sym³₀V₇` (`(300)`); `5 G(W)` in Racah's
normalization, five distinct values. -/
theorem so7_casimir_branch :
    casM (q Bf) = 0 ∧
    ∑ b, ((wc21 b : ℚ) / 168) • (q (cX b) * q (cX (pc21 b))) = (3 : ℚ) • (1 : M7) ∧
    (∀ X ∈ soB, ∑ b, ((wc21 b : ℚ) / 168) • adg (q (cX b)) (adg (q (cX (pc21 b))) X) = (5 : ℚ) • X) ∧
    (∀ S ∈ W27s, casM S = (7 : ℚ) • S) ∧ (∀ T ∈ W77, casT T = (12 : ℚ) • T) ∧
    [(0 : ℚ), 3, 5, 7, 12].Nodup :=
  ⟨casM_B, casS_V7, fun _ hX => casS_soB hX, casM_W27s, casT_W77, by norm_num⟩

end G2Phi
