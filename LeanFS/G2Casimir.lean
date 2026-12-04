import LeanFS.G2CasimirData
import Mathlib.Tactic.NoncommRing

/-!
# The Casimir of `g₂` separates 1, 7, 14, 27, 77 (stage 245, step C4c-10)

Racah classifies the `fⁿ` terms by the `G₂`-labels `U` and uses the Casimir `G(U)` of `G₂` (Racah IV, 1949). Here
`C = ∑_b w_b X_b X_{π b} / 168`, with the basis `X_b` = `L₊, L₋, L_z, Y₀, …, Y₁₀` of `g₂` (`bX`), the partner
`π` (`L₊ ↔ L₋`, `L_z`, `Y_k ↔ Y_{10-k}`, `pc`) and `w_b / 168` the entries of the inverse of the trace form
`tr(X_a X_b)` (`wc`; `checks/check_casimir.py`).

* **`casE_comm`**: in any representation `ρ` with `ρ([X, Y]) = ρ(Y)ρ(X) - ρ(X)ρ(Y)` (the actions `actQ` on
  3-tensors and `actS` on matrices), `C` commutes with `ρ(X)` for every `X ∈ g₂` (`casE_comm_g2`). The integer
  input is the invariance of the trace form, `w_{π y} f_{a, π y, x} + w_x f_{a, π x, y} = 0` (`inv_eq`), with the
  structure constants `2 [X_a, X_b] = ∑ f_abd X_d` (`br_eq`).
* By Schur's lemma (`G2Schur`) `C` is a scalar on each irreducible part, read off at the top vector:
  **`C = 0` on `φ` and `B`, `2` on `V₇`, `4` on `g₂` (adjoint), `14/3` on both 27s, `8` on the 77**
  (`cas_phi`, `cas_B`, `cas_V7`, `cas_g2`, `cas_W27`, `cas_W27s`, `cas_W77`; in the ratio `0 : 12 : 24 : 28 : 48`,
  `k(k + 5)/3` on `k ω₁`). **`casimir_branch`**: the five values are distinct, so `C` alone tells the
  irreducible parts of `⋀²V₇`, `⋀³V₇`, `Sym²V₇`, `Sym³V₇` apart.
-/

namespace G2Phi

open Submodule Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-- `∑ f / c = (∑ f) / c`. -/
lemma sum_div7 {ι : Type*} [Fintype ι] (f : ι → ℚ) (c : ℚ) :
    ∑ i, f i / c = (∑ i, f i) / c := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

/-- `∑ (w / 168) A = (∑ w A) / 168`. -/
lemma sum_div_mul7 {ι : Type*} [Fintype ι] (w A : ι → ℚ) : ∑ x, w x / 168 * A x = (∑ x, w x * A x) / 168 := by
  simp only [div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by ring

/-! ### The basis over `ℚ` -/

lemma bX_mem (b : Fin 14) : q (bX b) ∈ g2 := by
  rw [bX_eq]
  exact bQ_mem _

lemma range_bX : Set.range (fun b => q (bX b)) = Set.range bQ := by
  ext X
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨finSumFinEquiv.symm b, by simp [bX_eq]⟩
  · rintro ⟨s, rfl⟩
    exact ⟨finSumFinEquiv s, by simp [bX_eq]⟩

lemma mem_span_bX {X : M7} (hX : X ∈ g2) : X ∈ span ℚ (Set.range fun b => q (bX b)) := by
  rw [range_bX, span_bQ]
  exact hX

/-- The structure constants over `ℚ`. -/
lemma bracket_q (a b : Fin 14) :
    q (bX a) * q (bX b) - q (bX b) * q (bX a) = ∑ d, ((fZ a b d : ℚ) / 2) • q (bX d) := by
  ext i j
  have h : (2 : ℚ) * ∑ k, ((bX a i k : ℚ) * bX b k j - (bX b i k : ℚ) * bX a k j) =
      ∑ d, (fZ a b d : ℚ) * bX d i j := by exact_mod_cast br_eq a b i j
  rw [Finset.sum_sub_distrib] at h
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast]
  simp_rw [div_mul_eq_mul_div]
  rw [sum_div7]
  linear_combination h / 2

/-! ### `C` commutes with `g₂` -/

section General

variable {M : Type*} [AddCommGroup M] [Module ℚ M]

/-- **The Casimir** `C = ∑_b (w_b / 168) ρ(X_b) ρ(X_{π b})`. -/
def casE (ρ : Fin 14 → Module.End ℚ M) : Module.End ℚ M := ∑ b, ((wc b : ℚ) / 168) • (ρ b * ρ (pc b))

lemma casE_apply (ρ : Fin 14 → Module.End ℚ M) (x : M) :
    casE ρ x = ∑ b, ((wc b : ℚ) / 168) • ρ b (ρ (pc b) x) := by
  simp [casE, LinearMap.sum_apply]

/-- **`C` commutes with the basis**, from the invariance of the trace form. -/
theorem casE_comm (ρ : Fin 14 → Module.End ℚ M)
    (hbr : ∀ a b, ρ a * ρ b - ρ b * ρ a = -∑ d, ((fZ a b d : ℚ) / 2) • ρ d) (a : Fin 14) :
    ρ a * casE ρ = casE ρ * ρ a := by
  rw [← sub_eq_zero]
  have key : ∀ b, ρ a * (ρ b * ρ (pc b)) - ρ b * ρ (pc b) * ρ a =
      (ρ a * ρ b - ρ b * ρ a) * ρ (pc b) + ρ b * (ρ a * ρ (pc b) - ρ (pc b) * ρ a) := fun b => by noncomm_ring
  have hE : ∀ b, ((wc b : ℚ) / 168) • (ρ a * (ρ b * ρ (pc b)) - ρ b * ρ (pc b) * ρ a) =
      ∑ d, (-((wc b : ℚ) * fZ a b d / 336)) • (ρ d * ρ (pc b)) +
        ∑ d, (-((wc b : ℚ) * fZ a (pc b) d / 336)) • (ρ b * ρ d) := by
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
  have e1 : ρ a * casE ρ - casE ρ * ρ a =
      ∑ b, ((wc b : ℚ) / 168) • (ρ a * (ρ b * ρ (pc b)) - ρ b * ρ (pc b) * ρ a) := by
    simp only [casE, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, ← Finset.sum_sub_distrib,
      smul_sub]
  have hS1 : ∑ b, ∑ d, (-((wc b : ℚ) * fZ a b d / 336)) • (ρ d * ρ (pc b)) =
      ∑ x, ∑ y, (-((wc (pc y) : ℚ) * fZ a (pc y) x / 336)) • (ρ x * ρ y) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hinv : Function.Involutive pc := pc_pc
    rw [← Equiv.sum_comp hinv.toPerm]
    simp [pc_pc]
  rw [e1, Finset.sum_congr rfl fun b _ => hE b, Finset.sum_add_distrib, hS1, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [← add_smul]
  have h : ((wc (pc y) : ℚ) * fZ a (pc y) x + wc x * fZ a (pc x) y) = 0 := by exact_mod_cast inv_eq a x y
  have h' : -((wc (pc y) : ℚ) * fZ a (pc y) x / 336) + -((wc x : ℚ) * fZ a (pc x) y / 336) = 0 := by
    linear_combination -h / 336
  rw [h', zero_smul]

/-- **`C` commutes with every element of `g₂`** in a representation that reverses brackets. -/
theorem casE_comm_g2 (ρL : M7 →ₗ[ℚ] Module.End ℚ M)
    (hbr : ∀ X Y, ρL (X * Y - Y * X) = ρL Y * ρL X - ρL X * ρL Y) {X : M7} (hX : X ∈ g2) :
    ρL X * casE (fun b => ρL (q (bX b))) = casE (fun b => ρL (q (bX b))) * ρL X := by
  set C := casE fun b => ρL (q (bX b))
  have hb : ∀ a, ρL (q (bX a)) * C = C * ρL (q (bX a)) := casE_comm _ fun a b => by
    have := hbr (q (bX a)) (q (bX b))
    rw [bracket_q, map_sum] at this
    simp only [map_smul] at this
    rw [this, neg_sub]
  let Lf : M7 →ₗ[ℚ] Module.End ℚ M := (LinearMap.mulRight ℚ C) ∘ₗ ρL - (LinearMap.mulLeft ℚ C) ∘ₗ ρL
  have hle : span ℚ (Set.range fun b => q (bX b)) ≤ LinearMap.ker Lf :=
    span_le.mpr (Set.range_subset_iff.mpr fun a => by
      show ρL (q (bX a)) * C - C * ρL (q (bX a)) = 0
      rw [hb, sub_self])
  have := hle (mem_span_bX hX)
  exact sub_eq_zero.mp this

end General

/-! ### The representations -/

/-- `X ↦ actQ X` as a linear map into the endomorphisms of 3-tensors. -/
def rhoQ : M7 →ₗ[ℚ] Module.End ℚ T3 where
  toFun := actL
  map_add' X Y := LinearMap.ext fun T => actQ_add_left X Y T
  map_smul' c X := LinearMap.ext fun T => actQ_smul_left c X T

lemma rhoQ_bracket (X Y : M7) : rhoQ (X * Y - Y * X) = rhoQ Y * rhoQ X - rhoQ X * rhoQ Y :=
  LinearMap.ext fun T => funext fun i => funext fun j => funext fun k => actQ_bracket X Y T i j k

/-- `X ↦ actS X` as a linear map into the endomorphisms of matrices. -/
def rhoS : M7 →ₗ[ℚ] Module.End ℚ M7 where
  toFun := actS
  map_add' X Y := LinearMap.ext fun S => by
    simp only [actS_apply, LinearMap.add_apply, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
    abel
  map_smul' c X := LinearMap.ext fun S => by
    simp only [actS_apply, LinearMap.smul_apply, RingHom.id_apply, Matrix.transpose_smul, Matrix.smul_mul,
      Matrix.mul_smul, smul_add]

lemma rhoS_bracket (X Y : M7) : rhoS (X * Y - Y * X) = rhoS Y * rhoS X - rhoS X * rhoS Y := by
  ext1 S
  show actS (X * Y - Y * X) S = actS Y (actS X S) - actS X (actS Y S)
  simp only [actS_apply, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  abel

/-- The Casimir on 3-tensors and on matrices. -/
def cas3 : Module.End ℚ T3 := casE fun b => rhoQ (q (bX b))
def cas2 : Module.End ℚ M7 := casE fun b => rhoS (q (bX b))

lemma cas3_apply (T : T3) : cas3 T = ∑ b, ((wc b : ℚ) / 168) • actQ (q (bX b)) (actQ (q (bX (pc b))) T) :=
  casE_apply _ T

lemma cas2_apply (S : M7) : cas2 S = ∑ b, ((wc b : ℚ) / 168) • actS (q (bX b)) (actS (q (bX (pc b))) S) :=
  casE_apply _ S

lemma cas3_comm {X : M7} (hX : X ∈ g2) (T : T3) : cas3 (actQ X T) = actQ X (cas3 T) :=
  (LinearMap.congr_fun (casE_comm_g2 rhoQ rhoQ_bracket hX) T).symm

lemma cas2_comm {X : M7} (hX : X ∈ g2) (S : M7) : cas2 (actS X S) = actS X (cas2 S) :=
  (LinearMap.congr_fun (casE_comm_g2 rhoS rhoS_bracket hX) S).symm

/-! ### The values at the tops -/

/-- An integer 3-tensor over `ℚ`. -/
def tq (t : Fin 7 → Fin 7 → Fin 7 → ℤ) : T3 := fun i j k => (t i j k : ℚ)

lemma act_tq (X : Matrix (Fin 7) (Fin 7) ℤ) (t : Fin 7 → Fin 7 → Fin 7 → ℤ) : actQ (q X) (tq t) = tq (actZ X t) := by
  funext i j k
  simp only [actQ, actZ, tq, RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast, Int.cast_sum, Int.cast_add,
    Int.cast_mul]

lemma cas3_tq (t : Fin 7 → Fin 7 → Fin 7 → ℤ) (i j k : Fin 7) :
    cas3 (tq t) i j k = ((∑ b, wc b * actZ (bX b) (actZ (bX (pc b)) t) i j k : ℤ) : ℚ) / 168 := by
  rw [cas3_apply]
  simp only [act_tq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tq]
  push_cast
  rw [← sum_div7]
  exact Finset.sum_congr rfl fun b _ => by ring

lemma vQ0_eq : vQ 0 = tq t27 := by
  funext i j k
  simp only [vQ, toT_apply, VZ0, tq, t27]
  simp [e3Q, tri]

lemma vT0_eq : vT 0 = tq t77 := by
  funext i j k
  rw [vT_apply, symZ0]
  rfl

lemma cas_vQ0 : cas3 (vQ 0) = (14 / 3 : ℚ) • vQ 0 := by
  rw [vQ0_eq]
  funext i j k
  rw [cas3_tq, cas27Z]
  simp only [Pi.smul_apply, smul_eq_mul, tq]
  push_cast
  ring

lemma cas_vT0 : cas3 (vT 0) = (8 : ℚ) • vT 0 := by
  rw [vT0_eq]
  funext i j k
  rw [cas3_tq, cas77Z]
  simp only [Pi.smul_apply, smul_eq_mul, tq]
  push_cast
  ring

lemma cas_vS0 : cas2 (vS 0) = (14 / 3 : ℚ) • vS 0 := by
  have e : ∀ b, actS (q (bX b)) (actS (q (bX (pc b))) (vS 0)) = q (actSZ (bX b) (actSZ (bX (pc b)) (SZ 0))) := by
    intro b
    rw [q_actSZ, q_actSZ]
    rfl
  rw [cas2_apply]
  simp only [e]
  ext i j
  have h := cas27sZ i j
  have h' : ∑ b, (wc b : ℚ) * (actSZ (bX b) (actSZ (bX (pc b)) (SZ 0)) i j : ℚ) = 784 * (SZ 0 i j : ℚ) := by
    exact_mod_cast h
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, vS, RingHom.mapMatrix_apply, Matrix.map_apply,
    eq_intCast]
  refine (sum_div_mul7 _ _).trans ?_
  rw [h']
  ring

/-! ### Scalar on each part -/

lemma cas3_mem {W : Submodule ℚ T3} (hs : ∀ X ∈ g2, ∀ T ∈ W, actQ X T ∈ W) {T : T3} (hT : T ∈ W) : cas3 T ∈ W := by
  rw [cas3_apply]
  exact W.sum_mem fun b _ => W.smul_mem _ (hs _ (bX_mem b) _ (hs _ (bX_mem (pc b)) _ hT))

lemma cas2_mem {W : Submodule ℚ M7} (hs : ∀ X ∈ g2, ∀ S ∈ W, actS X S ∈ W) {S : M7} (hS : S ∈ W) : cas2 S ∈ W := by
  rw [cas2_apply]
  exact W.sum_mem fun b _ => W.smul_mem _ (hs _ (bX_mem b) _ (hs _ (bX_mem (pc b)) _ hS))

lemma scalar_eq {V : Type*} [AddCommGroup V] [Module ℚ V] {v : V} (hv : v ≠ 0) {c d : ℚ}
    (h : c • v = d • v) : c = d :=
  smul_left_injective ℚ hv h

/-- **`C = 14/3` on the 27 of `⋀³V₇`.** -/
theorem cas_W27 : ∀ T ∈ W27, cas3 T = (14 / 3 : ℚ) • T := by
  obtain ⟨c, hc⟩ := schur_W27 (f := cas3) (fun T hT => cas3_mem (fun X hX T hT => W27_stable hX hT) hT)
    fun X hX T _ => cas3_comm hX T
  have e : c = 14 / 3 := scalar_eq (vQ_li.ne_zero 0) ((hc _ (vQ_mem 0)).symm.trans cas_vQ0)
  intro T hT
  rw [hc T hT, e]

/-- **`C = 14/3` on the traceless symmetric matrices.** -/
theorem cas_W27s : ∀ S ∈ W27s, cas2 S = (14 / 3 : ℚ) • S := by
  obtain ⟨c, hc⟩ := schur_W27s (f := cas2) (fun S hS => cas2_mem (fun X hX S hS => W27s_stable hX hS) hS)
    fun X hX S _ => cas2_comm hX S
  have e : c = 14 / 3 := scalar_eq (vS_li.ne_zero 0) ((hc _ (vS_mem 0)).symm.trans cas_vS0)
  intro S hS
  rw [hc S hS, e]

/-- **`C = 8` on the 77.** -/
theorem cas_W77 : ∀ T ∈ W77, cas3 T = (8 : ℚ) • T := by
  obtain ⟨c, hc⟩ := schur_W77 (f := cas3) (fun T hT => cas3_mem (fun X hX T hT => W77_stable hX hT) hT)
    fun X hX T _ => cas3_comm hX T
  have e : c = 8 := scalar_eq (vT_li.ne_zero 0) ((hc _ (vT_mem 0)).symm.trans cas_vT0)
  intro T hT
  rw [hc T hT, e]

/-- **`C = 0` on `φ` and on `B`.** -/
theorem cas_phi : cas3 phiQ = 0 := by
  rw [cas3_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  have h0 : actQ (q (bX (pc b))) phiQ = 0 := funext fun i => funext fun j => funext fun k => bX_mem (pc b) i j k
  rw [h0, show actQ (q (bX b)) (0 : T3) = actL (q (bX b)) 0 from rfl, map_zero, smul_zero]

theorem cas_B : cas2 (q Bf) = 0 := by
  rw [cas2_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [actS_B (bX_mem (pc b)), map_zero, smul_zero]

/-- **`C = 2` on `V₇`**: `∑_b (w_b / 168) X_b X_{π b} = 2`. -/
theorem cas_V7 : ∑ b, ((wc b : ℚ) / 168) • (q (bX b) * q (bX (pc b))) = (2 : ℚ) • (1 : M7) := by
  ext i j
  have h : ∑ b, (wc b : ℚ) * ∑ k, (bX b i k : ℚ) * bX (pc b) k j = if i = j then 336 else 0 := by
    have := cas7Z i j
    split_ifs at this ⊢ <;> exact_mod_cast this
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, RingHom.mapMatrix_apply,
    Matrix.map_apply, eq_intCast, Matrix.one_apply]
  have e : ∑ b, (wc b : ℚ) / 168 * ∑ k, (bX b i k : ℚ) * bX (pc b) k j =
      (∑ b, (wc b : ℚ) * ∑ k, (bX b i k : ℚ) * bX (pc b) k j) / 168 := by
    rw [← sum_div7]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [e, h]
  split_ifs <;> norm_num

/-- The adjoint action `ad X Y = X Y - Y X`. -/
def adg (X : M7) : M7 →ₗ[ℚ] M7 where
  toFun Y := X * Y - Y * X
  map_add' Y Z := by simp only [Matrix.mul_add, Matrix.add_mul]; abel
  map_smul' c Y := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, smul_sub]

/-- **`C = 4` on `g₂`** (the adjoint representation). -/
theorem cas_g2 {X : M7} (hX : X ∈ g2) : ∑ b, ((wc b : ℚ) / 168) • adg (q (bX b)) (adg (q (bX (pc b))) X) =
    (4 : ℚ) • X := by
  let Lf : M7 →ₗ[ℚ] M7 := ∑ b, ((wc b : ℚ) / 168) • (adg (q (bX b)) ∘ₗ adg (q (bX (pc b)))) - (4 : ℚ) • LinearMap.id
  have hb : ∀ a, Lf (q (bX a)) = 0 := fun a => by
    simp only [Lf, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.id_apply]
    rw [sub_eq_zero]
    have e : ∀ b, adg (q (bX b)) (adg (q (bX (pc b))) (q (bX a))) = q (adZ (bX b) (adZ (bX (pc b)) (bX a))) := by
      intro b
      rw [q_adZ, q_adZ]
      rfl
    simp only [e]
    ext i j
    have h : ∑ b, (wc b : ℚ) * (adZ (bX b) (adZ (bX (pc b)) (bX a)) i j : ℚ) = 672 * (bX a i j : ℚ) := by
      exact_mod_cast cas14Z a i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, RingHom.mapMatrix_apply, Matrix.map_apply,
      eq_intCast]
    refine (sum_div_mul7 _ _).trans ?_
    rw [h]
    ring
  have hle : span ℚ (Set.range fun b => q (bX b)) ≤ LinearMap.ker Lf :=
    span_le.mpr (Set.range_subset_iff.mpr hb)
  have := hle (mem_span_bX hX)
  have h2 : Lf X = 0 := this
  simp only [Lf, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.id_apply] at h2
  exact sub_eq_zero.mp h2

/-- **The Casimir tells the parts apart**: `C = 0` on `φ` and `B`, `2` on `V₇`, `4` on `g₂`, `14/3` on both 27s,
`8` on the 77, five distinct values. -/
theorem casimir_branch :
    cas3 phiQ = 0 ∧ cas2 (q Bf) = 0 ∧
    ∑ b, ((wc b : ℚ) / 168) • (q (bX b) * q (bX (pc b))) = (2 : ℚ) • (1 : M7) ∧
    (∀ X ∈ g2, ∑ b, ((wc b : ℚ) / 168) • adg (q (bX b)) (adg (q (bX (pc b))) X) = (4 : ℚ) • X) ∧
    (∀ T ∈ W27, cas3 T = (14 / 3 : ℚ) • T) ∧ (∀ S ∈ W27s, cas2 S = (14 / 3 : ℚ) • S) ∧
    (∀ T ∈ W77, cas3 T = (8 : ℚ) • T) ∧
    [(0 : ℚ), 2, 4, 14 / 3, 8].Nodup :=
  ⟨cas_phi, cas_B, cas_V7, fun _ hX => cas_g2 hX, cas_W27, cas_W27s, cas_W77, by norm_num⟩

end G2Phi
