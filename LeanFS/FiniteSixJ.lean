import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic

/-!
# 3jm, 6j and gauge for small finite groups (feasibility study)

Part 1 (any group): the 6j matrix `F` relates two bases `L`, `R` of coupled states,
`L i = ∑ j, F i j • R j`. A gauge change is a change of basis of the multiplicity spaces.

Part 2: the two-dimensional irrep `E` of Q₈ (spin 1/2) and of D₈, with explicit matrices.
Both have `E ⊗ E = A ⊕ B₁ ⊕ B₂ ⊕ B₃` and the same character table. The gauge invariant
`F A A` (with trivial coupling to `A` fixed) tells them apart: `-1/2` for Q₈, `+1/2` for D₈.
-/

open Matrix

namespace FiniteSixJ

section General

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι] [DecidableEq ι]

/-- `F` is the recoupling (6j) matrix from `L` to `R`. -/
def IsRecoupling (L R : ι → V) (F : Matrix ι ι K) : Prop :=
  ∀ i, L i = ∑ j, F i j • R j

/-- The basis `v` after the change of basis `A`. -/
def gauge (A : Matrix ι ι K) (v : ι → V) : ι → V := fun i => ∑ j, A i j • v j

omit [DecidableEq ι] in
lemma gauge_mul (A B : Matrix ι ι K) (v : ι → V) : gauge A (gauge B v) = gauge (A * B) v := by
  ext i
  simp only [gauge, Matrix.mul_apply, Finset.smul_sum, Finset.sum_smul, smul_smul]
  exact Finset.sum_comm

lemma gauge_one (v : ι → V) : gauge (1 : Matrix ι ι K) v = v := by
  ext i
  simp [gauge, Matrix.one_apply, ite_smul]

omit [DecidableEq ι] in
lemma isRecoupling_iff (L R : ι → V) (F : Matrix ι ι K) :
    IsRecoupling L R F ↔ L = gauge F R := by
  simp only [IsRecoupling, funext_iff, gauge]

/-- **Gauge change of the 6j**: `F ↦ A F B⁻¹` (`B'` is the inverse of `B`). -/
theorem IsRecoupling.gauge {L R : ι → V} {F : Matrix ι ι K} (h : IsRecoupling L R F)
    (A B B' : Matrix ι ι K) (hB : B' * B = 1) :
    IsRecoupling (gauge A L) (gauge B R) (A * F * B') := by
  rw [isRecoupling_iff] at h ⊢
  rw [gauge_mul, Matrix.mul_assoc, hB, Matrix.mul_one, h, gauge_mul]

omit [DecidableEq ι] in
/-- The 6j matrix is unique when the `R j` are linearly independent. -/
theorem IsRecoupling.unique {L R : ι → V} {F F' : Matrix ι ι K} (hR : LinearIndependent K R)
    (h : IsRecoupling L R F) (h' : IsRecoupling L R F') : F = F' := by
  ext i j
  have e : ∑ k, (F i k - F' i k) • R k = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, ← h i, ← h' i, sub_self]
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hR _ e j)

omit [DecidableEq ι] in
/-- Recoupling along a path composes. -/
theorem IsRecoupling.trans {L M R : ι → V} {F G : Matrix ι ι K} (h : IsRecoupling L M F)
    (h' : IsRecoupling M R G) : IsRecoupling L R (F * G) := by
  rw [isRecoupling_iff] at *
  rw [h, h', gauge_mul]

/-- **Closed path**: a product of two recouplings `L → R → L`, where the two ends of the path
carry the same gauge, keeps its characteristic polynomial under independent gauge changes. -/
theorem closed_path_charpoly (F G : Matrix ι ι K) (A B : (Matrix ι ι K)ˣ) :
    (((A : Matrix ι ι K) * F * (B⁻¹ : (Matrix ι ι K)ˣ)) *
      ((B : Matrix ι ι K) * G * (A⁻¹ : (Matrix ι ι K)ˣ))).charpoly = (F * G).charpoly := by
  have : ((A : Matrix ι ι K) * F * (B⁻¹ : (Matrix ι ι K)ˣ)) *
      ((B : Matrix ι ι K) * G * (A⁻¹ : (Matrix ι ι K)ˣ))
      = (A : Matrix ι ι K) * (F * G) * (A⁻¹ : (Matrix ι ι K)ˣ) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (↑B⁻¹ : Matrix ι ι K) (↑B : Matrix ι ι K), Units.inv_mul,
      Matrix.one_mul]
  rw [this, Matrix.coe_units_inv]
  exact Matrix.charpoly_units_conj A (F * G)

omit [Fintype ι] [DecidableEq ι] in
/-- Multiplicity-free case: the gauge is a nonzero number for each coupling, and the
cross ratio of the 6j matrix is invariant. -/
theorem cross_ratio_invariant (F : Matrix ι ι K) (a b : ι → K) (ha : ∀ i, a i ≠ 0)
    (hb : ∀ i, b i ≠ 0) (i k j l : ι) :
    let F' := fun i j => a i * F i j / b j
    F' i j * F' k l / (F' i l * F' k j) = F i j * F k l / (F i l * F k j) := by
  intro F'
  have h1 := ha i
  have h2 := ha k
  have h3 := hb j
  have h4 := hb l
  have e1 : F' i j * F' k l = (a i * a k / (b j * b l)) * (F i j * F k l) := by
    simp only [F']; field_simp
  have e2 : F' i l * F' k j = (a i * a k / (b j * b l)) * (F i l * F k j) := by
    simp only [F']; field_simp
  rw [e1, e2, mul_div_mul_left]
  exact div_ne_zero (mul_ne_zero h1 h2) (mul_ne_zero h3 h4)

end General

/-! ## Two explicit groups -/

/-- 2×2 complex matrices. -/
abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ

/-- Four operators `E → E`; `s i` carries the coupling `i ⊗ E → E`. -/
def ops (g₁ g₂ : M2) : Fin 4 → M2 := ![1, g₁, g₂, g₁ * g₂]

/-- Characters of the one-dimensional irreps on the two generators. -/
def chi₁ : Fin 4 → ℂ := ![1, 1, -1, -1]
def chi₂ : Fin 4 → ℂ := ![1, -1, 1, -1]

/-- Generators of Q₈ on `E`. -/
def qI : M2 := !![Complex.I, 0; 0, -Complex.I]
def gJ : M2 := !![0, 1; -1, 0]
/-- The other generator of D₈ on `E` (a reflection). -/
def dR : M2 := !![1, 0; 0, -1]

theorem q8_relations : qI * qI = -1 ∧ gJ * gJ = -1 ∧ qI * gJ = -(gJ * qI) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [qI, gJ]

theorem d8_relations : dR * dR = 1 ∧ gJ * gJ = -1 ∧ dR * gJ = -(gJ * dR) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [dR, gJ]

/-- 3jm: the coupling `E ⊗ E → i` is the bilinear form with matrix `C * s i`. -/
def form (C g₁ g₂ : M2) (i : Fin 4) : M2 := C * ops g₁ g₂ i

/-- Bilinear forms transform by the character `i`: these are intertwiners. -/
theorem q8_form_equivariant (i : Fin 4) :
    qIᵀ * form gJ qI gJ i * qI = chi₁ i • form gJ qI gJ i ∧
    gJᵀ * form gJ qI gJ i * gJ = chi₂ i • form gJ qI gJ i := by
  constructor <;> fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [form, ops, chi₁, chi₂, qI, gJ, Matrix.mul_apply, Fin.sum_univ_two]

theorem d8_form_equivariant (i : Fin 4) :
    dRᵀ * form 1 dR gJ i * dR = chi₁ i • form 1 dR gJ i ∧
    gJᵀ * form 1 dR gJ i * gJ = chi₂ i • form 1 dR gJ i := by
  constructor <;> fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [form, ops, chi₁, chi₂, dR, gJ, Matrix.mul_apply, Fin.sum_univ_two]

/-- `s i` intertwines `i ⊗ E → E`. -/
theorem q8_ops_equivariant (i : Fin 4) :
    ops qI gJ i * qI = chi₁ i • (qI * ops qI gJ i) ∧
    ops qI gJ i * gJ = chi₂ i • (gJ * ops qI gJ i) := by
  constructor <;> fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [ops, chi₁, chi₂, qI, gJ, Matrix.mul_apply, Fin.sum_univ_two]

theorem d8_ops_equivariant (i : Fin 4) :
    ops dR gJ i * dR = chi₁ i • (dR * ops dR gJ i) ∧
    ops dR gJ i * gJ = chi₂ i • (gJ * ops dR gJ i) := by
  constructor <;> fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [ops, chi₁, chi₂, dR, gJ, Matrix.mul_apply, Fin.sum_univ_two]

/-- Tensors of maps `E ⊗ E ⊗ E → E`: inputs `v, w, u`, output `o`. -/
abbrev Tens := Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ

/-- `((E ⊗ E → i) ⊗ E → E)`. -/
def left (C g₁ g₂ : M2) (i : Fin 4) : Tens := fun v w u o =>
  form C g₁ g₂ i v w * ops g₁ g₂ i o u

/-- `(E ⊗ (E ⊗ E → j) → E)`. -/
def right (C g₁ g₂ : M2) (j : Fin 4) : Tens := fun v w u o =>
  form C g₁ g₂ j w u * ops g₁ g₂ j o v

/-- 6j matrix of Q₈ for four `E`. -/
noncomputable def F_Q8 : Matrix (Fin 4) (Fin 4) ℂ :=
  (1 / 2 : ℂ) • !![-1, 1, 1, 1; -1, 1, -1, -1; -1, -1, 1, -1; -1, -1, -1, 1]

/-- 6j matrix of D₈ for four `E`. -/
noncomputable def F_D8 : Matrix (Fin 4) (Fin 4) ℂ :=
  (1 / 2 : ℂ) • !![1, 1, -1, 1; 1, 1, 1, -1; 1, -1, -1, -1; 1, -1, 1, 1]

theorem q8_recoupling : IsRecoupling (left gJ qI gJ) (right gJ qI gJ) F_Q8 := by
  intro i
  fin_cases i <;> ext v w u o <;> fin_cases v <;> fin_cases w <;> fin_cases u <;> fin_cases o <;>
    simp [left, right, form, ops, qI, gJ, F_Q8, Fin.sum_univ_four, Matrix.mul_apply,
      Fin.sum_univ_two] <;> norm_num

theorem d8_recoupling : IsRecoupling (left 1 dR gJ) (right 1 dR gJ) F_D8 := by
  intro i
  fin_cases i <;> ext v w u o <;> fin_cases v <;> fin_cases w <;> fin_cases u <;> fin_cases o <;>
    simp [left, right, form, ops, dR, gJ, F_D8, Fin.sum_univ_four, Matrix.mul_apply,
      Fin.sum_univ_two] <;> norm_num

/-- The four right-hand couplings of Q₈ are independent, so its 6j matrix is unique. -/
theorem q8_right_independent : LinearIndependent ℂ (right gJ qI gJ) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h (v w u o : Fin 2) : ∑ j, g j * right gJ qI gJ j v w u o = 0 := by
    have := congrFun (congrFun (congrFun (congrFun hg v) w) u) o
    simpa [Finset.sum_apply] using this
  have h1 := h 0 0 1 0
  have h2 := h 1 0 1 1
  have h3 := h 0 0 0 1
  have h4 := h 1 0 0 0
  simp [right, form, ops, qI, gJ, Fin.sum_univ_four, Matrix.mul_apply,
    Fin.sum_univ_two] at h1 h2 h3 h4
  intro i
  fin_cases i
  · show g 0 = 0
    linear_combination (h1 + h2) / 2
  · show g 1 = 0
    linear_combination (h1 - h2) / 2
  · show g 2 = 0
    linear_combination (h3 - h4) / 2
  · show g 3 = 0
    linear_combination -(h3 + h4) / 2

/-- The same for D₈. -/
theorem d8_right_independent : LinearIndependent ℂ (right 1 dR gJ) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h (v w u o : Fin 2) : ∑ j, g j * right 1 dR gJ j v w u o = 0 := by
    have := congrFun (congrFun (congrFun (congrFun hg v) w) u) o
    simpa [Finset.sum_apply] using this
  have h1 := h 0 0 0 0
  have h2 := h 1 0 0 1
  have h3 := h 1 0 1 0
  have h4 := h 0 0 1 1
  simp [right, form, ops, dR, gJ, Fin.sum_univ_four, Matrix.mul_apply,
    Fin.sum_univ_two] at h1 h2 h3 h4
  intro i
  fin_cases i
  · show g 0 = 0
    linear_combination (h1 + h2) / 2
  · show g 1 = 0
    linear_combination (h1 - h2) / 2
  · show g 2 = 0
    linear_combination (h3 - h4) / 2
  · show g 3 = 0
    linear_combination (h3 + h4) / 2

/-- Phase gauge: `a i` for `E ⊗ E → i`, `b i` for `i ⊗ E → E`, `c i` for `E ⊗ i → E`.
The same `a` enters both sides. If the couplings with the trivial irrep are kept
(`b 0 = c 0`), the diagonal element of the trivial irrep does not change. -/
theorem trivial_element_invariant {L R : Fin 4 → Tens} {F F' : Matrix (Fin 4) (Fin 4) ℂ}
    (hR : LinearIndependent ℂ R) (h : IsRecoupling L R F) (a b c : Fin 4 → ℂ)
    (ha : ∀ i, a i ≠ 0) (hc : ∀ i, c i ≠ 0) (h0 : b 0 = c 0)
    (h' : IsRecoupling (fun i => (a i * b i) • L i) (fun i => (a i * c i) • R i) F') :
    F' 0 0 = F 0 0 := by
  have e : ∑ j, (F' 0 j * (a j * c j) - a 0 * b 0 * F 0 j) • R j = 0 := by
    have h1 := h' 0
    simp only [h 0, Finset.smul_sum, smul_smul] at h1
    simp only [sub_smul, Finset.sum_sub_distrib, ← h1, sub_self]
  have := Fintype.linearIndependent_iff.mp hR _ e 0
  rw [h0] at this
  have hne : a 0 * c 0 ≠ 0 := mul_ne_zero (ha 0) (hc 0)
  apply mul_right_cancel₀ hne
  linear_combination this

/-- For Q₈ (spin 1/2) the invariant is `-1/2` in every phase convention. -/
theorem q8_invariant (a b c : Fin 4 → ℂ) (ha : ∀ i, a i ≠ 0) (hc : ∀ i, c i ≠ 0)
    (h0 : b 0 = c 0) (F' : Matrix (Fin 4) (Fin 4) ℂ)
    (h' : IsRecoupling (fun i => (a i * b i) • left gJ qI gJ i)
      (fun i => (a i * c i) • right gJ qI gJ i) F') : F' 0 0 = -1 / 2 := by
  rw [trivial_element_invariant q8_right_independent q8_recoupling a b c ha hc h0 h']
  simp [F_Q8]; norm_num

/-- For D₈ it is `+1/2`. No choice of phases turns one 6j into the other. -/
theorem d8_invariant (a b c : Fin 4 → ℂ) (ha : ∀ i, a i ≠ 0) (hc : ∀ i, c i ≠ 0)
    (h0 : b 0 = c 0) (F' : Matrix (Fin 4) (Fin 4) ℂ)
    (h' : IsRecoupling (fun i => (a i * b i) • left 1 dR gJ i)
      (fun i => (a i * c i) • right 1 dR gJ i) F') : F' 0 0 = 1 / 2 := by
  rw [trivial_element_invariant d8_right_independent d8_recoupling a b c ha hc h0 h']
  simp [F_D8]

/-- A cross ratio of the Q₈ 6j: a sign that no phase convention can remove. -/
theorem q8_cross_ratio : F_Q8 0 0 * F_Q8 1 2 / (F_Q8 0 2 * F_Q8 1 0) = -1 := by
  simp [F_Q8]

end FiniteSixJ
