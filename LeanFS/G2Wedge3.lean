import LeanFS.G2Wedge2
import LeanFS.PhiUnique
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# `⋀³V₇ = 1 ⊕ 7 ⊕ 27` under `G₂` (stage 239, step C4c-4)

Racah's branching `W = (111) → U = (00) + (10) + (20)` (the quartets `⁴S`, `⁴F`, `⁴D ⁴G ⁴I` of `f³`). On the
alternating 3-tensors `alt3` (dimension 35, `finrank_alt3`) the form `fm S T = Σ_s sg_s S_s T_(rt s)` induced
by `B` (`rt` reverses a sorted triple `(a, b, c) ↦ (6 - c, 6 - b, 6 - a)`) is `g₂`-invariant (`fm_inv`, checked
on the basis by `decide +kernel`). The three parts are

* `W1 = span φ`, killed by `g₂`;
* `W7 = {ψ(v)·φ}`, the image of `χ v = ψ(v)·φ` with `X·χ(v) = -χ(Xv)` for `X ∈ g₂` (`chi_equiv`, from
  `psi_equiv` and `X·φ = 0`);
* `W27`, the alternating tensors `fm`-orthogonal to `φ` and the `χ(e_a)`.

The Gram matrix `G8` of `φ, χ(e_0), …, χ(e_6)` is invertible (integer certificate `H8`), which gives the
independence (`U8_li`), `alt3 = (W1 ⊔ W7) ⊔ W27` and the dimensions `1, 7, 27` (`wedge3_branch`). Each part is
`g₂`-stable. (`W7` and `W27` are irreducible: `G2Irr27`.) Numbers from `checks/check_wedge3.py --lean`.
-/

namespace G2Phi

open Submodule Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-- 3-tensors over `ℚ`. -/
abbrev T3 := Fin 7 → Fin 7 → Fin 7 → ℚ

/-- **The alternating 3-tensors** `⋀³V₇`. -/
def alt3 : Submodule ℚ T3 where
  carrier := {T | IsAlt T}
  add_mem' {S T} hS hT := ⟨fun i j k => by simp only [Pi.add_apply, hS.1 i j k, hT.1 i j k]; ring,
    fun i j k => by simp only [Pi.add_apply, hS.2 i j k, hT.2 i j k]; ring⟩
  zero_mem' := ⟨fun _ _ _ => by simp, fun _ _ _ => by simp⟩
  smul_mem' c T hT := ⟨fun i j k => by simp only [Pi.smul_apply, smul_eq_mul, hT.1 i j k]; ring,
    fun i j k => by simp only [Pi.smul_apply, smul_eq_mul, hT.2 i j k]; ring⟩

lemma mem_alt3 {T : T3} : T ∈ alt3 ↔ IsAlt T := Iff.rfl

/-- `X·T` is alternating when `T` is. -/
lemma actQ_alt (X : M7) {T : T3} (hT : IsAlt T) : IsAlt (actQ X T) := by
  constructor <;> intro i j k <;> simp only [actQ, ← Finset.sum_neg_distrib] <;>
    refine Finset.sum_congr rfl fun l _ => ?_
  · rw [hT.1 i l k, hT.1 l j k, hT.1 i j l]; ring
  · rw [hT.2 l j k, hT.2 i j l, hT.2 i l k]; ring

/-- `T ↦ X·T` as a linear map. -/
def actL (X : M7) : T3 →ₗ[ℚ] T3 where
  toFun T := actQ X T
  map_add' S T := by
    funext i j k
    simp only [actQ, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  map_smul' c T := by
    funext i j k
    simp only [actQ, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

lemma actL_apply (X : M7) (T : T3) : actL X T = actQ X T := rfl

lemma actQ_add_left (X Y : M7) (T : T3) : actQ (X + Y) T = actQ X T + actQ Y T :=
  funext fun i => funext fun j => funext fun k => actQ_add X Y T i j k

lemma actQ_smul_left (c : ℚ) (X : M7) (T : T3) : actQ (c • X) T = c • actQ X T :=
  funext fun i => funext fun j => funext fun k => actQ_smul c X T i j k

/-- The sorted components. -/
def ev (T : T3) (s : Fin 35) : ℚ := T (tri s).1 (tri s).2.1 (tri s).2.2

/-- `e_a ∧ e_b ∧ e_c` over `ℤ`. -/
def e3Z (s : Fin 35) (i j k : Fin 7) : ℤ := e3 (tri s).1 (tri s).2.1 (tri s).2.2 i j k

/-- The reversed triple and the sign of `B` on it. -/
def rt : Fin 35 → Fin 35 := ![0, 34, 33, 30, 24, 14, 32, 29, 23, 13, 27, 21, 18, 9, 5, 31, 28, 22, 12, 26, 20, 11, 17, 8, 4, 25, 19, 10, 16, 7, 3, 15, 6, 2, 1]
def sg : Fin 35 → ℤ := ![(-1), (-1), 1, (-1), 1, (-1), (-1), 1, (-1), 1, (-1), 1, (-1), 1, (-1), 1, (-1), 1, (-1), 1, (-1), 1, 1, (-1), 1, (-1), 1, (-1), (-1), 1, (-1), 1, (-1), 1, (-1)]

theorem rt_tri : ∀ s, tri (rt s) = (6 - (tri s).2.2, 6 - (tri s).2.1, 6 - (tri s).1) := by decide +kernel

theorem rt_rt : ∀ s, rt (rt s) = s := by decide +kernel

/-- `rt` as a permutation. -/
def rtE : Equiv.Perm (Fin 35) := ⟨rt, rt, rt_rt, rt_rt⟩

lemma rtE_apply (s : Fin 35) : rtE s = rt s := rfl

/-- **The invariance of `fm` on the basis** (`X` in the basis of `g₂`). -/
theorem fm_basis : ∀ b s₁ s₂, sg (rt s₂) * actZ (bZ b) (e3Z s₁) (tri (rt s₂)).1 (tri (rt s₂)).2.1 (tri (rt s₂)).2.2 +
    sg s₁ * actZ (bZ b) (e3Z s₂) (tri (rt s₁)).1 (tri (rt s₁)).2.1 (tri (rt s₁)).2.2 = 0 := by decide +kernel

/-- The `B`-form on 3-tensors, `fm S T = Σ_s sg_s S_s T_(rt s)`. -/
def fm : T3 →ₗ[ℚ] T3 →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ (fun S T => ∑ s, (sg s : ℚ) * ev S s * ev T (rt s))
    (fun S S' T => by simp only [ev, Pi.add_apply, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring)
    (fun c S T => by simp only [ev, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring)
    (fun S T T' => by simp only [ev, Pi.add_apply, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring)
    (fun c S T => by simp only [ev, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring)

lemma fm_apply (S T : T3) : fm S T = ∑ s, (sg s : ℚ) * ev S s * ev T (rt s) := rfl

/-- The basis action in components. -/
lemma ev_act (b : Fin 3 ⊕ Fin 11) {T : T3} (hT : IsAlt T) (u : Fin 35) :
    ev (actQ (bQ b) T) u = ∑ s, ev T s * (actZ (bZ b) (e3Z s) (tri u).1 (tri u).2.1 (tri u).2.2 : ℚ) := by
  have hTe : (fun a b c => ∑ s, ev T s * e3Q s a b c) = T := funext fun a => funext fun b => funext fun c =>
    (alt_expand hT a b c).symm
  have h := actQ_sum (bQ b) (ev T) e3Q (tri u).1 (tri u).2.1 (tri u).2.2
  rw [hTe] at h
  show actQ (bQ b) T (tri u).1 (tri u).2.1 (tri u).2.2 = _
  rw [h]
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  simp [actQ, actZ, e3Q, e3Z, bQ]

/-- **`fm` is `g₂`-invariant on the basis.** -/
lemma fm_inv_basis (b : Fin 3 ⊕ Fin 11) {S T : T3} (hS : IsAlt S) (hT : IsAlt T) :
    fm (actQ (bQ b) S) T + fm S (actQ (bQ b) T) = 0 := by
  set A : Fin 35 → Fin 35 → ℚ := fun s u => (actZ (bZ b) (e3Z s) (tri u).1 (tri u).2.1 (tri u).2.2 : ℚ) with hA
  have h1 : fm (actQ (bQ b) S) T = ∑ s, ∑ u, ev S s * ev T u * ((sg (rt u) : ℚ) * A s (rt u)) := by
    rw [fm_apply]
    simp only [ev_act b hS]
    rw [← Equiv.sum_comp rtE]
    simp only [rtE_apply, rt_rt, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun u _ => by rw [hA]; ring
  have h2 : fm S (actQ (bQ b) T) = ∑ s, ∑ u, ev S s * ev T u * ((sg s : ℚ) * A u (rt s)) := by
    rw [fm_apply]
    simp only [ev_act b hT, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun u _ => by rw [hA]; ring
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [← mul_add]
  have := congrArg (Int.cast : ℤ → ℚ) (fm_basis b s u)
  push_cast at this
  rw [hA]
  simp only
  rw [this, mul_zero]

/-- **`fm` is `g₂`-invariant.** -/
theorem fm_inv {X : M7} (hX : X ∈ g2) {S T : T3} (hS : IsAlt S) (hT : IsAlt T) :
    fm (actQ X S) T + fm S (actQ X T) = 0 := by
  have hX' : X ∈ span ℚ (Set.range bQ) := by rw [span_bQ]; exact hX
  clear hX
  induction hX' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    exact fm_inv_basis b hS hT
  | zero =>
    have : ∀ T : T3, actQ 0 T = 0 := fun T => by simpa using actQ_smul_left 0 0 T
    rw [this, this, map_zero, LinearMap.zero_apply, map_zero, add_zero]
  | add x y _ _ hx hy =>
    rw [actQ_add_left, actQ_add_left, map_add, LinearMap.add_apply, map_add]
    linear_combination hx + hy
  | smul c x _ hx =>
    rw [actQ_smul_left, actQ_smul_left, map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul]
    linear_combination c * hx

/-! ### The parts `1` and `7` -/

lemma phi_isAlt : IsAlt phiQ := ⟨fun i j k => by simp only [phiQ]; exact_mod_cast phi_alt.1 i j k,
  fun i j k => by simp only [phiQ]; exact_mod_cast phi_alt.2 i j k⟩

lemma g2_phi {X : M7} (hX : X ∈ g2) : actQ X phiQ = 0 :=
  funext fun i => funext fun j => funext fun k => hX i j k

/-- `X ↦ X·φ`. -/
def actPhi : M7 →ₗ[ℚ] T3 where
  toFun X := actQ X phiQ
  map_add' X Y := actQ_add_left X Y phiQ
  map_smul' c X := actQ_smul_left c X phiQ

/-- **`χ v = ψ(v)·φ`**, `V₇ → ⋀³V₇`. -/
def chi : (Fin 7 → ℚ) →ₗ[ℚ] T3 := actPhi ∘ₗ psi

lemma chi_apply (v : Fin 7 → ℚ) : chi v = actQ (psi v) phiQ := rfl

/-- **`χ` is `g₂`-equivariant**: `X·χ(v) = -χ(Xv)`. -/
theorem chi_equiv {X : M7} (hX : X ∈ g2) (v : Fin 7 → ℚ) : actQ X (chi v) = -chi (X *ᵥ v) := by
  have h := fun i j k => actQ_bracket (psi v) X phiQ i j k
  have e : psi v * X - X * psi v = (-1 : ℚ) • psi (X *ᵥ v) := by rw [psi_equiv hX]; module
  funext i j k
  have := h i j k
  have h0 : actQ (psi v) (0 : T3) i j k = 0 := actQ_zero _ i j k
  rw [e, actQ_smul, g2_phi hX, h0, sub_zero] at this
  simp only [chi_apply, Pi.neg_apply]
  linarith

/-- The eight tensors `φ, χ(e_0), …, χ(e_6)` over `ℤ`. -/
def U8Z : Fin 8 → Fin 7 → Fin 7 → Fin 7 → ℤ := Fin.cons phi fun a => actZ (PhiM a) phi

def U8 (j : Fin 8) : T3 := fun i k l => (U8Z j i k l : ℚ)

lemma U8_zero : U8 0 = phiQ := rfl

lemma U8_succ (a : Fin 7) : U8 a.succ = chi (Pi.single a 1) := by
  funext i j k
  rw [chi_apply, psi_apply, Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
  simp [U8, U8Z, actQ, actZ, phiQ]

/-- The integer form, for the Gram matrix. -/
def fmZ (S T : Fin 7 → Fin 7 → Fin 7 → ℤ) : ℤ :=
  ∑ s, sg s * S (tri s).1 (tri s).2.1 (tri s).2.2 * T (tri (rt s)).1 (tri (rt s)).2.1 (tri (rt s)).2.2

def G8 : Matrix (Fin 8) (Fin 8) ℤ := !![(-7), 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, (-36); 0, 0, 0, 0, 0, 0, 36, 0; 0, 0, 0, 0, 0, (-36), 0, 0; 0, 0, 0, 0, 36, 0, 0, 0; 0, 0, 0, (-36), 0, 0, 0, 0; 0, 0, 36, 0, 0, 0, 0, 0; 0, (-36), 0, 0, 0, 0, 0, 0]
def H8 : Matrix (Fin 8) (Fin 8) ℤ := !![(-36), 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, (-7); 0, 0, 0, 0, 0, 0, 7, 0; 0, 0, 0, 0, 0, (-7), 0, 0; 0, 0, 0, 0, 7, 0, 0, 0; 0, 0, 0, (-7), 0, 0, 0, 0; 0, 0, 7, 0, 0, 0, 0, 0; 0, (-7), 0, 0, 0, 0, 0, 0]

theorem G8_eq : Matrix.of (fun i j => fmZ (U8Z i) (U8Z j)) = G8 := by decide +kernel

lemma fm_U8 (i j : Fin 8) : fm (U8 i) (U8 j) = G8 i j := by
  have := congrFun (congrFun G8_eq i) j
  rw [Matrix.of_apply] at this
  rw [← this, fm_apply]
  simp [fmZ, ev, U8]

/-! ### The decomposition -/

/-- `F8 T = (fm T (U8 j))_j`. -/
def F8 : T3 →ₗ[ℚ] (Fin 8 → ℚ) := LinearMap.pi fun j => fm.flip (U8 j)

lemma F8_apply (T : T3) (j : Fin 8) : F8 T j = fm T (U8 j) := rfl

theorem GH_cert : ∀ j k, ∑ i, G8 i j * H8 i k = if j = k then 252 else 0 := by decide +kernel

theorem GH_cert' : ∀ i k, ∑ j, G8 i j * H8 j k = if i = k then 252 else 0 := by decide +kernel

lemma F8_comb (g : Fin 8 → ℚ) (j : Fin 8) : F8 (∑ i, g i • U8 i) j = ∑ i, g i * G8 i j := by
  rw [F8_apply, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, LinearMap.smul_apply, fm_U8, smul_eq_mul]

/-- **The Gram matrix is invertible**: `Σ_i g_i G_ij = 0` for all `j` forces `g = 0`. -/
lemma gram_zero {g : Fin 8 → ℚ} (h : ∀ j, ∑ i, g i * G8 i j = 0) : g = 0 := by
  funext k
  have hc := fun i k => congrArg (Int.cast : ℤ → ℚ) (GH_cert' i k)
  push_cast at hc
  have e : ∑ j, (∑ i, g i * G8 i j) * (H8 j k : ℚ) = 252 * g k := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    have : ∀ i, ∑ j, g i * (G8 i j : ℚ) * H8 j k = g i * (if i = k then (252 : ℚ) else 0) := fun i => by
      rw [← hc i k, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [this, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  simp only [h, zero_mul, Finset.sum_const_zero] at e
  simp only [Pi.zero_apply]
  linarith

/-- **`F8` is onto** on the span of `U8`. -/
lemma gram_solve (w : Fin 8 → ℚ) : F8 (∑ i, ((1 / 252 : ℚ) * ∑ k, (H8 i k : ℚ) * w k) • U8 i) = w := by
  funext j
  rw [F8_comb]
  have hc := fun j k => congrArg (Int.cast : ℤ → ℚ) (GH_cert j k)
  push_cast at hc
  have : ∀ i, (1 / 252 : ℚ) * (∑ k, (H8 i k : ℚ) * w k) * G8 i j =
      ∑ k, (1 / 252 : ℚ) * w k * ((G8 i j : ℚ) * H8 i k) := fun i => by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [this]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hc, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  field_simp

theorem U8_li : LinearIndependent ℚ U8 := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have := gram_zero (g := g) fun j => by rw [← F8_comb, hg, map_zero, Pi.zero_apply]
  exact fun i => congrFun this i

lemma U8_alt (j : Fin 8) : U8 j ∈ alt3 := by
  refine Fin.cases ?_ (fun a => ?_) j
  · exact phi_isAlt
  · rw [U8_succ, chi_apply]
    exact actQ_alt _ phi_isAlt

lemma U8_eq : U8 = Fin.cons phiQ fun a => chi (Pi.single a 1) := by
  funext j
  refine Fin.cases ?_ (fun a => ?_) j
  · rfl
  · rw [Fin.cons_succ, U8_succ]

/-- The three parts. -/
def W1 : Submodule ℚ T3 := span ℚ {phiQ}
def W7 : Submodule ℚ T3 := LinearMap.range chi
def W27 : Submodule ℚ T3 := alt3 ⊓ LinearMap.ker F8

lemma range_chi : W7 = span ℚ (Set.range fun a => chi (Pi.single a 1)) := by
  rw [W7, LinearMap.range_eq_map, ← (Pi.basisFun ℚ (Fin 7)).span_eq, Submodule.map_span, ← Set.range_comp]
  simp [Function.comp_def, Pi.basisFun_apply]

lemma span_U8 : span ℚ (Set.range U8) = W1 ⊔ W7 := by
  rw [U8_eq, Fin.range_cons, span_insert, range_chi, W1]

lemma sup_le_alt3 : W1 ⊔ W7 ≤ alt3 := by
  rw [← span_U8, span_le]
  rintro _ ⟨j, rfl⟩
  exact U8_alt j

theorem finrank_W7 : Module.finrank ℚ W7 = 7 := by
  have hli : LinearIndependent ℚ fun a => chi (Pi.single a 1) := by
    have := U8_li.comp Fin.succ (Fin.succ_injective _)
    simpa [Function.comp_def, U8_succ] using this
  rw [range_chi, finrank_span_eq_card hli, Fintype.card_fin]

theorem finrank_sup : Module.finrank ℚ (W1 ⊔ W7 : Submodule ℚ T3) = 8 := by
  rw [← span_U8, finrank_span_eq_card U8_li, Fintype.card_fin]

lemma phi_ne_zero : phiQ ≠ 0 := fun h => by
  have := congrFun (congrFun (congrFun h 0) 3) 6
  simp only [phiQ, Pi.zero_apply] at this
  exact absurd (by exact_mod_cast this) (by decide +kernel : phi 0 3 6 ≠ 0)

theorem finrank_W1 : Module.finrank ℚ W1 = 1 := finrank_span_singleton phi_ne_zero

theorem disjoint_W1_W7 : Disjoint W1 W7 := by
  rw [Submodule.disjoint_def]
  intro T h1 h7
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp h1
  rw [range_chi] at h7
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp h7
  have h : ∑ j, (Fin.cons c (fun a => -d a) : Fin 8 → ℚ) j • U8 j = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, U8_zero, U8_succ, neg_smul, Finset.sum_neg_distrib, hd]
    exact add_neg_cancel _
  have := congrFun (gram_zero fun j => by rw [← F8_comb, h, map_zero, Pi.zero_apply]) 0
  simp only [Fin.cons_zero, Pi.zero_apply] at this
  simp [this]

theorem sup_eq_alt3 : alt3 = (W1 ⊔ W7) ⊔ W27 := by
  refine le_antisymm (fun T hT => ?_) (sup_le sup_le_alt3 inf_le_left)
  set P := ∑ i, ((1 / 252 : ℚ) * ∑ k, (H8 i k : ℚ) * F8 T k) • U8 i with hP
  have hP1 : P ∈ W1 ⊔ W7 := by
    rw [← span_U8]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (subset_span ⟨i, rfl⟩)
  have hP2 : T - P ∈ W27 := ⟨alt3.sub_mem hT (sup_le_alt3 hP1), by
    show F8 (T - P) = 0
    rw [map_sub, hP, gram_solve, sub_self]⟩
  rw [show T = P + (T - P) by abel]
  exact Submodule.add_mem_sup hP1 hP2

theorem disjoint_sup_W27 : Disjoint (W1 ⊔ W7) W27 := by
  rw [Submodule.disjoint_def]
  intro T h8 h27
  rw [← span_U8] at h8
  obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp h8
  have hk : F8 (∑ i, g i • U8 i) = 0 := h27.2
  rw [gram_zero (g := g) fun j => by rw [← F8_comb, hk, Pi.zero_apply]]
  simp

/-- The sorted components as a linear map on `alt3`. -/
def evL : alt3 →ₗ[ℚ] (Fin 35 → ℚ) where
  toFun T s := ev T s
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma e3Q_alt (s : Fin 35) : IsAlt (e3Q s) :=
  ⟨fun i j k => by simp only [e3Q]; exact_mod_cast (e3_alt s).1 i j k,
    fun i j k => by simp only [e3Q]; exact_mod_cast (e3_alt s).2 i j k⟩

theorem finrank_alt3 : Module.finrank ℚ alt3 = 35 := by
  have hb : Function.Bijective evL := by
    constructor
    · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro T hT
      have h0 : ∀ s, ev T s = 0 := fun s => congrFun hT s
      ext i j k
      rw [alt_expand T.2 i j k]
      simp [show ∀ s, (T : T3) (tri s).1 (tri s).2.1 (tri s).2.2 = 0 from h0]
    · intro c
      let T : T3 := ∑ s, c s • e3Q s
      have hT : T ∈ alt3 := alt3.sum_mem fun s _ => alt3.smul_mem _ (e3Q_alt s)
      refine ⟨⟨T, hT⟩, funext fun u => ?_⟩
      show ev T u = c u
      have e : ∀ s, e3Q s (tri u).1 (tri u).2.1 (tri u).2.2 = if s = u then 1 else 0 := fun s => by
        have := e3_tri s u
        simp only [e3Q]
        rw [this]
        split_ifs <;> simp
      simp only [T, ev, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [(LinearEquiv.ofBijective evL hb).finrank_eq, Module.finrank_fin_fun]

theorem finrank_W27 : Module.finrank ℚ W27 = 27 := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (W1 ⊔ W7) W27
  rw [← sup_eq_alt3, disjoint_sup_W27.eq_bot, finrank_bot, finrank_alt3, finrank_sup] at h
  omega

/-! ### Stability under `g₂` -/

lemma W1_stable {X : M7} (hX : X ∈ g2) {T : T3} (hT : T ∈ W1) : actQ X T = 0 := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hT
  rw [← actL_apply, map_smul, actL_apply, g2_phi hX, smul_zero]

lemma W7_stable {X : M7} (hX : X ∈ g2) {T : T3} (hT : T ∈ W7) : actQ X T ∈ W7 := by
  obtain ⟨v, rfl⟩ := hT
  rw [chi_equiv hX]
  exact W7.neg_mem ⟨_, rfl⟩

lemma sup_stable {X : M7} (hX : X ∈ g2) {T : T3} (hT : T ∈ W1 ⊔ W7) : actQ X T ∈ W1 ⊔ W7 := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hT
  rw [← actL_apply, map_add, actL_apply, actL_apply, W1_stable hX ha, zero_add]
  exact Submodule.mem_sup_right (W7_stable hX hb)

lemma W27_stable {X : M7} (hX : X ∈ g2) {T : T3} (hT : T ∈ W27) : actQ X T ∈ W27 := by
  refine ⟨actQ_alt X hT.1, funext fun j => ?_⟩
  have hk : ∀ S ∈ W1 ⊔ W7, fm T S = 0 := by
    intro S hS
    rw [← span_U8] at hS
    refine Submodule.span_induction (p := fun S _ => fm T S = 0) ?_ (map_zero _) ?_ ?_ hS
    · rintro _ ⟨i, rfl⟩
      exact congrFun hT.2 i
    · intro x y _ _ hx hy
      rw [map_add, hx, hy, add_zero]
    · intro c x _ hx
      rw [map_smul, hx, smul_zero]
  have := fm_inv hX hT.1 (U8_alt j)
  rw [hk _ (sup_stable hX (by rw [← span_U8]; exact subset_span ⟨j, rfl⟩)), add_zero] at this
  rw [F8_apply, this, Pi.zero_apply]

/-- **`⋀³V₇ = 1 ⊕ 7 ⊕ 27` under `G₂`** (Racah's `(111) → (00) + (10) + (20)`): `alt3 = (W1 ⊔ W7) ⊔ W27`, the
sums direct, of dimensions `1, 7, 27`, each part `g₂`-stable, and `χ : V₇ → W7` an injective map with
`X·χ(v) = -χ(Xv)`. -/
theorem wedge3_branch : alt3 = (W1 ⊔ W7) ⊔ W27 ∧ Disjoint W1 W7 ∧ Disjoint (W1 ⊔ W7) W27 ∧
    Module.finrank ℚ W1 = 1 ∧ Module.finrank ℚ W7 = 7 ∧ Module.finrank ℚ W27 = 27 ∧
    (∀ X ∈ g2, ∀ T ∈ W1, actQ X T = 0) ∧ (∀ X ∈ g2, ∀ v, actQ X (chi v) = -chi (X *ᵥ v)) ∧
    (∀ X ∈ g2, ∀ T ∈ W27, actQ X T ∈ W27) :=
  ⟨sup_eq_alt3, disjoint_W1_W7, disjoint_sup_W27, finrank_W1, finrank_W7, finrank_W27,
    fun _ hX _ hT => W1_stable hX hT, fun _ hX v => chi_equiv hX v, fun _ hX _ hT => W27_stable hX hT⟩

end G2Phi
