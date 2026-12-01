import LeanFS.ManyShell
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction

/-!
# Seniority: the pair operators

Orbitals `E` with an antisymmetric nondegenerate form `β` (every fermion shell with time reversal), a basis `e` and the
basis `b*` with `β(b*ᵢ, eⱼ) = δᵢⱼ`. In the exterior algebra:
* `L = ∑ eᵢ ∧ b*ᵢ ∧`, adds the pair `J = 0`; `Λ = ∑ ι(eᵢ) ι(b*ᵢ)`, removes it.
* `numOp` : `∑ fᵢ ∧ ι(gᵢ)` is the derivation of `v ↦ ∑ β(gᵢ, v) fᵢ`; on `n` electrons `n` for `id`.
* `quasispin` : **`Λ L - L Λ = 4n - 2N`** on `n` electrons, `N = dim E`.
* `ΛL_inj`, `lefschetz`, `lefschetz_unique` : below half filling, `n` electrons are `p + L y` with `Λ p = 0`
  (seniority `n`) and `y` unique: seniority is well defined.
* `Λ_Lpow`, `prim_zero`, `Lpow_top` : `Λ Lᵏ q = 2k(2v - N + 2k - 2) Lᵏ⁻¹ q`; no primitive states above half filling;
  `L^(N/2 - v + 1) q = 0`.
* `hole_seniority` : **particles and holes**: `Lᵃ p ∧ Lᵇ q` is `0` unless `v = v'`, and then `p ∧ Lᵃ⁺ᵇ q`.
* `exists_dual`, `bl_antisym`, `seniority_jn` : every shell `jⁿ`, `j` half-integer, fulfils the assumptions.
-/

open TensorProduct exteriorPower

namespace Corep

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- `ι(w)`: the contraction with `β(w, ·)`. -/
noncomputable def iw (β : Bil E) (w : E) : ExteriorAlgebra ℂ E →ₗ[ℂ] ExteriorAlgebra ℂ E :=
  CliffordAlgebra.contractLeft (Q := 0) (β w)

lemma iw_ι_mul (β : Bil E) (w v : E) (x : ExteriorAlgebra ℂ E) :
    iw β w (ExteriorAlgebra.ι ℂ v * x) = β w v • x - ExteriorAlgebra.ι ℂ v * iw β w x :=
  CliffordAlgebra.contractLeft_ι_mul (Q := 0) (β w) v x

/-- Four operators reordered. -/
lemma quad (β : Bil E) (a b c d : E) (x : ExteriorAlgebra ℂ E) :
    iw β a (iw β b (ExteriorAlgebra.ι ℂ c * (ExteriorAlgebra.ι ℂ d * x)))
      = ExteriorAlgebra.ι ℂ c * (ExteriorAlgebra.ι ℂ d * iw β a (iw β b x)) + (β b c * β a d - β a c * β b d) • x
        - β b c • (ExteriorAlgebra.ι ℂ d * iw β a x) + β a c • (ExteriorAlgebra.ι ℂ d * iw β b x)
        + β b d • (ExteriorAlgebra.ι ℂ c * iw β a x) - β a d • (ExteriorAlgebra.ι ℂ c * iw β b x) := by
  simp only [iw_ι_mul, map_sub, map_smul, mul_sub, mul_smul_comm, smul_sub]
  module

/-- A sum of `f ∧ ι(g)`. -/
noncomputable def numOp (β : Bil E) {N : ℕ} (f g : Fin N → E) (x : ExteriorAlgebra ℂ E) : ExteriorAlgebra ℂ E :=
  ∑ i, ExteriorAlgebra.ι ℂ (f i) * iw β (g i) x

/-- `numOp` is the derivation of `h`. -/
lemma numOp_ι_mul (β : Bil E) {N : ℕ} (f g : Fin N → E) (v : E) (y : ExteriorAlgebra ℂ E) :
    numOp β f g (ExteriorAlgebra.ι ℂ v * y)
      = ExteriorAlgebra.ι ℂ (∑ i, β (g i) v • f i) * y + ExteriorAlgebra.ι ℂ v * numOp β f g y := by
  simp only [numOp, iw_ι_mul, mul_sub, mul_smul_comm, Finset.sum_sub_distrib, map_sum, map_smul, Finset.sum_mul,
    smul_mul_assoc, Finset.mul_sum]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, ← mul_assoc, eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (f i) v), neg_mul, neg_neg]

/-- **On `n` electrons, `numOp` of `h = c` is `c n`.** -/
lemma numOp_scalar (β : Bil E) {N : ℕ} (f g : Fin N → E) (c : ℂ) (hh : ∀ v, ∑ i, β (g i) v • f i = c • v) (n : ℕ)
    (x : ⋀[ℂ]^n E) : numOp β f g x = ((n : ℂ) * c) • (x : ExteriorAlgebra ℂ E) := by
  refine det_induction (P := fun x : ⋀[ℂ]^n E => numOp β f g x = ((n : ℂ) * c) • (x : ExteriorAlgebra ℂ E))
    (fun a => ?_) (fun x y hx hy => ?_) (fun d x hx => ?_) x
  · rw [ιMulti_apply_coe]
    clear x
    induction n with
    | zero =>
      simp only [numOp, ExteriorAlgebra.ιMulti_zero_apply, Nat.cast_zero, zero_mul, zero_smul]
      exact Finset.sum_eq_zero fun i _ => by
        rw [iw, CliffordAlgebra.contractLeft_one, mul_zero]
    | succ n ih =>
      rw [ExteriorAlgebra.ιMulti_succ_apply, numOp_ι_mul, hh, ih (Matrix.vecTail a)]
      rw [map_smul, smul_mul_assoc, mul_smul_comm, ← add_smul]
      congr 1
      push_cast; ring
  · simp only [numOp, Submodule.coe_add, map_add, mul_add, Finset.sum_add_distrib] at hx hy ⊢
    rw [hx, hy, smul_add]
  · simp only [numOp, Submodule.coe_smul, map_smul, mul_smul_comm, ← Finset.smul_sum] at hx ⊢
    rw [hx, smul_comm]

section Quasispin

variable {β : Bil E} {N : ℕ} (e : Module.Basis (Fin N) ℂ E) (bs : Fin N → E)

/-- Adds the pair `J = 0`. -/
noncomputable def Lp (x : ExteriorAlgebra ℂ E) : ExteriorAlgebra ℂ E :=
  ∑ i, ExteriorAlgebra.ι ℂ (e i) * (ExteriorAlgebra.ι ℂ (bs i) * x)

/-- Removes the pair `J = 0`. -/
noncomputable def Λp (β : Bil E) (x : ExteriorAlgebra ℂ E) : ExteriorAlgebra ℂ E := ∑ j, iw β (e j) (iw β (bs j) x)

variable (hβ : ∀ u w, β w u = -β u w) (hn : Nondeg β) (hd : ∀ i j, β (bs i) (e j) = if i = j then 1 else 0)
include hd

omit hd in
lemma iw_sum {ι : Type*} (s : Finset ι) (c : ι → ℂ) (w : ι → E) (x : ExteriorAlgebra ℂ E) :
    ∑ i ∈ s, c i • iw β (w i) x = iw β (∑ i ∈ s, c i • w i) x := by
  simp only [iw, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]

/-- `v = ∑ β(b*ⱼ, v) eⱼ`. -/
lemma expand₁ (v : E) : ∑ j, β (bs j) v • e j = v := by
  conv_rhs => rw [← e.sum_repr v]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [← e.sum_repr v]
  simp only [map_sum, map_smul, hd, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

include hβ hn in
/-- `∑ β(eⱼ, v) b*ⱼ = -v`. -/
lemma expand₂ (v : E) : ∑ j, β (e j) v • bs j = -v := by
  have hk : ∀ k, β (e k) (∑ j, β (e j) v • bs j + v) = 0 := fun k => by
    rw [map_add, map_sum]
    simp only [map_smul, smul_eq_mul]
    rw [Finset.sum_congr rfl fun j _ => by rw [hβ (bs j) (e k), hd, mul_neg, mul_ite, mul_one, mul_zero]]
    rw [Finset.sum_neg_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), neg_add_cancel]
  have h : ∀ u, β u (∑ j, β (e j) v • bs j + v) = 0 := fun u => by
    rw [← expand₁ e bs hd u]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hk, smul_zero, Finset.sum_const_zero]
  exact eq_neg_of_add_eq_zero_left (hn _ h)

include hβ hn in
/-- **Quasispin: `Λ L - L Λ = 4n - 2N`** on `n` electrons. -/
theorem quasispin (n : ℕ) (x : ⋀[ℂ]^n E) :
    Λp e bs β (Lp e bs x) - Lp e bs (Λp e bs β x) = ((4 * n : ℂ) - 2 * N) • (x : ExteriorAlgebra ℂ E) := by
  have h1 := numOp_scalar β e bs 1 (fun v => by rw [expand₁ e bs hd, one_smul]) n x
  have h2 := numOp_scalar β bs e (-1) (fun v => by rw [expand₂ e bs hβ hn hd, neg_one_smul]) n x
  simp only [numOp] at h1 h2
  have hdd : ∀ i j, β (e j) (bs i) = if j = i then -1 else 0 := fun i j => by
    rw [hβ, hd]; split_ifs with h h' h' <;> first | rfl | (exfalso; exact h' h.symm) | (exfalso; exact h h'.symm)
  simp only [Lp, Λp, map_sum, quad]
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have pull : ∀ (b : E) (c : Fin N → ℂ) (w : Fin N → E), ∑ j, c j • (ExteriorAlgebra.ι ℂ b * iw β (w j) (x : _))
      = ExteriorAlgebra.ι ℂ b * iw β (∑ j, c j • w j) x := fun b c w => by
    rw [← iw_sum, Finset.mul_sum]; simp only [mul_smul_comm]
  have t0 : ∑ i, ∑ j, ((β (bs j) (e i) * β (e j) (bs i) - β (e j) (e i) * β (bs j) (bs i)) • (x : ExteriorAlgebra ℂ E))
      = (-2 * N : ℂ) • (x : ExteriorAlgebra ℂ E) := by
    simp only [← Finset.sum_smul]
    congr 1
    have a1 : ∀ i, ∑ j, β (bs j) (e i) * β (e j) (bs i) = -1 := fun i => by
      simp only [hd, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hdd, ite_true]
    have a2 : ∀ i, ∑ j, β (e j) (e i) * β (bs j) (bs i) = 1 := fun i => by
      have := congrArg (fun v => β v (e i)) (expand₁ e bs hd (bs i))
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hd, ite_true] at this
      rw [← this]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    simp only [Finset.sum_sub_distrib, a1, a2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have t1 : ∑ i, ∑ j, β (bs j) (e i) • (ExteriorAlgebra.ι ℂ (bs i) * iw β (e j) (x : _))
      = ∑ i, ExteriorAlgebra.ι ℂ (bs i) * iw β (e i) x := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hd, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have t2 : ∑ i, ∑ j, β (e j) (e i) • (ExteriorAlgebra.ι ℂ (bs i) * iw β (bs j) (x : _))
      = -∑ i, ExteriorAlgebra.ι ℂ (bs i) * iw β (e i) x := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pull, expand₂ e bs hβ hn hd, iw, map_neg, map_neg, LinearMap.neg_apply, mul_neg]; rfl
  have t3 : ∑ i, ∑ j, β (bs j) (bs i) • (ExteriorAlgebra.ι ℂ (e i) * iw β (e j) (x : _))
      = ∑ i, ExteriorAlgebra.ι ℂ (e i) * iw β (bs i) x := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pull, expand₁ e bs hd]
  have t4 : ∑ i, ∑ j, β (e j) (bs i) • (ExteriorAlgebra.ι ℂ (e i) * iw β (bs j) (x : _))
      = -∑ i, ExteriorAlgebra.ι ℂ (e i) * iw β (bs i) x := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hdd, ite_smul, neg_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have t5 : ∑ i, ∑ j, ExteriorAlgebra.ι ℂ (e i) * (ExteriorAlgebra.ι ℂ (bs i) * iw β (e j) (iw β (bs j) (x : _)))
      = ∑ i, ExteriorAlgebra.ι ℂ (e i) * (ExteriorAlgebra.ι ℂ (bs i) * ∑ j, iw β (e j) (iw β (bs j) x)) := by
    simp only [Finset.mul_sum]
  rw [t0, t1, t2, t3, t4, t5, h1, h2]
  module

/-! ### Degrees -/

omit hd in
lemma ι_mul_mem (v : E) {m : ℕ} {x : ExteriorAlgebra ℂ E} (hx : x ∈ ⋀[ℂ]^m E) :
    ExteriorAlgebra.ι ℂ v * x ∈ ⋀[ℂ]^(m + 1) E := by
  rw [ExteriorAlgebra.exteriorPower, pow_succ']
  exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ v) hx

omit hd in
lemma iw_mem (w : E) {m : ℕ} {x : ExteriorAlgebra ℂ E} (hx : x ∈ ⋀[ℂ]^m E) :
    iw β w x ∈ ⋀[ℂ]^(m - 1) E ∧ (m = 0 → iw β w x = 0) := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    refine ⟨?_, fun _ => ?_⟩ <;> rw [iw, CliffordAlgebra.contractLeft_algebraMap]
    exact Submodule.zero_mem _
  | add x y _ hx hy ihx ihy =>
    rw [map_add]
    exact ⟨Submodule.add_mem _ ihx.1 ihy.1, fun h => by rw [ihx.2 h, ihy.2 h, add_zero]⟩
  | mem_mul a ha i x hx ih =>
    obtain ⟨v, rfl⟩ := ha
    refine ⟨?_, fun h => absurd h (Nat.succ_ne_zero _)⟩
    rw [iw_ι_mul, Nat.succ_sub_one]
    refine Submodule.sub_mem _ (Submodule.smul_mem _ _ hx) ?_
    rcases i with _ | i
    · rw [ih.2 rfl, mul_zero]; exact Submodule.zero_mem _
    · exact ι_mul_mem v ih.1

omit hd in
lemma Lp_mem {m : ℕ} {x : ExteriorAlgebra ℂ E} (hx : x ∈ ⋀[ℂ]^m E) : Lp e bs x ∈ ⋀[ℂ]^(m + 2) E :=
  Submodule.sum_mem _ fun _ _ => ι_mul_mem _ (ι_mul_mem _ hx)

omit hd in
lemma Λp_mem {m : ℕ} {x : ExteriorAlgebra ℂ E} (hx : x ∈ ⋀[ℂ]^m E) :
    Λp e bs β x ∈ ⋀[ℂ]^(m - 2) E ∧ (m < 2 → Λp e bs β x = 0) := by
  refine ⟨Submodule.sum_mem _ fun j _ => ?_, fun h => Finset.sum_eq_zero fun j _ => ?_⟩
  · have := (iw_mem (β := β) (e j) (iw_mem (β := β) (bs j) hx).1).1
    rwa [Nat.sub_sub] at this
  · rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
    · rw [(iw_mem (bs j) hx).2 rfl, map_zero]
    · exact (iw_mem (e j) (iw_mem (bs j) hx).1).2 rfl

include hβ hn in
lemma quasispin' {m : ℕ} {y : ExteriorAlgebra ℂ E} (hy : y ∈ ⋀[ℂ]^m E) :
    Λp e bs β (Lp e bs y) = Lp e bs (Λp e bs β y) + ((4 * m : ℂ) - 2 * N) • y :=
  eq_add_of_sub_eq' (quasispin e bs hβ hn hd m ⟨y, hy⟩)

/-- `L` and `Λ`, as linear maps. -/
noncomputable def LpL : ExteriorAlgebra ℂ E →ₗ[ℂ] ExteriorAlgebra ℂ E :=
  ∑ i, LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (e i)) ∘ₗ LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (bs i))
noncomputable def ΛpL (β : Bil E) : ExteriorAlgebra ℂ E →ₗ[ℂ] ExteriorAlgebra ℂ E := ∑ j, iw β (e j) ∘ₗ iw β (bs j)

omit hd in
lemma LpL_apply (y : ExteriorAlgebra ℂ E) : LpL e bs y = Lp e bs y := by simp [LpL, Lp]
omit hd in
lemma ΛpL_apply (y : ExteriorAlgebra ℂ E) : ΛpL e bs β y = Λp e bs β y := by simp [ΛpL, Λp]

/-- `Λ L`, as a linear map. -/
noncomputable def ΛL (β : Bil E) : ExteriorAlgebra ℂ E →ₗ[ℂ] ExteriorAlgebra ℂ E :=
  (∑ j, iw β (e j) ∘ₗ iw β (bs j)) ∘ₗ ∑ i, LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (e i)) ∘ₗ
    LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (bs i))

omit hd in
lemma ΛL_apply (y : ExteriorAlgebra ℂ E) : ΛL e bs β y = Λp e bs β (Lp e bs y) := by
  simp [ΛL, Λp, Lp]

include hβ hn in
/-- **`Λ L + d` is injective below half filling**, for `d ≤ 0`. -/
theorem ΛL_inj : ∀ m, 2 * m < N → ∀ d : ℝ, d ≤ 0 → ∀ y, y ∈ ⋀[ℂ]^m E →
    Λp e bs β (Lp e bs y) + (d : ℂ) • y = 0 → y = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro hm d hd0 y hy h
  have hc : ((4 * m : ℂ) - 2 * N + d) ≠ 0 := fun h0 => by
    have := congrArg Complex.re h0
    simp at this
    have : (4 * m : ℝ) - 2 * N + d < 0 := by
      have : (2 * m : ℝ) < N := by exact_mod_cast hm
      linarith
    linarith
  rw [quasispin' e bs hβ hn hd hy] at h
  by_cases hm2 : m < 2
  · rw [(Λp_mem e bs hy).2 hm2, ← LpL_apply, map_zero, zero_add, ← add_smul] at h
    exact (smul_eq_zero.mp h).resolve_left hc
  · push Not at hm2
    have hf : FiniteDimensional ℂ E := Module.Finite.of_basis e
    have hmem : ∀ z ∈ ⋀[ℂ]^(m - 2) E, ΛL e bs β z ∈ ⋀[ℂ]^(m - 2) E := fun z hz => by
      rw [ΛL_apply]
      simpa using (Λp_mem e bs (Lp_mem e bs hz)).1
    let T : ⋀[ℂ]^(m - 2) E →ₗ[ℂ] ⋀[ℂ]^(m - 2) E := (ΛL e bs β).restrict hmem
    have hT : Function.Injective T := fun a b hab => by
      have h0 := ih (m - 2) (by omega) (by omega) 0 le_rfl ((a : ExteriorAlgebra ℂ E) - b)
        (Submodule.sub_mem _ a.2 b.2) (by
          rw [Complex.ofReal_zero, zero_smul, add_zero, ← ΛL_apply, map_sub, sub_eq_zero]
          exact congrArg Subtype.val hab)
      exact Subtype.ext (sub_eq_zero.mp h0)
    have hΛy : Λp e bs β y ∈ ⋀[ℂ]^(m - 2) E := (Λp_mem e bs hy).1
    obtain ⟨⟨y', hy'⟩, hT'⟩ := (LinearMap.injective_iff_surjective.mp hT) ⟨_, hΛy⟩
    have hT'' : Λp e bs β (Lp e bs y') = Λp e bs β y := by
      rw [← ΛL_apply]; exact congrArg Subtype.val hT'
    set p := y - Lp e bs y' with hp
    have hpp : Λp e bs β p = 0 := by rw [hp, ← ΛpL_apply, map_sub, ΛpL_apply, ΛpL_apply, hT'', sub_self]
    have hyp : y = p + Lp e bs y' := by rw [hp, sub_add_cancel]
    set c : ℂ := (4 * m : ℂ) - 2 * N + d
    -- the equation, with `w = Λ L y' + c y'`
    have hw_mem : Λp e bs β (Lp e bs y') + c • y' ∈ ⋀[ℂ]^(m - 2) E :=
      Submodule.add_mem _ (hmem y' hy' |> fun h => by rwa [ΛL_apply] at h) (Submodule.smul_mem _ _ hy')
    have h' : Lp e bs (Λp e bs β (Lp e bs y')) + c • y = 0 := by
      rw [← hT''] at h; rwa [add_assoc, ← add_smul] at h
    have e1 : c • p + Lp e bs (Λp e bs β (Lp e bs y') + c • y') = 0 := by
      rw [← LpL_apply, map_add, map_smul, LpL_apply, LpL_apply]
      rw [hyp, smul_add] at h'
      rw [← h']; abel
    have e2 := congrArg (Λp e bs β) e1
    rw [← ΛpL_apply, map_add, map_smul, ΛpL_apply, hpp, smul_zero, zero_add, ΛpL_apply, ← ΛpL_apply e bs
        (0 : ExteriorAlgebra ℂ E), map_zero]
      at e2
    have hw : Λp e bs β (Lp e bs y') + c • y' = 0 := by
      refine ih (m - 2) (by omega) (by omega) 0 le_rfl _ hw_mem ?_
      rw [Complex.ofReal_zero, zero_smul, add_zero]; exact e2
    rw [hw, ← LpL_apply, map_zero, add_zero] at e1
    have hp0 : p = 0 := (smul_eq_zero.mp e1).resolve_left hc
    have hy0 : y' = 0 := by
      refine ih (m - 2) (by omega) (by omega) ((4 * m : ℝ) - 2 * N + d) ?_ y' hy' ?_
      · have : (2 * m : ℝ) < N := by exact_mod_cast hm
        linarith
      · rw [← hw]; congr 1; simp [c]
    rw [hyp, hp0, hy0, ← LpL_apply, map_zero, add_zero]

include hβ hn in
/-- **The seniority decomposition**: below half filling, `x = p + L y` with `Λ p = 0` (existence of `y`); `y` is
unique by `lefschetz_unique`. -/
theorem lefschetz {n : ℕ} (_h2 : 2 ≤ n) (hN : 2 * (n - 2) < N) {x : ExteriorAlgebra ℂ E} (hx : x ∈ ⋀[ℂ]^n E) :
    ∃ y ∈ ⋀[ℂ]^(n - 2) E, Λp e bs β (x - Lp e bs y) = 0 := by
  have hf : FiniteDimensional ℂ E := Module.Finite.of_basis e
  have hmem : ∀ z ∈ ⋀[ℂ]^(n - 2) E, ΛL e bs β z ∈ ⋀[ℂ]^(n - 2) E := fun z hz => by
    rw [ΛL_apply]; simpa using (Λp_mem e bs (Lp_mem e bs hz)).1
  let T : ⋀[ℂ]^(n - 2) E →ₗ[ℂ] ⋀[ℂ]^(n - 2) E := (ΛL e bs β).restrict hmem
  have hT : Function.Injective T := fun a b hab => by
    have h0 := ΛL_inj e bs hβ hn hd (n - 2) hN 0 le_rfl ((a : ExteriorAlgebra ℂ E) - b)
      (Submodule.sub_mem _ a.2 b.2) (by
        rw [Complex.ofReal_zero, zero_smul, add_zero, ← ΛL_apply, map_sub, sub_eq_zero]
        exact congrArg Subtype.val hab)
    exact Subtype.ext (sub_eq_zero.mp h0)
  obtain ⟨⟨y, hy⟩, hT'⟩ := (LinearMap.injective_iff_surjective.mp hT) ⟨_, (Λp_mem e bs hx).1⟩
  refine ⟨y, hy, ?_⟩
  rw [← ΛpL_apply, map_sub, ΛpL_apply, ΛpL_apply, ← ΛL_apply]
  exact sub_eq_zero.mpr (congrArg Subtype.val hT').symm

include hβ hn in
/-- The decomposition is unique: `L` is injective there, and `L y` is not primitive unless `0`. -/
theorem lefschetz_unique {n : ℕ} (hN : 2 * n < N) {y : ExteriorAlgebra ℂ E} (hy : y ∈ ⋀[ℂ]^n E)
    (h : Λp e bs β (Lp e bs y) = 0) : y = 0 :=
  ΛL_inj e bs hβ hn hd n hN 0 le_rfl y hy (by rw [Complex.ofReal_zero, zero_smul, add_zero]; exact h)

/-! ### Primitive states: seniority `v` -/

omit hd in
lemma Lp_pow_mem {v : ℕ} {q : ExteriorAlgebra ℂ E} (hq : q ∈ ⋀[ℂ]^v E) (k : ℕ) :
    (Lp e bs)^[k] q ∈ ⋀[ℂ]^(v + 2 * k) E := by
  induction k with
  | zero => simpa using hq
  | succ k ih => rw [Function.iterate_succ_apply']; exact Lp_mem e bs ih

include hβ hn in
/-- **`Λ Lᵏ q = 2k(2v - N + 2k - 2) Lᵏ⁻¹ q`** for primitive `q` of degree `v`. -/
theorem Λ_Lpow {v : ℕ} {q : ExteriorAlgebra ℂ E} (hq : q ∈ ⋀[ℂ]^v E) (hp : Λp e bs β q = 0) (k : ℕ) :
    Λp e bs β ((Lp e bs)^[k + 1] q) = ((2 * (k + 1) : ℂ) * (2 * v - N + 2 * k)) • (Lp e bs)^[k] q := by
  induction k with
  | zero =>
    rw [Function.iterate_one, quasispin' e bs hβ hn hd hq, hp, ← LpL_apply, map_zero, zero_add]
    simp only [Function.iterate_zero, id]; congr 1; ring
  | succ k ih =>
    rw [Function.iterate_succ_apply', quasispin' e bs hβ hn hd (Lp_pow_mem e bs hq (k + 1)), ih, ← LpL_apply,
      map_smul, LpL_apply, ← Function.iterate_succ_apply' (Lp e bs), ← add_smul]
    congr 1; push_cast; ring

/-- The pair: `L x = ω x`. -/
noncomputable def ωp : ExteriorAlgebra ℂ E := ∑ i, ExteriorAlgebra.ι ℂ (e i) * ExteriorAlgebra.ι ℂ (bs i)

omit hd in
lemma Lp_eq (x : ExteriorAlgebra ℂ E) : Lp e bs x = ωp e bs * x := by
  simp only [Lp, ωp, Finset.sum_mul, mul_assoc]

omit hd in
/-- `ω` is even, so it commutes with everything. -/
lemma ωp_comm (x : ExteriorAlgebra ℂ E) : ωp e bs * x = x * ωp e bs := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => rw [Algebra.commutes]
  | ι v =>
    simp only [ωp, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := ℂ) (bs i) v)
    have h2 := eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := ℂ) (e i) v)
    rw [h1, mul_neg, ← mul_assoc, h2, neg_mul, neg_neg, mul_assoc]
  | mul a b ha hb => rw [← mul_assoc, ha, mul_assoc, hb, mul_assoc]
  | add a b ha hb => rw [mul_add, ha, hb, add_mul]

omit hd in
lemma Lp_pow_eq (k : ℕ) (x : ExteriorAlgebra ℂ E) : (Lp e bs)^[k] x = ωp e bs ^ k * x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, Lp_eq, ← mul_assoc, ← pow_succ']

omit hd in
/-- **Pairs move across**: `Lᵃ p ∧ Lᵇ q = p ∧ Lᵃ⁺ᵇ q`. -/
lemma pairs_move (a b : ℕ) (p q : ExteriorAlgebra ℂ E) :
    (Lp e bs)^[a] p * (Lp e bs)^[b] q = p * (Lp e bs)^[a + b] q := by
  have hc := (Commute.pow_left (show Commute (ωp e bs) p from ωp_comm e bs p) a).eq
  rw [Lp_pow_eq, Lp_pow_eq, Lp_pow_eq, hc, mul_assoc, ← mul_assoc (ωp e bs ^ a), ← pow_add]

omit hd in
lemma pairs_move' (a b : ℕ) (p q : ExteriorAlgebra ℂ E) :
    (Lp e bs)^[a] p * (Lp e bs)^[b] q = (Lp e bs)^[a + b] p * q := by
  have hc := (Commute.pow_left (show Commute (ωp e bs) p from ωp_comm e bs p) b).eq
  rw [Lp_pow_eq, Lp_pow_eq, Lp_pow_eq, mul_assoc, ← mul_assoc p, ← hc, ← mul_assoc, ← mul_assoc, ← pow_add,
    mul_assoc]

omit hd in
include e in
/-- Above `N` electrons there is nothing. -/
lemma above_zero {m : ℕ} (hm : N < m) {x : ExteriorAlgebra ℂ E} (hx : x ∈ ⋀[ℂ]^m E) : x = 0 := by
  have : Module.Free ℂ E := Module.Free.of_basis e
  have : Module.Finite ℂ E := Module.Finite.of_basis e
  have h0 : Module.finrank ℂ (⋀[ℂ]^m E) = 0 := by
    rw [exteriorPower.finrank_eq, Module.finrank_eq_card_basis e, Fintype.card_fin, Nat.choose_eq_zero_of_lt hm]
  have : Subsingleton (⋀[ℂ]^m E) := Module.finrank_zero_iff.mp h0
  exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : ⋀[ℂ]^m E) 0)

include hβ hn in
/-- **No primitive states above half filling.** -/
theorem prim_zero {v : ℕ} (hv : N < 2 * v) {q : ExteriorAlgebra ℂ E} (hq : q ∈ ⋀[ℂ]^v E) (hp : Λp e bs β q = 0) :
    q = 0 := by
  have h : ∀ j, (Lp e bs)^[N + 1 - j] q = 0 := fun j => by
    induction j with
    | zero => exact above_zero e (by omega) (Lp_pow_mem e bs hq _)
    | succ j ih =>
      by_cases hj : N + 1 ≤ j
      · rwa [show N + 1 - (j + 1) = N + 1 - j by omega]
      · obtain ⟨k, hk⟩ : ∃ k, N + 1 - j = k + 1 := ⟨N - j, by omega⟩
        rw [show N + 1 - (j + 1) = k by omega]
        have e1 := Λ_Lpow e bs hβ hn hd hq hp k
        rw [← hk, ih, ← ΛpL_apply, map_zero] at e1
        refine (smul_eq_zero.mp e1.symm).resolve_left ?_
        have : (2 * v : ℂ) - N + 2 * k ≠ 0 := fun h0 => by
          have := congrArg Complex.re h0; simp at this
          have : (N : ℝ) < 2 * v := by exact_mod_cast hv
          linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
        exact mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast k.succ_ne_zero)) this
  simpa using h (N + 1)

include hβ hn in
/-- **`L` kills a primitive state after `N/2 - v` pairs.** -/
theorem Lpow_top {Ωo v : ℕ} (hN : N = 2 * Ωo) (hv : v ≤ Ωo) {q : ExteriorAlgebra ℂ E} (hq : q ∈ ⋀[ℂ]^v E)
    (hp : Λp e bs β q = 0) : (Lp e bs)^[Ωo - v + 1] q = 0 := by
  refine prim_zero e bs hβ hn hd (v := v + 2 * (Ωo - v + 1)) (by omega) (Lp_pow_mem e bs hq _) ?_
  rw [Λ_Lpow e bs hβ hn hd hq hp]
  convert zero_smul ℂ _
  rw [hN]; push_cast [Nat.cast_sub hv]; ring

include hβ hn in
/-- **Particles and holes in the seniority scheme**: with `v + 2a + v' + 2b = N` electrons, primitive `p`, `q` of
seniority `v`, `v'`, the closed shell `Lᵃ p ∧ Lᵇ q` is `0` unless `v = v'`, and then `p ∧ Lᵃ⁺ᵇ q`. -/
theorem hole_seniority {Ωo v v' a b : ℕ} (hN : N = 2 * Ωo) (hv : v ≤ Ωo) (hv' : v' ≤ Ωo)
    (h : v + 2 * a + v' + 2 * b = N)
    {p q : ExteriorAlgebra ℂ E} (hpm : p ∈ ⋀[ℂ]^v E) (hp : Λp e bs β p = 0) (hqm : q ∈ ⋀[ℂ]^v' E)
    (hq : Λp e bs β q = 0) :
    (Lp e bs)^[a] p * (Lp e bs)^[b] q = if v = v' then p * (Lp e bs)^[a + b] q else 0 := by
  split_ifs with hvv
  · exact pairs_move e bs a b p q
  rcases lt_or_gt_of_ne hvv with hlt | hgt
  · rw [pairs_move, show a + b = (a + b - (Ωo - v' + 1)) + (Ωo - v' + 1) by omega, Function.iterate_add_apply,
      Lpow_top e bs hβ hn hd hN hv' hqm hq]
    rw [show (Lp e bs)^[a + b - (Ωo - v' + 1)] 0 = 0 from by rw [Lp_pow_eq, mul_zero], mul_zero]
  · rw [pairs_move', show a + b = (a + b - (Ωo - v + 1)) + (Ωo - v + 1) by omega, Function.iterate_add_apply,
      Lpow_top e bs hβ hn hd hN hv hpm hp]
    rw [show (Lp e bs)^[a + b - (Ωo - v + 1)] 0 = 0 from by rw [Lp_pow_eq, mul_zero], zero_mul]

end Quasispin

/-- The dual basis exists. -/
theorem exists_dual {β : Bil E} (hβ : ∀ u w, β w u = -β u w) (hn : Nondeg β) {N : ℕ} (e : Module.Basis (Fin N) ℂ E) :
    ∃ bs : Fin N → E, ∀ i j, β (bs i) (e j) = if i = j then 1 else 0 := by
  have : FiniteDimensional ℂ E := Module.Finite.of_basis e
  let f : E →ₗ[ℂ] Module.Dual ℂ E := β
  have hi : Function.Injective f := (injective_iff_map_eq_zero f).mpr fun v hv => hn v fun u => by
    have : β v u = 0 := LinearMap.congr_fun hv u
    rw [hβ, this, neg_zero]
  have hd : Module.finrank ℂ E = Module.finrank ℂ (Module.Dual ℂ E) := Subspace.dual_finrank_eq.symm
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi
  choose bs hbs using fun i => hs (e.coord i)
  refine ⟨bs, fun i j => ?_⟩
  change f (bs i) (e j) = _
  rw [hbs, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

end Corep

namespace Su2Corep

open Corep

/-- **The form of a spin `j = m/2` is antisymmetric if `m` is odd.** -/
theorem bl_antisym {m : ℕ} (hm : Odd m) : ∀ u w : V m, bl m w u = -bl m u w := by
  obtain ⟨ε, -, hε⟩ := sysSU2.bil_symm unit_SU2 m
  have h1 := hε (mono m 0) (mono m (Fin.last m))
  change bl m _ _ = _ * bl m _ _ at h1
  rw [bil_mono, bil_mono, ite_eq_left (by simp), ite_eq_left (by simp)] at h1
  simp only [Fin.val_last, Fin.val_zero, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, mul_one, one_mul,
    hm.neg_one_pow] at h1
  have hf : (m.factorial : ℂ) / ((m + 1).factorial : ℂ) ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr m.factorial_ne_zero) (Nat.cast_ne_zero.mpr (m + 1).factorial_ne_zero)
  have hε1 : (ε : ℂ) = -1 := by
    have := mul_right_cancel₀ hf (show (ε : ℂ) * (m.factorial / (m + 1).factorial) = -1 *
        (m.factorial / (m + 1).factorial)
      by rw [← h1]; ring)
    exact this
  intro u w
  exact (hε u w).trans (by rw [hε1, neg_one_mul]; rfl)

/-- **Seniority for every shell `jⁿ`, `j` half-integer**: a basis with its dual exists, so all theorems above hold for
`V m` with its invariant form. -/
theorem seniority_jn {m : ℕ} (hm : Odd m) : ∃ (e : Module.Basis (Fin (m + 1)) ℂ (V m)) (bs : Fin (m + 1) → V m),
    ∀ i j, bl m (bs i) (e j) = if i = j then 1 else 0 :=
  have e := Module.finBasisOfFinrankEq ℂ (V m) (finrank_V m)
  ⟨e, exists_dual (bl_antisym hm) (sysSU2.bil_nondeg unit_SU2 m) e⟩

end Su2Corep
