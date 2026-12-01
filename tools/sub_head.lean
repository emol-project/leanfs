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

--@MV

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
