import LeanFS.HoweSpKer

/-!
# Howe duality, the symplectic side, S4: `P_m` is irreducible (stage 195)

For `m ≤ Ω` the primitive states `P_m` (`primS`) of `m` electrons form an irreducible representation of `SpG β`,
and different `m` give non-isomorphic ones.

* `occ i` : the occupation of `eᵢ`, `x ↦ -eᵢ ∧ ι(fᵢ) x`; idempotent, commuting (`occ_occ`, `occ_comm`), equal to
  `-D_{eᵢ,fᵢ}` on states without `f` (`occ_mem`).
* `exists_occ` : in an invariant subspace, a nonzero state without `f` gives one that is a joint eigenvector of all
  `occ i`; `card_occ` : the number of occupied `eᵢ` is `m` (`num_split`); `eq_mono` : such a state is a multiple of
  the monomial `e_{s₁} ∧ … ∧ e_{s_m}`.
* `emon`, `fmon` : `e_[m] = e₁ ∧ … ∧ e_m`, `f_[m] = f₁ ∧ … ∧ f_m`. **`emon_mem`** : **every nonzero invariant
  subspace of `P_m` contains `e_[m]`** (a common kernel vector of the `D_v`, `v ∈ span e` (`exists_common_ker`), has
  no `f` (`noF_primS`); the joint eigenvector is a monomial, moved to `e_[m]` by a permutation (`exists_perm`,
  `Darboux.perm`)); `fmon_mem` : and `f_[m]` (`Darboux.flip`).
* `extForm_map` : `extForm β m` is invariant under `SpG β`; `pair_ef` : `B_m(e_[m], f_[m]) = 1`.
* **`irr_primS`** : **an invariant subspace of `P_m` is `0` or `P_m`.** If `U ≠ 0`, the states of `P_m` orthogonal
  to `U` form an invariant subspace `W`; if `W ≠ 0`, then `e_[m] ∈ U` and `f_[m] ∈ W` contradict `pair_ef`; so
  `W = 0` and `dim P_m ≤ dim U`. The proof uses only that the invariant subspaces are invariant under the `D_{u,w}`
  (`DpInv`) and under maps permuting the `eᵢ` and one `eᵢ ↦ fᵢ`: **`irr_primS_of`** states it for any subgroup `H`
  of `SpG β` with these properties (stage 211a; used for the compact form in `HoweUSp`).
* **`hom_primS_eq_zero`** : **for `m ≠ m'` every `SpG β`-intertwiner `P_m → P_m'` is zero**: the image `y` of
  `e_[m]` is killed by the `X_ij`, so has no `f`, and `∑ᵢ D_{eᵢ,fᵢ}` is `-m` on `e_[m]` and `-m'` on `y`. The proof
  uses only that the map commutes with `H` and with the `D_{u,w}`: **`hom_primS_eq_zero_of`** (stage 212).
-/

namespace Corep

/-- Two injections of `Fin k` differ by a permutation. -/
lemma exists_perm {k n : ℕ} (s t : Fin k → Fin n) (hs : Function.Injective s) (ht : Function.Injective t) :
    ∃ σ : Equiv.Perm (Fin n), ∀ j, σ (s j) = t j := by
  classical
  refine ⟨Equiv.extendSubtype (p := (· ∈ Set.range s)) (q := (· ∈ Set.range t))
    ((Equiv.ofInjective s hs).symm.trans (Equiv.ofInjective t ht)), fun j => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem _ _ ⟨j, rfl⟩]
  simp

section SpIrr

variable {E : Type} [AddCommGroup E] [Module ℂ E] {β : Bil E}

lemma iw_iw (v : E) (x : ExteriorAlgebra ℂ E) : iw β v (iw β v x) = 0 :=
  CliffordAlgebra.contractLeft_contractLeft _ _

/-- `ι(w)` kills a product of vectors orthogonal to `w`. -/
lemma iw_ιMulti {n : ℕ} (w : E) (v : Fin n → E) (h : ∀ i, β w (v i) = 0) :
    iw β w (ExteriorAlgebra.ιMulti ℂ n v) = 0 := by
  induction n with
  | zero => rw [ExteriorAlgebra.ιMulti_zero_apply, iw, CliffordAlgebra.contractLeft_one]
  | succ n ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, iw_ι_mul, h, zero_smul, zero_sub,
      ih (Matrix.vecTail v) fun i => h _, mul_zero, neg_zero]

lemma dv_smul (c : ℂ) (v : E) (x : ExteriorAlgebra ℂ E) : dv β (c • v) x = (c * c) • dv β v x := by
  simp only [dv_apply, iw, map_smul, LinearMap.smul_apply, smul_mul_smul_comm]

/-- `D_v` and `D_w` commute when `β(v, w) = 0`. -/
lemma dv_comm (v w : E) (h1 : β v w = 0) (h2 : β w v = 0) (x : ExteriorAlgebra ℂ E) :
    dv β v (dv β w x) = dv β w (dv β v x) := by
  simp only [dv_apply, iw_ι_mul, h1, h2, zero_smul, zero_sub, mul_neg]
  rw [iw_comm β w v, ← mul_assoc, ← mul_assoc, ι_swap w v]
  simp only [mul_neg, neg_mul, neg_neg]

/-- `g` on `⋀ᵐE`. -/
noncomputable def mapM (g : E ≃ₗ[ℂ] E) (m : ℕ) : ⋀[ℂ]^m E →ₗ[ℂ] ⋀[ℂ]^m E :=
  (ExteriorAlgebra.map (g : E →ₗ[ℂ] E)).toLinearMap.restrict fun _ hx => map_mem g hx

/-- **`extForm β m` is invariant under `SpG β`.** -/
lemma extForm_map (g : E ≃ₗ[ℂ] E) (hg : g ∈ SpG β) (m : ℕ) (x y : ⋀[ℂ]^m E) :
    extForm β m (mapM g m x) (mapM g m y) = extForm β m x y := by
  have h : ∀ v : Fin m → E, mapM g m (exteriorPower.ιMulti ℂ m v) = exteriorPower.ιMulti ℂ m (g ∘ v) :=
    fun v => Subtype.ext (by
      change ExteriorAlgebra.map (g : E →ₗ[ℂ] E) (exteriorPower.ιMulti ℂ m v : ExteriorAlgebra ℂ E) = _
      rw [exteriorPower.ιMulti_apply_coe, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.map_apply_ιMulti]
      rfl)
  refine det_induction₂ (P := fun x y => extForm β m (mapM g m x) (mapM g m y) = extForm β m x y)
    (fun v w => ?_) (fun x y z hx hy => by simp only [map_add, LinearMap.add_apply, hx, hy])
    (fun c x z hx => by simp only [map_smul, LinearMap.smul_apply, hx])
    (fun x y z hx hy => by simp only [map_add, hx, hy]) (fun c x z hx => by simp only [map_smul, hx]) x y
  rw [h, h, extForm_det, extForm_det]
  congr 1; ext i j; exact hg _ _

variable (hβ : ∀ u w, β w u = -β u w)

include hβ in
/-- `D_v D_v = 0`. -/
lemma dv_dv (v : E) (x : ExteriorAlgebra ℂ E) : dv β v (dv β v x) = 0 := by
  simp only [dv_apply, iw_ι_mul, self_zero hβ v, zero_smul, zero_sub, iw_iw, mul_zero, neg_zero]

/-- A subspace invariant under every `D_{u,w}` (the action of `sp`). -/
abbrev DpInv (β : Bil E) (U : Submodule ℂ (ExteriorAlgebra ℂ E)) : Prop :=
  ∀ u w, ∀ x ∈ U, dpair β u w x ∈ U

include hβ in
lemma dpInv_of_sp {U : Submodule ℂ (ExteriorAlgebra ℂ E)} (hU : SpInv β U) : DpInv β U :=
  fun u w _ hx => dpair_mem hβ hU u w hx

/-- `D_{v,v} = 2 D_v`. -/
lemma dpair_self (v : E) (x : ExteriorAlgebra ℂ E) : dpair β v v x = (2 : ℂ) • dv β v x := by
  rw [dpair, LinearMap.sub_apply, LinearMap.sub_apply, ← two_smul ℂ v, dv_smul]
  module

lemma dv_mem_of_dp {U : Submodule ℂ (ExteriorAlgebra ℂ E)} (hU : DpInv β U) (v : E) {x : ExteriorAlgebra ℂ E}
    (hx : x ∈ U) : dv β v x ∈ U := by
  have h := U.smul_mem (1 / 2 : ℂ) (hU v v x hx)
  rwa [dpair_self, smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul] at h

namespace Darboux

variable {Ω : ℕ} (D : Darboux β Ω)

/-- **The occupation of `eᵢ`**: `x ↦ -eᵢ ∧ ι(fᵢ) x`. -/
noncomputable def occ (i : Fin Ω) : Module.End ℂ (ExteriorAlgebra ℂ E) :=
  -(LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (D.e i)) ∘ₗ iw β (D.f i))

lemma occ_apply (i : Fin Ω) (x : ExteriorAlgebra ℂ E) :
    D.occ i x = -(ExteriorAlgebra.ι ℂ (D.e i) * iw β (D.f i) x) := rfl

/-- `e_[m] = e₁ ∧ … ∧ e_m`. -/
noncomputable def emon {m : ℕ} (hm : m ≤ Ω) : ExteriorAlgebra ℂ E :=
  ExteriorAlgebra.ιMulti ℂ m (D.e ∘ Fin.castLE hm)

/-- `f_[m] = f₁ ∧ … ∧ f_m`. -/
noncomputable def fmon {m : ℕ} (hm : m ≤ Ω) : ExteriorAlgebra ℂ E :=
  ExteriorAlgebra.ιMulti ℂ m (D.f ∘ Fin.castLE hm)

lemma emon_iwe {m : ℕ} (hm : m ≤ Ω) (k : Fin Ω) : iw β (D.e k) (D.emon hm) = 0 :=
  iw_ιMulti _ _ fun _ => D.ee _ _

/-- **`B_m(e_[m], f_[m]) = 1`.** -/
lemma pair_ef {m : ℕ} (hm : m ≤ Ω) :
    extForm β m (exteriorPower.ιMulti ℂ m (D.e ∘ Fin.castLE hm)) (exteriorPower.ιMulti ℂ m (D.f ∘ Fin.castLE hm))
      = 1 := by
  rw [extForm_det]
  have : (Matrix.of fun i j : Fin m => β ((D.e ∘ Fin.castLE hm) i) ((D.f ∘ Fin.castLE hm) j)) = 1 := by
    ext i j
    simp [D.ef, Matrix.one_apply, (Fin.castLE_injective hm).eq_iff]
  rw [this, Matrix.det_one]

include hβ

lemma occ_occ (i : Fin Ω) (x : ExteriorAlgebra ℂ E) : D.occ i (D.occ i x) = D.occ i x := by
  simp [occ_apply, iw_ι_mul, D.fe hβ, iw_iw]

lemma occ_comm (i j : Fin Ω) (x : ExteriorAlgebra ℂ E) : D.occ i (D.occ j x) = D.occ j (D.occ i x) := by
  by_cases h : i = j
  · rw [h]
  simp only [occ_apply, map_neg, iw_ι_mul, D.fe hβ, h, Ne.symm h, ↓reduceIte, zero_smul, zero_sub, mul_neg,
    neg_neg]
  rw [iw_comm β (D.f j) (D.f i), ← mul_assoc, ← mul_assoc, ι_swap (D.e j) (D.e i)]
  simp only [mul_neg, neg_mul, neg_neg]

omit hβ in
lemma iwe_occ (k i : Fin Ω) (x : ExteriorAlgebra ℂ E) : iw β (D.e k) (D.occ i x) = D.occ i (iw β (D.e k) x) := by
  simp only [occ_apply, map_neg, iw_ι_mul, D.ee, zero_smul, zero_sub, neg_neg, iw_comm β (D.e k) (D.f i), mul_neg]

lemma iwf_occ (t s : Fin Ω) (h : t ≠ s) (x : ExteriorAlgebra ℂ E) :
    iw β (D.f t) (D.occ s x) = D.occ s (iw β (D.f t) x) := by
  simp only [occ_apply, map_neg, iw_ι_mul, D.fe hβ, h, ↓reduceIte, zero_smul, zero_sub, neg_neg,
    iw_comm β (D.f t) (D.f s), mul_neg]

omit hβ in
/-- `occ i = -D_{eᵢ,fᵢ}` on a state without `f`. -/
lemma occ_mem {U : Submodule ℂ (ExteriorAlgebra ℂ E)} (hU : DpInv β U) (i : Fin Ω) {x : ExteriorAlgebra ℂ E}
    (hx : x ∈ U) (h0 : iw β (D.e i) x = 0) : D.occ i x ∈ U := by
  have := hU (D.e i) (D.f i) x hx
  rw [dpair_apply, h0, mul_zero, add_zero] at this
  rw [occ_apply]
  exact U.neg_mem this

/-- **A joint eigenvector of the occupations** in an invariant subspace. -/
lemma exists_occ {U : Submodule ℂ (ExteriorAlgebra ℂ E)} (hU : DpInv β U) (L : List (Fin Ω))
    {z : ExteriorAlgebra ℂ E} (hz : z ∈ U) (hz0 : z ≠ 0) (hf : ∀ k, iw β (D.e k) z = 0) :
    ∃ y ∈ U, y ≠ 0 ∧ (∀ k, iw β (D.e k) y = 0) ∧ ∀ i ∈ L, D.occ i y = y ∨ D.occ i y = 0 := by
  induction L with
  | nil => exact ⟨z, hz, hz0, hf, by simp⟩
  | cons i L ih =>
    obtain ⟨y, hy, hy0, hyf, hL⟩ := ih
    by_cases h : D.occ i y = 0
    · refine ⟨y, hy, hy0, hyf, fun j hj => ?_⟩
      rcases List.mem_cons.mp hj with rfl | hj
      · exact Or.inr h
      · exact hL j hj
    · refine ⟨D.occ i y, D.occ_mem hU i hy (hyf i), h, fun k => by rw [D.iwe_occ, hyf, map_zero],
        fun j hj => ?_⟩
      rcases List.mem_cons.mp hj with rfl | hj
      · exact Or.inl (D.occ_occ hβ _ _)
      · rw [D.occ_comm hβ]
        rcases hL j hj with h' | h'
        · rw [h']; exact Or.inl rfl
        · rw [h', map_zero]; exact Or.inr rfl

/-- **A joint eigenvector is a monomial**: `occ (s j) y = y` for all `j` and `y ∈ ⋀ᵏE` give
`y = c • e_{s₁} ∧ … ∧ e_{s_k}`. -/
lemma eq_mono (k : ℕ) (s : Fin k → Fin Ω) (hs : Function.Injective s) (y : ExteriorAlgebra ℂ E)
    (hy : y ∈ ⋀[ℂ]^k E) (ho : ∀ j, D.occ (s j) y = y) :
    ∃ c : ℂ, y = c • ExteriorAlgebra.ιMulti ℂ k (D.e ∘ s) := by
  induction k generalizing y with
  | zero =>
    rw [ExteriorAlgebra.exteriorPower, pow_zero, Submodule.mem_one] at hy
    obtain ⟨c, rfl⟩ := hy
    exact ⟨c, by rw [ExteriorAlgebra.ιMulti_zero_apply, Algebra.algebraMap_eq_smul_one]⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih (s ∘ Fin.succ) (hs.comp (Fin.succ_injective _)) (iw β (D.f (s 0)) y)
      (iw_mem (β := β) (D.f (s 0)) hy).1 fun j => by
        rw [Function.comp_apply, ← D.iwf_occ hβ _ _ (hs.ne (Fin.succ_ne_zero j).symm), ho]
    refine ⟨-c, ?_⟩
    rw [← ho 0, occ_apply, hc, ExteriorAlgebra.ιMulti_succ_apply, mul_smul_comm, neg_smul]
    rfl

variable {N : ℕ} (eb : Module.Basis (Fin N) ℂ E) (hN : N = 2 * Ω)

lemma na_apply (y : ExteriorAlgebra ℂ E) :
    (D.car hβ).na y = ∑ i, ExteriorAlgebra.ι ℂ (D.e i) * iw β (D.f i) y := by
  simp [CarD.na, car, LinearMap.sum_apply]

include eb hN in
/-- `∑ᵢ D_{eᵢ,fᵢ} = -k` on a state of `k` electrons without `f`. -/
lemma sum_dpair {k : ℕ} {x : ExteriorAlgebra ℂ E} (hx : x ∈ ⋀[ℂ]^k E) (hf : ∀ i, iw β (D.e i) x = 0) :
    ∑ i, dpair β (D.e i) (D.f i) x = -((k : ℂ) • x) := by
  have h := D.num_split hβ eb hN hx
  rw [nb_apply] at h
  simp only [hf, mul_zero, Finset.sum_const_zero, zero_sub] at h
  simp only [dpair_apply, hf, mul_zero, add_zero]
  rw [← h, neg_neg, na_apply]

include eb hN in
/-- **The number of occupied `eᵢ` is `m`.** -/
lemma card_occ {m : ℕ} {y : ExteriorAlgebra ℂ E} (hy : y ∈ ⋀[ℂ]^m E) (hy0 : y ≠ 0)
    (hf : ∀ k, iw β (D.e k) y = 0) (ho : ∀ i, D.occ i y = y ∨ D.occ i y = 0) (S : Finset (Fin Ω))
    (hS : ∀ i, i ∈ S ↔ D.occ i y = y) : S.card = m := by
  classical
  have h := D.sum_dpair hβ eb hN hy hf
  simp only [dpair_apply, hf, mul_zero, add_zero] at h
  have hs : ∑ i, ExteriorAlgebra.ι ℂ (D.e i) * iw β (D.f i) y = -∑ i, if i ∈ S then y else 0 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h'
    · have := (hS i).mp h'
      rwa [occ_apply, neg_eq_iff_eq_neg] at this
    · have := (ho i).resolve_left (mt (hS i).mpr h')
      rw [occ_apply, neg_eq_zero] at this
      rw [this, neg_zero]
  rw [hs, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, neg_inj] at h
  have h3 : ((S.card : ℂ) - m) • y = 0 := by rw [sub_smul, h, sub_self]
  exact_mod_cast sub_eq_zero.mp ((smul_eq_zero.mp h3).resolve_right hy0)

variable (bs : Fin N → E) (hd : ∀ i j, β (bs i) (eb j) = if i = j then 1 else 0)

include hd hN in
lemma emon_primS {m : ℕ} (hm : m ≤ Ω) : D.emon hm ∈ primS eb bs β m := by
  rw [mem_primS]
  refine ⟨by
    have := (exteriorPower.ιMulti ℂ m (D.e ∘ Fin.castLE hm)).2
    rwa [exteriorPower.ιMulti_apply_coe] at this, ?_⟩
  rw [Λp_darboux eb bs hβ hd D hN, Finset.sum_eq_zero fun i _ => by rw [iw_comm β, D.emon_iwe, map_zero, neg_zero],
    smul_zero]

omit hβ in
lemma emon_ne_zero {m : ℕ} (hm : m ≤ Ω) : D.emon hm ≠ 0 := by
  intro h
  have h0 : exteriorPower.ιMulti ℂ m (D.e ∘ Fin.castLE hm) = 0 :=
    Subtype.ext (by rw [exteriorPower.ιMulti_apply_coe]; exact h)
  have := D.pair_ef hm
  rw [h0, map_zero, LinearMap.zero_apply] at this
  exact zero_ne_one this

include eb hN hd in
/-- **Every nonzero invariant subspace of `P_m` contains `e_[m]`**: invariant under the `D_{u,w}` and under maps
that permute the `eᵢ`. -/
theorem emon_mem {m : ℕ} (hm : m ≤ Ω) {U : Submodule ℂ (ExteriorAlgebra ℂ E)} (hUP : U ≤ primS eb bs β m)
    (hU : DpInv β U)
    (hperm : ∀ σ : Equiv.Perm (Fin Ω), ∃ g : E ≃ₗ[ℂ] E, (∀ i, g (D.e i) = D.e (σ i)) ∧
      ∀ x ∈ U, ExteriorAlgebra.map (g : E →ₗ[ℂ] E) x ∈ U)
    (hU0 : U ≠ ⊥) : D.emon hm ∈ U := by
  classical
  have : FiniteDimensional ℂ E := Module.Finite.of_basis eb
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU0
  set l := (Finset.univ : Finset (Fin Ω × Fin Ω)).toList.map fun p => dv β (D.e p.1 + D.e p.2)
  have hA : ∀ p q : Fin Ω × Fin Ω, β (D.e p.1 + D.e p.2) (D.e q.1 + D.e q.2) = 0 := fun p q => by simp [D.ee]
  have hsq : ∀ T ∈ l, T * T = 0 := fun T hT => by
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hT
    refine LinearMap.ext fun y => ?_
    rw [mul_apply_eq_comp, dv_dv hβ, LinearMap.zero_apply]
  have hcl : ∀ S ∈ l, ∀ T ∈ l, S * T = T * S := fun S hS T hT => by
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hS
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hT
    refine LinearMap.ext fun y => ?_
    rw [mul_apply_eq_comp, mul_apply_eq_comp, dv_comm _ _ (hA p q) (hA q p)]
  obtain ⟨z, hz, hz0, hzk⟩ := exists_common_ker U l
    (fun T hT y hy => by obtain ⟨p, -, rfl⟩ := List.mem_map.mp hT; exact dv_mem_of_dp hU _ hy) hsq hcl hx hx0
  have hk : ∀ i j, dv β (D.e i + D.e j) z = 0 := fun i j =>
    hzk (dv β (D.e i + D.e j)) (List.mem_map.mpr ⟨(i, j), Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩)
  have hk1 : ∀ i, dv β (D.e i) z = 0 := fun i => by
    have h := hk i i
    rw [← two_smul ℂ (D.e i), dv_smul] at h
    exact (smul_eq_zero.mp h).resolve_left (by norm_num)
  have hX : ∀ i j, dpair β (D.e i) (D.e j) z = 0 := fun i j => by
    simp only [dpair, LinearMap.sub_apply, hk, hk1, sub_zero]
  obtain ⟨y, hy, hy0, hyf, ho⟩ := D.exists_occ hβ hU (List.finRange Ω) hz hz0
    fun k => D.noF_primS hβ eb hN bs hd hm (hUP hz) hX k
  have hym := ((mem_primS eb bs).mp (hUP hy)).1
  set S := Finset.univ.filter fun i => D.occ i y = y
  have hS := D.card_occ hβ eb hN hym hy0 hyf (fun i => ho i (List.mem_finRange i)) S (fun i => by simp [S])
  obtain ⟨c, hc⟩ := D.eq_mono hβ m (S.orderEmbOfFin hS) (S.orderEmbOfFin hS).injective y hym
    fun j => (Finset.mem_filter.mp (S.orderEmbOfFin_mem hS j)).2
  have hc0 : c ≠ 0 := by rintro rfl; rw [zero_smul] at hc; exact hy0 hc
  have hm1 : ExteriorAlgebra.ιMulti ℂ m (D.e ∘ S.orderEmbOfFin hS) ∈ U := by
    have := U.smul_mem c⁻¹ hy
    rwa [hc, smul_smul, inv_mul_cancel₀ hc0, one_smul] at this
  obtain ⟨σ, hσ⟩ := exists_perm _ _ (S.orderEmbOfFin hS).injective (Fin.castLE_injective hm)
  obtain ⟨g, hg, hgU⟩ := hperm σ
  convert hgU _ hm1 using 1
  rw [ExteriorAlgebra.map_apply_ιMulti, emon]
  congr 1; funext j
  simp only [Function.comp_apply, LinearEquiv.coe_coe, hg]
  exact congrArg D.e (hσ j).symm

include eb hN hd in
/-- Every nonzero invariant subspace of `P_m` contains `f_[m]`: invariant also under a map `eᵢ ↦ fᵢ`. -/
theorem fmon_mem {m : ℕ} (hm : m ≤ Ω) {U : Submodule ℂ (ExteriorAlgebra ℂ E)} (hUP : U ≤ primS eb bs β m)
    (hU : DpInv β U)
    (hperm : ∀ σ : Equiv.Perm (Fin Ω), ∃ g : E ≃ₗ[ℂ] E, (∀ i, g (D.e i) = D.e (σ i)) ∧
      ∀ x ∈ U, ExteriorAlgebra.map (g : E →ₗ[ℂ] E) x ∈ U)
    (hflip : ∃ g : E ≃ₗ[ℂ] E, (∀ i, g (D.e i) = D.f i) ∧ ∀ x ∈ U, ExteriorAlgebra.map (g : E →ₗ[ℂ] E) x ∈ U)
    (hU0 : U ≠ ⊥) : D.fmon hm ∈ U := by
  obtain ⟨g, hg, hgU⟩ := hflip
  convert hgU _ (D.emon_mem hβ eb hN bs hd hm hUP hU hperm hU0) using 1
  rw [emon, ExteriorAlgebra.map_apply_ιMulti, fmon]
  congr 1; funext j
  simp only [Function.comp_apply, LinearEquiv.coe_coe, hg]

end Darboux

variable {Ω N : ℕ} (eb : Module.Basis (Fin N) ℂ E) (hN : N = 2 * Ω) (bs : Fin N → E)
  (hd : ∀ i j, β (bs i) (eb j) = if i = j then 1 else 0) (hn : Nondeg β)

include hβ hn hN hd in
/-- **`P_m` is irreducible under a subgroup `H` of `SpG β`** (`m ≤ Ω`) closed under inverses, containing maps that
permute the `eᵢ` of a Darboux basis `D` and one `eᵢ ↦ fᵢ`, and whose invariant subspaces are invariant under every
`D_{u,w}`: an `H`-invariant subspace of `P_m` is `0` or `P_m`. -/
theorem irr_primS_of (D : Darboux β Ω) {H : Set (E ≃ₗ[ℂ] E)} (hH : ∀ g ∈ H, g ∈ SpG β)
    (hHs : ∀ g ∈ H, g.symm ∈ H) (hperm : ∀ σ : Equiv.Perm (Fin Ω), ∃ g ∈ H, ∀ i, g (D.e i) = D.e (σ i))
    (hflip : ∃ g ∈ H, ∀ i, g (D.e i) = D.f i)
    (hLie : ∀ U : Submodule ℂ (ExteriorAlgebra ℂ E),
      (∀ g ∈ H, ∀ x ∈ U, ExteriorAlgebra.map (g : E →ₗ[ℂ] E) x ∈ U) → DpInv β U)
    {m : ℕ} (hm : m ≤ Ω) {U : Submodule ℂ (ExteriorAlgebra ℂ E)} (hUP : U ≤ primS eb bs β m)
    (hU : ∀ g ∈ H, ∀ x ∈ U, ExteriorAlgebra.map (g : E →ₗ[ℂ] E) x ∈ U) : U = ⊥ ∨ U = primS eb bs β m := by
  by_cases hU0 : U = ⊥
  · exact Or.inl hU0
  right
  have hperm' : ∀ (V : Submodule ℂ (ExteriorAlgebra ℂ E)),
      (∀ g ∈ H, ∀ x ∈ V, ExteriorAlgebra.map (g : E →ₗ[ℂ] E) x ∈ V) → ∀ σ : Equiv.Perm (Fin Ω),
      ∃ g : E ≃ₗ[ℂ] E, (∀ i, g (D.e i) = D.e (σ i)) ∧ ∀ x ∈ V, ExteriorAlgebra.map (g : E →ₗ[ℂ] E) x ∈ V :=
    fun V hV σ => by obtain ⟨g, hg, hge⟩ := hperm σ; exact ⟨g, hge, hV g hg⟩
  have := finExt eb bs hβ hn hd hN
  have hPm : primS eb bs β m ≤ ⋀[ℂ]^m E := fun x hx => ((mem_primS eb bs).mp hx).1
  let Φ : primS eb bs β m →ₗ[ℂ] (U →ₗ[ℂ] ℂ) :=
    ((extForm β m).compl₁₂ (Submodule.inclusion (hUP.trans hPm)) (Submodule.inclusion hPm)).flip
  have hK : LinearMap.ker Φ = ⊥ := by
    by_contra hK
    set W := (LinearMap.ker Φ).map (primS eb bs β m).subtype
    have hW0 : W ≠ ⊥ := by
      obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
      exact (Submodule.ne_bot_iff W).mpr ⟨x, ⟨x, hx, rfl⟩, fun h => hx0 (Subtype.ext h)⟩
    have hW : ∀ g ∈ H, ∀ x ∈ W, ExteriorAlgebra.map (g : E →ₗ[ℂ] E) x ∈ W := by
      rintro g hgH _ ⟨x, hx, rfl⟩
      have hg := hH g hgH
      refine ⟨mapPHom eb bs hβ hd m ⟨g, hg⟩ x, ?_, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker] at hx ⊢
      refine LinearMap.ext fun u => ?_
      set G : SpG β := ⟨g, hg⟩
      have hu' := hU _ (hHs g hgH) _ u.2
      have key : ExteriorAlgebra.map ((G : E ≃ₗ[ℂ] E) : E →ₗ[ℂ] E)
          (ExteriorAlgebra.map ((G⁻¹ : SpG β) : E ≃ₗ[ℂ] E).toLinearMap (u : ExteriorAlgebra ℂ E)) = u := by
        rw [← map_mul_apply, mul_inv_cancel, map_one_apply]
      have e1 : Submodule.inclusion (hUP.trans hPm) u = mapM g m (Submodule.inclusion (hUP.trans hPm) ⟨_, hu'⟩) :=
        Subtype.ext key.symm
      have e2 : Submodule.inclusion hPm (mapPHom eb bs hβ hd m G x) = mapM g m (Submodule.inclusion hPm x) :=
        Subtype.ext rfl
      have h1 := LinearMap.congr_fun hx ⟨_, hu'⟩
      simp only [Φ, LinearMap.flip_apply, LinearMap.compl₁₂_apply, LinearMap.zero_apply] at h1 ⊢
      rw [e1, e2, extForm_map g hg, h1]
    obtain ⟨x, hx, hxf⟩ := D.fmon_mem hβ eb hN bs hd hm (Submodule.map_subtype_le _ _) (hLie W hW) (hperm' W hW)
      (by obtain ⟨g, hg, hge⟩ := hflip; exact ⟨g, hge, hW g hg⟩) hW0
    have he := D.emon_mem hβ eb hN bs hd hm hUP (hLie U hU) (hperm' U hU) hU0
    have h1 := LinearMap.congr_fun (LinearMap.mem_ker.mp hx) ⟨_, he⟩
    simp only [Φ, LinearMap.flip_apply, LinearMap.compl₁₂_apply, LinearMap.zero_apply] at h1
    rw [show Submodule.inclusion (hUP.trans hPm) ⟨_, he⟩ = exteriorPower.ιMulti ℂ m (D.e ∘ Fin.castLE hm) from
        Subtype.ext (by rw [exteriorPower.ιMulti_apply_coe]; rfl),
      show Submodule.inclusion hPm x = exteriorPower.ιMulti ℂ m (D.f ∘ Fin.castLE hm) from
        Subtype.ext (by rw [exteriorPower.ιMulti_apply_coe]; exact hxf), D.pair_ef hm] at h1
    exact one_ne_zero h1
  have h := LinearMap.finrank_range_add_finrank_ker Φ
  rw [hK, finrank_bot, add_zero] at h
  have h2 : Module.finrank ℂ (LinearMap.range Φ) ≤ Module.finrank ℂ U :=
    (Submodule.finrank_le _).trans Subspace.dual_finrank_eq.le
  exact Submodule.eq_of_le_of_finrank_le hUP (by rw [← h]; exact h2)

include hβ hn hN hd in
/-- **`P_m` is irreducible under `SpG β`** for `m ≤ Ω`: an invariant subspace is `0` or `P_m`. -/
theorem irr_primS {m : ℕ} (hm : m ≤ Ω) {U : Submodule ℂ (ExteriorAlgebra ℂ E)} (hUP : U ≤ primS eb bs β m)
    (hU : SpInv β U) : U = ⊥ ∨ U = primS eb bs β m := by
  obtain ⟨D⟩ := exists_darboux_of eb hβ hn hN
  have : FiniteDimensional ℂ E := Module.Finite.of_basis eb
  have hdim : Module.finrank ℂ E = 2 * Ω := by rw [Module.finrank_eq_card_basis eb, Fintype.card_fin, hN]
  exact irr_primS_of hβ eb hN bs hd hn D (H := (SpG β : Set (E ≃ₗ[ℂ] E))) (fun _ h => h)
    (fun g hg => ((⟨g, hg⟩ : SpG β)⁻¹).2)
    (fun σ => ⟨_, D.equivTo_mem hβ hdim (D.perm σ), D.equivTo_e hβ hdim (D.perm σ)⟩)
    ⟨_, D.equivTo_mem hβ hdim (D.flip hβ), D.equivTo_e hβ hdim (D.flip hβ)⟩
    (fun _ hV => dpInv_of_sp hβ hV) hm hUP hU

include hβ hn hN hd in
/-- **`P_m` and `P_m'` are not isomorphic under `H`** for `m ≠ m'`, `H` as in `irr_primS_of`: a linear map
`φ : P_m → P_m'` that commutes with `H` and with every `D_{u,w}` is zero. -/
theorem hom_primS_eq_zero_of (D : Darboux β Ω) {H : Set (E ≃ₗ[ℂ] E)} (hH : ∀ g ∈ H, g ∈ SpG β)
    (hHs : ∀ g ∈ H, g.symm ∈ H) (hperm : ∀ σ : Equiv.Perm (Fin Ω), ∃ g ∈ H, ∀ i, g (D.e i) = D.e (σ i))
    (hflip : ∃ g ∈ H, ∀ i, g (D.e i) = D.f i)
    (hLie : ∀ U : Submodule ℂ (ExteriorAlgebra ℂ E),
      (∀ g ∈ H, ∀ x ∈ U, ExteriorAlgebra.map (g : E →ₗ[ℂ] E) x ∈ U) → DpInv β U)
    {m m' : ℕ} (hm : m ≤ Ω) (hm' : m' ≤ Ω) (hmm : m ≠ m') (φ : primS eb bs β m →ₗ[ℂ] primS eb bs β m')
    (hφ : ∀ g ∈ H, ∀ x y : primS eb bs β m, (y : ExteriorAlgebra ℂ E) = ExteriorAlgebra.map (g : E →ₗ[ℂ] E) x →
      (φ y : ExteriorAlgebra ℂ E) = ExteriorAlgebra.map (g : E →ₗ[ℂ] E) (φ x))
    (hcomm : ∀ (u w : E) (x y : primS eb bs β m), (y : ExteriorAlgebra ℂ E) = dpair β u w x →
      (φ y : ExteriorAlgebra ℂ E) = dpair β u w (φ x)) : φ = 0 := by
  have hP : ∀ k, SpInv β (primS eb bs β k) := fun k g hg x hx => (mapP eb bs hβ hd g hg k ⟨x, hx⟩).2
  have hcommP : ∀ (u w : E) (x : primS eb bs β m),
      (φ ⟨dpair β u w x, dpair_mem hβ (hP m) u w x.2⟩ : ExteriorAlgebra ℂ E) = dpair β u w (φ x) :=
    fun u w x => hcomm u w x _ rfl
  set e0 : primS eb bs β m := ⟨D.emon hm, D.emon_primS hβ eb hN bs hd hm⟩
  have hX : ∀ i j, dpair β (D.e i) (D.e j) (φ e0) = 0 := fun i j => by
    have e : (⟨dpair β (D.e i) (D.e j) e0, dpair_mem hβ (hP m) _ _ e0.2⟩ : primS eb bs β m) = 0 :=
      Subtype.ext (by simp [e0, dpair_apply, D.emon_iwe])
    have h := hcommP (D.e i) (D.e j) e0
    rw [e, map_zero, Submodule.coe_zero] at h
    exact h.symm
  have hyf := D.noF_primS hβ eb hN bs hd hm' (φ e0).2 hX
  have hym := ((mem_primS eb bs).mp (φ e0).2).1
  have hsum : (-((m : ℂ) • e0) : primS eb bs β m) =
      ∑ i, ⟨dpair β (D.e i) (D.f i) e0, dpair_mem hβ (hP m) _ _ e0.2⟩ := Subtype.ext (by
    rw [Submodule.coe_sum, D.sum_dpair hβ eb hN (((mem_primS eb bs).mp e0.2).1) (D.emon_iwe hm)]
    rfl)
  have key := congrArg Subtype.val (congrArg φ hsum)
  rw [map_neg, map_smul, Submodule.coe_neg, Submodule.coe_smul, map_sum, Submodule.coe_sum] at key
  simp only [hcommP] at key
  rw [D.sum_dpair hβ eb hN hym hyf, neg_inj, ← sub_eq_zero, ← sub_smul] at key
  have hy0 : φ e0 = 0 := Subtype.ext ((smul_eq_zero.mp key).resolve_left
    (sub_ne_zero.mpr (by exact_mod_cast hmm)))
  have hK : ∀ g ∈ H, ∀ x ∈ (LinearMap.ker φ).map (primS eb bs β m).subtype,
      ExteriorAlgebra.map (g : E →ₗ[ℂ] E) x ∈ (LinearMap.ker φ).map (primS eb bs β m).subtype := by
    rintro g hg _ ⟨x, hx, rfl⟩
    refine ⟨⟨_, hP m g (hH g hg) x x.2⟩, ?_, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker] at hx ⊢
    refine Subtype.ext ?_
    rw [hφ g hg x _ rfl, hx]
    simp
  rcases irr_primS_of hβ eb hN bs hd hn D hH hHs hperm hflip hLie hm (Submodule.map_subtype_le _ _) hK with h | h
  · have he : (e0 : ExteriorAlgebra ℂ E) ∈ (LinearMap.ker φ).map (primS eb bs β m).subtype := ⟨e0, hy0, rfl⟩
    rw [h] at he
    exact absurd ((Submodule.mem_bot ℂ).mp he) (D.emon_ne_zero hm)
  · refine LinearMap.ext fun x => ?_
    have hx : (x : ExteriorAlgebra ℂ E) ∈ (LinearMap.ker φ).map (primS eb bs β m).subtype := by rw [h]; exact x.2
    obtain ⟨x', hx', hxx⟩ := hx
    rw [← Subtype.ext hxx]
    exact hx'

include hβ hn hN hd in
/-- **`P_m` and `P_m'` are not isomorphic for `m ≠ m'`**: every `SpG β`-intertwiner `P_m → P_m'` is zero. -/
theorem hom_primS_eq_zero {m m' : ℕ} (hm : m ≤ Ω) (hm' : m' ≤ Ω) (hmm : m ≠ m')
    (φ : primS eb bs β m →ₗ[ℂ] primS eb bs β m')
    (hφ : ∀ g : SpG β, φ ∘ₗ mapPHom eb bs hβ hd m g = mapPHom eb bs hβ hd m' g ∘ₗ φ) : φ = 0 := by
  obtain ⟨D⟩ := exists_darboux_of eb hβ hn hN
  have : FiniteDimensional ℂ E := Module.Finite.of_basis eb
  have hdim : Module.finrank ℂ E = 2 * Ω := by rw [Module.finrank_eq_card_basis eb, Fintype.card_fin, hN]
  have hP : ∀ k, SpInv β (primS eb bs β k) := fun k g hg x hx => (mapP eb bs hβ hd g hg k ⟨x, hx⟩).2
  have hG : ∀ (g : SpG β) (x y : primS eb bs β m), (y : ExteriorAlgebra ℂ E) =
      ExteriorAlgebra.map ((g : E ≃ₗ[ℂ] E) : E →ₗ[ℂ] E) x →
      (φ y : ExteriorAlgebra ℂ E) = ExteriorAlgebra.map ((g : E ≃ₗ[ℂ] E) : E →ₗ[ℂ] E) (φ x) := fun g x y hy => by
    have e : y = mapPHom eb bs hβ hd m g x := Subtype.ext hy
    have h := congrArg Subtype.val (LinearMap.congr_fun (hφ g) x)
    simp only [LinearMap.comp_apply] at h
    rw [e, h]
    rfl
  have hcomm : ∀ (v : E) (x : primS eb bs β m) (hx : dv β v x ∈ primS eb bs β m),
      (φ ⟨dv β v x, hx⟩ : ExteriorAlgebra ℂ E) = dv β v (φ x) := fun v x hx => by
    set G : SpG β := ⟨transv hβ v, transv_mem hβ v⟩
    have h := congrArg Subtype.val (LinearMap.congr_fun (hφ G) x)
    have e : (⟨dv β v x, hx⟩ : primS eb bs β m) = mapPHom eb bs hβ hd m G x - x :=
      Subtype.ext (by change dv β v (x : ExteriorAlgebra ℂ E) = _; rw [Submodule.coe_sub, dv_eq hβ]; rfl)
    rw [e, map_sub, Submodule.coe_sub]
    simp only [LinearMap.comp_apply] at h
    rw [h, dv_eq hβ]
    rfl
  refine hom_primS_eq_zero_of hβ eb hN bs hd hn D (H := (SpG β : Set (E ≃ₗ[ℂ] E))) (fun _ h => h)
    (fun g hg => ((⟨g, hg⟩ : SpG β)⁻¹).2)
    (fun σ => ⟨_, D.equivTo_mem hβ hdim (D.perm σ), D.equivTo_e hβ hdim (D.perm σ)⟩)
    ⟨_, D.equivTo_mem hβ hdim (D.flip hβ), D.equivTo_e hβ hdim (D.flip hβ)⟩
    (fun _ hV => dpInv_of_sp hβ hV) hm hm' hmm φ (fun g hg x y hy => hG ⟨g, hg⟩ x y hy) (fun u w x y hy => ?_)
  have e : y = ⟨dv β (u + w) x, dv_mem hβ (hP m) _ x.2⟩ - ⟨dv β u x, dv_mem hβ (hP m) _ x.2⟩ -
      ⟨dv β w x, dv_mem hβ (hP m) _ x.2⟩ := Subtype.ext (by rw [hy]; simp [dpair])
  rw [e, map_sub, map_sub, Submodule.coe_sub, Submodule.coe_sub, hcomm, hcomm, hcomm]
  simp [dpair]

end SpIrr

end Corep
