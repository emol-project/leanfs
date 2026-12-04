import LeanFS.G2Sym3

/-!
# Schur's lemma for the 27s and the 77 (stage 244, step C4c-9)

Over `ℚ`, an irreducible module can have a commutant larger than `ℚ` (a division algebra). For the 27s and the
77 of `G₂` it is `ℚ`: each is spanned by `so(3)`-strings on which `H = L₊·L₋· + L_z·L_z·` has distinct
eigenvalues, so an equivariant map sends the top `v_0` to a multiple `c v_0` (`eig_line`), and the kernel of
`f - c` is a nonzero `g₂`-stable subspace, hence everything (`eq_zero_of_irr`).

* **`schur_W27`**, **`schur_W27s`**, **`schur_W77`**: a `g₂`-equivariant linear map of `(⋀³V₇)₂₇`, of
  `Sym²₀V₇` and of `Sym³₀V₇` into itself is a scalar there.
* **`hom27_line`**: a `g₂`-equivariant map `Sym²₀V₇ → (⋀³V₇)₂₇` is a multiple of `F(S) = (B S)·φ` of `G2Iso27`, so
  the isomorphism of the two 27s is unique up to a factor.

No new numbers: the tops and the eigenvalues are those of `G2Irr27`, `G2Sym2`, `G2Sym3` (`hv 0 = hvS 0 = 36`).
The commutants are checked numerically in `checks/check_schur.py`.
-/

namespace G2Phi

open Submodule Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

section General

variable {M N : Type*} [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]

/-- **A simple eigenvalue**: in the span of independent eigenvectors `v_k` of `H` with distinct eigenvalues,
an eigenvector of eigenvalue `h_j` is a multiple of `v_j`. -/
theorem eig_line {n : ℕ} {H : M →ₗ[ℚ] M} {v : Fin n → M} {h : Fin n → ℚ} (hinj : Function.Injective h)
    (hv : ∀ k, H (v k) = h k • v k) (hli : LinearIndependent ℚ v) {x : M}
    (hx : x ∈ span ℚ (Set.range v)) (j : Fin n) (hH : H x = h j • x) : ∃ c : ℚ, x = c • v j := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hx
  refine ⟨a j, ?_⟩
  have e : ∑ k, (a k * (h k - h j)) • v k = 0 := by
    rw [← sub_eq_zero.mpr hH, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, hv, smul_smul, smul_smul, ← sub_smul]
    congr 1
    ring
  have hz := Fintype.linearIndependent_iff.mp hli _ e
  rw [Finset.sum_eq_single j]
  · intro k _ hk
    rcases mul_eq_zero.mp (hz k) with h0 | h0
    · rw [h0, zero_smul]
    · exact absurd (sub_eq_zero.mp h0) (hinj.ne hk)
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- **The kernel argument**: an equivariant map from an irreducible `W` that kills one nonzero vector of `W`
kills `W`. -/
theorem eq_zero_of_irr {ι : Type*} (P : ι → Prop) (actM : ι → M →ₗ[ℚ] M) (actN : ι → N →ₗ[ℚ] N)
    {W : Submodule ℚ M}
    (hirr : ∀ U : Submodule ℚ M, U ≤ W → (∀ X, P X → ∀ x ∈ U, actM X x ∈ U) → U = ⊥ ∨ U = W)
    (hst : ∀ X, P X → ∀ x ∈ W, actM X x ∈ W)
    {h : M →ₗ[ℚ] N} (hh : ∀ X, P X → ∀ x ∈ W, h (actM X x) = actN X (h x))
    {v : M} (hv : v ∈ W) (hv0 : v ≠ 0) (h0 : h v = 0) : ∀ x ∈ W, h x = 0 := by
  have hs : ∀ X, P X → ∀ x ∈ W ⊓ LinearMap.ker h, actM X x ∈ W ⊓ LinearMap.ker h :=
    fun X hX x hx => ⟨hst X hX x hx.1, LinearMap.mem_ker.mpr (by
      rw [hh X hX x hx.1, LinearMap.mem_ker.mp hx.2, map_zero])⟩
  rcases hirr _ inf_le_left hs with hb | hb
  · have : v ∈ W ⊓ LinearMap.ker h := ⟨hv, LinearMap.mem_ker.mpr h0⟩
    rw [hb, Submodule.mem_bot] at this
    exact absurd this hv0
  · intro x hx
    have : x ∈ W ⊓ LinearMap.ker h := by rw [hb]; exact hx
    exact LinearMap.mem_ker.mp this.2

end General

/-! ### The 27 of `⋀³V₇` -/

lemma HL_comm {f : T3 →ₗ[ℚ] T3} (hf : ∀ X ∈ g2, ∀ T ∈ W27, f (actQ X T) = actQ X (f T)) {T : T3}
    (hT : T ∈ W27) : HL (f T) = f (HL T) := by
  have c1 : ∀ i, ∀ T ∈ W27, actQ (bQ (bsel i)) (f T) = f (actQ (bQ (bsel i)) T) :=
    fun i T hT => (hf _ (bQ_mem _) T hT).symm
  rw [HL_apply, HL_apply, c1 1 _ hT, c1 0 _ (W27_stable (bQ_mem _) hT), c1 2 _ hT,
    c1 2 _ (W27_stable (bQ_mem _) hT), map_add]

/-- **Schur's lemma for the 27 of `⋀³V₇`.** -/
theorem schur_W27 {f : T3 →ₗ[ℚ] T3} (hfW : ∀ T ∈ W27, f T ∈ W27)
    (hf : ∀ X ∈ g2, ∀ T ∈ W27, f (actQ X T) = actQ X (f T)) : ∃ c : ℚ, ∀ T ∈ W27, f T = c • T := by
  have hH : HL (f (vQ 0)) = (hv 0 : ℚ) • f (vQ 0) := by
    rw [HL_comm hf (vQ_mem 0), HL_vQ, map_smul]
  obtain ⟨c, hc⟩ := eig_line hv_inj' HL_vQ vQ_li (by rw [span_vQ]; exact hfW _ (vQ_mem 0)) 0 hH
  refine ⟨c, fun T hT => sub_eq_zero.mp ?_⟩
  have := eq_zero_of_irr (fun X => X ∈ g2) actL actL (W := W27) (fun U hU hs => W27_irr hU hs)
    (fun X hX T hT => W27_stable hX hT) (h := f - c • LinearMap.id)
    (fun X hX T hT => by
      show f (actQ X T) - c • actQ X T = actL X (f T - c • T)
      rw [map_sub, map_smul, hf X hX T hT]
      rfl)
    (vQ_mem 0) (vQ_li.ne_zero 0) (by simp [hc]) T hT
  simpa using this

/-! ### The 27 of `Sym²V₇` -/

lemma HS_comm {f : M7 →ₗ[ℚ] M7} (hf : ∀ X ∈ g2, ∀ S ∈ W27s, f (actS X S) = actS X (f S)) {S : M7}
    (hS : S ∈ W27s) : HS (f S) = f (HS S) := by
  have c1 : ∀ X ∈ g2, ∀ S ∈ W27s, actS X (f S) = f (actS X S) := fun X hX S hS => (hf X hX S hS).symm
  have hp : q Lp ∈ g2 := bQ_mem (Sum.inl 0)
  have hm : q Lm ∈ g2 := bQ_mem (Sum.inl 1)
  have hz : q Lz ∈ g2 := bQ_mem (Sum.inl 2)
  rw [HS_apply, HS_apply, c1 _ hm _ hS, c1 _ hp _ (W27s_stable hm hS), c1 _ hz _ hS,
    c1 _ hz _ (W27s_stable hz hS), map_add]

/-- **Schur's lemma for the traceless symmetric matrices.** -/
theorem schur_W27s {f : M7 →ₗ[ℚ] M7} (hfW : ∀ S ∈ W27s, f S ∈ W27s)
    (hf : ∀ X ∈ g2, ∀ S ∈ W27s, f (actS X S) = actS X (f S)) : ∃ c : ℚ, ∀ S ∈ W27s, f S = c • S := by
  have hH : HS (f (vS 0)) = (hvS 0 : ℚ) • f (vS 0) := by
    rw [HS_comm hf (vS_mem 0), HS_vS, map_smul]
  obtain ⟨c, hc⟩ := eig_line hvS_inj27 HS_vS vS_li (by rw [span_vS]; exact hfW _ (vS_mem 0)) 0 hH
  refine ⟨c, fun S hS => sub_eq_zero.mp ?_⟩
  have := eq_zero_of_irr (fun X => X ∈ g2) actS actS (W := W27s) (fun U hU hs => W27s_irr hU hs)
    (fun X hX S hS => W27s_stable hX hS) (h := f - c • LinearMap.id)
    (fun X hX S hS => by simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub,
      map_smul, hf X hX S hS])
    (vS_mem 0) (vS_li.ne_zero 0) (by simp [hc]) S hS
  simpa using this

/-! ### The 77 of `Sym³V₇` -/

lemma HL3_apply (T : T3) : HL3 T = actQ (q Lp) (actQ (q Lm) T) + actQ (q Lz) (actQ (q Lz) T) := rfl

lemma HL3_comm {f : T3 →ₗ[ℚ] T3} (hf : ∀ X ∈ g2, ∀ T ∈ W77, f (actQ X T) = actQ X (f T)) {T : T3}
    (hT : T ∈ W77) : HL3 (f T) = f (HL3 T) := by
  have c1 : ∀ X ∈ g2, ∀ T ∈ W77, actQ X (f T) = f (actQ X T) := fun X hX T hT => (hf X hX T hT).symm
  have hp : q Lp ∈ g2 := bQ_mem (Sum.inl 0)
  have hm : q Lm ∈ g2 := bQ_mem (Sum.inl 1)
  have hz : q Lz ∈ g2 := bQ_mem (Sum.inl 2)
  rw [HL3_apply, HL3_apply, c1 _ hm _ hT, c1 _ hp _ (W77_stable hm hT), c1 _ hz _ hT,
    c1 _ hz _ (W77_stable hz hT), map_add]

/-- **Schur's lemma for the 77.** -/
theorem schur_W77 {f : T3 →ₗ[ℚ] T3} (hfW : ∀ T ∈ W77, f T ∈ W77)
    (hf : ∀ X ∈ g2, ∀ T ∈ W77, f (actQ X T) = actQ X (f T)) : ∃ c : ℚ, ∀ T ∈ W77, f T = c • T := by
  have hH : HL3 (f (vT 0)) = (hv3 0 : ℚ) • f (vT 0) := by
    rw [HL3_comm hf (vT_mem 0), HL3_vT, map_smul]
  obtain ⟨c, hc⟩ := eig_line hv3_inj' HL3_vT vT_li (by rw [span_vT]; exact hfW _ (vT_mem 0)) 0 hH
  refine ⟨c, fun T hT => sub_eq_zero.mp ?_⟩
  have := eq_zero_of_irr (fun X => X ∈ g2) actL actL (W := W77) (fun U hU hs => W77_irr hU hs)
    (fun X hX T hT => W77_stable hX hT) (h := f - c • LinearMap.id)
    (fun X hX T hT => by
      show f (actQ X T) - c • actQ X T = actL X (f T - c • T)
      rw [map_sub, map_smul, hf X hX T hT]
      rfl)
    (vT_mem 0) (vT_li.ne_zero 0) (by simp [hc]) T hT
  simpa using this

/-! ### Maps from one 27 to the other -/

/-- An equivariant `Sym²₀V₇ → (⋀³V₇)₂₇` sends the top `v_0` of `G2Sym2` to a multiple of the top of
`G2Irr27` (both have `H`-eigenvalue 36). -/
lemma hom_top {F : M7 →ₗ[ℚ] T3} (hFW : ∀ S ∈ W27s, F S ∈ W27)
    (hF : ∀ X ∈ g2, ∀ S ∈ W27s, F (actS X S) = actQ X (F S)) : ∃ c : ℚ, F (vS 0) = c • vQ 0 := by
  have c1 : ∀ X ∈ g2, ∀ S ∈ W27s, actQ X (F S) = F (actS X S) := fun X hX S hS => (hF X hX S hS).symm
  have hp : q Lp ∈ g2 := bQ_mem (Sum.inl 0)
  have hm : q Lm ∈ g2 := bQ_mem (Sum.inl 1)
  have hz : q Lz ∈ g2 := bQ_mem (Sum.inl 2)
  have e36 : (hvS 0 : ℚ) = (hv 0 : ℚ) := by norm_num [hvS, hv]
  have hH : HL (F (vS 0)) = (hv 0 : ℚ) • F (vS 0) := by
    have h0 := vS_mem 0
    show actQ (q Lp) (actQ (q Lm) (F (vS 0))) + actQ (q Lz) (actQ (q Lz) (F (vS 0))) = _
    rw [c1 _ hm _ h0, c1 _ hp _ (W27s_stable hm h0), c1 _ hz _ h0, c1 _ hz _ (W27s_stable hz h0), ← map_add,
      ← HS_apply, HS_vS, map_smul, e36]
  exact eig_line hv_inj' HL_vQ vQ_li (by rw [span_vQ]; exact hFW _ (vS_mem 0)) 0 hH

/-- **The `g₂`-maps `Sym²₀V₇ → (⋀³V₇)₂₇` are the multiples of `F(S) = (B S)·φ`.** -/
theorem hom27_line {F : M7 →ₗ[ℚ] T3} (hFW : ∀ S ∈ W27s, F S ∈ W27)
    (hF : ∀ X ∈ g2, ∀ S ∈ W27s, F (actS X S) = actQ X (F S)) : ∃ c : ℚ, ∀ S ∈ W27s, F S = c • FL S := by
  obtain ⟨a, ha⟩ := hom_top hFW hF
  obtain ⟨d, hd⟩ := hom_top (fun S hS => FL_W27 hS) (fun X hX S hS => (FL_equiv hX S).symm)
  have hd0 : d ≠ 0 := by
    rintro rfl
    have : vS 0 ∈ W27s ⊓ LinearMap.ker FL := ⟨vS_mem 0, LinearMap.mem_ker.mpr (by rw [hd, zero_smul])⟩
    rw [FL_inj, Submodule.mem_bot] at this
    exact vS_li.ne_zero 0 this
  refine ⟨a / d, fun S hS => sub_eq_zero.mp ?_⟩
  have := eq_zero_of_irr (fun X => X ∈ g2) actS actL (W := W27s) (fun U hU hs => W27s_irr hU hs)
    (fun X hX S hS => W27s_stable hX hS) (h := F - (a / d) • FL)
    (fun X hX S hS => by
      show F (actS X S) - (a / d) • FL (actS X S) = actL X (F S - (a / d) • FL S)
      rw [map_sub, map_smul, hF X hX S hS, ← FL_equiv hX S]
      rfl)
    (vS_mem 0) (vS_li.ne_zero 0)
    (by rw [LinearMap.sub_apply, LinearMap.smul_apply, ha, hd, smul_smul, div_mul_cancel₀ a hd0, sub_self])
    S hS
  simpa using this

end G2Phi
