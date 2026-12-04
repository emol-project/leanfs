import LeanFS.G2Phi
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# `g₂ = l = 1 ⊕ l = 5` as an `so(3)`-module (stage 231, step C4a of `notes/PLAN_fshell_20261203.md`)

In the basis of `G2Phi` (`e_a = L₋ᵃ e₃`, integer `L±`, `L_z`, `φ`), the adjoint action of the `l = 3` `so(3)` splits
`g₂ = Stab(φ)` into the `so(3)` itself (`l = 1`) and an `l = 5` part, as Racah's `g₂ = span(V¹, V⁵)`:

* `Yv k` (`k = 0, …, 10`): an integer highest-weight vector `Y₀ = e₀₅ + e₁₆` of weight `5` and its lowerings
  `Y_{k+1} = [L₋, Y_k]`; they fix `φ` (`Y_phi`), `[L₊, Y₀] = 0`, `[L₋, Y₁₀] = 0`, `[L_z, Y_k] = (5 - k) Y_k`,
  `[L₊, Y_{k+1}] = (k + 1)(10 - k) Y_k` (`Y_top`, `Y_bot`, `Y_z`, `Y_up`); the doubled Casimir
  `2 ad L_z² + ad L₊ ad L₋ + ad L₋ ad L₊` is `60 = 2·5·6` on them and `4 = 2·1·2` on `L±`, `L_z` (`cas_Y`, `cas_L`).
* **`g2_eq_sup`**, **`disjoint_V1_V5`**: `g₂ = V₁ ⊕ V₅` with `V₁ = span(L₊, L₋, L_z)`, `V₅ = span(Y_k)`, of
  dimensions `3` and `11` (`finrank_V1`, `finrank_V5`); the 14 matrices are linearly independent (`bQ_li`: their
  coordinates at the entries `fr` of `G2Phi` have the integer inverse `NcF / 84`).
* **`V1_eq_so3`**: `V₁` is the `so(3)` of `G2Phi` (`lieSpan` of `L±`, `L_z`).
* **`mem_V1_iff`**, **`mem_V5_iff`**: `V₁` and `V₅` are the eigenspaces of the Casimir in `g₂` with the eigenvalues
  `2` and `30` (`l(l + 1)` for `l = 1, 5`; here doubled).
* **`ad_V5`**: `V₅` is stable under `ad L₊`, `ad L₋`, `ad L_z`.

The integer facts are `decide +kernel`; numbers from `checks/check_g2dec.py --lean`.
-/

namespace G2Phi

open Matrix

/-! ### Integer data -/

/-- The commutator of integer matrices. -/
def adZ (X Y : Matrix (Fin 7) (Fin 7) ℤ) : Matrix (Fin 7) (Fin 7) ℤ := X * Y - Y * X

/-- The doubled Casimir `2 ad L_z² + ad L₊ ad L₋ + ad L₋ ad L₊` (eigenvalue `2 l(l + 1)`). -/
def casZ (X : Matrix (Fin 7) (Fin 7) ℤ) : Matrix (Fin 7) (Fin 7) ℤ :=
  2 • adZ Lz (adZ Lz X) + adZ Lp (adZ Lm X) + adZ Lm (adZ Lp X)

/-- `L₊`, `L₋`, `L_z`. -/
def Lv : Fin 3 → Matrix (Fin 7) (Fin 7) ℤ := ![Lp, Lm, Lz]

/-- **The `l = 5` part of `g₂`**: `Y₀ = e₀₅ + e₁₆` and `Y_{k+1} = [L₋, Y_k]`. -/
def Yv : Fin 11 → Matrix (Fin 7) (Fin 7) ℤ := ![
  !![0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0],
  !![0, 0, 0, 0, (-1), 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0],
  !![0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, (-1), 0, 0; 0, 0, 0, 0, 0, (-1), 0; 0, 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0],
  !![0, 0, (-1), 0, 0, 0, 0; 0, 0, 0, 2, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, (-2), 0; 0, 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0],
  !![0, 1, 0, 0, 0, 0, 0; 0, 0, (-3), 0, 0, 0, 0; 0, 0, 0, 2, 0, 0, 0; 0, 0, 0, 0, 2, 0, 0; 0, 0, 0, 0, 0, (-3), 0; 0, 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 0, 0, 0],
  !![(-1), 0, 0, 0, 0, 0, 0; 0, 4, 0, 0, 0, 0, 0; 0, 0, (-5), 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 5, 0, 0; 0, 0, 0, 0, 0, (-4), 0; 0, 0, 0, 0, 0, 0, 1],
  !![0, 0, 0, 0, 0, 0, 0; (-5), 0, 0, 0, 0, 0, 0; 0, 9, 0, 0, 0, 0, 0; 0, 0, (-5), 0, 0, 0, 0; 0, 0, 0, (-5), 0, 0, 0; 0, 0, 0, 0, 9, 0, 0; 0, 0, 0, 0, 0, (-5), 0],
  !![0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; (-14), 0, 0, 0, 0, 0, 0; 0, 14, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, (-14), 0, 0, 0; 0, 0, 0, 0, 14, 0, 0],
  !![0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; (-28), 0, 0, 0, 0, 0, 0; 0, 14, 0, 0, 0, 0, 0; 0, 0, 14, 0, 0, 0, 0; 0, 0, 0, (-28), 0, 0, 0],
  !![0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; (-42), 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 42, 0, 0, 0, 0],
  !![0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; (-42), 0, 0, 0, 0, 0, 0; 0, (-42), 0, 0, 0, 0, 0]]

/-- The coordinates of `L±`, `L_z`, `Y_k` at the entries `fr`, inverted up to the factor `84`. -/
def NcF : Matrix (Fin 14) (Fin 14) ℤ := !![0, 0, 0, 84, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 84, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 84, 0, 0, 0, 0, 0, 0, 0, 0;
  3, 0, 0, 0, 0, 0, 0, (-18), 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 84, 0, 0, 0, 0, 0, 0, 0;
  0, 30, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0;
  0, 0, (-6), 0, 0, 0, 0, 0, (-18), 0, 0, 0, 0, 0;
  9, 0, 0, 0, 0, 0, 0, 30, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-2);
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-3), 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0;
  0, 54, 0, 0, 0, 0, 0, 0, 0, (-6), 0, 0, 0, 0;
  0, 0, (-24), 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0]

theorem Y_phi : ∀ k i j l, actZ (Yv k) phi i j l = 0 := by decide +kernel

theorem Y_top : adZ Lp (Yv 0) = 0 := by decide +kernel

theorem Y_bot : adZ Lm (Yv 10) = 0 := by decide +kernel

theorem Y_low : ∀ k : Fin 10, adZ Lm (Yv k.castSucc) = Yv k.succ := by decide +kernel

theorem Y_z : ∀ k : Fin 11, adZ Lz (Yv k) = (5 - (k : ℤ)) • Yv k := by decide +kernel

theorem Y_up : ∀ k : Fin 10, adZ Lp (Yv k.succ) = (((k : ℤ) + 1) * (10 - k)) • Yv k.castSucc := by decide +kernel

/-- **The Casimir on the `l = 5` part**: `2 · 5 · 6 = 60`. -/
theorem cas_Y : ∀ k, casZ (Yv k) = 60 • Yv k := by decide +kernel

/-- **The Casimir on `so(3)`**: `2 · 1 · 2 = 4`. -/
theorem cas_L : ∀ k, casZ (Lv k) = 4 • Lv k := by decide +kernel

/-- The structure constants of `so(3)` in the basis `L₊, L₋, L_z`. -/
def cbr : Fin 3 → Fin 3 → Fin 3 → ℤ :=
  ![![![0, 0, 0], ![0, 0, 2], ![-1, 0, 0]], ![![0, 0, -2], ![0, 0, 0], ![0, 1, 0]],
    ![![1, 0, 0], ![0, -1, 0], ![0, 0, 0]]]

theorem L_br : ∀ s t, adZ (Lv s) (Lv t) = cbr s t 0 • Lp + cbr s t 1 • Lm + cbr s t 2 • Lz := by decide +kernel

/-- The 14 integer matrices `L₊, L₋, L_z, Y₀, …, Y₁₀`. -/
def bZ : Fin 3 ⊕ Fin 11 → Matrix (Fin 7) (Fin 7) ℤ := Sum.elim Lv Yv

theorem bZ_inv : ∀ s s', ∑ t, bZ s (fr t).1 (fr t).2 * NcF t (finSumFinEquiv s') = if s = s' then 84 else 0 := by
  decide +kernel

/-! ### Over `ℚ` -/

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The 14 matrices over `ℚ`. -/
abbrev bQ (s : Fin 3 ⊕ Fin 11) : M7 := q (bZ s)

lemma q_adZ (X Y : Matrix (Fin 7) (Fin 7) ℤ) : q (adZ X Y) = q X * q Y - q Y * q X := by
  simp only [adZ, map_sub, map_mul]

lemma q_add (X Y : Matrix (Fin 7) (Fin 7) ℤ) : q (X + Y) = q X + q Y := map_add _ X Y

lemma q_smul (c : ℤ) (X : Matrix (Fin 7) (Fin 7) ℤ) : q (c • X) = (c : ℚ) • q X := by
  show (Int.castRingHom ℚ).mapMatrix (c • X) = _
  rw [map_zsmul, Int.cast_smul_eq_zsmul]

/-- **The 14 matrices are linearly independent.** -/
theorem bQ_li : LinearIndependent ℚ bQ := by
  rw [Fintype.linearIndependent_iff]
  intro g hg s'
  have he : ∀ t, ∑ s, g s * (bZ s (fr t).1 (fr t).2 : ℚ) = 0 := fun t => by
    have := congrFun (congrFun hg (fr t).1) (fr t).2
    simpa [Matrix.sum_apply, bQ, q, RingHom.mapMatrix_apply, Matrix.map_apply] using this
  have h84 : g s' * 84 = ∑ t, (∑ s, g s * (bZ s (fr t).1 (fr t).2 : ℚ)) * (NcF t (finSumFinEquiv s') : ℚ) := by
    simp only [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    have hs : ∀ s, ∑ t, (bZ s (fr t).1 (fr t).2 : ℚ) * (NcF t (finSumFinEquiv s') : ℚ) =
        if s = s' then 84 else 0 := fun s => by
      have := congrArg (Int.cast : ℤ → ℚ) (bZ_inv s s')
      push_cast at this
      rw [this]
    simp only [hs, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [he, zero_mul, Finset.sum_const_zero] at h84
  linarith

/-- `V₁ = span(L₊, L₋, L_z)`. -/
def V1 : Submodule ℚ M7 := Submodule.span ℚ (Set.range (bQ ∘ Sum.inl))

/-- `V₅ = span(Y₀, …, Y₁₀)`. -/
def V5 : Submodule ℚ M7 := Submodule.span ℚ (Set.range (bQ ∘ Sum.inr))

lemma bQ_mem (s : Fin 3 ⊕ Fin 11) : bQ s ∈ g2 := by
  intro i j k
  rw [actQ_q]
  rcases s with s | s
  · have := L_phi i j k
    fin_cases s <;> simp only [bZ, Lv, Sum.elim_inl] <;> exact_mod_cast (by tauto)
  · exact_mod_cast Y_phi s i j k

lemma span_bQ_le : Submodule.span ℚ (Set.range bQ) ≤ g2.toSubmodule :=
  Submodule.span_le.mpr (by rintro _ ⟨s, rfl⟩; exact bQ_mem s)

/-- **The 14 matrices span `g₂`.** -/
theorem span_bQ : Submodule.span ℚ (Set.range bQ) = g2.toSubmodule := by
  refine Submodule.eq_of_le_of_finrank_eq span_bQ_le ?_
  rw [finrank_span_eq_card bQ_li]
  have : Module.finrank ℚ g2.toSubmodule = 14 := finrank_g2
  rw [this]
  simp

/-- **`g₂ = V₁ + V₅`.** -/
theorem g2_eq_sup : g2.toSubmodule = V1 ⊔ V5 := by
  rw [← span_bQ, V1, V5, ← Submodule.span_union, ← Set.Sum.elim_range]
  congr 2
  ext s
  rcases s with s | s <;> rfl

/-- **`V₁ ∩ V₅ = 0`.** -/
theorem disjoint_V1_V5 : Disjoint V1 V5 := (linearIndependent_sum.mp bQ_li).2.2

theorem finrank_V1 : Module.finrank ℚ V1 = 3 := by
  rw [V1, finrank_span_eq_card (linearIndependent_sum.mp bQ_li).1]
  simp

theorem finrank_V5 : Module.finrank ℚ V5 = 11 := by
  rw [V5, finrank_span_eq_card (linearIndependent_sum.mp bQ_li).2.1]
  simp

/-! ### `V₁` is the `so(3)` -/

/-- The commutator as a bilinear map. -/
def brQ : M7 →ₗ[ℚ] M7 →ₗ[ℚ] M7 := LinearMap.mul ℚ M7 - (LinearMap.mul ℚ M7).flip

lemma brQ_apply (X Y : M7) : brQ X Y = X * Y - Y * X := rfl

lemma V1_bracket_gen : ∀ s t : Fin 3, q (Lv s) * q (Lv t) - q (Lv t) * q (Lv s) ∈ V1 := by
  have hm : ∀ s, q (Lv s) ∈ V1 := fun s => Submodule.subset_span ⟨s, rfl⟩
  intro s t
  rw [← q_adZ, L_br, q_add, q_add, q_smul, q_smul, q_smul]
  exact V1.add_mem (V1.add_mem (V1.smul_mem _ (hm 0)) (V1.smul_mem _ (hm 1))) (V1.smul_mem _ (hm 2))

/-- `V₁` is closed under the bracket. -/
lemma V1_lie {X Y : M7} (hX : X ∈ V1) (hY : Y ∈ V1) : X * Y - Y * X ∈ V1 := by
  have h : Submodule.map₂ brQ V1 V1 ≤ V1 := by
    rw [V1, Submodule.map₂_span_span, Submodule.span_le]
    rintro _ ⟨_, ⟨s, rfl⟩, _, ⟨t, rfl⟩, rfl⟩
    exact V1_bracket_gen s t
  exact h (Submodule.apply_mem_map₂ brQ hX hY)

/-- `V₁` as a Lie subalgebra. -/
def V1L : LieSubalgebra ℚ M7 :=
  { V1 with lie_mem' := fun hX hY => by rw [Ring.lie_def]; exact V1_lie hX hY }

/-- **`V₁` is the `so(3)` of `G2Phi`.** -/
theorem V1_eq_so3 : V1 = so3.toSubmodule := by
  refine le_antisymm ?_ ?_
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨s, rfl⟩
    refine LieSubalgebra.subset_lieSpan ?_
    fin_cases s <;> simp [bQ, bZ, Lv]
  · have : so3 ≤ V1L := LieSubalgebra.lieSpan_le.mpr (by
      rintro _ (rfl | rfl | rfl)
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨1, rfl⟩
      · exact Submodule.subset_span ⟨2, rfl⟩)
    exact this

/-! ### The Casimir -/

/-- `ad A` over `ℚ`. -/
def adQ (A : M7) : M7 →ₗ[ℚ] M7 := brQ A

/-- The doubled Casimir over `ℚ`. -/
def casQ : M7 →ₗ[ℚ] M7 :=
  2 • (adQ (q Lz) ∘ₗ adQ (q Lz)) + adQ (q Lp) ∘ₗ adQ (q Lm) + adQ (q Lm) ∘ₗ adQ (q Lp)

lemma casQ_q (X : Matrix (Fin 7) (Fin 7) ℤ) : casQ (q X) = q (casZ X) := by
  simp only [casQ, casZ, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, adQ, brQ_apply,
    map_add, ← q_adZ]
  rw [map_nsmul]

lemma casQ_bQ_l (s : Fin 3) : casQ (bQ (Sum.inl s)) = (4 : ℚ) • bQ (Sum.inl s) := by
  simp only [bQ, bZ, Sum.elim_inl, casQ_q, cas_L, map_nsmul]
  rw [ofNat_smul_eq_nsmul (R := ℚ)]

lemma casQ_bQ_r (k : Fin 11) : casQ (bQ (Sum.inr k)) = (60 : ℚ) • bQ (Sum.inr k) := by
  simp only [bQ, bZ, Sum.elim_inr, casQ_q, cas_Y, map_nsmul]
  rw [ofNat_smul_eq_nsmul (R := ℚ)]

lemma casQ_V1 {X : M7} (hX : X ∈ V1) : casQ X = (4 : ℚ) • X := by
  have : V1 ≤ LinearMap.ker (casQ - (4 : ℚ) • LinearMap.id) := Submodule.span_le.mpr (by
    rintro _ ⟨s, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      Function.comp_apply, casQ_bQ_l, sub_self])
  have h := this hX
  simpa [sub_eq_zero] using h

lemma casQ_V5 {X : M7} (hX : X ∈ V5) : casQ X = (60 : ℚ) • X := by
  have : V5 ≤ LinearMap.ker (casQ - (60 : ℚ) • LinearMap.id) := Submodule.span_le.mpr (by
    rintro _ ⟨s, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      Function.comp_apply, casQ_bQ_r, sub_self])
  have h := this hX
  simpa [sub_eq_zero] using h

/-- **`V₅` is the Casimir eigenspace `l(l + 1) = 30` in `g₂`** (doubled: `60`). -/
theorem mem_V5_iff {X : M7} : X ∈ V5 ↔ X ∈ g2 ∧ casQ X = (60 : ℚ) • X := by
  constructor
  · intro hX
    exact ⟨(g2_eq_sup ▸ Submodule.mem_sup_right hX : X ∈ g2.toSubmodule), casQ_V5 hX⟩
  · rintro ⟨hg, hc⟩
    have hg' : X ∈ V1 ⊔ V5 := g2_eq_sup ▸ hg
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hg'
    rw [map_add, casQ_V1 ha, casQ_V5 hb, smul_add] at hc
    have h1 : (4 : ℚ) • a = (60 : ℚ) • a := add_right_cancel hc
    have : (56 : ℚ) • a = 0 := by rw [show (56 : ℚ) = 60 - 4 by norm_num, sub_smul, ← h1, sub_self]
    have ha0 : a = 0 := (smul_eq_zero.mp this).resolve_left (by norm_num)
    rw [ha0, zero_add]
    exact hb

/-- **`V₁ = so(3)` is the Casimir eigenspace `l(l + 1) = 2` in `g₂`** (doubled: `4`). -/
theorem mem_V1_iff {X : M7} : X ∈ V1 ↔ X ∈ g2 ∧ casQ X = (4 : ℚ) • X := by
  constructor
  · intro hX
    exact ⟨(g2_eq_sup ▸ Submodule.mem_sup_left hX : X ∈ g2.toSubmodule), casQ_V1 hX⟩
  · rintro ⟨hg, hc⟩
    have hg' : X ∈ V1 ⊔ V5 := g2_eq_sup ▸ hg
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hg'
    rw [map_add, casQ_V1 ha, casQ_V5 hb, smul_add] at hc
    have h1 : (60 : ℚ) • b = (4 : ℚ) • b := add_left_cancel hc
    have : (56 : ℚ) • b = 0 := by rw [show (56 : ℚ) = 60 - 4 by norm_num, sub_smul, h1, sub_self]
    have hb0 : b = 0 := (smul_eq_zero.mp this).resolve_left (by norm_num)
    rw [hb0, add_zero]
    exact ha

/-! ### `V₅` is an `so(3)`-module -/

lemma Yq_mem (k : Fin 11) : q (Yv k) ∈ V5 := Submodule.subset_span ⟨k, rfl⟩

/-- **`V₅` is stable under `ad L₊`, `ad L₋`, `ad L_z`.** -/
theorem ad_V5 {X : M7} (hX : X ∈ V5) :
    adQ (q Lp) X ∈ V5 ∧ adQ (q Lm) X ∈ V5 ∧ adQ (q Lz) X ∈ V5 := by
  have key : ∀ A : Matrix (Fin 7) (Fin 7) ℤ, (∀ k, q (adZ A (Yv k)) ∈ V5) → adQ (q A) X ∈ V5 := by
    intro A hA
    have : V5 ≤ V5.comap (adQ (q A)) := Submodule.span_le.mpr (by
      rintro _ ⟨k, rfl⟩
      show adQ (q A) (q (Yv k)) ∈ V5
      rw [adQ, brQ_apply, ← q_adZ]
      exact hA k)
    exact this hX
  refine ⟨key Lp fun k => ?_, key Lm fun k => ?_, key Lz fun k => ?_⟩
  · refine Fin.cases ?_ (fun j => ?_) k
    · rw [Y_top]; simp
    · rw [Y_up, q_smul]; exact V5.smul_mem _ (Yq_mem _)
  · refine Fin.lastCases ?_ (fun j => ?_) k
    · rw [show Fin.last 10 = 10 from rfl, Y_bot]; simp
    · rw [Y_low]; exact Yq_mem _
  · rw [Y_z, q_smul]; exact V5.smul_mem _ (Yq_mem _)

end G2Phi
