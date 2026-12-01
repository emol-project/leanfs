import LeanFS.LinCoupling
import LeanFS.HoleTop

/-!
# The couplings of a linear molecule fulfil `Sys`

* `chans x y` : the channels of `X x ⊗ X y`: `E_m ⊗ E_m' = E_(m+m') ⊕ E_|m-m'|` for `m ≠ m'`,
  `E_m ⊗ E_m = E_2m ⊕ 0⁺ ⊕ 0⁻`, `0⁻ ⊗ 0⁻ = 0⁺`, `0⁻ ⊗ E_m = E_m`, and `0⁺` is the unit.
* `bMap x y z` : the intertwiner `X z → X x ⊗ X y` (from `LinCoupling`; `m < m'` and `E_m ⊗ 0⁻` by the swap of the
  factors, times the exchange sign `(-1)^(j₁+j₂-J)` of Clebsch–Gordan coefficients); `bMap_spec` : it commutes with
  the group and is not zero for `z ∈ chans x y`. With the embedding into the spins of SU(2) (`LinEmbed`) these are
  exactly the projections of the Condon–Shortley coupling `⟨j₁ m₁ j₂ m₂|J M⟩` with the primary `j`-values of
  Damhus–Harnung–Schäffer (Theor. Chim. Acta 65, 389 (1984), choice (i)); checked in `check_linear.py`.
* `dim_count` : the dimensions add up, so `coup x y` is a **complete set of couplings** (`decompOf`).
* `sysLin` : **the couplings of a linear molecule with time reversal are multiplicity free with `D = ℝ`** (`Sys`), so
  the results on fractional parentage, holes, CSFs and two-body operators hold for the shells of a linear molecule.
-/

open ComplexConjugate TensorProduct

namespace LinMol

open Corep Su2Corep

/-- **The channels of the product of two channels.** -/
def chans : Ch → Ch → Finset Ch
  | .zp, y => {y}
  | .zm, .zp => {.zm}
  | .zm, .zm => {.zp}
  | .zm, .e k => {.e k}
  | .e k, .zp => {.e k}
  | .e k, .zm => {.e k}
  | .e k, .e k' => if k = k' then {.e (k + k' + 1), .zp, .zm} else {.e (k + k' + 1), .e (k - k' + (k' - k) - 1)}

/-- The dimensions of the channels. -/
def dim : Ch → ℕ
  | .e _ => 2
  | _ => 1

lemma finrank_X : ∀ z, Module.finrank ℂ (X z) = dim z
  | .zp => Module.finrank_self ℂ
  | .zm => Module.finrank_self ℂ
  | .e _ => Module.finrank_fin_fun ℂ

/-- **The dimensions add up.** -/
lemma dim_count (x y : Ch) : ∑ z ∈ chans x y, dim z = dim x * dim y := by
  rcases x with _ | _ | k <;> rcases y with _ | _ | k' <;> simp [chans, dim]
  by_cases hk : k = k'
  · subst hk
    simp only [↓reduceIte]
    rw [Finset.sum_insert (by simp), Finset.sum_pair (by simp)]
    rfl
  · simp only [hk, ↓reduceIte]
    rw [Finset.sum_pair (fun h => by have := Ch.e.inj h; omega)]
    rfl

/-- The swap of the factors. -/
noncomputable abbrev sw (E F : Type) [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F] :
    F ⊗[ℂ] E →ₗ[ℂ] E ⊗[ℂ] F := (TensorProduct.comm ℂ F E).toLinearMap

/-- **The intertwiner `X z → X x ⊗ X y`** (zero if `z` does not occur). -/
noncomputable def bMap : (x y z : Ch) → (X z →ₗ[ℂ] X x ⊗[ℂ] X y)
  | .zp, .zp, .zp => TensorProduct.mk ℂ ℂ ℂ 1
  | .zp, .zm, .zm => TensorProduct.mk ℂ ℂ ℂ 1
  | .zp, .e k, .e j => if j = k then TensorProduct.mk ℂ ℂ (Fin 2 → ℂ) 1 else 0
  | .zm, .zp, .zm => sw ℂ ℂ ∘ₗ TensorProduct.mk ℂ ℂ ℂ 1
  | .zm, .zm, .zp => bMM
  | .zm, .e k, .e j => if j = k then bMS else 0
  | .e k, .zp, .e j => if j = k then sw (Fin 2 → ℂ) ℂ ∘ₗ TensorProduct.mk ℂ ℂ (Fin 2 → ℂ) 1 else 0
  | .e k, .zm, .e j => if j = k then -(sw (Fin 2 → ℂ) ℂ ∘ₗ bMS) else 0
  | .e k, .e k', .e j =>
    if j = k + k' + 1 then bSum else if j + k' + 1 = k then bGt k'
    else if j + k + 1 = k' then (((-1 : ℝ) ^ (k + 1) : ℝ) : ℂ) • (sw (Fin 2 → ℂ) (Fin 2 → ℂ) ∘ₗ bGt k) else 0
  | .e k, .e k', .zp => if k = k' then bP k else 0
  | .e k, .e k', .zm => if k = k' then bM k else 0
  | _, _, _ => 0

lemma mk_one_ne {W : Type} [AddCommGroup W] [Module ℂ W] [Nontrivial W] : TensorProduct.mk ℂ ℂ W 1 ≠ 0 := fun h => by
  obtain ⟨v, hv⟩ := exists_ne (0 : W)
  have := congrArg (TensorProduct.lid ℂ W) (LinearMap.congr_fun h v)
  exact hv (by simpa using this)

lemma sw_ne {E F Z : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F] [AddCommGroup Z] [Module ℂ Z]
    {b : Z →ₗ[ℂ] F ⊗[ℂ] E} (h : b ≠ 0) : sw E F ∘ₗ b ≠ 0 := fun h0 =>
  h (LinearMap.ext fun v => (TensorProduct.comm ℂ F E).injective (by simpa using LinearMap.congr_fun h0 v))

/-- **The intertwiners commute with the group and with time reversal, and are not zero.** -/
theorem bMap_spec (x y z : Ch) (h : z ∈ chans x y) :
    Comm (τ z) ((τ x).tprod (τ y)) (bMap x y z) ∧ bMap x y z ≠ 0 := by
  rcases x with _ | _ | k <;> rcases y with _ | _ | k' <;> rcases z with _ | _ | j <;>
    try (exfalso; simp [chans] at h; done)
  · exact ⟨comm_mk_one gradingT (τ .zp), mk_one_ne⟩
  · exact ⟨comm_mk_one gradingT (τ .zm), mk_one_ne⟩
  · obtain rfl : j = k' := by simpa [chans] using h
    rw [show bMap .zp (.e j) (.e j) = TensorProduct.mk ℂ ℂ (Fin 2 → ℂ) 1 by simp [bMap]]
    exact ⟨comm_mk_one gradingT (τ (.e j)), mk_one_ne⟩
  · exact ⟨Comm.comp (comm_tcomm (τ .zp) (τ .zm)) (comm_mk_one gradingT (τ .zm)), sw_ne mk_one_ne⟩
  · exact ⟨comm_bMM, bMM_ne⟩
  · obtain rfl : j = k' := by simpa [chans] using h
    rw [show bMap .zm (.e j) (.e j) = bMS by simp [bMap]]
    exact ⟨comm_bMS j, bMS_ne⟩
  · obtain rfl : j = k := by simpa [chans] using h
    rw [show bMap (.e j) .zp (.e j) = sw (Fin 2 → ℂ) ℂ ∘ₗ TensorProduct.mk ℂ ℂ (Fin 2 → ℂ) 1 by simp [bMap]]
    exact ⟨Comm.comp (comm_tcomm (τ .zp) (τ (.e j))) (comm_mk_one gradingT (τ (.e j))), sw_ne mk_one_ne⟩
  · obtain rfl : j = k := by simpa [chans] using h
    rw [show bMap (.e j) .zm (.e j) = -(sw (Fin 2 → ℂ) ℂ ∘ₗ bMS) by simp [bMap]]
    exact ⟨(Comm.comp (comm_tcomm (τ .zm) (τ (.e j))) (comm_bMS j)).neg, neg_ne_zero.mpr (sw_ne bMS_ne)⟩
  · have hk : k = k' := by
      by_contra hk
      simp [chans, hk] at h
    subst hk
    rw [show bMap (.e k) (.e k) .zp = bP k by simp [bMap]]
    exact ⟨comm_bP k, bP_ne k⟩
  · have hk : k = k' := by
      by_contra hk
      simp [chans, hk] at h
    subst hk
    rw [show bMap (.e k) (.e k) .zm = bM k by simp [bMap]]
    exact ⟨comm_bM k, bM_ne k⟩
  · have hj : j = k + k' + 1 ∨ (k ≠ k' ∧ j = k - k' + (k' - k) - 1) := by
      by_cases hk : k = k'
      · subst hk
        exact Or.inl (by simpa [chans] using h)
      · have := h
        simp only [chans, hk, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton, Ch.e.injEq] at this
        exact this.imp id fun q => ⟨hk, q⟩
    rcases hj with rfl | ⟨hk, hj⟩
    · rw [show bMap (.e k) (.e k') (.e (k + k' + 1)) = bSum by simp [bMap]]
      exact ⟨comm_bSum k k', bSum_ne⟩
    · rcases Nat.lt_or_gt_of_ne hk with hlt | hgt
      · obtain rfl : k' = j + k + 1 := by omega
        have e1 : ¬ j = k + (j + k + 1) + 1 := by omega
        have e2 : ¬ j + (j + k + 1) + 1 = k := by omega
        rw [show bMap (.e k) (.e (j + k + 1)) (.e j) =
          (((-1 : ℝ) ^ (k + 1) : ℝ) : ℂ) • (sw (Fin 2 → ℂ) (Fin 2 → ℂ) ∘ₗ bGt k) by simp [bMap, e1, e2]]
        exact ⟨Comm.real_smul _ (Comm.comp (comm_tcomm (τ (.e (j + k + 1))) (τ (.e k))) (comm_bGt j k)),
          smul_ne_zero (by norm_num) (sw_ne (bGt_ne k))⟩
      · obtain rfl : k = j + k' + 1 := by omega
        have e1 : ¬ j = j + k' + 1 + k' + 1 := by omega
        rw [show bMap (.e (j + k' + 1)) (.e k') (.e j) = bGt k' by simp [bMap, e1]]
        exact ⟨comm_bGt j k', bGt_ne k'⟩

/-! ### The complete sets of couplings -/

/-- Labels: at most one for each channel. -/
abbrev L (x y z : Ch) := {i : ↥(chans x y) // i.1 = z}

instance (x y : Ch) : Fintype (Σ z, L x y z) := labelFintype (fun i : ↥(chans x y) => i.1)

lemma dim_sum (x y : Ch) : ∑ i : ↥(chans x y), Module.finrank ℂ (X i.1) = Module.finrank ℂ (X x ⊗[ℂ] X y) := by
  rw [Module.finrank_tensorProduct, finrank_X, finrank_X, ← dim_count,
    ← Finset.sum_coe_sort (chans x y) dim]
  exact Finset.sum_congr rfl fun i _ => finrank_X i.1

/-- **The coupling of two channels of a linear molecule**, complete, commuting with the group and with `T`. -/
noncomputable def coup (x y : Ch) : Decomp ((τ x).tprod (τ y)) τ (L x y) :=
  decompOf (c := fun i : ↥(chans x y) => i.1) Subtype.val_injective (fun i => bMap x y i.1)
    (fun i => (bMap_spec x y i.1 i.2).1)
    (total_bijective distinct Subtype.val_injective _ (fun i => (bMap_spec x y i.1 i.2).1)
      (fun i => (bMap_spec x y i.1 i.2).2) (dim_sum x y))

lemma zp_mem (x : Ch) : Ch.zp ∈ chans x x := by
  rcases x with _ | _ | k <;> simp [chans]

lemma eq_of_zp_mem {x y : Ch} (h : Ch.zp ∈ chans x y) : x = y := by
  rcases x with _ | _ | k <;> rcases y with _ | _ | k' <;> simp [chans] at h
  · rfl
  · rfl
  · by_cases hk : k = k'
    · rw [hk]
    · simp [hk] at h

/-- **The couplings of a linear molecule with time reversal**: multiplicity free, `D = ℝ`, the unit `0⁺`. -/
noncomputable def sysLin : Sys τ L where
  distinct := distinct
  real := fun {x} {_} hf => endo_real x hf
  coup := coup
  uniq p q := Subtype.ext (Subtype.ext (p.2.trans q.2.symm))
  o := .zp
  lab0 x := ⟨⟨.zp, zp_mem x⟩, rfl⟩
  eq_of_lab p := eq_of_zp_mem (p.2 ▸ p.1.2)
  fin _ := inferInstance

end LinMol
