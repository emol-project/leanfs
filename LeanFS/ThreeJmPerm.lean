import LeanFS.SixJReal

/-!
# Permutations of 3jm

`J ρ₁ ρ₂ ρ₃` is the real space of 3jm, the invariant maps `(V₁ ⊗ V₂) ⊗ V₃ → ℂ`.
* `swap12`, `swap23` : the transpositions `(12)`, `(23)` (which generate `S₃`) are real isomorphisms of the
  3jm spaces; so the number of 3jm does not depend on the order (`finrank_swap12`, `finrank_swap23`).
* For two equal factors, `swap12` is an **involution** of `J ρ ρ ρ₃` (`swap12_swap12`): every 3jm is uniquely
  the sum of a symmetric and an antisymmetric one (`sym_split`, `sym_unique`).
* `sign_of_one` : when the 3jm is unique up to a real factor, `(12)` acts by a sign `ε = ±1`, the same for every
  3jm: **the symmetry sign is independent of the convention** (cf. Derome and Sharp, J. Math. Phys. 6, 1584
  (1965)). The same holds for `(23)` with `ρ₂ = ρ₃`.
-/

open TensorProduct

namespace Corep

variable {G : Type*} [Group G] {anti : G → Bool} (hg : IsGrading anti)
variable {V₁ V₂ V₃ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
variable [AddCommGroup V₃] [Module ℂ V₃]

/-- The real space of 3jm. -/
noncomputable abbrev J (ρ₁ : Cor anti V₁) (ρ₂ : Cor anti V₂) (ρ₃ : Cor anti V₃) :
    Submodule ℝ ((V₁ ⊗[ℂ] V₂) ⊗[ℂ] V₃ →ₗ[ℂ] ℂ) :=
  Hom ((ρ₁.tprod ρ₂).tprod ρ₃) (triv hg)

/-- `(v₁ ⊗ v₂) ⊗ v₃ ↦ (v₂ ⊗ v₁) ⊗ v₃`. -/
noncomputable def e12 (V₁ V₂ V₃ : Type*) [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    [AddCommGroup V₃] [Module ℂ V₃] : (V₁ ⊗[ℂ] V₂) ⊗[ℂ] V₃ ≃ₗ[ℂ] (V₂ ⊗[ℂ] V₁) ⊗[ℂ] V₃ :=
  TensorProduct.congr (TensorProduct.comm ℂ V₁ V₂) (LinearEquiv.refl ℂ V₃)

lemma comm_e12 (ρ₁ : Cor anti V₁) (ρ₂ : Cor anti V₂) (ρ₃ : Cor anti V₃) :
    Comm ((ρ₁.tprod ρ₂).tprod ρ₃) ((ρ₂.tprod ρ₁).tprod ρ₃) (e12 V₁ V₂ V₃).toLinearMap := by
  refine comm_of_tmul fun g t z => ?_
  induction t using TensorProduct.inductionOn with
  | tmul v w =>
    rw [tprod_tmul]
    change (ρ₂.op g w ⊗ₜ ρ₁.op g v) ⊗ₜ ρ₃.op g z = ((ρ₂.tprod ρ₁).tprod ρ₃).op g ((w ⊗ₜ v) ⊗ₜ z)
    rw [tprod_tmul, tprod_tmul]
  | add x y hx hy =>
    rw [map_add, TensorProduct.add_tmul, map_add, hx, hy, TensorProduct.add_tmul, map_add, map_add]

variable (ρ₁ : Cor anti V₁) (ρ₂ : Cor anti V₂) (ρ₃ : Cor anti V₃)

/-- **The transposition `(12)` of 3jm**: `t ↦ t ∘ (12)`. -/
noncomputable def swap12 : J hg ρ₂ ρ₁ ρ₃ ≃ₗ[ℝ] J hg ρ₁ ρ₂ ρ₃ := homPre (e12 V₁ V₂ V₃) (comm_e12 ρ₁ ρ₂ ρ₃)

/-- **The transposition `(23)` of 3jm**. -/
noncomputable def swap23 : J hg ρ₁ ρ₃ ρ₂ ≃ₗ[ℝ] J hg ρ₁ ρ₂ ρ₃ :=
  homPre (TensorProduct.rightComm ℂ V₁ V₂ V₃) (comm_rightComm ρ₁ ρ₂ ρ₃)

lemma swap12_apply (t : J hg ρ₂ ρ₁ ρ₃) (x : (V₁ ⊗[ℂ] V₂) ⊗[ℂ] V₃) :
    (swap12 hg ρ₁ ρ₂ ρ₃ t).1 x = t.1 (e12 V₁ V₂ V₃ x) := rfl

lemma swap23_apply (t : J hg ρ₁ ρ₃ ρ₂) (x : (V₁ ⊗[ℂ] V₂) ⊗[ℂ] V₃) :
    (swap23 hg ρ₁ ρ₂ ρ₃ t).1 x = t.1 (TensorProduct.rightComm ℂ V₁ V₂ V₃ x) := rfl

theorem finrank_swap12 : Module.finrank ℝ (J hg ρ₂ ρ₁ ρ₃) = Module.finrank ℝ (J hg ρ₁ ρ₂ ρ₃) :=
  (swap12 hg ρ₁ ρ₂ ρ₃).finrank_eq

theorem finrank_swap23 : Module.finrank ℝ (J hg ρ₁ ρ₃ ρ₂) = Module.finrank ℝ (J hg ρ₁ ρ₂ ρ₃) :=
  (swap23 hg ρ₁ ρ₂ ρ₃).finrank_eq

/-! ### Two equal factors -/

lemma e12_e12 (x : (V₁ ⊗[ℂ] V₁) ⊗[ℂ] V₃) : e12 V₁ V₁ V₃ (e12 V₁ V₁ V₃ x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul t z =>
    induction t using TensorProduct.inductionOn with
    | tmul v w => rfl
    | add a b ha hb => rw [TensorProduct.add_tmul, map_add, map_add, ha, hb]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

lemma rc_rc (x : (V₁ ⊗[ℂ] V₂) ⊗[ℂ] V₂) :
    TensorProduct.rightComm ℂ V₁ V₂ V₂ (TensorProduct.rightComm ℂ V₁ V₂ V₂ x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul t z =>
    induction t using TensorProduct.inductionOn with
    | tmul v w => rfl
    | add a b ha hb => rw [TensorProduct.add_tmul, map_add, map_add, ha, hb]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

/-- **`(12)` is an involution** when the first two factors are equal. -/
theorem swap12_swap12 (ρ : Cor anti V₁) (t : J hg ρ ρ ρ₃) : swap12 hg ρ ρ ρ₃ (swap12 hg ρ ρ ρ₃ t) = t :=
  Subtype.ext <| LinearMap.ext fun x => by
    rw [swap12_apply, swap12_apply, e12_e12]

theorem swap23_swap23 (ρ : Cor anti V₂) (t : J hg ρ₁ ρ ρ) : swap23 hg ρ₁ ρ ρ (swap23 hg ρ₁ ρ ρ t) = t :=
  Subtype.ext <| LinearMap.ext fun x => by
    rw [swap23_apply, swap23_apply, rc_rc]

section Involution

variable {M : Type*} [AddCommGroup M] [Module ℝ M] (s : M →ₗ[ℝ] M) (hs : ∀ t, s (s t) = t)
include hs

/-- Every element is a symmetric plus an antisymmetric part. -/
theorem inv_split (t : M) : ∃ a b, t = a + b ∧ s a = a ∧ s b = -b := by
  refine ⟨(1 / 2 : ℝ) • (t + s t), (1 / 2 : ℝ) • (t - s t), by module, ?_, ?_⟩
  · rw [map_smul, map_add, hs, add_comm]
  · rw [map_smul, map_sub, hs, ← smul_neg, neg_sub]

omit hs in
/-- The parts are unique. -/
theorem inv_unique {a b : M} (h : a + b = 0) (ha : s a = a) (hb : s b = -b) : a = 0 ∧ b = 0 := by
  have h2 : a - b = 0 := by
    have := congrArg s h
    rwa [map_add, ha, hb, map_zero, ← sub_eq_add_neg] at this
  have ha0 : a = 0 := by
    have : (2 : ℝ) • a = 0 := by rw [two_smul]; nth_rw 2 [← sub_add_cancel a b]; rw [h2, zero_add, h]
    exact (smul_eq_zero.mp this).resolve_left two_ne_zero
  exact ⟨ha0, by rw [ha0, zero_add] at h; exact h⟩

/-- In dimension one the involution is a sign. -/
theorem inv_sign (h1 : Module.finrank ℝ M = 1) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ t, s t = ε • t := by
  have := Module.finite_of_finrank_eq_succ h1
  obtain ⟨v, hv, hspan⟩ := finrank_eq_one_iff'.mp h1
  obtain ⟨ε, hε⟩ := hspan (s v)
  have hsq : ε * ε = 1 := by
    have := hs v
    rw [← hε, map_smul, ← hε, smul_smul] at this
    by_contra hne
    exact hv (by
      have h0 : (ε * ε - 1) • v = 0 := by rw [sub_smul, this, one_smul, sub_self]
      exact (smul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne))
  refine ⟨ε, mul_self_eq_one_iff.mp hsq, fun t => ?_⟩
  obtain ⟨c, rfl⟩ := hspan t
  rw [map_smul, ← hε, smul_comm]

end Involution

/-- **Symmetric and antisymmetric 3jm**: for equal first factors, uniquely. -/
theorem sym_split (ρ : Cor anti V₁) (t : J hg ρ ρ ρ₃) : ∃ a b, t = a + b ∧
    swap12 hg ρ ρ ρ₃ a = a ∧ swap12 hg ρ ρ ρ₃ b = -b :=
  inv_split (swap12 hg ρ ρ ρ₃).toLinearMap (swap12_swap12 hg ρ₃ ρ) t

theorem sym_unique (ρ : Cor anti V₁) {a b : J hg ρ ρ ρ₃} (h : a + b = 0) (ha : swap12 hg ρ ρ ρ₃ a = a)
    (hb : swap12 hg ρ ρ ρ₃ b = -b) : a = 0 ∧ b = 0 :=
  inv_unique (swap12 hg ρ ρ ρ₃).toLinearMap h ha hb

/-- **The symmetry sign of a unique 3jm does not depend on the convention**: `(12)` acts by `ε = ±1`. -/
theorem sign_of_one (ρ : Cor anti V₁)
    (h1 : Module.finrank ℝ (J hg ρ ρ ρ₃) = 1) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ t, swap12 hg ρ ρ ρ₃ t = ε • t :=
  inv_sign (swap12 hg ρ ρ ρ₃).toLinearMap (swap12_swap12 hg ρ₃ ρ) h1

/-- The same for `(23)`. -/
theorem sign_of_one₂₃ (ρ : Cor anti V₂)
    (h1 : Module.finrank ℝ (J hg ρ₁ ρ ρ) = 1) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ t, swap23 hg ρ₁ ρ ρ t = ε • t :=
  inv_sign (swap23 hg ρ₁ ρ ρ).toLinearMap (swap23_swap23 hg ρ₁ ρ) h1

end Corep
