import LeanFS.G2Simple

/-!
# `⋀²V₇ = V₇ ⊕ g₂` under `G₂` (stage 238, step C4c-3)

Racah's branching `W = (110) → U = (10) + (11)` (the triplets of `f²`): `⋀²V₇ ≅ so(7, B)` by `X ↦ BX`
(`soB_skew`), `so(B) = g₂ ⊕ V₃` (`soB_eq_sup`), and **`V₃ ≅ V₇` as `g₂`-modules** (`wedge2_branch`) by the
contraction with `φ`: `ψ(e_a) = Φ_a = -B φ(e_a, ·, ·)` (`PhiM`, integer), with `[X, Φ_a] = Σ_b X_ba Φ_b` for the
basis of `g₂` (`Phi_equiv`), so `ψ (X v) = [X, ψ v]` for `X ∈ g₂` (`psi_equiv`). `ψ` is injective because `V₇` is
irreducible for `g₂` (`V7_irr_g2`), and its range is `V₃` (`range_psi`); in particular `[g₂, V₃] ⊆ V₃`
(`V3_g2_stable`).
-/

namespace G2Phi

open Submodule Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-- `Φ_a = -B φ(e_a, ·, ·)`. -/
def PhiM : Fin 7 → Matrix (Fin 7) (Fin 7) ℤ := ![
  !![0, 0, 0, (-1), 0, 0, 0; 0, 0, 0, 0, (-2), 0, 0; 0, 0, 0, 0, 0, (-2), 0; 0, 0, 0, 0, 0, 0, (-1); 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0],
  !![0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, (-1), 0; 0, 0, 0, 0, 0, 0, (-1); 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0],
  !![0, (-1), 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, (-1); 0, 0, 0, 0, 0, 0, 0],
  !![1, 0, 0, 0, 0, 0, 0; 0, (-1), 0, 0, 0, 0, 0; 0, 0, (-1), 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, (-1)],
  !![0, 0, 0, 0, 0, 0, 0; 2, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, (-1), 0, 0, 0, 0; 0, 0, 0, (-1), 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 2, 0],
  !![0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 2, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, (-1), 0, 0, 0; 0, 0, 0, 0, (-2), 0, 0],
  !![0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0]]

theorem PhiM_def : ∀ a, PhiM a = -(Bf * Matrix.of (phi a)) := by decide +kernel

theorem PhiM_so : ∀ a, (PhiM a)ᵀ * Bf + Bf * PhiM a = 0 := by decide +kernel

theorem cas_Phi : ∀ a, casZ (PhiM a) = 24 • PhiM a := by decide +kernel

/-- **`ψ` commutes with `g₂`** on the basis: `[X, Φ_a] = Σ_b X_ba Φ_b`. -/
theorem Phi_equiv : ∀ s a, adZ (bZ s) (PhiM a) = ∑ b, bZ s b a • PhiM b := by decide +kernel

theorem Bf_symm : Bfᵀ = Bf := by decide +kernel

/-- **`so(B) ≅ ⋀²V₇`**: `X ∈ so(B)` iff `BX` is antisymmetric. -/
theorem soB_skew {X : M7} : X ∈ soB ↔ (q Bf * X)ᵀ = -(q Bf * X) := by
  have hB : (q Bf)ᵀ = q Bf := by
    show (Bf.map (Int.castRingHom ℚ))ᵀ = Bf.map (Int.castRingHom ℚ)
    rw [← Matrix.transpose_map, Bf_symm]
  show Xᵀ * q Bf + q Bf * X = 0 ↔ _
  rw [Matrix.transpose_mul, hB, add_eq_zero_iff_eq_neg]

/-- `ψ v = Σ_a v_a Φ_a`. -/
def psi : (Fin 7 → ℚ) →ₗ[ℚ] M7 where
  toFun v := ∑ a, v a • q (PhiM a)
  map_add' v w := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

lemma psi_apply (v : Fin 7 → ℚ) : psi v = ∑ a, v a • q (PhiM a) := rfl

lemma Phi_mem_V3 (a : Fin 7) : q (PhiM a) ∈ V3 :=
  mem_V3_iff.mpr ⟨q_soB _ (PhiM_so a), by
    rw [casQ_q, cas_Phi]
    simp only [map_nsmul]
    rw [ofNat_smul_eq_nsmul (R := ℚ)]⟩

lemma psi_mem_V3 (v : Fin 7 → ℚ) : psi v ∈ V3 := by
  rw [psi_apply]
  exact V3.sum_mem fun a _ => V3.smul_mem _ (Phi_mem_V3 a)

lemma q_sum (f : Fin 7 → Matrix (Fin 7) (Fin 7) ℤ) : q (∑ b, f b) = ∑ b, q (f b) :=
  map_sum (Int.castRingHom ℚ).mapMatrix f _

lemma psi_equiv_basis (s : Fin 3 ⊕ Fin 11) (v : Fin 7 → ℚ) :
    psi (bQ s *ᵥ v) = bQ s * psi v - psi v * bQ s := by
  have he : ∀ a, bQ s * q (PhiM a) - q (PhiM a) * bQ s = ∑ b, (bZ s b a : ℚ) • q (PhiM b) := fun a => by
    rw [show bQ s = q (bZ s) from rfl, ← q_adZ, Phi_equiv, q_sum]
    exact Finset.sum_congr rfl fun b _ => q_smul _ _
  simp only [psi_apply, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, ← Finset.sum_sub_distrib,
    ← smul_sub, he, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Matrix.mulVec, dotProduct, Finset.sum_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [bQ, q, mul_comm]

/-- **`ψ (X v) = [X, ψ v]` for `X ∈ g₂`.** -/
theorem psi_equiv {X : M7} (hX : X ∈ g2) (v : Fin 7 → ℚ) : psi (X *ᵥ v) = X * psi v - psi v * X := by
  have hX' : X ∈ span ℚ (Set.range bQ) := by rw [span_bQ]; exact hX
  clear hX
  induction hX' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, rfl⟩ := hx
    exact psi_equiv_basis s v
  | zero => simp
  | add x y _ _ hx hy =>
    rw [Matrix.add_mulVec, map_add, hx, hy, Matrix.add_mul, Matrix.mul_add]
    abel
  | smul c x _ hx =>
    rw [Matrix.smul_mulVec, map_smul, hx, Matrix.smul_mul, Matrix.mul_smul, smul_sub]

/-- **`ψ` is injective** (`V₇` is irreducible for `g₂`). -/
theorem psi_injective : Function.Injective psi := by
  have hk := V7_irr_g2 (W := LinearMap.ker psi) fun X hX x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    rw [psi_equiv hX, hx, Matrix.mul_zero, Matrix.zero_mul, sub_zero]
  rcases hk with h | h
  · exact LinearMap.ker_eq_bot.mp h
  · exfalso
    have h0 : Pi.single 0 (1 : ℚ) ∈ LinearMap.ker psi := h ▸ Submodule.mem_top
    rw [LinearMap.mem_ker, psi_apply] at h0
    have : ∑ a, (Pi.single 0 (1 : ℚ) : Fin 7 → ℚ) a • q (PhiM a) = q (PhiM 0) := by
      rw [Finset.sum_eq_single 0 (fun b _ hb => by simp [hb]) (by simp)]
      simp
    rw [this] at h0
    exact q_ne_zero (by decide +kernel) h0

/-- **The range of `ψ` is `V₃`.** -/
theorem range_psi : LinearMap.range psi = V3 := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rintro _ ⟨v, rfl⟩
    exact psi_mem_V3 v
  · rw [LinearMap.finrank_range_of_inj psi_injective, finrank_V3]
    simp

/-- **`[g₂, V₃] ⊆ V₃`.** -/
theorem V3_g2_stable {X Z : M7} (hX : X ∈ g2) (hZ : Z ∈ V3) : X * Z - Z * X ∈ V3 := by
  rw [← range_psi] at hZ ⊢
  obtain ⟨v, rfl⟩ := hZ
  exact ⟨X *ᵥ v, psi_equiv hX v⟩

/-- **`⋀²V₇ ≅ so(B) = g₂ ⊕ V₃` with `V₃ ≅ V₇` as `g₂`-modules** (Racah's `(110) → (10) + (11)`). -/
theorem wedge2_branch : soB.toSubmodule = g2.toSubmodule ⊔ V3 ∧ Disjoint g2.toSubmodule V3 ∧
    ∃ e : (Fin 7 → ℚ) ≃ₗ[ℚ] V3, ∀ X ∈ g2, ∀ v, (e (X *ᵥ v) : M7) = X * e v - e v * X := by
  refine ⟨soB_eq_sup, disjoint_g2_V3, ?_⟩
  let e := (LinearEquiv.ofInjective psi psi_injective).trans (LinearEquiv.ofEq _ _ range_psi)
  exact ⟨e, fun X hX v => psi_equiv hX v⟩

end G2Phi
