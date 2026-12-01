import LeanFS.OStarWedge
import LeanFS.HermPos
import LeanFS.PhysNorm

/-!
# The Hermitian forms of the eight channels of `O*`

* `basisON` : an orthonormal family of `finrank` vectors for a form is a basis.
* `tO` : time reversal `(1, i)` of `O* × Z₄`, antilinear and central.
* `hO` : the physical forms `hStd` of the spins (also for the twisted channels), and `hStd 4` restricted to `E`.
* `bO` : orthonormal bases (`hbO`): the standard basis of the spins; `(x⁴ + y⁴)/√2`, `√6 x²y²` for `E`.
* **`hO_inv`, `hO_pos`** : the eight forms are invariant and positive.
-/

open MvPolynomial ComplexConjugate TensorProduct

namespace Corep

variable {F : Type*} [AddCommGroup F] [Module ℂ F]

/-- An orthonormal family is linearly independent. -/
lemma li_of_on {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ι → F} {h : F →ₗ⋆[ℂ] F →ₗ[ℂ] ℂ}
    (hv : ∀ i j, h (v i) (v j) = if i = j then 1 else 0) : LinearIndependent ℂ v :=
  Fintype.linearIndependent_iff.mpr fun g hg i => by
    have := congrArg (h (v i)) hg
    simpa [map_sum, hv] using this

/-- **An orthonormal family of `finrank` vectors is a basis.** -/
noncomputable def basisON {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [FiniteDimensional ℂ F] (v : ι → F)
    {h : F →ₗ⋆[ℂ] F →ₗ[ℂ] ℂ} (hv : ∀ i j, h (v i) (v j) = if i = j then 1 else 0)
    (hc : Fintype.card ι = Module.finrank ℂ F) : Module.Basis ι ℂ F :=
  basisOfLinearIndependentOfCardEqFinrank (li_of_on hv) hc

lemma basisON_apply {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [FiniteDimensional ℂ F] (v : ι → F)
    {h : F →ₗ⋆[ℂ] F →ₗ[ℂ] ℂ} (hv : ∀ i j, h (v i) (v j) = if i = j then 1 else 0)
    (hc : Fintype.card ι = Module.finrank ℂ F) (i : ι) : basisON v hv hc i = v i := by
  simp [basisON]

end Corep

namespace OStar

open Corep Su2Corep SpinRestrict RacahGeneral

/-- **Time reversal** of `O* × Z₄`. -/
noncomputable def tO : Ostar × Multiplicative (ZMod 4) := (1, Multiplicative.ofAdd 1)

lemma tO_anti : antiT tO = true := rfl

lemma tO_comm (g : Ostar × Multiplicative (ZMod 4)) : tO * g = g * tO :=
  Prod.ext (by simp [tO]) (mul_comm _ _)

/-! ### The forms -/

/-- The form of `E`: `hStd 4` restricted. -/
noncomputable def hE : pE →ₗ⋆[ℂ] pE →ₗ[ℂ] ℂ := ((hStd 4).comp pE.subtype).compl₂ pE.subtype

lemma hE_apply (u w : pE) : hE u w = hStd 4 u.1 w.1 := rfl

/-- **The forms of the channels.** -/
noncomputable def hO : ∀ x, XO x →ₗ⋆[ℂ] XO x →ₗ[ℂ] ℂ
  | .a1 | .a2 => hStd 0
  | .e => hE
  | .t1 | .t2 => hStd 2
  | .e1 | .e2 => hStd 1
  | .u => hStd 3

lemma inv_spin (n : ℕ) : InvS (spinH Ostar n) (hStd n) := fun g u w => hStd_inv n (inclH Ostar g) u w

lemma inv_tw (n : ℕ) : InvS ((spinH Ostar n).twist chiT) (hStd n) := fun g u w => by
  rw [twist_op, twist_op, LinearMap.map_smulₛₗ₂, map_smul, inv_spin, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    Complex.conj_ofReal]
  change ((chi g.1 : ℂ) * chi g.1) * _ = _
  rw [chi_sq, one_mul]

lemma inv_E : InvS cE hE := fun g u w => by
  change hStd 4 (cE.op g u).1 (cE.op g w).1 = _
  rw [cE_op, cE_op, inv_spin]
  rfl

/-- **The eight forms are invariant.** -/
theorem hO_inv : ∀ x, InvS (τO x) (hO x)
  | .a1 => inv_spin 0
  | .a2 => inv_tw 0
  | .e => inv_E
  | .t1 => inv_spin 2
  | .t2 => inv_tw 2
  | .e1 => inv_spin 1
  | .e2 => inv_tw 1
  | .u => inv_spin 3

/-! ### Orthonormal bases -/

/-- The standard basis of a spin, orthonormal. -/
noncomputable def stdB (n : ℕ) : Module.Basis (Fin (n + 1)) ℂ (V n) :=
  basisON (std n) (hStd_std n) (by rw [Fintype.card_fin, finrank_V])

lemma stdB_on (n : ℕ) (i j : Fin (n + 1)) : hStd n (stdB n i) (stdB n j) = if i = j then 1 else 0 := by
  rw [stdB, basisON_apply, basisON_apply, hStd_std]

lemma e1_mono : e1 = mono 4 0 + mono 4 4 := Subtype.ext (by simp [e1, q1, mono])
lemma e2_mono : e2 = mono 4 2 := Subtype.ext (by simp [e2, q2, mono])

/-- `(x⁴ + y⁴)/√2`, `√6 x²y²`. -/
noncomputable def eON : Fin 2 → pE :=
  ![⟨((√2 : ℝ) : ℂ)⁻¹ • e1, pE.smul_mem _ e1_mem⟩, ⟨((√6 : ℝ) : ℂ) • e2, pE.smul_mem _ e2_mem⟩]

lemma hStd_e : hStd 4 e1 e1 = 2 ∧ hStd 4 e1 e2 = 0 ∧ hStd 4 e2 e1 = 0 ∧ hStd 4 e2 e2 = 6⁻¹ := by
  simp only [e1_mono, e2_mono, map_add, LinearMap.add_apply, hStd_mono]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Fin.ext_iff] <;> norm_num [Nat.choose]

lemma eON_on (i j : Fin 2) : hE (eON i) (eON j) = if i = j then 1 else 0 := by
  obtain ⟨h11, h12, h21, h22⟩ := hStd_e
  have s2 : (((√2 : ℝ) : ℂ))⁻¹ * (((√2 : ℝ) : ℂ))⁻¹ * 2 = 1 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have s6 : ((√6 : ℝ) : ℂ) * ((√6 : ℝ) : ℂ) * 6⁻¹ = 1 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  fin_cases i <;> fin_cases j <;>
    simp [hE_apply, eON, h11, h12, h21, h22, Complex.conj_ofReal, ← mul_assoc, s2, s6]

/-- The orthonormal basis of `E`. -/
noncomputable def eBON : Module.Basis (Fin 2) ℂ pE := basisON eON eON_on (by rw [Fintype.card_fin, finrank_pE])

lemma eBON_on (i j : Fin 2) : hE (eBON i) (eBON j) = if i = j then 1 else 0 := by
  rw [eBON, basisON_apply, basisON_apply, eON_on]

/-- **Orthonormal bases of the eight channels.** -/
noncomputable def bO : ∀ x, Module.Basis (Fin (dimO x)) ℂ (XO x)
  | .a1 | .a2 => stdB 0
  | .e => eBON
  | .t1 | .t2 => stdB 2
  | .e1 | .e2 => stdB 1
  | .u => stdB 3

theorem hbO : ∀ x i j, hO x (bO x i) (bO x j) = if i = j then 1 else 0
  | .a1 => stdB_on 0
  | .a2 => stdB_on 0
  | .e => eBON_on
  | .t1 => stdB_on 2
  | .t2 => stdB_on 2
  | .e1 => stdB_on 1
  | .e2 => stdB_on 1
  | .u => stdB_on 3

/-- **The eight forms are positive.** -/
theorem hO_pos (x : Ch) : IsPosHerm (hO x) := posHerm_of_basis (bO x) (hbO x)

end OStar
