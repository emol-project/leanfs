import LeanFS.GreyShell
import LeanFS.LinCoupling
import LeanFS.HoleTop

/-!
# hexpr (1): a spatial orbital as a shell of spin `1/2`

The CSFs of `hexpr` (Sasaki's reduction for molecules without spatial symmetry) are built from spatial
orbitals, each holding `0`, `1` or `2` electrons of spin `1/2`, coupled one orbital at a time with the new
orbital on the left, `Φ_k = (f_k Φ_{k-1})^{S_k}`. One orbital is the shell `⋀ᵏ (V 1)` of SU(2) with time
reversal; its conventions are those of `hexpr`:
* `bas n` : the basis `mono n` of `V n`; for `V 1` the spin-up `x` and spin-down `y`. `op_su2`, `op_tr0`,
  `op_tr1` : SU(2) and `T` on `x, y` (`T x = y`, `T y = -x`).
* `θ` : `⋀² V 1 → V 0`, the determinant of the coordinates; `comm_θ`.
* `D0`, `D1`, `D2` : `⋀⁰ ≅ 0` (the vacuum), `⋀¹ ≅ 1/2` (`a†_m`), `⋀² ≅ 0` with `b2_one` : the state is
  `x ∧ y = a†_α a†_β`, i.e. `hexpr`'s `[a† a†]⁰ / √2`. `DOrb k` for every `k` (`⋀ᵏ = 0` for `k ≥ 3`).
-/

open TensorProduct ComplexConjugate exteriorPower MvPolynomial Corep Su2Corep

namespace Hexpr

/-! ### The basis of `V n` and the action on `V 1` -/

lemma mono_li₁ (n : ℕ) : LinearIndependent ℂ (mono n) :=
  Fintype.linearIndependent_iff.mpr fun g hg k => mono_li g hg k

/-- The basis `mono n` of `V n`. -/
noncomputable def bas (n : ℕ) : Module.Basis (Fin (n + 1)) ℂ (V n) :=
  basisOfLinearIndependentOfCardEqFinrank (mono_li₁ n) (by rw [finrank_V, Fintype.card_fin])

lemma bas_apply (n : ℕ) (i : Fin (n + 1)) : bas n i = mono n i := by
  simp [bas]

/-- The coordinates in `V 1`: `u = cd u 0 • x + cd u 1 • y`. -/
noncomputable abbrev cd (u : V 1) : Fin 2 → ℂ := (bas 1).equivFun u

lemma cd_mono (i j : Fin 2) : cd (mono 1 i) j = if i = j then 1 else 0 := by
  rw [cd, ← bas_apply, Module.Basis.equivFun_self]

@[simp] lemma repr_mono (i j : Fin 2) : (bas 1).repr (mono 1 i) j = if i = j then 1 else 0 := cd_mono i j

lemma decomp1 (u : V 1) : u = cd u 0 • mono 1 0 + cd u 1 • mono 1 1 := by
  conv_lhs => rw [← (bas 1).sum_equivFun u]
  simp [Fin.sum_univ_two, bas_apply]

lemma anti_su2 (s : SU2) : anti (s, 1) = false := rfl

lemma anti_tr : anti tr = true := rfl

lemma act_su2 (s : SU2) (p : P) : act (s, 1) p = sub s.1 p := by
  rw [act_eq]; simp

/-- SU(2) on `x, y`: the columns of the matrix. -/
lemma op_su2 (s : SU2) (i : Fin 2) :
    (spin 1).op (s, 1) (mono 1 i) = s.1 0 i • mono 1 0 + s.1 1 i • mono 1 1 := by
  apply Subtype.ext
  rw [spin_op, act_su2]
  fin_cases i <;> simp [mono, sub_X, Fin.sum_univ_two, smul_eq_C_mul]

lemma kap_X (i : Fin 2) : kap (X i) = X i := by simp [kap]

/-- `T x = y`. -/
lemma op_tr0 : (spin 1).op tr (mono 1 0) = mono 1 1 := by
  apply Subtype.ext
  rw [spin_op, act_tr]
  simp [Su2Corep.T, mono, kap_X, sub_X, Fin.sum_univ_two, eps]

/-- `T y = -x`. -/
lemma op_tr1 : (spin 1).op tr (mono 1 1) = -mono 1 0 := by
  apply Subtype.ext
  rw [spin_op, act_tr]
  simp [Su2Corep.T, mono, kap_X, sub_X, Fin.sum_univ_two, eps]

lemma cd_su2 (s : SU2) (u : V 1) (j : Fin 2) :
    cd ((spin 1).op (s, 1) u) j = s.1 j 0 * cd u 0 + s.1 j 1 * cd u 1 := by
  conv_lhs => rw [decomp1 u]
  rw [map_add, op_cj, op_cj, anti_su2, op_su2, op_su2]
  simp only [cj, Bool.false_eq_true, ite_false, map_add, map_smul, smul_eq_mul, Pi.add_apply,
    Pi.smul_apply, cd_mono]
  fin_cases j <;> simp <;> ring

lemma cd_tr (u : V 1) :
    cd ((spin 1).op tr u) 0 = -conj (cd u 1) ∧ cd ((spin 1).op tr u) 1 = conj (cd u 0) := by
  have h : (spin 1).op tr u = conj (cd u 0) • mono 1 1 - conj (cd u 1) • mono 1 0 := by
    conv_lhs => rw [decomp1 u]
    rw [map_add, op_cj, op_cj, anti_tr, op_tr0, op_tr1]
    simp [cj, smul_neg, sub_eq_add_neg]
  rw [h]
  simp

/-! ### `θ : ⋀² V 1 → V 0` -/

/-- The determinant of the coordinates, as an alternating map. -/
noncomputable def detA : V 1 [⋀^Fin 2]→ₗ[ℂ] ℂ :=
  Matrix.detRowAlternating.compLinearMap (bas 1).equivFun.toLinearMap

lemma detA_apply (v : Fin 2 → V 1) : detA v = cd (v 0) 0 * cd (v 1) 1 - cd (v 0) 1 * cd (v 1) 0 :=
  (Matrix.det_fin_two (fun i => (bas 1).equivFun (v i))).trans (by simp)

noncomputable def θ0 : ⋀[ℂ]^2 (V 1) →ₗ[ℂ] ℂ := alternatingMapLinearEquiv detA

lemma θ0_det (v : Fin 2 → V 1) :
    θ0 (ιMulti ℂ 2 v) = cd (v 0) 0 * cd (v 1) 1 - cd (v 0) 1 * cd (v 1) 0 := by
  rw [θ0, alternatingMapLinearEquiv_apply_ιMulti, detA_apply]

/-- The constant `1 ∈ V 0`. -/
lemma op_one0 (g : Gr) : (spin 0).op g (mono 0 0) = mono 0 0 := by
  apply Subtype.ext
  rw [spin_op]
  simp [mono]

lemma op0 (g : Gr) (c : ℂ) : (spin 0).op g (c • mono 0 0) = cj (anti g) c • mono 0 0 := by
  rw [op_cj, op_one0]

/-- `θ = θ0 · 1`. -/
noncomputable def θ : ⋀[ℂ]^2 (V 1) →ₗ[ℂ] V 0 := LinearMap.toSpanSingleton ℂ (V 0) (mono 0 0) ∘ₗ θ0

lemma θ_apply (w : ⋀[ℂ]^2 (V 1)) : θ w = θ0 w • mono 0 0 := rfl

lemma su2_det (s : SU2) : s.1 0 0 * s.1 1 1 - s.1 0 1 * s.1 1 0 = 1 := by
  have h := (Matrix.mem_specialUnitaryGroup_iff.mp s.2).2
  rwa [Matrix.det_fin_two] at h

/-- Checking intertwining on determinants, for one group element. -/
lemma comm_one_det {g : Gr} {f : ⋀[ℂ]^2 (V 1) →ₗ[ℂ] V 0}
    (h : ∀ v, f ((extCor grading (spin 1) 2).op g (ιMulti ℂ 2 v)) = (spin 0).op g (f (ιMulti ℂ 2 v)))
    (w : ⋀[ℂ]^2 (V 1)) : f ((extCor grading (spin 1) 2).op g w) = (spin 0).op g (f w) :=
  det_induction (P := fun w => f ((extCor grading (spin 1) 2).op g w) = (spin 0).op g (f w)) h
    (fun x y hx hy => by simp only [map_add, hx, hy])
    (fun c x hx => by rw [op_cj, map_smul, hx, map_smul, op_cj]) w

theorem comm_θ : Comm (extCor grading (spin 1) 2) (spin 0) θ := by
  refine comm_of_gen (G₀ := SU2) (fun s w => comm_one_det (fun v => ?_) w) (fun w => comm_one_det (fun v => ?_) w)
  · rw [ext_det, θ_apply, θ_apply, θ0_det, θ0_det, op0, anti_su2, cd_su2, cd_su2, cd_su2, cd_su2]
    simp only [cj, Bool.false_eq_true, ite_false, RingHom.id_apply]
    congr 1
    linear_combination (cd (v 0) 0 * cd (v 1) 1 - cd (v 0) 1 * cd (v 1) 0) * su2_det s
  · change θ ((extCor grading (spin 1) 2).op tr (ιMulti ℂ 2 v)) = (spin 0).op tr (θ (ιMulti ℂ 2 v))
    rw [ext_det, θ_apply, θ_apply, θ0_det, θ0_det, op0, anti_tr, (cd_tr _).1, (cd_tr _).1, (cd_tr _).2,
      (cd_tr _).2]
    simp only [cj, ite_true, map_sub, map_mul]
    congr 1
    ring

/-! ### The conventions of one orbital -/

/-- The coordinate `V 0 ≃ ℂ`. -/
noncomputable def e0 : V 0 ≃ₗ[ℂ] ℂ := (bas 0).equivFun.trans (LinearEquiv.funUnique (Fin 1) ℂ ℂ)

lemma e0_mono : e0 (mono 0 0) = 1 := by
  simp [e0, ← bas_apply]

lemma v0_eq (u : V 0) : u = e0 u • mono 0 0 := by
  conv_lhs => rw [← (bas 0).sum_equivFun u]
  simp [e0, bas_apply]

lemma e0_op (g : Gr) (u : V 0) : e0 ((spin 0).op g u) = cj (anti g) (e0 u) := by
  conv_lhs => rw [v0_eq u, op0, map_smul, e0_mono, smul_eq_mul, mul_one]

/-- `⋀⁰ ≅ 0`: the vacuum. -/
noncomputable def b0 : V 0 →ₗ[ℂ] ⋀[ℂ]^0 (V 1) := (e0.trans (zeroEquiv ℂ (V 1)).symm).toLinearMap

lemma comm_b0 : Comm (spin 0) (extCor grading (spin 1) 0) b0 := fun g u => by
  simp only [b0, LinearEquiv.coe_coe, LinearEquiv.trans_apply, zeroEquiv_symm_apply, e0_op]
  rw [op_cj, ext_det]
  congr 2
  exact Subsingleton.elim _ _

/-- `⋀¹ ≅ 1/2`: `a†_m`. -/
noncomputable def b1 : V 1 →ₗ[ℂ] ⋀[ℂ]^1 (V 1) := (oneEquiv ℂ (V 1)).symm.toLinearMap

lemma comm_b1 : Comm (spin 1) (extCor grading (spin 1) 1) b1 := fun g v => by
  simp only [b1, LinearEquiv.coe_coe, oneEquiv_symm_apply]
  rw [ext_det]

/-- `x ∧ y = a†_α a†_β`. -/
noncomputable def e12 : ⋀[ℂ]^2 (V 1) := ιMulti ℂ 2 ![mono 1 0, mono 1 1]

/-- `⋀² ≅ 0`: `u ↦ u · x ∧ y`. -/
noncomputable def b2 : V 0 →ₗ[ℂ] ⋀[ℂ]^2 (V 1) := LinearMap.smulRight e0.toLinearMap e12

lemma b2_one : b2 (mono 0 0) = ιMulti ℂ 2 ![mono 1 0, mono 1 1] := by
  simp [b2, e0_mono, e12]

lemma θ0_e12 : θ0 e12 = 1 := by
  rw [e12, θ0_det]; simp [cd_mono]

lemma θ_b2 (u : V 0) : θ (b2 u) = u := by
  rw [θ_apply, b2, LinearMap.smulRight_apply, map_smul, θ0_e12, smul_eq_mul, mul_one]
  exact (v0_eq u).symm

lemma finrank_w2 : Module.finrank ℂ (⋀[ℂ]^2 (V 1)) = Module.finrank ℂ (V 0) := by
  rw [finrank_eq, finrank_V, finrank_V]; simp

lemma b2_bij : Function.Bijective b2 := by
  have hi : Function.Injective b2 := fun x y h => by rw [← θ_b2 x, h, θ_b2]
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank finrank_w2.symm).mp hi⟩

lemma comm_b2 : Comm (spin 0) (extCor grading (spin 1) 2) b2 := fun g u => by
  have hi : Function.Injective θ := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank finrank_w2).mpr fun z => ⟨b2 z, θ_b2 z⟩
  apply hi
  rw [θ_b2, comm_θ, θ_b2]

/-- `⋀ᵏ (V 1) = 0` for `k ≥ 3`. -/
lemma wedge_zero (k : ℕ) (w : ⋀[ℂ]^(k + 3) (V 1)) : w = 0 :=
  det_induction (P := fun w => w = 0) (fun v => by
      refine (ιMulti ℂ (k + 3)).map_linearDependent v fun hv => ?_
      have := hv.fintype_card_le_finrank
      rw [Fintype.card_fin, finrank_V] at this
      omega)
    (fun x y hx hy => by rw [hx, hy, add_zero]) (fun c x hx => by rw [hx, smul_zero]) w

/-- The number of couplings of `⋀ᵏ`, and their channel. -/
def cnt : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | _ + 3 => 0

def chOrb : ℕ → ℕ
  | 1 => 1
  | _ => 0

/-- The labels of the conventions of one orbital. -/
abbrev ROrb (k x : ℕ) := {_i : Fin (cnt k) // chOrb k = x}

noncomputable def D0 : Decomp (extCor grading (spin 1) 0) spin (ROrb 0) :=
  Decomp.ofIso 0 b0 comm_b0 (e0.trans (zeroEquiv ℂ (V 1)).symm).bijective

noncomputable def D1 : Decomp (extCor grading (spin 1) 1) spin (ROrb 1) :=
  Decomp.ofIso 1 b1 comm_b1 (oneEquiv ℂ (V 1)).symm.bijective

noncomputable def D2 : Decomp (extCor grading (spin 1) 2) spin (ROrb 2) :=
  Decomp.ofIso 0 b2 comm_b2 b2_bij

/-- No couplings for `k ≥ 3`. -/
noncomputable def Dz (k : ℕ) : Decomp (extCor grading (spin 1) (k + 3)) spin (ROrb (k + 3)) where
  a _ r := r.1.elim0
  b _ r := r.1.elim0
  ha _ r := r.1.elim0
  hb _ r := r.1.elim0
  complete w := by rw [wedge_zero k w]; exact Finset.sum_eq_zero fun i _ => i.2.1.elim0
  orth _ r := r.1.elim0

/-- **The conventions of `hexpr` for one orbital**, every number of electrons. -/
noncomputable def DOrb : ∀ k, Decomp (extCor grading (spin 1) k) spin (ROrb k)
  | 0 => D0
  | 1 => D1
  | 2 => D2
  | k + 3 => Dz k

/-- The single label of `⋀ᵏ`, `k ≤ 2`. -/
def r0 (k : ℕ) (hk : 0 < cnt k) : ROrb k (chOrb k) := ⟨⟨0, hk⟩, rfl⟩

lemma DOrb_b0 (u : V 0) : (DOrb 0).b 0 (r0 0 Nat.one_pos) u = b0 u := rfl
lemma DOrb_b1 (u : V 1) : (DOrb 1).b 1 (r0 1 Nat.one_pos) u = b1 u := rfl
lemma DOrb_b2 (u : V 0) : (DOrb 2).b 0 (r0 2 Nat.one_pos) u = b2 u := rfl

end Hexpr
