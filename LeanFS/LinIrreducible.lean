import LeanFS.LinGroup

/-!
# The channels of a linear molecule are irreducible, pairwise inequivalent, with `D = ℝ`

* `rotZ`, `flip` : the rotations about the axis and the rotation by `π` about a perpendicular axis; their action and
  that of time reversal on `E_m` (`op_rotZ`, `op_flip`, `op_T`).
* `irr_e`, `irr_zp`, `irr_zm` : **every channel is irreducible**.
* `ineq_e` : `E_m` and `E_m'` are inequivalent for `m ≠ m'` (a rotation of order `2(m + m' + 1)` separates them).
* `distinct` : **the channels `0⁺`, `0⁻`, `E_m` are irreducible and pairwise inequivalent** (infinitely many).
* `endo_real` : **`D = ℝ`** for each of them.
-/

open ComplexConjugate

namespace Corep

variable {G₀ : Type*} [Group G₀] {E : Type*} [AddCommGroup E] [Module ℂ E]
variable (ρ₀ : G₀ →* Module.End ℝ E) (T : Module.End ℝ E)
  (hl : ∀ g (c : ℂ) v, ρ₀ g (c • v) = c • ρ₀ g v) (hT : ∀ (c : ℂ) v, T (c • v) = conj c • T v)
  (hc : ∀ g, Commute T (ρ₀ g)) (h4 : T ^ 4 = 1)

/-- The elements of `G₀` act by `ρ₀`. -/
lemma ofLinT_lin (g : G₀) (v : E) : (Cor.ofLinT ρ₀ T hl hT hc h4).op (g, 1) v = ρ₀ g v := by
  change (ρ₀ g * T ^ (0 : ZMod 4).val) v = _
  rw [ZMod.val_zero, pow_zero, mul_one]

/-- The generator of `Z₄` acts by `T`. -/
lemma ofLinT_T (v : E) : (Cor.ofLinT ρ₀ T hl hT hc h4).op (1, Multiplicative.ofAdd 1) v = T v := by
  change (ρ₀ 1 * T ^ 1) v = _
  rw [map_one, pow_one, one_mul]

end Corep

namespace LinMol

open Corep Su2Corep

/-- The element `T` of the group. -/
abbrev tr : axial × Multiplicative (ZMod 4) := (1, Multiplicative.ofAdd 1)

lemma anti_tr : antiT tr = true := rfl

/-- The rotation about the axis, `diag(z, z̄)`. -/
noncomputable def rotZ (z : ℂ) (hz : z * conj z = 1) : axial :=
  ⟨mk z 0 (by simp [hz]), Or.inl (by simp [mk])⟩

/-- The rotation by `π` about a perpendicular axis, `(0, -1; 1, 0)`. -/
noncomputable def flip : axial := ⟨mk 0 1 (by simp), Or.inr (by simp [mk])⟩

/-! ### The action on `E_m` -/

lemma cE_lin (k : ℕ) (g : axial) (v : Fin 2 → ℂ) : (τ (.e k)).op (g, 1) v = rho k g v :=
  ofLinT_lin (rho k) (tE (k + 1)) (fun _ c v => lin_smul _ c v) (tE_anti (k + 1)) _ _ g v

lemma op_rotZ (k : ℕ) (z : ℂ) (hz : z * conj z = 1) (v : Fin 2 → ℂ) :
    (τ (.e k)).op (rotZ z hz, 1) v = ![z ^ (k + 1) * v 0, conj z ^ (k + 1) * v 1] := by
  refine (cE_lin k (rotZ z hz) v).trans ?_
  funext i
  fin_cases i <;> simp [rho, rotZ, lin, pw, mk, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma op_flip (k : ℕ) (v : Fin 2 → ℂ) : (τ (.e k)).op (flip, 1) v = ![(-1) ^ (k + 1) * v 1, v 0] := by
  refine (cE_lin k flip v).trans ?_
  funext i
  fin_cases i <;> simp [rho, flip, lin, pw, mk, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma op_T (k : ℕ) (v : Fin 2 → ℂ) : (τ (.e k)).op tr v = ![(-1) ^ (k + 1) * conj (v 1), conj (v 0)] :=
  ofLinT_T (rho k) (tE (k + 1)) (fun _ c v => lin_smul _ c v) (tE_anti (k + 1)) _ _ v

/-- The rotation `zz (k+1)` has different eigenvalues on the two vectors of `E_m`, `m = k + 1`. -/
lemma zz_ne (k : ℕ) : zz (k + 1) ^ (k + 1) ≠ conj (zz (k + 1)) ^ (k + 1) := fun h => by
  have := ev_inj (k + 1) (a₁ := 0) (a₂ := Fin.last (k + 1)) (by simp [ev, h])
  exact absurd (congrArg Fin.val this) (by simp)

lemma e0_mem {p : Submodule ℂ (Fin 2 → ℂ)} {c : ℂ} (hc : c ≠ 0) (h : ![c, 0] ∈ p) : ![(1 : ℂ), 0] ∈ p := by
  have := p.smul_mem c⁻¹ h
  have e : c⁻¹ • ![c, 0] = ![(1 : ℂ), 0] := by
    funext i
    fin_cases i <;> simp [hc]
  rwa [e] at this

lemma e1_mem {p : Submodule ℂ (Fin 2 → ℂ)} {c : ℂ} (hc : c ≠ 0) (h : ![0, c] ∈ p) : ![(0 : ℂ), 1] ∈ p := by
  have := p.smul_mem c⁻¹ h
  have e : c⁻¹ • ![0, c] = ![(0 : ℂ), 1] := by
    funext i
    fin_cases i <;> simp [hc]
  rwa [e] at this

lemma vec_eq (w : Fin 2 → ℂ) : w = w 0 • ![(1 : ℂ), 0] + w 1 • ![(0 : ℂ), 1] := by
  funext i
  fin_cases i <;> simp

/-- **`E_m` is irreducible already on the linear elements.** -/
theorem irr_e_lin (k : ℕ) (p : Submodule ℂ (Fin 2 → ℂ))
    (hp : ∀ g : axial, ∀ v ∈ p, (τ (.e k)).op (g, 1) v ∈ p) : p = ⊥ ∨ p = ⊤ := by
  have hab := zz_ne k
  have hrot : ∀ v ∈ p, ![zz (k + 1) ^ (k + 1) * v 0, conj (zz (k + 1)) ^ (k + 1) * v 1] ∈ p := fun v hv => by
    have h := hp (rotZ (zz (k + 1)) (zz_conj (k + 1))) v hv
    rwa [op_rotZ] at h
  have hflip : ∀ v ∈ p, ![(-1) ^ (k + 1) * v 1, v 0] ∈ p := fun v hv => by
    have h := hp flip v hv
    rwa [op_flip] at h
  generalize zz (k + 1) ^ (k + 1) = a at hab hrot
  generalize conj (zz (k + 1)) ^ (k + 1) = b at hab hrot
  by_cases h : p = ⊥
  · exact Or.inl h
  right
  obtain ⟨v, hvp, hv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have h0 : ![v 0, 0] ∈ p := by
    have h1 : (a - b) • ![v 0, 0] ∈ p := by
      have e : (a - b) • ![v 0, 0] = ![a * v 0, b * v 1] - b • v := by
        funext i
        fin_cases i <;> simp
        ring
      rw [e]
      exact p.sub_mem (hrot v hvp) (p.smul_mem b hvp)
    have := p.smul_mem (a - b)⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hab), one_smul] at this
  have h1 : ![0, v 1] ∈ p := by
    have h1 : (b - a) • ![0, v 1] ∈ p := by
      have e : (b - a) • ![0, v 1] = ![a * v 0, b * v 1] - a • v := by
        funext i
        fin_cases i <;> simp
        ring
      rw [e]
      exact p.sub_mem (hrot v hvp) (p.smul_mem a hvp)
    have := p.smul_mem (b - a)⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hab.symm), one_smul] at this
  have hv01 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra hcon
    obtain ⟨c0, c1⟩ := not_or.mp hcon
    refine hv ?_
    funext i
    fin_cases i <;> simp [not_not.mp c0, not_not.mp c1]
  have he : ![(1 : ℂ), 0] ∈ p ∧ ![(0 : ℂ), 1] ∈ p := by
    rcases hv01 with c | c
    · have e0 := e0_mem c h0
      exact ⟨e0, by simpa using hflip _ e0⟩
    · have e1 := e1_mem c h1
      have h' : ![(-1 : ℂ) ^ (k + 1), 0] ∈ p := by simpa using hflip _ e1
      exact ⟨e0_mem (pow_ne_zero _ (by norm_num)) h', e1⟩
  refine eq_top_iff.mpr fun w _ => ?_
  rw [vec_eq w]
  exact p.add_mem (p.smul_mem _ he.1) (p.smul_mem _ he.2)

/-- **`E_m` is irreducible.** -/
theorem irr_e (k : ℕ) : Irreducible (τ (.e k)) :=
  ⟨inferInstanceAs (Nontrivial (Fin 2 → ℂ)), fun p hp => irr_e_lin k p fun g => hp (g, 1)⟩

/-- **`D = ℝ` for `E_m`.** -/
theorem endo_e (k : ℕ) {f : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)} (hf : Comm (τ (.e k)) (τ (.e k)) f) :
    ∃ r : ℝ, ∀ v, f v = (r : ℂ) • v := by
  have hab := zz_ne k
  have r0 := hf (rotZ (zz (k + 1)) (zz_conj (k + 1)), 1) ![1, 0]
  have r1 := hf (rotZ (zz (k + 1)) (zz_conj (k + 1)), 1) ![0, 1]
  rw [op_rotZ, op_rotZ] at r0 r1
  generalize zz (k + 1) ^ (k + 1) = a at hab r0 r1
  generalize conj (zz (k + 1)) ^ (k + 1) = b at hab r0 r1
  have e0 : ![a * (![(1 : ℂ), 0] 0), b * (![(1 : ℂ), 0] 1)] = a • ![(1 : ℂ), 0] := by
    funext i
    fin_cases i <;> simp
  have e1 : ![a * (![(0 : ℂ), 1] 0), b * (![(0 : ℂ), 1] 1)] = b • ![(0 : ℂ), 1] := by
    funext i
    fin_cases i <;> simp
  rw [e0, map_smul] at r0
  rw [e1, map_smul] at r1
  have hu1 : f ![1, 0] 1 = 0 := by
    have h : a * f ![1, 0] 1 = b * f ![1, 0] 1 := by simpa using congrFun r0 1
    exact (mul_eq_mul_right_iff.mp h).resolve_left hab
  have hw0 : f ![0, 1] 0 = 0 := by
    have h : b * f ![0, 1] 0 = a * f ![0, 1] 0 := by simpa using congrFun r1 0
    exact (mul_eq_mul_right_iff.mp h).resolve_left hab.symm
  have hfl := hf (flip, 1) ![1, 0]
  rw [op_flip, op_flip] at hfl
  have hT := hf tr ![1, 0]
  rw [op_T, op_T] at hT
  have ef : ![(-1 : ℂ) ^ (k + 1) * (![(1 : ℂ), 0] 1), ![(1 : ℂ), 0] 0] = ![(0 : ℂ), 1] := by
    funext i
    fin_cases i <;> simp
  have eT : ![(-1 : ℂ) ^ (k + 1) * conj (![(1 : ℂ), 0] 1), conj (![(1 : ℂ), 0] 0)] = ![(0 : ℂ), 1] := by
    funext i
    fin_cases i <;> simp
  rw [ef] at hfl
  rw [eT] at hT
  have hw1 : f ![0, 1] 1 = f ![1, 0] 0 := by simpa using congrFun hfl 1
  have hre : f ![0, 1] 1 = conj (f ![1, 0] 0) := by simpa using congrFun hT 1
  have hr : f ![1, 0] 0 = ((f ![1, 0] 0).re : ℂ) := (Complex.conj_eq_iff_re.mp (hre.symm.trans hw1)).symm
  refine ⟨(f ![1, 0] 0).re, fun v => ?_⟩
  conv_lhs => rw [vec_eq v]
  rw [map_add, map_smul, map_smul, ← hr]
  funext i
  fin_cases i
  · simp [hw0, mul_comm]
  · simp [hu1, hw1, mul_comm]

/-! ### Different `m` -/

/-- `zz n` is a primitive root of unity of order `2 (n + 1)`. -/
lemma zz_prim (n : ℕ) : IsPrimitiveRoot (zz n) (2 * (n + 1)) := by
  have h := Complex.isPrimitiveRoot_exp (2 * (n + 1)) (by omega)
  have e : zz n = Complex.exp (2 * Real.pi * Complex.I / ((2 * (n + 1) : ℕ) : ℂ)) := by
    have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [zz]
    congr 1
    push_cast
    rw [div_eq_div_iff hn (mul_ne_zero two_ne_zero hn)]
    ring
  rwa [e]

/-- **`E_m` and `E_m'` are inequivalent** for `m ≠ m'`. -/
theorem ineq_e {k k' : ℕ} (h : k ≠ k') (f : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ))
    (hf : Comm (τ (.e k)) (τ (.e k')) f) : ¬ Function.Bijective f := fun hb => by
  have hp := zz_prim (k + k' + 2)
  have hz1 : zz (k + k' + 2) ^ (k + 1) ≠ zz (k + k' + 2) ^ (k' + 1) := fun e => by
    have := hp.pow_inj (by omega) (by omega) e
    omega
  have hz2 : zz (k + k' + 2) ^ (k + 1) ≠ conj (zz (k + k' + 2)) ^ (k' + 1) := fun e => by
    have h1 : zz (k + k' + 2) ^ (k + 1 + (k' + 1)) = 1 := by
      rw [pow_add, e, ← mul_pow, mul_comm, zz_conj, one_pow]
    exact hp.pow_ne_one_of_pos_of_lt (by omega) (by omega) h1
  have r0 := hf (rotZ (zz (k + k' + 2)) (zz_conj (k + k' + 2)), 1) ![1, 0]
  rw [op_rotZ, op_rotZ] at r0
  generalize zz (k + k' + 2) ^ (k + 1) = a at hz1 hz2 r0
  generalize zz (k + k' + 2) ^ (k' + 1) = b at hz1 r0
  generalize conj (zz (k + k' + 2)) ^ (k' + 1) = c at hz2 r0
  generalize conj (zz (k + k' + 2)) ^ (k + 1) = d at r0
  have e0 : ![a * (![(1 : ℂ), 0] 0), d * (![(1 : ℂ), 0] 1)] = a • ![(1 : ℂ), 0] := by
    funext i
    fin_cases i <;> simp
  rw [e0, map_smul] at r0
  have hu0 : f ![1, 0] 0 = 0 := by
    have h : a * f ![1, 0] 0 = b * f ![1, 0] 0 := by simpa using congrFun r0 0
    exact (mul_eq_mul_right_iff.mp h).resolve_left hz1
  have hu1 : f ![1, 0] 1 = 0 := by
    have h : a * f ![1, 0] 1 = c * f ![1, 0] 1 := by simpa using congrFun r0 1
    exact (mul_eq_mul_right_iff.mp h).resolve_left hz2
  have hzero : f ![1, 0] = f 0 := by
    rw [map_zero]
    funext i
    fin_cases i
    · exact hu0
    · exact hu1
  have := congrFun (hb.1 hzero) 0
  simp at this

/-! ### The one-dimensional channels -/

lemma op_zp (g : axial × Multiplicative (ZMod 4)) (z : ℂ) : (τ .zp).op g z = cj (antiT g) z := rfl

lemma op_zm_flip (z : ℂ) : (τ .zm).op (flip, 1) z = -z := by
  have e : (τ .zm).op (flip, 1) z = eps flip.1.1 * z := by
    change (rhoM flip * Complex.conjAe.toLinearMap ^ (0 : ZMod 4).val) z = _
    rw [ZMod.val_zero, pow_zero, mul_one]
    rfl
  rw [e]
  simp [eps, flip, mk]

lemma op_zm_T (z : ℂ) : (τ .zm).op tr z = conj z := by
  change (rhoM 1 * Complex.conjAe.toLinearMap ^ 1) z = _
  rw [map_one, pow_one, one_mul]
  rfl

theorem irr_zp : Irreducible (τ .zp) :=
  ⟨inferInstanceAs (Nontrivial ℂ), fun p _ => Ideal.eq_bot_or_top (show Ideal ℂ from p)⟩

theorem irr_zm : Irreducible (τ .zm) :=
  ⟨inferInstanceAs (Nontrivial ℂ), fun p _ => Ideal.eq_bot_or_top (show Ideal ℂ from p)⟩

lemma flip_zp (z : ℂ) : (τ .zp).op (flip, 1) z = z := by
  rw [op_zp, cj_eq]
  rfl

/-- `0⁺` and `0⁻` are inequivalent: the rotation by `π` about a perpendicular axis separates them. -/
lemma ineq_pm (f : ℂ →ₗ[ℂ] ℂ) (hf : Comm (τ .zp) (τ .zm) f) : ¬ Function.Bijective f := fun hb => by
  have h := hf (flip, 1) 1
  rw [flip_zp, op_zm_flip] at h
  have h0 : f 1 = f 0 := by
    rw [map_zero]
    linear_combination (1 / 2 : ℂ) * h
  exact one_ne_zero (hb.1 h0)

lemma ineq_mp (f : ℂ →ₗ[ℂ] ℂ) (hf : Comm (τ .zm) (τ .zp) f) : ¬ Function.Bijective f := fun hb => by
  have h := hf (flip, 1) 1
  rw [flip_zp, op_zm_flip, map_neg] at h
  have h0 : f 1 = f 0 := by
    rw [map_zero]
    linear_combination (-1 / 2 : ℂ) * h
  exact one_ne_zero (hb.1 h0)

lemma ineq_12 (f : ℂ →ₗ[ℂ] (Fin 2 → ℂ)) : ¬ Function.Bijective f := fun hb => by
  have := (LinearEquiv.ofBijective f hb).finrank_eq
  rw [Module.finrank_self, Module.finrank_fin_fun] at this
  omega

lemma ineq_21 (f : (Fin 2 → ℂ) →ₗ[ℂ] ℂ) : ¬ Function.Bijective f := fun hb => by
  have := (LinearEquiv.ofBijective f hb).finrank_eq
  rw [Module.finrank_self, Module.finrank_fin_fun] at this
  omega

/-- **The channels of a linear molecule are irreducible and pairwise inequivalent.** -/
theorem distinct : Distinct τ := by
  refine ⟨fun x => match x with | .zp => irr_zp | .zm => irr_zm | .e k => irr_e k, fun x y hxy f hf hb => ?_⟩
  rcases x with _ | _ | k <;> rcases y with _ | _ | k'
  · exact absurd rfl hxy
  · exact ineq_pm f hf hb
  · exact ineq_12 f hb
  · exact ineq_mp f hf hb
  · exact absurd rfl hxy
  · exact ineq_12 f hb
  · exact ineq_21 f hb
  · exact ineq_21 f hb
  · exact ineq_e (fun h => hxy (by rw [h])) f hf hb

/-- `D = ℝ` for `0⁻`. -/
lemma endo_m {f : ℂ →ₗ[ℂ] ℂ} (hf : Comm (τ .zm) (τ .zm) f) : ∃ r : ℝ, ∀ v, f v = (r : ℂ) • v := by
  have h := hf tr 1
  rw [op_zm_T, op_zm_T, map_one] at h
  refine ⟨(f 1).re, fun z => ?_⟩
  rw [Complex.conj_eq_iff_re.mp h.symm, smul_eq_mul, mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

/-- **`D = ℝ`**: every self-intertwiner of a channel is a real multiple of the identity. -/
theorem endo_real : ∀ (x : Ch) {f : X x →ₗ[ℂ] X x}, Comm (τ x) (τ x) f → ∃ r : ℝ, ∀ v, f v = (r : ℂ) • v
  | .zp, f, hf => by
    obtain ⟨r, hr⟩ := triv_endo gradingT (g := tr) anti_tr ⟨f, hf⟩
    exact ⟨r, fun z => hr z⟩
  | .zm, _, hf => endo_m hf
  | .e k, _, hf => endo_e k hf

end LinMol
