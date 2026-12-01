import LeanFS.OStar
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Twisting by a real character; the channels `A₂`, `T₂`, `E₂` of `O*`

* `Cor.twist χ ρ` : `g ↦ χ(g) ρ(g)` for a real character `χ` (the product `χ ⊗ ρ` with a one-dimensional
  channel). It has the same invariant subspaces and the same intertwiners as `ρ` (`irr_twist`, `comm_twist`).
* `pA2` : `x⁵y - xy⁵ = xy(x⁴ - y⁴) ∈ V 6` (proportional to `|3 2⟩ - |3 -2⟩`). Every element of `O*` maps it to `±`
  itself (`sub_A2`), which defines **the sign character `chi`** of `O*` (`chi_d4 : χ(C4) = -1`, `chi_r3 : χ(C3) = 1`).
* `cA2`, `cT2`, `cE2` : **`A₂ = χ ⊗ A₁`, `T₂ = χ ⊗ T₁`, `E₂ = Γ₇ = χ ⊗ E₁`**: irreducible (`irr_A2`, …), `D = ℝ`
  (`endo_tw`), with the same `T` as the untwisted channel (`twist_T`).
* `embA2`, `comm_embA2` : `A₂` is the line of `xy(x⁴ - y⁴)` in spin `3`.
-/

open ComplexConjugate MvPolynomial

namespace Corep

variable {G : Type*} [Group G] {anti : G → Bool} {E F : Type*} [AddCommGroup E] [Module ℂ E]
  [AddCommGroup F] [Module ℂ F]

/-- **The twist by a real character**: `g ↦ χ(g) ρ(g)`. -/
noncomputable def Cor.twist (χ : G →* ℝ) (ρ : Cor anti E) : Cor anti E where
  op :=
    { toFun := fun g => χ g • ρ.op g
      map_one' := by rw [map_one, map_one, one_smul]
      map_mul' := fun g h => by rw [map_mul, map_mul, smul_mul_smul_comm] }
  semilinear g c v := by
    change χ g • ρ.op g (c • v) = _ • χ g • ρ.op g v
    rw [ρ.semilinear, ← Complex.coe_smul, ← Complex.coe_smul, smul_comm]

variable (χ : G →* ℝ)

lemma twist_op (ρ : Cor anti E) (g : G) (v : E) : (ρ.twist χ).op g v = (χ g : ℂ) • ρ.op g v :=
  (Complex.coe_smul _ _).symm

lemma chi_ne (g : G) : (χ g : ℂ) ≠ 0 := fun h => by
  have := map_mul χ g g⁻¹
  rw [mul_inv_cancel, map_one] at this
  have h' : χ g = 0 := by exact_mod_cast h
  rw [h', zero_mul] at this
  exact one_ne_zero this

/-- The twist has the same invariant subspaces. -/
theorem irr_twist {ρ : Cor anti E} (hρ : Irreducible ρ) : Irreducible (ρ.twist χ) :=
  ⟨hρ.1, fun p hp => hρ.2 p fun g v hv => by
    have h := p.smul_mem ((χ g : ℂ)⁻¹) (hp g v hv)
    rwa [twist_op, smul_smul, inv_mul_cancel₀ (chi_ne χ g), one_smul] at h⟩

/-- **The twist has the same intertwiners.** -/
theorem comm_twist {ρ : Cor anti E} {σ : Cor anti F} {f : E →ₗ[ℂ] F} :
    Comm (ρ.twist χ) (σ.twist χ) f ↔ Comm ρ σ f :=
  ⟨fun h g v => by
    have := h g v
    rw [twist_op, twist_op, map_smul] at this
    exact smul_right_injective F (chi_ne χ g) this,
   fun h g v => by rw [twist_op, twist_op, map_smul, h]⟩

end Corep

namespace OStar

open Corep Su2Corep SpinRestrict

/-! ### Polynomial identities -/

/-- `(1 - i)/2`, `(1 + i)/2`: the entries of `C3`. -/
noncomputable def ca : ℂ := (1 - Complex.I) / 2
noncomputable def cb : ℂ := (1 + Complex.I) / 2

lemma conj_ca : conj ca = cb := by
  rw [ca, cb, map_div₀, map_sub, map_one, Complex.conj_I, map_ofNat, sub_neg_eq_add]

lemma ca2 : ca ^ 2 = -Complex.I / 2 := by rw [ca]; linear_combination (1 / 4 : ℂ) * Complex.I_sq
lemma cb2 : cb ^ 2 = Complex.I / 2 := by rw [cb]; linear_combination (1 / 4 : ℂ) * Complex.I_sq
lemma cab : ca * cb = 1 / 2 := by rw [ca, cb]; linear_combination (-1 / 4 : ℂ) * Complex.I_sq
lemma ca4 : ca ^ 4 = -1 / 4 := by linear_combination (ca ^ 2 - Complex.I / 2) * ca2 + (1 / 4 : ℂ) * Complex.I_sq
lemma cb4 : cb ^ 4 = -1 / 4 := by linear_combination (cb ^ 2 + Complex.I / 2) * cb2 + (1 / 4 : ℂ) * Complex.I_sq

lemma r3_00 : r3.1.1 0 0 = ca := rfl
lemma r3_10 : r3.1.1 1 0 = ca := rfl
lemma r3_01 : r3.1.1 0 1 = -cb := by
  rw [← conj_ca]
  rfl
lemma r3_11 : r3.1.1 1 1 = cb := by
  rw [← conj_ca]
  rfl

lemma zz4 : zz 3 ^ 4 = -1 := by
  rw [zz, ← Complex.exp_nat_mul]
  have : ((4 : ℕ) : ℂ) * (Real.pi * Complex.I / ((3 : ℕ) + 1)) = Real.pi * Complex.I := by
    push_cast
    ring
  rw [this, Complex.exp_pi_mul_I]

lemma zz4' : conj (zz 3) ^ 4 = -1 := by rw [← map_pow, zz4, map_neg, map_one]

lemma eval_sub0 (M : Matrix (Fin 2) (Fin 2) ℂ) (x : Fin 2 → ℂ) :
    eval x (sub M (X 0)) = M 0 0 * x 0 + M 1 0 * x 1 := by simp [sub_X, Fin.sum_univ_two]

lemma eval_sub1 (M : Matrix (Fin 2) (Fin 2) ℂ) (x : Fin 2 → ℂ) :
    eval x (sub M (X 1)) = M 0 1 * x 0 + M 1 1 * x 1 := by simp [sub_X, Fin.sum_univ_two]

lemma sub_smul' (M : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ) (q : P) : sub M (c • q) = c • sub M q := by
  rw [smul_eq_C_mul, map_mul, sub_C, ← smul_eq_C_mul]

lemma T_X0 : Su2Corep.T (X 0) = X 1 := by simp [Su2Corep.T, kap, sub_X, Fin.sum_univ_two, eps]
lemma T_X1 : Su2Corep.T (X 1) = -X 0 := by simp [Su2Corep.T, kap, sub_X, Fin.sum_univ_two, eps]

/-! ### The sign character -/

/-- `xy(x⁴ - y⁴)`. -/
noncomputable def pA2 : P := X 0 ^ 5 * X 1 - X 0 * X 1 ^ 5

lemma pA2_hom : pA2.IsHomogeneous 6 :=
  ((isHomogeneous_X_pow (0 : Fin 2) 5).mul (isHomogeneous_X ℂ (1 : Fin 2))).sub
    ((isHomogeneous_X ℂ (0 : Fin 2)).mul (isHomogeneous_X_pow (1 : Fin 2) 5))

lemma pA2_ne : pA2 ≠ 0 := fun h => by
  have := congrArg (eval ![1, 2]) h
  norm_num [pA2] at this

lemma pA2_ne' : -pA2 ≠ pA2 := fun h => pA2_ne (by
  have : (2 : ℂ) • pA2 = 0 := by rw [two_smul]; nth_rw 1 [← h]; exact neg_add_cancel _
  exact (smul_eq_zero.mp this).resolve_left two_ne_zero)

lemma sub_d4_A2 : sub d4.1.1 pA2 = -pA2 := by
  apply MvPolynomial.funext
  intro x
  simp only [pA2, map_sub, map_mul, map_pow, map_neg, eval_sub0, eval_sub1, eval_X, d4_00, d4_01, d4_10, d4_11]
  linear_combination (x 0 ^ 5 * x 1) * (zz 3 ^ 4 * zz_conj 3 + zz4) -
    (x 0 * x 1 ^ 5) * (conj (zz 3) ^ 4 * zz_conj 3 + zz4')

lemma sub_r3_A2 : sub r3.1.1 pA2 = pA2 := by
  apply MvPolynomial.funext
  intro x
  simp only [pA2, map_sub, map_mul, map_pow, eval_sub0, eval_sub1, eval_X, r3_00, r3_01, r3_10, r3_11]
  have h1 : ca ^ 5 * cb = -1 / 8 := by linear_combination (ca * cb) * ca4 + (-1 / 4 : ℂ) * cab
  have h2 : ca * cb ^ 5 = -1 / 8 := by linear_combination (ca * cb) * cb4 + (-1 / 4 : ℂ) * cab
  linear_combination ((x 0 + x 1) ^ 5 * (x 1 - x 0)) * h1 - ((x 0 + x 1) * (x 1 - x 0) ^ 5) * h2

lemma T_A2 : Su2Corep.T pA2 = pA2 := by
  simp only [pA2, map_sub, map_mul, map_pow, T_X0, T_X1]
  ring

lemma sub_inv_sub (x : SU2) (q : P) : sub x⁻¹.1 (sub x.1 q) = q := by
  have e : x⁻¹.1 * x.1 = 1 := congrArg Subtype.val (inv_mul_cancel x)
  rw [← RingHom.comp_apply, ← Su2Corep.sub_mul, e, sub_one]
  rfl

/-- **Every element of `O*` maps `xy(x⁴ - y⁴)` to `±` itself.** -/
lemma sub_A2 {x : SU2} (hx : x ∈ Ostar) : sub x.1 pA2 = pA2 ∨ sub x.1 pA2 = -pA2 := by
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact Or.inr sub_d4_A2
    · exact Or.inl sub_r3_A2
  | one =>
    left
    change sub 1 pA2 = pA2
    rw [sub_one]
    rfl
  | mul x y _ _ hx hy =>
    have e : sub (x * y).1 pA2 = sub x.1 (sub y.1 pA2) := by
      change sub (x.1 * y.1) pA2 = _
      rw [Su2Corep.sub_mul]
      rfl
    rw [e]
    rcases hy with h | h <;> rcases hx with h' | h' <;> simp [h, h', map_neg]
  | inv x _ hx =>
    have key := sub_inv_sub x pA2
    rcases hx with h | h
    · left
      rwa [h] at key
    · right
      rw [h, map_neg] at key
      exact neg_eq_iff_eq_neg.mp key

open Classical in
/-- The sign of an element of `O*` on `xy(x⁴ - y⁴)`. -/
noncomputable def chiF (g : Ostar) : ℝ := if sub g.1.1 pA2 = pA2 then 1 else -1

lemma chi_spec (g : Ostar) : sub g.1.1 pA2 = ((chiF g : ℝ) : ℂ) • pA2 := by
  unfold chiF
  rcases sub_A2 g.2 with h | h <;> simp [h, pA2_ne']

/-- **The sign character of `O*`**: `g (xy(x⁴ - y⁴)) = χ(g) xy(x⁴ - y⁴)`. -/
noncomputable def chi : Ostar →* ℝ where
  toFun := chiF
  map_one' := by simp [chiF, sub_one]
  map_mul' g h := by
    have e : sub (g * h).1.1 pA2 = sub g.1.1 (sub h.1.1 pA2) := by
      change sub (g.1.1 * h.1.1) pA2 = _
      rw [Su2Corep.sub_mul]
      rfl
    rw [chi_spec, chi_spec h, sub_smul', chi_spec g, smul_smul] at e
    have := smul_left_injective ℂ pA2_ne e
    exact_mod_cast this.trans (mul_comm _ _)

lemma chi_apply (g : Ostar) : chi g = chiF g := rfl

lemma chi_d4 : chi d4 = -1 := by simp [chi_apply, chiF, sub_d4_A2, pA2_ne']
lemma chi_r3 : chi r3 = 1 := by simp [chi_apply, chiF, sub_r3_A2]

/-- The character on `O* × Z₄` (trivial on `T`). -/
noncomputable def chiT : Ostar × Multiplicative (ZMod 4) →* ℝ := chi.comp (MonoidHom.fst _ _)

/-! ### The channels `A₂`, `T₂`, `E₂` -/

/-- `A₂ = χ ⊗ A₁`. -/
noncomputable abbrev cA2 : Cor (antiT (G₀ := Ostar)) (V 0) := (spinH Ostar 0).twist chiT
/-- `E₂ = Γ₇ = χ ⊗ E₁`. -/
noncomputable abbrev cE2 : Cor (antiT (G₀ := Ostar)) (V 1) := (spinH Ostar 1).twist chiT
/-- `T₂ = χ ⊗ T₁`. -/
noncomputable abbrev cT2 : Cor (antiT (G₀ := Ostar)) (V 2) := (spinH Ostar 2).twist chiT

theorem irr_A2 : Irreducible cA2 := irr_twist chiT irr_A1
theorem irr_E2 : Irreducible cE2 := irr_twist chiT irr_E1
theorem irr_T2 : Irreducible cT2 := irr_twist chiT irr_T1

/-- **`D = ℝ` for the twisted spins `n/2`, `n ≤ 3`.** -/
theorem endo_tw {n : ℕ} (hn : n ≤ 3) {f : V n →ₗ[ℂ] V n}
    (hf : Comm ((spinH Ostar n).twist chiT) ((spinH Ostar n).twist chiT) f) : ∃ x : ℝ, ∀ v, f v = (x : ℂ) • v :=
  endo_O hn ((comm_twist chiT).mp hf)

/-- The twist does not change `T`. -/
lemma twist_T {E : Type*} [AddCommGroup E] [Module ℂ E] (ρ : Cor (antiT (G₀ := Ostar)) E) (v : E) :
    (ρ.twist chiT).op (1, Multiplicative.ofAdd 1) v = ρ.op (1, Multiplicative.ofAdd 1) v := by
  rw [twist_op]
  simp [chiT]

lemma twist_lin {E : Type*} [AddCommGroup E] [Module ℂ E] (ρ : Cor (antiT (G₀ := Ostar)) E) (h : Ostar) (v : E) :
    (ρ.twist chiT).op (h, 1) v = (chi h : ℂ) • ρ.op (h, 1) v := twist_op _ _ _ _

/-! ### `A₂` inside spin `3` -/

/-- `v ↦ v · xy(x⁴ - y⁴)`, `V 0 → V 6`. -/
noncomputable def embA2 : V 0 →ₗ[ℂ] V 6 where
  toFun v := ⟨v.1 * pA2, by simpa using v.2.mul pA2_hom⟩
  map_add' v w := Subtype.ext (add_mul v.1 w.1 pA2)
  map_smul' c v := Subtype.ext (by
    change (c • v.1) * pA2 = c • (v.1 * pA2)
    rw [smul_mul_assoc])

/-- **`A₂` is the line of `xy(x⁴ - y⁴)` in spin `3`.** -/
theorem comm_embA2 : Comm cA2 (spinH Ostar 6) embA2 := by
  refine comm_of_gen (fun h v => Subtype.ext ?_) (fun v => Subtype.ext ?_)
  · rw [twist_lin]
    change ((chi h : ℂ) • ((spinH Ostar 0).op (h, 1) v).1) * pA2 = ((spinH Ostar 6).op (h, 1) (embA2 v)).1
    rw [spinH_lin, spinH_lin]
    change _ = sub h.1.1 (v.1 * pA2)
    rw [map_mul, chi_spec, smul_mul_assoc, mul_smul_comm]
    rfl
  · rw [twist_T, spinH_T, spinH_T]
    change ((spin 0).op tr v).1 * pA2 = ((spin 6).op tr (embA2 v)).1
    rw [spin_op, spin_op, act_tr, act_tr]
    change _ = Su2Corep.T (v.1 * pA2)
    rw [map_mul, T_A2]

lemma embA2_ne : embA2 ≠ 0 := fun h => by
  have := congrArg Subtype.val (LinearMap.congr_fun h (mono 0 0))
  change (mono 0 0).1 * pA2 = 0 at this
  exact mul_ne_zero (fun h0 => mono_ne 0 0 (Subtype.ext h0)) pA2_ne this

end OStar
