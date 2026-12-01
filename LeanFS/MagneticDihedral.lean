import LeanFS.HoleD
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Example: channels that are not self-dual (magnetic dihedral group)

The dihedral group `D_m` (`r i` rotations, linear; `sr i` antilinear). It is the magnetic point group `n2'2'`
(the rotations `C_n`, and time reversal times the two-fold rotations `C₂'`): `m = n` for the single group and
`m = 2n` for the double group, where `(T C₂')² = T² C₂'² = 1` and the channels with `μⁿ = -1` are the spinor ones.
The channels are the `m`-th roots of unity `μ` (`Ch m`): `χ_μ` on `ℂ` with `r i ↦ μⁱ`, `sr i ↦ μ⁻ⁱ · conj`.
* `distinct` : the channels are irreducible and inequivalent; `endo_real` : **`D = ℝ` for each of them**.
* `forms` : reference forms with **`dual μ = μ̄`**; `dual_forced` : every choice of `Forms` has this dual, so it is
  not a convention; `dual_eq_iff` : `χ_μ` is self-dual exactly when `μ = ±1`; `exists_not_self_dual` : for
  `m ≥ 3` there is a channel that is not self-dual (`μ = e^{2πi/m}`).
* `adj_eq` : the adjoint `D_μ → D_μ̄` of `FormD` is the identity of `ℝ`.

So `D = ℝ` does not imply self-dual for corepresentations (for groups it does, by Frobenius–Schur): this is why
`Corep.Forms` carries a dual channel even when `D = ℝ`.
-/

open TensorProduct ComplexConjugate DihedralGroup

namespace Corep.MagD

variable {m : ℕ}

/-- `sr i` is antilinear. -/
def anti : DihedralGroup m → Bool
  | r _ => false
  | sr _ => true

theorem grading : IsGrading (anti (m := m)) := by
  intro g h; cases g <;> cases h <;> rfl

/-- The channels: the `m`-th roots of unity. -/
abbrev Ch (m : ℕ) := {μ : ℂ // μ ^ m = 1}

noncomputable instance : DecidableEq (Ch m) := Classical.decEq _

variable [NeZero m]

variable (μ : Ch m)

omit [NeZero m] in
lemma pow_mod' (k : ℕ) : μ.1 ^ (k % m) = μ.1 ^ k := by
  conv_rhs => rw [← Nat.mod_add_div k m, pow_add, pow_mul, μ.2, one_pow, mul_one]

/-- `μⁱ`. -/
noncomputable def c (i : ZMod m) : ℂ := μ.1 ^ i.val

lemma c_add (i j : ZMod m) : c μ (i + j) = c μ i * c μ j := by
  rw [c, ZMod.val_add, pow_mod', pow_add]; rfl

omit [NeZero m] in
lemma c_zero : c μ 0 = 1 := by simp [c]

omit [NeZero m] in
lemma c_one : c μ 1 = μ.1 := by rw [c, ZMod.val_one_eq_one_mod, pow_mod', pow_one]

lemma norm_eq_one : ‖μ.1‖ = 1 := by
  have h : ‖μ.1‖ ^ m = 1 := by rw [← norm_pow, μ.2, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne m)).mp h

lemma conj_mul_self : conj μ.1 * μ.1 = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_eq_one]; simp

lemma conj_c (i : ZMod m) : conj (c μ i) = c μ (-i) := by
  have h1 : conj (c μ i) * c μ i = 1 := by rw [c, map_pow, ← mul_pow, conj_mul_self, one_pow]
  have h2 : c μ (-i) * c μ i = 1 := by rw [← c_add, neg_add_cancel, c_zero]
  exact mul_right_cancel₀ (fun h => by simp [h] at h1) (h1.trans h2.symm)

/-- The operators of `χ_μ`. -/
noncomputable def opF : DihedralGroup m → Module.End ℝ ℂ
  | r i => LinearMap.mulLeft ℝ (c μ i)
  | sr i => LinearMap.mulLeft ℝ (c μ (-i)) ∘ₗ Complex.conjAe.toLinearMap

omit [NeZero m] in
lemma opF_r (i : ZMod m) (z : ℂ) : opF μ (r i) z = c μ i * z := rfl

omit [NeZero m] in
lemma opF_sr (i : ZMod m) (z : ℂ) : opF μ (sr i) z = c μ (-i) * conj z := rfl

/-- **The corepresentation `χ_μ`.** -/
noncomputable def χ : Cor (anti (m := m)) ℂ where
  op :=
    { toFun := opF μ
      map_one' := LinearMap.ext fun z => by
        rw [one_def, opF_r, c_zero, one_mul]; rfl
      map_mul' := fun g h => LinearMap.ext fun z => by
        rw [mul_apply_eq_comp]
        cases g <;> cases h
        · rw [r_mul_r, opF_r, opF_r, opF_r, c_add, mul_assoc]
        · rw [r_mul_sr, opF_sr, opF_r, opF_sr, ← mul_assoc, ← c_add]; congr 2; ring
        · rw [sr_mul_r, opF_sr, opF_r, opF_sr, map_mul, conj_c, ← mul_assoc, ← c_add]; congr 2; ring
        · rw [sr_mul_sr, opF_r, opF_sr, opF_sr, map_mul, conj_c, Complex.conj_conj, ← mul_assoc, ← c_add]
          congr 2; ring }
  semilinear g a z := by
    cases g
    · change c μ _ * (a * z) = _ • (c μ _ * z); simp only [anti, Bool.false_eq_true, ↓reduceIte, smul_eq_mul]; ring
    · change c μ _ * conj (a * z) = _ • (c μ _ * conj z); simp only [anti, ↓reduceIte, smul_eq_mul, map_mul]; ring

lemma χ_r (i : ZMod m) (z : ℂ) : (χ μ).op (r i) z = c μ i * z := rfl

lemma χ_sr (i : ZMod m) (z : ℂ) : (χ μ).op (sr i) z = c μ (-i) * conj z := rfl

omit [NeZero m] in
lemma triv_op (g : DihedralGroup m) (z : ℂ) : (triv grading).op g z = cj (anti g) z := rfl

/-- The channels. -/
noncomputable def τ : ∀ _ : Ch m, Cor (anti (m := m)) ℂ := χ

theorem irr : Irreducible (χ μ) :=
  ⟨inferInstanceAs (Nontrivial ℂ), fun p _ => Ideal.eq_bot_or_top (show Ideal ℂ from p)⟩

lemma lin_eq (f : ℂ →ₗ[ℂ] ℂ) (z : ℂ) : f z = z * f 1 := by
  rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

/-- An intertwiner `χ_μ → χ_ν` that is not zero forces `μ = ν`. -/
theorem eq_of_comm {μ ν : Ch m} {f : ℂ →ₗ[ℂ] ℂ} (hf : Comm (χ μ) (χ ν) f) (h0 : f ≠ 0) : μ = ν := by
  have h := hf (r 1) 1
  rw [χ_r, χ_r, c_one, c_one, mul_one, lin_eq f μ.1] at h
  have h1 : f 1 ≠ 0 := fun h1 => h0 (LinearMap.ext fun z => by rw [lin_eq, h1, mul_zero]; rfl)
  exact Subtype.ext (mul_right_cancel₀ h1 h)

/-- **The channels are irreducible and inequivalent.** -/
theorem distinct : Distinct (X := fun _ : Ch m => ℂ) τ :=
  ⟨fun μ => irr μ, fun _ _ hxy f hf hb => hxy (eq_of_comm hf fun h => by
    have := hb.1 (show f 1 = f 0 by rw [h]; rfl)
    exact one_ne_zero this)⟩

/-- **`D = ℝ`**: every self-intertwiner of `χ_μ` is a real multiple of the identity. -/
theorem endo_real (d : endo (χ μ)) : ∃ x : ℝ, ∀ z, (d : ℂ →ₗ[ℂ] ℂ) z = x * z := by
  have h := d.2 (sr 0) 1
  rw [χ_sr, χ_sr, neg_zero, c_zero, one_mul, one_mul, map_one] at h
  refine ⟨((d : ℂ →ₗ[ℂ] ℂ) 1).re, fun z => ?_⟩
  rw [lin_eq, Complex.conj_eq_iff_re.mp h.symm, mul_comm]

/-! ### Duals -/

/-- `μ̄`. -/
def dualCh : Ch m := ⟨conj μ.1, by rw [← map_pow, μ.2, map_one]⟩

lemma c_dual (i : ZMod m) : c (dualCh μ) i = c μ (-i) := by
  rw [← conj_c, c, c, map_pow]; rfl

/-- `u ⊗ w ↦ u w`. -/
noncomputable def fm : ℂ ⊗[ℂ] ℂ →ₗ[ℂ] ℂ := LinearMap.mul' ℂ ℂ

lemma fm_tmul (u w : ℂ) : fm (u ⊗ₜ w) = u * w := rfl

lemma fm_ne : fm ≠ 0 := fun h => by
  have := LinearMap.congr_fun h ((1 : ℂ) ⊗ₜ (1 : ℂ))
  rw [fm_tmul] at this; simp at this

lemma prod_c (i : ZMod m) : c μ i * c μ (-i) = 1 := by rw [← c_add, add_neg_cancel, c_zero]

theorem comm_fm : Comm ((χ μ).tprod (χ (dualCh μ))) (triv grading) fm :=
  comm_of_tmul fun g u w => by
    rw [triv_op, fm_tmul, fm_tmul]
    cases g with
    | r i =>
      rw [χ_r, χ_r, c_dual]
      change _ = u * w
      linear_combination (u * w) * prod_c μ i
    | sr i =>
      rw [χ_sr, χ_sr, c_dual]
      change _ = conj (u * w)
      rw [map_mul]
      linear_combination (conj u * conj w) * prod_c μ (-i)

/-- **Reference forms: the dual of `μ` is `μ̄`.** -/
noncomputable def forms : Forms (X := fun _ : Ch m => ℂ) τ (triv grading) where
  dual := dualCh
  inj _ _ h := Subtype.ext ((starRingEnd ℂ).injective (congrArg Subtype.val h))
  f _ := fm
  comm := comm_fm
  ne _ := fm_ne

/-- A nonzero invariant form `χ_μ ⊗ χ_ν → ℂ` forces `μ ν = 1`. -/
theorem mul_eq_one {μ ν : Ch m} {g : ℂ ⊗[ℂ] ℂ →ₗ[ℂ] ℂ} (hg : Comm ((χ μ).tprod (χ ν)) (triv grading) g)
    (h0 : g ≠ 0) : μ.1 * ν.1 = 1 := by
  have h := hg (r 1) ((1 : ℂ) ⊗ₜ (1 : ℂ))
  rw [tprod_tmul, χ_r, χ_r, c_one, c_one, triv_op, mul_one, mul_one] at h
  change g (μ.1 ⊗ₜ ν.1) = g (1 ⊗ₜ 1) at h
  have e : ∀ u w : ℂ, g (u ⊗ₜ w) = u * w * g (1 ⊗ₜ 1) := fun u w => by
    rw [show u ⊗ₜ[ℂ] w = (u * w) • ((1 : ℂ) ⊗ₜ (1 : ℂ)) by
      rw [mul_smul, ← tmul_smul, smul_tmul', smul_eq_mul, smul_eq_mul, mul_one, mul_one], map_smul,
      smul_eq_mul]
  have h1 : g (1 ⊗ₜ 1) ≠ 0 := fun h1 => h0 (eq_zero_of_tmul fun u w => by rw [e, h1, mul_zero])
  rw [e] at h
  exact mul_right_cancel₀ h1 (h.trans (one_mul _).symm)

/-- **The dual is not a convention**: every choice of reference forms has `dual μ = μ̄`. -/
theorem dual_forced (F : Forms (X := fun _ : Ch m => ℂ) τ (triv grading)) : F.dual μ = dualCh μ := by
  have h := mul_eq_one (F.comm μ) (F.ne μ)
  apply Subtype.ext
  change (F.dual μ).1 = conj μ.1
  have h2 := conj_mul_self μ
  rw [mul_comm] at h2
  have hμ : μ.1 ≠ 0 := fun h0 => by simp [h0] at h2
  exact mul_left_cancel₀ hμ (h.trans h2.symm)

/-- `χ_μ` is self-dual exactly when `μ = ±1`. -/
theorem dual_eq_iff : dualCh μ = μ ↔ μ.1 = 1 ∨ μ.1 = -1 := by
  rw [← mul_self_eq_one_iff]
  constructor
  · intro h
    have := conj_mul_self μ
    rwa [show conj μ.1 = μ.1 from congrArg Subtype.val h] at this
  · intro h
    apply Subtype.ext
    have h2 := conj_mul_self μ
    exact mul_right_cancel₀ (fun h0 => by simp [h0] at h) (h2.trans h.symm)

/-- **For `m ≥ 3` there is a channel that is not self-dual**: `μ = e^{2πi/m}`. -/
theorem exists_not_self_dual (hm : 3 ≤ m) : ∃ μ : Ch m, dualCh μ ≠ μ := by
  have hζ := Complex.isPrimitiveRoot_exp m (NeZero.ne m)
  refine ⟨⟨_, hζ.pow_eq_one⟩, fun h => ?_⟩
  have h2 := (dual_eq_iff _).mp h
  rw [← mul_self_eq_one_iff, ← sq] at h2
  have := Nat.le_of_dvd two_pos ((hζ.pow_eq_one_iff_dvd 2).mp h2)
  omega

lemma finrank_W : Module.finrank ℂ ℂ = 1 := Module.finrank_self ℂ

/-- **The adjoint `D_μ → D_μ̄` is the identity** (on `ℝ`). -/
theorem adj_eq (d : endo (χ μ)) :
    ((adj (comm_fm μ) (irr μ) (irr (dualCh μ)) fm_ne finrank_W d : endo (χ (dualCh μ))) : ℂ →ₗ[ℂ] ℂ)
      = (d : ℂ →ₗ[ℂ] ℂ) := by
  refine factor_unique (comm_fm μ) (irr (dualCh μ)) fm_ne fun u w => ?_
  rw [adj_spec, fm_tmul, fm_tmul, lin_eq _ u, lin_eq _ w]
  ring

end Corep.MagD
