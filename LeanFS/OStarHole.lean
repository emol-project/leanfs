import LeanFS.OStarU
import LeanFS.HoleD
import LeanFS.HoleTop
import LeanFS.ElectronsExist

/-!
# The shell `Uⁿ` of `O*`: forms, the top form, holes

* `formsO` : **the eight invariant forms** `J ⊗ J → A₁` (all channels are self-dual), transvectants `(u, w)ₙ`
  (`n = 4` restricted to `E`); nonzero.
* `thetaO`, `comm_thetaO` : the top form `⋀⁴ U → A₁`, the one of spin `3/2` restricted to `O*`.
* `exists_extU` : **couplings of `Uⁿ` exist** for all `n ≥ 1` (from `U` and the eight `U ⊗ x`).
* `hole_U` : **the particle–hole relation of the couplings of `Uᵏ`** (`k + 1 + l = 4`) in any conventions of
  `⋀ᵏ U`, `⋀ᵏ⁺¹ U`, `⋀ˡ U`, `⋀ˡ⁺¹ U` and any complete couplings `K` of `U ⊗ J₀`, with multiplicity (`HoleD.hole_coord`).
  The entries lie in `endo (τ J)`, which is `ℝ` here (`OStar.endo_real`).
-/

open MvPolynomial ComplexConjugate TensorProduct exteriorPower

namespace OStar

open Corep Su2Corep SpinRestrict Trv

/-! ### The forms -/

lemma trvB_ne {r m d N : ℕ} {hN : d + m - 2 * r = N} (u : V m) (w : V d)
    (h : eval ![1, 1] (trv r w.1 u.1) ≠ 0) : trvB r m d N hN ≠ 0 := fun h0 => h (by
  have := congrArg Subtype.val (LinearMap.congr_fun h0 (u ⊗ₜ w))
  rw [trvB_tmul] at this
  rw [this, LinearMap.zero_apply, ZeroMemClass.coe_zero, map_zero])

/-- The twist does not change an invariant form (`χ² = 1`). -/
lemma comm_form_tw (n : ℕ) :
    Comm (((spinH Ostar n).twist chiT).tprod ((spinH Ostar n).twist chiT)) (spinH Ostar 0)
      (trvB n n n 0 (by omega)) :=
  comm_of_tmul fun g u w => by
    have := comm_trvB (H := Ostar) n n n 0 (by omega) g (u ⊗ₜ w)
    rw [tprod_tmul] at this
    rw [twist_op, twist_op, smul_tmul_smul, map_smul, this]
    change ((chi g.1 : ℂ) * chi g.1) • _ = _
    rw [chi_sq, one_smul]

/-- The additive group of `E ⊗ E` (the automatic search does not find it). -/
noncomputable instance instEE : AddCommGroup (pE ⊗[ℂ] pE) := TensorProduct.addCommGroup (M := pE) (N := pE)

/-- `E ⊗ E → V 4 ⊗ V 4`. -/
noncomputable def inEE : pE ⊗[ℂ] pE →ₗ[ℂ] V 4 ⊗[ℂ] V 4 := TensorProduct.map pE.subtype pE.subtype

lemma comm_inEE : Comm (cE.tprod cE) ((spinH Ostar 4).tprod (spinH Ostar 4)) inEE :=
  comm_of_tmul fun g u w => by
    rw [inEE, TensorProduct.map_tmul, TensorProduct.map_tmul, tprod_tmul]
    rfl

/-- The forms `(u, w)ₙ`. -/
noncomputable def formF : ∀ J : Ch, XO J ⊗[ℂ] XO J →ₗ[ℂ] XO .a1
  | .a1 | .a2 => trvB 0 0 0 0 rfl
  | .e => trvB 4 4 4 0 rfl ∘ₗ inEE
  | .t1 | .t2 => trvB 2 2 2 0 rfl
  | .e1 | .e2 => trvB 1 1 1 0 rfl
  | .u => trvB 3 3 3 0 rfl

lemma comm_formF : ∀ J, Comm ((τO J).tprod (τO J)) (τO .a1) (formF J)
  | .a1 => comm_trvB 0 0 0 0 rfl
  | .a2 => comm_form_tw 0
  | .e => Comm.comp (comm_trvB 4 4 4 0 rfl) comm_inEE
  | .t1 => comm_trvB 2 2 2 0 rfl
  | .t2 => comm_form_tw 2
  | .e1 => comm_trvB 1 1 1 0 rfl
  | .e2 => comm_form_tw 1
  | .u => comm_trvB 3 3 3 0 rfl

lemma form0_ne : trvB 0 0 0 0 rfl ≠ 0 := trvB_ne (mono 0 0) (mono 0 0) (by
  change eval ![1, 1] (trv 0 (X 0 ^ (0 - 0) * X 1 ^ 0) (X 0 ^ (0 - 0) * X 1 ^ 0)) ≠ 0
  simp only [trv_zero]
  norm_num)

lemma form1_ne : trvB 1 1 1 0 rfl ≠ 0 := trvB_ne (mono 1 0) (mono 1 1) (by
  change eval ![1, 1] (trv 1 (X 0 ^ (1 - 1) * X 1 ^ 1) (X 0 ^ (1 - 0) * X 1 ^ 0)) ≠ 0
  simp only [trv_succ, trv_zero]
  norm_num [pderiv_X])

lemma form2_ne : trvB 2 2 2 0 rfl ≠ 0 := trvB_ne (mono 2 0) (mono 2 2) (by
  change eval ![1, 1] (trv 2 (X 0 ^ (2 - 2) * X 1 ^ 2) (X 0 ^ (2 - 0) * X 1 ^ 0)) ≠ 0
  simp only [trv_succ, trv_zero]
  norm_num [pderiv_X])

lemma form3_ne : trvB 3 3 3 0 rfl ≠ 0 := trvB_ne (mono 3 0) (mono 3 3) (by
  change eval ![1, 1] (trv 3 (X 0 ^ (3 - 3) * X 1 ^ 3) (X 0 ^ (3 - 0) * X 1 ^ 0)) ≠ 0
  simp only [trv_succ, trv_zero]
  norm_num [pderiv_X])

lemma formE_ne : trvB 4 4 4 0 rfl ∘ₗ inEE ≠ 0 := fun h0 => by
  have := congrArg Subtype.val (LinearMap.congr_fun h0 (⟨e1, e1_mem⟩ ⊗ₜ ⟨e1, e1_mem⟩))
  rw [LinearMap.comp_apply, inEE, TensorProduct.map_tmul, trvB_tmul, LinearMap.zero_apply,
    ZeroMemClass.coe_zero] at this
  change trv 4 q1 q1 = 0 at this
  have h1 := congrArg (eval ![1, 1]) this
  simp only [trv_succ, trv_zero] at h1
  norm_num [q1, pderiv_X] at h1

lemma formF_ne : ∀ J, formF J ≠ 0
  | .a1 | .a2 => form0_ne
  | .e => formE_ne
  | .t1 | .t2 => form2_ne
  | .e1 | .e2 => form1_ne
  | .u => form3_ne

/-- **The eight invariant forms** (every channel is its own dual). -/
noncomputable def formsO : Forms τO (τO .a1) where
  dual := id
  inj := Function.injective_id
  f := formF
  comm := comm_formF
  ne := formF_ne

lemma finrank_A1 : Module.finrank ℂ (XO .a1) = 1 := finrank_V 0

/-! ### The top form -/

lemma exists_theta : ∃ θ : ⋀[ℂ]^4 (V 3) →ₗ[ℂ] V 0,
    Comm (extCor grading (spin 3) 4) (spin 0) θ ∧ Function.Injective θ :=
  sysSU2.exists_top grading (finrank_V 3) (closed 3)

/-- **The top form of `U`**: `⋀⁴ U → A₁`. -/
noncomputable def thetaO : ⋀[ℂ]^4 (XO .u) →ₗ[ℂ] XO .a1 := exists_theta.choose

theorem comm_thetaO : Comm (extCor gradingT (τO .u) 4) (τO .a1) thetaO := fun g v =>
  exists_theta.choose_spec.1 (inclH Ostar g) v

/-! ### Couplings of `Uⁿ` -/

lemma exK : ∀ x, ∃ (n : ℕ) (cls : Fin n → Ch),
    Nonempty (Decomp ((τO .u).tprod (τO x)) τO (fun y => {i : Fin n // cls i = y}))
  | .a1 => exists_sub (DUs 0 (by norm_num)) distinct LinearMap.id Comm.id Function.injective_id
  | .a2 => exists_sub (DUt 0 (by norm_num)) distinct LinearMap.id Comm.id Function.injective_id
  | .e => exists_sub DUE distinct LinearMap.id Comm.id Function.injective_id
  | .t1 => exists_sub (DUs 2 (by norm_num)) distinct LinearMap.id Comm.id Function.injective_id
  | .t2 => exists_sub (DUt 2 (by norm_num)) distinct LinearMap.id Comm.id Function.injective_id
  | .e1 => exists_sub (DUs 1 (by norm_num)) distinct LinearMap.id Comm.id Function.injective_id
  | .e2 => exists_sub (DUt 1 (by norm_num)) distinct LinearMap.id Comm.id Function.injective_id
  | .u => exists_sub (DUs 3 (by norm_num)) distinct LinearMap.id Comm.id Function.injective_id

/-- **Couplings of `Uⁿ` exist**, `n ≥ 1`. -/
theorem exists_extU (n : ℕ) : ∃ (m : ℕ) (cls : Fin m → Ch),
    Nonempty (Decomp (extCor gradingT (τO .u) (n + 1)) τO (fun x => {i : Fin m // cls i = x})) := by
  choose k cls hK using exK
  exact exists_ext gradingT distinct (brO 3 (by norm_num)) (fun x => (hK x).some) n

/-! ### Holes -/

/-- **The particle–hole relation for `Uᵏ`**, in any conventions and with multiplicity: the statement of
`HoleD.hole_coord` for the forms `formsO` and the top form `thetaO`. -/
theorem hole_U {k l : ℕ} (h : k + 1 + l = 4) (h' : k + (l + 1) = 4) {J₀ : Ch} {M R₀ R₁ R₂ R₃ : Ch → Type*}
    [∀ x, Fintype (M x)] [∀ x, DecidableEq (M x)] [Fintype (Σ x, M x)]
    [∀ x, Fintype (R₀ x)] [∀ x, DecidableEq (R₀ x)] [Fintype (Σ x, R₀ x)]
    [∀ x, Fintype (R₁ x)] [∀ x, DecidableEq (R₁ x)] [Fintype (Σ x, R₁ x)]
    [∀ x, Fintype (R₂ x)] [∀ x, DecidableEq (R₂ x)] [Fintype (Σ x, R₂ x)]
    [∀ x, Fintype (R₃ x)] [∀ x, DecidableEq (R₃ x)] [Fintype (Σ x, R₃ x)]
    (K : Decomp ((τO .u).tprod (τO J₀)) τO M)
    (D₀ : Decomp (extCor gradingT (τO .u) k) τO R₀) (D₁ : Decomp (extCor gradingT (τO .u) (k + 1)) τO R₁)
    (D₂ : Decomp (extCor gradingT (τO .u) l) τO R₂) (D₃ : Decomp (extCor gradingT (τO .u) (l + 1)) τO R₃)
    (J : Ch) (r : R₀ J₀) (s : R₂ J) :
    type_of% (hole_coord formsO distinct finrank_A1 comm_thetaO h h' K D₀ D₁ D₂ D₃ J r s) :=
  hole_coord formsO distinct finrank_A1 comm_thetaO h h' K D₀ D₁ D₂ D₃ J r s

end OStar
