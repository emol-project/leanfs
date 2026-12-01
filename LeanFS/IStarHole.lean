import LeanFS.IStarMult
import LeanFS.OStarHole

/-!
# The shells `G′ⁿ` and `I′ⁿ` of `I*`: forms, top forms, holes

* `formsI` : **the nine invariant forms** `J ⊗ J → A` (all channels are self-dual), transvectants `(u, w)ₙ`
  (`n = 6` restricted to `T₂`, `G`; `n = 7` restricted to `E₂′`); nonzero.
* `thetaG`, `thetaI` : the top forms `⋀⁴ G′ → A`, `⋀⁶ I′ → A`, those of spins `3/2`, `5/2` restricted to `I*`.
* `exists_extG`, `exists_extI` : **couplings of `G′ⁿ` and `I′ⁿ` exist** for all `n ≥ 1` (from the eighteen couplings
  `G′ ⊗ x`, `I′ ⊗ x` of `DIs` and `IStarMult`).
* `hole_G`, `hole_I` : **the particle–hole relations of the couplings of `G′ᵏ` and `I′ᵏ`** in any conventions, with
  multiplicity (`HoleD.hole_coord`); the entries lie in `endo (τ J)`, which is `ℝ` here (`IStar.endo_real`).
-/

open MvPolynomial ComplexConjugate TensorProduct

namespace IStar

open Corep Su2Corep SpinRestrict Trv

/-! ### The forms -/

noncomputable instance instSS {m : ℕ} {p : Submodule ℂ (V m)} : AddCommGroup (p ⊗[ℂ] p) :=
  TensorProduct.addCommGroup (M := p) (N := p)

/-- `p ⊗ p → spin m/2 ⊗ spin m/2` for a subspace `p`. -/
noncomputable def inSS {m : ℕ} (p : Submodule ℂ (V m)) : p ⊗[ℂ] p →ₗ[ℂ] V m ⊗[ℂ] V m :=
  TensorProduct.map p.subtype p.subtype

lemma comm_inSS {m : ℕ} (p : Submodule ℂ (V m)) (hp : ∀ g, ∀ v ∈ p, (spinH Istar m).op g v ∈ p) :
    Comm ((subCor (spinH Istar m) p hp).tprod (subCor (spinH Istar m) p hp))
      ((spinH Istar m).tprod (spinH Istar m)) (inSS p) :=
  comm_of_tmul fun g u w => by
    rw [inSS, TensorProduct.map_tmul, TensorProduct.map_tmul, tprod_tmul]
    rfl

/-- The forms of `T₂`, `G`, `E₂′`: `(u, w)₆`, `(u, w)₆`, `(u, w)₇`. -/
noncomputable def formT : pT2 ⊗[ℂ] pT2 →ₗ[ℂ] V 0 := trvB 6 6 6 0 rfl ∘ₗ inSS pT2
noncomputable def formG : pG ⊗[ℂ] pG →ₗ[ℂ] V 0 := trvB 6 6 6 0 rfl ∘ₗ inSS pG
noncomputable def formE : pE2 ⊗[ℂ] pE2 →ₗ[ℂ] V 0 := trvB 7 7 7 0 rfl ∘ₗ inSS pE2

/-- The forms `(u, w)ₙ`. -/
noncomputable def formF : ∀ J : Ch, XI J ⊗[ℂ] XI J →ₗ[ℂ] XI .a
  | .a => trvB 0 0 0 0 rfl
  | .e1 => trvB 1 1 1 0 rfl
  | .t1 => trvB 2 2 2 0 rfl
  | .g' => trvB 3 3 3 0 rfl
  | .h => trvB 4 4 4 0 rfl
  | .i' => trvB 5 5 5 0 rfl
  | .t2 => formT
  | .g => formG
  | .e2 => formE

lemma comm_formF : ∀ J, Comm ((τI J).tprod (τI J)) (τI .a) (formF J)
  | .a => comm_trvB 0 0 0 0 rfl
  | .e1 => comm_trvB 1 1 1 0 rfl
  | .t1 => comm_trvB 2 2 2 0 rfl
  | .g' => comm_trvB 3 3 3 0 rfl
  | .h => comm_trvB 4 4 4 0 rfl
  | .i' => comm_trvB 5 5 5 0 rfl
  | .t2 => (comm_trvB 6 6 6 0 rfl).comp (comm_inSS pT2 inv_T2)
  | .g => (comm_trvB 6 6 6 0 rfl).comp (comm_inSS pG inv_G)
  | .e2 => (comm_trvB 7 7 7 0 rfl).comp (comm_inSS pE2 inv_E2)

/-- `(xⁿ, yⁿ)ₙ = n!² ≠ 0`. -/
lemma formS_ne (n : ℕ) (hN : n + n - 2 * n = 0)
    (h : eval ![1, 1] (trv n (X 0 ^ (n - n) * X 1 ^ n) (X 0 ^ (n - 0) * X 1 ^ 0)) ≠ 0) : trvB n n n 0 hN ≠ 0 :=
  OStar.trvB_ne (mono n 0) (mono n (Fin.last n)) h

lemma formT_ne : formT ≠ 0 :=
  ne_of_ev _ ((⟨eT2 0, Submodule.subset_span ⟨0, rfl⟩⟩ : pT2) ⊗ₜ ⟨eT2 0, Submodule.subset_span ⟨0, rfl⟩⟩) (by
    rw [ev_apply, show (formT ((⟨eT2 0, Submodule.subset_span ⟨0, rfl⟩⟩ : pT2) ⊗ₜ
      ⟨eT2 0, Submodule.subset_span ⟨0, rfl⟩⟩)).1 = trv 6 (X 0 ^ 3 * X 1 ^ 3) (X 0 ^ 3 * X 1 ^ 3) from rfl]
    trv_num)

lemma formG_ne : formG ≠ 0 :=
  ne_of_ev _ ((⟨eG 0, Submodule.subset_span ⟨0, rfl⟩⟩ : pG) ⊗ₜ ⟨eG 1, Submodule.subset_span ⟨1, rfl⟩⟩) (by
    rw [ev_apply, show (formG ((⟨eG 0, Submodule.subset_span ⟨0, rfl⟩⟩ : pG) ⊗ₜ
      ⟨eG 1, Submodule.subset_span ⟨1, rfl⟩⟩)).1 = trv 6 (X 0 ^ 2 * X 1 ^ 4) (X 0 ^ 4 * X 1 ^ 2) from rfl]
    trv_num)

lemma formE_ne : formE ≠ 0 :=
  ne_of_ev _ ((⟨eE2 0, Submodule.subset_span ⟨0, rfl⟩⟩ : pE2) ⊗ₜ ⟨eE2 1, Submodule.subset_span ⟨1, rfl⟩⟩) (by
    rw [ev_apply, show (formE ((⟨eE2 0, Submodule.subset_span ⟨0, rfl⟩⟩ : pE2) ⊗ₜ
      ⟨eE2 1, Submodule.subset_span ⟨1, rfl⟩⟩)).1 = trv 7 ((7 : ℂ) • (X 0 ^ 5 * X 1 ^ 2) + X 0 ^ 0 * X 1 ^ 7)
        (X 0 ^ 7 * X 1 ^ 0 + (-7 : ℂ) • (X 0 ^ 2 * X 1 ^ 5)) from rfl]
    trv_num)

lemma formF_ne : ∀ J, formF J ≠ 0
  | .a => formS_ne 0 rfl (by trv_num)
  | .e1 => formS_ne 1 rfl (by trv_num)
  | .t1 => formS_ne 2 rfl (by trv_num)
  | .g' => formS_ne 3 rfl (by trv_num)
  | .h => formS_ne 4 rfl (by trv_num)
  | .i' => formS_ne 5 rfl (by trv_num)
  | .t2 => formT_ne
  | .g => formG_ne
  | .e2 => formE_ne

/-- **The nine invariant forms** (every channel is its own dual). -/
noncomputable def formsI : Forms τI (τI .a) where
  dual := id
  inj := Function.injective_id
  f := formF
  comm := comm_formF
  ne := formF_ne

lemma finrank_A : Module.finrank ℂ (XI .a) = 1 := finrank_V 0

/-! ### The top forms -/

lemma exists_theta (n : ℕ) : ∃ θ : ⋀[ℂ]^(n + 1) (V n) →ₗ[ℂ] V 0,
    Comm (extCor grading (spin n) (n + 1)) (spin 0) θ ∧ Function.Injective θ :=
  sysSU2.exists_top grading (finrank_V n) (closed n)

/-- **The top form of `G′`**: `⋀⁴ G′ → A`. -/
noncomputable def thetaG : ⋀[ℂ]^4 (XI .g') →ₗ[ℂ] XI .a := (exists_theta 3).choose

theorem comm_thetaG : Comm (extCor gradingT (τI .g') 4) (τI .a) thetaG := fun g v =>
  (exists_theta 3).choose_spec.1 (inclH Istar g) v

/-- **The top form of `I′`**: `⋀⁶ I′ → A`. -/
noncomputable def thetaI : ⋀[ℂ]^6 (XI .i') →ₗ[ℂ] XI .a := (exists_theta 5).choose

theorem comm_thetaI : Comm (extCor gradingT (τI .i') 6) (τI .a) thetaI := fun g v =>
  (exists_theta 5).choose_spec.1 (inclH Istar g) v

/-! ### Couplings of `G′ⁿ` and `I′ⁿ` -/

lemma exKG : ∀ x, ∃ (n : ℕ) (cls : Fin n → Ch),
    Nonempty (Decomp ((τI .g').tprod (τI x)) τI (fun y => {i : Fin n // cls i = y}))
  | .a => exists_sub (DIs 3 0 (by norm_num)) distinct LinearMap.id Comm.id Function.injective_id
  | .e1 => exists_sub (DIs 3 1 (by norm_num)) distinct LinearMap.id Comm.id Function.injective_id
  | .t1 => exists_sub (DIs 3 2 (by norm_num)) distinct LinearMap.id Comm.id Function.injective_id
  | .g' => exists_sub (DIs 3 3 (by norm_num)) distinct LinearMap.id Comm.id Function.injective_id
  | .h => exists_sub (DIs 3 4 (by norm_num)) distinct LinearMap.id Comm.id Function.injective_id
  | .i' => exists_sub (DIs 3 5 (by norm_num)) distinct LinearMap.id Comm.id Function.injective_id
  | .t2 => exists_sub DGT distinct LinearMap.id Comm.id Function.injective_id
  | .g => exists_sub DGG distinct LinearMap.id Comm.id Function.injective_id
  | .e2 => exists_sub DGE distinct LinearMap.id Comm.id Function.injective_id

lemma exKI : ∀ x, ∃ (n : ℕ) (cls : Fin n → Ch),
    Nonempty (Decomp ((τI .i').tprod (τI x)) τI (fun y => {i : Fin n // cls i = y}))
  | .a => exists_sub (DIs 5 0 (by norm_num)) distinct LinearMap.id Comm.id Function.injective_id
  | .e1 => exists_sub (DIs 5 1 (by norm_num)) distinct LinearMap.id Comm.id Function.injective_id
  | .t1 => exists_sub (DIs 5 2 (by norm_num)) distinct LinearMap.id Comm.id Function.injective_id
  | .g' => exists_sub (DIs 5 3 (by norm_num)) distinct LinearMap.id Comm.id Function.injective_id
  | .h => exists_sub (DIs 5 4 (by norm_num)) distinct LinearMap.id Comm.id Function.injective_id
  | .i' => exists_sub (DIs 5 5 (by norm_num)) distinct LinearMap.id Comm.id Function.injective_id
  | .t2 => exists_sub DIT distinct LinearMap.id Comm.id Function.injective_id
  | .g => exists_sub DIG distinct LinearMap.id Comm.id Function.injective_id
  | .e2 => exists_sub DIE distinct LinearMap.id Comm.id Function.injective_id

/-- **Couplings of `G′ⁿ` exist**, `n ≥ 1`. -/
theorem exists_extG (n : ℕ) : ∃ (m : ℕ) (cls : Fin m → Ch),
    Nonempty (Decomp (extCor gradingT (τI .g') (n + 1)) τI (fun x => {i : Fin m // cls i = x})) := by
  choose k cls hK using exKG
  exact exists_ext gradingT distinct (brI 3 (by norm_num)) (fun x => (hK x).some) n

/-- **Couplings of `I′ⁿ` exist**, `n ≥ 1`. -/
theorem exists_extI (n : ℕ) : ∃ (m : ℕ) (cls : Fin m → Ch),
    Nonempty (Decomp (extCor gradingT (τI .i') (n + 1)) τI (fun x => {i : Fin m // cls i = x})) := by
  choose k cls hK using exKI
  exact exists_ext gradingT distinct (brI 5 (by norm_num)) (fun x => (hK x).some) n

/-! ### Holes -/

/-- **The particle–hole relation for `G′ᵏ`**, in any conventions and with multiplicity: the statement of
`HoleD.hole_coord` for the forms `formsI` and the top form `thetaG`. -/
theorem hole_G {k l : ℕ} (h : k + 1 + l = 4) (h' : k + (l + 1) = 4) {J₀ : Ch} {M R₀ R₁ R₂ R₃ : Ch → Type*}
    [∀ x, Fintype (M x)] [∀ x, DecidableEq (M x)] [Fintype (Σ x, M x)]
    [∀ x, Fintype (R₀ x)] [∀ x, DecidableEq (R₀ x)] [Fintype (Σ x, R₀ x)]
    [∀ x, Fintype (R₁ x)] [∀ x, DecidableEq (R₁ x)] [Fintype (Σ x, R₁ x)]
    [∀ x, Fintype (R₂ x)] [∀ x, DecidableEq (R₂ x)] [Fintype (Σ x, R₂ x)]
    [∀ x, Fintype (R₃ x)] [∀ x, DecidableEq (R₃ x)] [Fintype (Σ x, R₃ x)]
    (K : Decomp ((τI .g').tprod (τI J₀)) τI M)
    (D₀ : Decomp (extCor gradingT (τI .g') k) τI R₀) (D₁ : Decomp (extCor gradingT (τI .g') (k + 1)) τI R₁)
    (D₂ : Decomp (extCor gradingT (τI .g') l) τI R₂) (D₃ : Decomp (extCor gradingT (τI .g') (l + 1)) τI R₃)
    (J : Ch) (r : R₀ J₀) (s : R₂ J) :
    type_of% (hole_coord formsI distinct finrank_A comm_thetaG h h' K D₀ D₁ D₂ D₃ J r s) :=
  hole_coord formsI distinct finrank_A comm_thetaG h h' K D₀ D₁ D₂ D₃ J r s

/-- **The particle–hole relation for `I′ᵏ`** (`k + 1 + l = 6`). -/
theorem hole_I {k l : ℕ} (h : k + 1 + l = 6) (h' : k + (l + 1) = 6) {J₀ : Ch} {M R₀ R₁ R₂ R₃ : Ch → Type*}
    [∀ x, Fintype (M x)] [∀ x, DecidableEq (M x)] [Fintype (Σ x, M x)]
    [∀ x, Fintype (R₀ x)] [∀ x, DecidableEq (R₀ x)] [Fintype (Σ x, R₀ x)]
    [∀ x, Fintype (R₁ x)] [∀ x, DecidableEq (R₁ x)] [Fintype (Σ x, R₁ x)]
    [∀ x, Fintype (R₂ x)] [∀ x, DecidableEq (R₂ x)] [Fintype (Σ x, R₂ x)]
    [∀ x, Fintype (R₃ x)] [∀ x, DecidableEq (R₃ x)] [Fintype (Σ x, R₃ x)]
    (K : Decomp ((τI .i').tprod (τI J₀)) τI M)
    (D₀ : Decomp (extCor gradingT (τI .i') k) τI R₀) (D₁ : Decomp (extCor gradingT (τI .i') (k + 1)) τI R₁)
    (D₂ : Decomp (extCor gradingT (τI .i') l) τI R₂) (D₃ : Decomp (extCor gradingT (τI .i') (l + 1)) τI R₃)
    (J : Ch) (r : R₀ J₀) (s : R₂ J) :
    type_of% (hole_coord formsI distinct finrank_A comm_thetaI h h' K D₀ D₁ D₂ D₃ J r s) :=
  hole_coord formsI distinct finrank_A comm_thetaI h h' K D₀ D₁ D₂ D₃ J r s

end IStar
