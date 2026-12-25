import LeanFS.HexprRed

/-!
# hexpr's one-orbital operators and their reduced elements (stage H2)

hexpr's operators are built from `a†` and `ã` (`ã_{1/2} = a_β`, `ã_{-1/2} = -a_α`) with the unitary couplings:
* `At` : `ã`, twice the contraction with the invariant form (`at_xy`, `at_yx`).
* `cplU` : the product of blocks coupled by `sysU` (`cplU_tmul`); a multiple of `cpl` (`cpl_smul_left`, `cpl_smul_right`).
* `xCAS = [a†ã]⁰`, `xCAT = [a†ã]¹`, `xCCS = -[a†a†]⁰`, `xAAS = [ãã]⁰`, `xCCA = -1/2 ([a†a†]⁰ ã)^{1/2}`,
  `xCAA = -1/2 (a† [ãã]⁰)^{1/2}`, `xCCAA = -1/2 ([a†a†]⁰ [ãã]⁰)⁰`: the operators of hexpr's one-orbital table.
* `RedIs.smul` : the reduced elements of a real multiple.
* `red_xA`, `red_xCAS`, … : **their reduced elements between the states of one orbital** (with `red_I`, `red_C`):
  `a†`: `1, √2`; `ã`: `√2, -1`; `[a†ã]⁰`: `-√2/2, -√2`; `[a†ã]¹`: `√6/2`; `xCCS`: `-√2`; `xAAS`: `-√2`; `xCCA`: `-1`;
  `xCAA`: `√2/2`; `xCCAA`: `1` (`checks/check_hexpr_exact.py`, part 2).
-/

open TensorProduct exteriorPower Corep

namespace Corep

variable {G : Type*} [Group G] {anti : G → Bool} {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F]
  [Module ℂ F]

/-- A real multiple of an intertwiner is one. -/
lemma Comm.smul_real {ρ : Cor anti E} {σ : Cor anti F} (c : ℝ) {f : E →ₗ[ℂ] F} (hf : Comm ρ σ f) :
    Comm ρ σ ((c : ℂ) • f) := fun g v => by
  rw [LinearMap.smul_apply, LinearMap.smul_apply, hf, σ.semilinear]
  split_ifs <;> simp

end Corep

namespace Hexpr

open Su2Corep Su2Coupling RacahGeneral

/-- **The reduced elements of a real multiple.** -/
theorem redIs_smul {b : ℕ} {B : Blk (V b) (V 1)} {hB : ∀ k k', Comm ((spin b).tprod (ext1 k)) (ext1 k') (B k k')}
    {v : ∀ l l' (y : ℕ), ROrb l' y → ∀ x, ROrb l x → Lab b x y → ℝ} (h : sysU.RedIs (physD DOrbN) hB v) (c : ℝ) :
    sysU.RedIs (physD DOrbN) (B := fun k k' => (c : ℂ) • B k k') (fun k k' => (hB k k').smul_real c)
      (fun l l' y r' x s t => c * v l l' y r' x s t) := by
  intro l l' y r' x s t w
  have h0 := h l l' y r' x s t w
  rw [rmat_apply] at h0 ⊢
  change (physD DOrbN l').a y r' (((c : ℂ) • B l l') _) = _
  rw [LinearMap.smul_apply, map_smul]
  erw [h0]
  rw [smul_smul, Complex.ofReal_mul]

/-- `ã`: `ã_{1/2} = a_β`, `ã_{-1/2} = -a_α`. -/
noncomputable def At : Blk (V 1) (V 1) := fun k k' => ((2 : ℝ) : ℂ) • Ab k k'

lemma at_xy : At 1 0 (mono 1 0 ⊗ₜ s1 (mono 1 1)) = vac := by
  rw [At, LinearMap.smul_apply, a0, blv01]; simp

lemma at_yx : At 1 0 (mono 1 1 ⊗ₜ s1 (mono 1 0)) = -vac := by
  rw [At, LinearMap.smul_apply, a0, blv10, smul_smul]; norm_num

/-- **The product of blocks coupled by the unitary couplings.** -/
noncomputable def cplU {a b : ℕ} (O₁ : Blk (V a) (V 1)) (O₂ : Blk (V b) (V 1)) (d : ℤ) {z : ℕ} (p : Lab a b z) :
    Blk (V z) (V 1) := fun k k' => (((mu a b p.1)⁻¹ : ℝ) : ℂ) • cpl O₁ O₂ d p k k'

lemma cplU_tmul {a b z : ℕ} (O₁ : Blk (V a) (V 1)) (O₂ : Blk (V b) (V 1)) (d : ℤ) (p : Lab a b z) (k k' : ℕ)
    (e : V z) (x : ⋀[ℂ]^k (V 1)) :
    cplU O₁ O₂ d p k k' (e ⊗ₜ x) = compBlk O₁ O₂ d k k' ((sysU.coup a b).b z p e ⊗ₜ x) := by
  rw [cplU, LinearMap.smul_apply, cpl_tmul, sysSU2.scale_b, LinearMap.smul_apply, ← smul_tmul', map_smul]
  rfl

lemma cpl_smul_left {a b z : ℕ} (c : ℂ) (O₁ : Blk (V a) (V 1)) (O₂ : Blk (V b) (V 1)) (d : ℤ) (p : Lab a b z)
    (k k' : ℕ) : cpl (fun k k' => c • O₁ k k') O₂ d p k k' = c • cpl O₁ O₂ d p k k' := by
  simp [cpl, compBlk, LinearMap.smul_comp]

lemma cpl_smul_right {a b z : ℕ} (c : ℂ) (O₁ : Blk (V a) (V 1)) (O₂ : Blk (V b) (V 1)) (d : ℤ) (p : Lab a b z)
    (k k' : ℕ) : cpl O₁ (fun k k' => c • O₂ k k') d p k k' = c • cpl O₁ O₂ d p k k' := by
  simp [cpl, compBlk, LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.lTensor_smul]

/-! ### hexpr's operators -/

/-- `[a†ã]⁰`, `[a†ã]¹`. -/
noncomputable def xCAS : Blk (V 0) (V 1) := cplU Cb At (-1) pS
noncomputable def xCAT : Blk (V 2) (V 1) := cplU Cb At (-1) pT
/-- `[a†a†]⁰`, `[ãã]⁰`. -/
noncomputable def CC0 : Blk (V 0) (V 1) := cplU Cb Cb 1 pS
noncomputable def AA0 : Blk (V 0) (V 1) := cplU At At (-1) pS
/-- hexpr's `CCS = -[a†a†]⁰`, `AAS = [ãã]⁰`. -/
noncomputable def xCCS : Blk (V 0) (V 1) := fun k k' => ((-1 : ℝ) : ℂ) • CC0 k k'
noncomputable def xAAS : Blk (V 0) (V 1) := AA0
/-- hexpr's `CCA = -1/2 ([a†a†]⁰ ã)^{1/2}`, `CAA = -1/2 (a† [ãã]⁰)^{1/2}`, `CCAA = -1/2 ([a†a†]⁰ [ãã]⁰)⁰`. -/
noncomputable def xCCA : Blk (V 1) (V 1) := fun k k' => ((-1 / 2 : ℝ) : ℂ) • cplU CC0 At (-1) p01 k k'
noncomputable def xCAA : Blk (V 1) (V 1) := fun k k' => ((-1 / 2 : ℝ) : ℂ) • cplU Cb AA0 (-2) p10 k k'
noncomputable def xCCAA : Blk (V 0) (V 1) := fun k k' => ((-1 / 2 : ℝ) : ℂ) • cplU CC0 AA0 (-2) p00 k k'

lemma sqrt2_sq : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)

lemma sqrt2_inv : (√2)⁻¹ = √2 / 2 := by
  have h0 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  field_simp
  linarith [sqrt2_sq]

lemma At_eq : At = fun k k' => ((2 : ℝ) : ℂ) • Ab k k' := rfl

lemma cplU_eq {a b z : ℕ} (O₁ : Blk (V a) (V 1)) (O₂ : Blk (V b) (V 1)) (d : ℤ) (p : Lab a b z) :
    cplU O₁ O₂ d p = fun k k' => (((mu a b p.1)⁻¹ : ℝ) : ℂ) • cpl O₁ O₂ d p k k' := rfl

lemma mu_T : mu 1 1 pT.1 = 2 := by
  rw [mu, show ((pT.1 : ℕ)) = 0 from rfl]
  norm_num [kf, normK, Nat.factorial]

lemma xCAS_eq : xCAS = fun k k' => ((√2 : ℝ) : ℂ) • CAS k k' := by
  funext k k'
  simp only [xCAS, cplU_eq, At_eq, cpl_smul_right, smul_smul, CAS, mu_S pS,
    ]
  congr 1
  have e : ((√2)⁻¹ * 2 : ℝ) = √2 := by rw [sqrt2_inv]; ring
  exact_mod_cast e

lemma xCAT_eq : xCAT = fun k k' => CAT k k' := by
  funext k k'
  simp only [xCAT, cplU_eq, At_eq, cpl_smul_right, smul_smul, CAT, mu_T,
    ]
  rw [← Complex.ofReal_mul]
  norm_num

lemma xCCS_eq : xCCS = fun k k' => ((-(√2)⁻¹ : ℝ) : ℂ) • CCS k k' := by
  funext k k'
  simp only [xCCS, CC0, cplU_eq, smul_smul, CCS, mu_S pS,
    ]
  congr 1
  have e : ((-1) * (√2)⁻¹ : ℝ) = -(√2)⁻¹ := by ring
  exact_mod_cast e

lemma xAAS_eq : xAAS = fun k k' => ((2 * √2 : ℝ) : ℂ) • AAS k k' := by
  funext k k'
  simp only [xAAS, AA0, cplU_eq, At_eq, cpl_smul_left, cpl_smul_right, smul_smul, AAS, mu_S pS,
    ]
  congr 1
  have e : ((√2)⁻¹ * (2 * 2) : ℝ) = 2 * √2 := by rw [sqrt2_inv]; ring
  exact_mod_cast e

lemma xCCA_eq : xCCA = fun k k' => ((-(√2)⁻¹ : ℝ) : ℂ) • CCA k k' := by
  funext k k'
  simp only [xCCA, CC0, cplU_eq, At_eq, cpl_smul_left, cpl_smul_right, smul_smul, CCA, CCS, mu_S pS, mu_l0 p01,
    ]
  congr 1
  have e : ((-1 / 2) * ((1 : ℝ)⁻¹ * (2 * (√2)⁻¹)) : ℝ) = -(√2)⁻¹ := by rw [inv_one]; ring
  exact_mod_cast e

lemma xCAA_eq : xCAA = fun k k' => ((-√2 : ℝ) : ℂ) • CAA k k' := by
  funext k k'
  simp only [xCAA, AA0, cplU_eq, At_eq, cpl_smul_left, cpl_smul_right, smul_smul, CAA, AAS, mu_S pS,
    mu_r0 p10]
  congr 1
  have e : ((-1 / 2) * ((1 : ℝ)⁻¹ * ((√2)⁻¹ * (2 * 2))) : ℝ) = -√2 := by rw [sqrt2_inv, inv_one]; ring
  exact_mod_cast e

lemma xCCAA_eq : xCCAA = fun k k' => ((-1 : ℝ) : ℂ) • CCAA k k' := by
  funext k k'
  simp only [xCCAA, CC0, AA0, cplU_eq, At_eq, cpl_smul_left, cpl_smul_right, smul_smul, CCAA, CCS, AAS, mu_S pS,
    mu_l0 p00]
  congr 1
  have e : ((-1 / 2) * ((1 : ℝ)⁻¹ * ((√2)⁻¹ * (2 * 2) * (√2)⁻¹)) : ℝ) = -1 := by rw [sqrt2_inv, inv_one]; linear_combination (-1 / 2 : ℝ) * sqrt2_sq
  exact_mod_cast e

/-! ### Their reduced elements -/

/-- The reduced elements of a block that is a real multiple of another. -/
theorem redIs_eq {b : ℕ} {B B' : Blk (V b) (V 1)} {c : ℝ} (e : B' = fun k k' => (c : ℂ) • B k k')
    {hB : ∀ k k', Comm ((spin b).tprod (ext1 k)) (ext1 k') (B k k')}
    {v : ∀ l l' (y : ℕ), ROrb l' y → ∀ x, ROrb l x → Lab b x y → ℝ} (h : sysU.RedIs (physD DOrbN) hB v)
    (hB' : ∀ k k', Comm ((spin b).tprod (ext1 k)) (ext1 k') (B' k k'))
    {v' : ∀ l l' (y : ℕ), ROrb l' y → ∀ x, ROrb l x → Lab b x y → ℝ}
    (hv : ∀ l l' y r' x s t, v' l l' y r' x s t = c * v l l' y r' x s t) : sysU.RedIs (physD DOrbN) hB' v' := by
  subst e
  intro l l' y r' x s t w
  rw [hv]
  exact redIs_smul h c l l' y r' x s t w

lemma comm_xCAT : ∀ k k', Comm ((spin 2).tprod (ext1 k)) (ext1 k') (xCAT k k') := by rw [xCAT_eq]; exact hCAT

/-- `[a†ã]¹`: `√6/2`. -/
theorem red_xCAT : sysU.RedIs (physD DOrbN) comm_xCAT (fun l l' _ _ _ _ _ => if l = 1 ∧ l' = 1 then √6 / 2 else 0) := by
  have e := xCAT_eq
  intro l l' y r' x s t w
  have h := red_CAT l l' y r' x s t w
  rw [rmat_apply] at h ⊢
  rw [← h]
  simp only [e]

lemma comm_xA : ∀ k k', Comm ((spin 1).tprod (ext1 k)) (ext1 k') (At k k') := by
  rw [At_eq]; exact fun k k' => (hAb k k').smul_real _

theorem red_xA : sysU.RedIs (physD DOrbN) comm_xA (fun l l' _ _ _ _ _ => if l = 1 ∧ l' = 0 then √2 else if l = 2 ∧ l' = 1 then -1 else 0) :=
  redIs_eq At_eq red_A comm_xA fun l l' _ _ _ _ _ => by
    split_ifs <;> ring

lemma comm_xCAS : ∀ k k', Comm ((spin 0).tprod (ext1 k)) (ext1 k') (xCAS k k') := by
  rw [xCAS_eq]; exact fun k k' => (hCAS k k').smul_real _

theorem red_xCAS : sysU.RedIs (physD DOrbN) comm_xCAS (fun l l' _ _ _ _ _ => if l = 1 ∧ l' = 1 then -√2 / 2 else if l = 2 ∧ l' = 2 then -√2 else 0) :=
  redIs_eq xCAS_eq red_CAS comm_xCAS fun l l' _ _ _ _ _ => by
    split_ifs <;> ring

lemma comm_xCCS : ∀ k k', Comm ((spin 0).tprod (ext1 k)) (ext1 k') (xCCS k k') := by
  rw [xCCS_eq]; exact fun k k' => (hCCS k k').smul_real _

theorem red_xCCS : sysU.RedIs (physD DOrbN) comm_xCCS (fun l l' _ _ _ _ _ => if l = 0 ∧ l' = 2 then -√2 else 0) :=
  redIs_eq xCCS_eq red_CCS comm_xCCS fun l l' _ _ _ _ _ => by
    split_ifs <;> first | ring1 | (rw [sqrt2_inv]; ring1)

lemma comm_xAAS : ∀ k k', Comm ((spin 0).tprod (ext1 k)) (ext1 k') (xAAS k k') := by
  rw [xAAS_eq]; exact fun k k' => (hAAS k k').smul_real _

theorem red_xAAS : sysU.RedIs (physD DOrbN) comm_xAAS (fun l l' _ _ _ _ _ => if l = 2 ∧ l' = 0 then -√2 else 0) :=
  redIs_eq xAAS_eq red_AAS comm_xAAS fun l l' _ _ _ _ _ => by
    split_ifs <;> ring

lemma comm_xCCA : ∀ k k', Comm ((spin 1).tprod (ext1 k)) (ext1 k') (xCCA k k') := by
  rw [xCCA_eq]; exact fun k k' => (hCCA k k').smul_real _

theorem red_xCCA : sysU.RedIs (physD DOrbN) comm_xCCA (fun l l' _ _ _ _ _ => if l = 1 ∧ l' = 2 then -1 else 0) :=
  redIs_eq xCCA_eq red_CCA comm_xCCA fun l l' _ _ _ _ _ => by
    split_ifs <;> first | ring1 | (rw [sqrt2_inv]; linear_combination (1 / 2 : ℝ) * sqrt2_sq)

lemma comm_xCAA : ∀ k k', Comm ((spin 1).tprod (ext1 k)) (ext1 k') (xCAA k k') := by
  rw [xCAA_eq]; exact fun k k' => (hCAA k k').smul_real _

theorem red_xCAA : sysU.RedIs (physD DOrbN) comm_xCAA (fun l l' _ _ _ _ _ => if l = 2 ∧ l' = 1 then √2 / 2 else 0) :=
  redIs_eq xCAA_eq red_CAA comm_xCAA fun l l' _ _ _ _ _ => by
    split_ifs <;> ring

lemma comm_xCCAA : ∀ k k', Comm ((spin 0).tprod (ext1 k)) (ext1 k') (xCCAA k k') := by
  rw [xCCAA_eq]; exact fun k k' => (hCCAA k k').smul_real _

theorem red_xCCAA : sysU.RedIs (physD DOrbN) comm_xCCAA (fun l l' _ _ _ _ _ => if l = 2 ∧ l' = 2 then 1 else 0) :=
  redIs_eq xCCAA_eq red_CCAA comm_xCCAA fun l l' _ _ _ _ _ => by
    split_ifs <;> ring

end Hexpr
