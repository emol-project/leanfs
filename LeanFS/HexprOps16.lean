import LeanFS.HexprOps
import LeanFS.OrbComp
import LeanFS.SixJValue
import LeanFS.SixJClosed

/-!
# The sixteen one-orbital operators of hexpr span all operators (stage E2 in the exterior algebra)

From creation `C = a†` and the contraction `A = ã` (`HexprOps`) the coupled products (`cpl`, the blocks of the product
after the coupling `b`) give hexpr's ten one-orbital operators, up to constant factors:
`I`, `C`, `A`, `CAS = [a†ã]⁰`, `CAT = [a†ã]¹`, `CCS = [a†a†]⁰`, `AAS = [ãã]⁰`, `CCA = ([a†a†]⁰ ã)^{1/2}`,
`CAA = (a† [ãã]⁰)^{1/2}`, `CCAA = ([a†a†]⁰ [ãã]⁰)⁰`, with `1+2+2+1+3+1+1+2+2+1 = 16` components.
* `b_S`, `b_T`, `b_l0`, `b_r0` : the couplings `b` on the top vectors.
* `cas_ne`, `cat_ne`, `ccs_ne`, `aas_ne`, `cca_ne`, `caa_ne`, `ccaa_ne` : **the coupled products are nonzero in their
  lowest frames** (`(1,1)`, `(1,1)`, `(0,2)`, `(2,0)`, `(1,2)`, `(2,1)`, `(2,2)`).
* `ops16_span` : **the components of the ten operators span all operators of the one-orbital Fock space**
  `⋀⁰ ⊕ ⋀¹ ⊕ ⋀²` (the nine frames): in each frame and channel the tensor operators are the multiples of one
  (`orb_top_unique`), and the operators are triangular across the frames.
-/

open TensorProduct exteriorPower Corep Su2Corep

namespace Hexpr

open Su2Coupling RacahGeneral

/-! ### The couplings on the top vectors -/

/-- The labels used. -/
def pS : Lab 1 1 0 := ⟨⟨1, by decide⟩, rfl⟩
def pT : Lab 1 1 2 := ⟨⟨0, by decide⟩, rfl⟩
def p01 : Lab 0 1 1 := ⟨⟨0, by decide⟩, rfl⟩
def p10 : Lab 1 0 1 := ⟨⟨0, by decide⟩, rfl⟩
def p00 : Lab 0 0 0 := ⟨⟨0, by decide⟩, rfl⟩

/-- `b : 0 → 1/2 ⊗ 1/2` is `κ (x ⊗ y - y ⊗ x)` (written with `+` for the rewriting under `⊗`). -/
lemma b_S : (coup 1 1).b 0 pS (mono 0 0) =
    ((kf 1 1 1 : ℚ) : ℂ) • (mono 1 0 ⊗ₜ mono 1 1) + (-((kf 1 1 1 : ℚ) : ℂ)) • (mono 1 1 ⊗ₜ mono 1 0) := by
  rw [b_top]
  have e1 : racahV 1 1 1 0 (0, 0) = 0 := racahV_off _ (by decide)
  have e2 : racahV 1 1 1 0 (1, 1) = 0 := racahV_off _ (by decide)
  have e3 : racahV 1 1 1 0 (0, 1) = 1 := by rw [racahV_top (by norm_num) (by norm_num) _ (by decide)]; norm_num [fa]
  have e4 : racahV 1 1 1 0 (1, 0) = -1 := by rw [racahV_top (by norm_num) (by norm_num) _ (by decide)]; norm_num [fa]
  rw [show ((pS.1 : ℕ)) = 1 from rfl]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp only [Fin.succ_zero_eq_one, Fin.isValue, e1, e2, e3, e4]
  simp
  module

/-- `b : 1 → 1/2 ⊗ 1/2` on the top vector is `κ (x ⊗ x)`. -/
lemma b_T : (coup 1 1).b 2 pT (mono 2 0) = ((kf 1 1 0 : ℚ) : ℂ) • (mono 1 0 ⊗ₜ mono 1 0) := by
  rw [b_top]
  have e1 : racahV 1 1 0 0 (0, 0) = 1 := by rw [racahV_top (by norm_num) (by norm_num) _ (by decide)]; norm_num [fa]
  have e2 : racahV 1 1 0 0 (0, 1) = 0 := racahV_off _ (by decide)
  have e3 : racahV 1 1 0 0 (1, 0) = 0 := racahV_off _ (by decide)
  have e4 : racahV 1 1 0 0 (1, 1) = 0 := racahV_off _ (by decide)
  rw [show ((pT.1 : ℕ)) = 0 from rfl]
  simp [Fin.sum_univ_succ, e1, e2, e3, e4]

/-- `b : n → 0 ⊗ n` on the top vector. -/
lemma b_l0 {n : ℕ} (p : Lab 0 n n) : (coup 0 n).b n p (mono n 0) =
    ((kf 0 n p.1 * racahV 0 n p.1 0 (0, 0) : ℚ) : ℂ) • (mono 0 0 ⊗ₜ mono n 0) := by
  rw [b_top, Fin.sum_univ_one, Finset.sum_eq_single 0, smul_smul]
  · simp
  · intro b _ hb
    have hp : (p.1 : ℕ) = 0 := by have := lab_le p; omega
    rw [racahV_off _ (fun h => hb (Fin.ext (by simp only [Fin.val_zero, Fin.isValue] at h ⊢; omega)))]
    simp
  · simp

lemma b_r0 {n : ℕ} (p : Lab n 0 n) : (coup n 0).b n p (mono n 0) =
    ((kf n 0 p.1 * racahV n 0 p.1 0 (0, 0) : ℚ) : ℂ) • (mono n 0 ⊗ₜ mono 0 0) := by
  have hp : (p.1 : ℕ) = 0 := by have := lab_le p; omega
  rw [b_top, Finset.sum_comm, Fin.sum_univ_one, Finset.sum_eq_single 0, smul_smul]
  · simp
  · intro b _ hb
    rw [racahV_off _ (fun h => hb (Fin.ext (by simp only [Fin.val_zero, Fin.isValue] at h ⊢; omega)))]
    simp
  · simp

lemma racah0 {n : ℕ} (p : Lab 0 n n) : racahV 0 n p.1 0 (0, 0) ≠ 0 := by
  have hp : (p.1 : ℕ) = 0 := by have := lab_le p; omega
  rw [racahV_top (by omega) (by omega) _ (by simp [hp])]
  simp [fa, hp, Nat.factorial_ne_zero]

lemma racah0' {n : ℕ} (p : Lab n 0 n) : racahV n 0 p.1 0 (0, 0) ≠ 0 := by
  have hp : (p.1 : ℕ) = 0 := by have := lab_le p; omega
  rw [racahV_top (by omega) (by omega) _ (by simp [hp])]
  simp [fa, hp, Nat.factorial_ne_zero]

/-! ### The operators -/

/-- Creation and the contraction, the blocks of rank `1/2`. -/
noncomputable abbrev Cb : Blk (V 1) (V 1) := cBlk (V 1)
noncomputable abbrev Ab : Blk (V 1) (V 1) := aBlk (bl 1)

/-- **The coupled product** of blocks: `(O₁ O₂)^z`, `O₂` of shift `d`. -/
noncomputable def cpl {a b : ℕ} (O₁ : Blk (V a) (V 1)) (O₂ : Blk (V b) (V 1)) (d : ℤ) {z : ℕ} (p : Lab a b z) :
    Blk (V z) (V 1) := fun k k' => compBlk O₁ O₂ d k k' ∘ₗ ((coup a b).b z p).rTensor _

lemma cpl_tmul {a b z : ℕ} (O₁ : Blk (V a) (V 1)) (O₂ : Blk (V b) (V 1)) (d : ℤ) (p : Lab a b z) (k k' : ℕ)
    (e : V z) (x : ⋀[ℂ]^k (V 1)) :
    cpl O₁ O₂ d p k k' (e ⊗ₜ x) = compBlk O₁ O₂ d k k' ((coup a b).b z p e ⊗ₜ x) := rfl

/-- The identity, with the index `V 0`. -/
noncomputable def Iop : Blk (V 0) (V 1) := fun k k' => idBlk (V 1) k k' ∘ₗ e0.toLinearMap.rTensor _

noncomputable def CCS : Blk (V 0) (V 1) := cpl Cb Cb 1 pS
noncomputable def AAS : Blk (V 0) (V 1) := cpl Ab Ab (-1) pS
noncomputable def CAS : Blk (V 0) (V 1) := cpl Cb Ab (-1) pS
noncomputable def CAT : Blk (V 2) (V 1) := cpl Cb Ab (-1) pT
noncomputable def CCA : Blk (V 1) (V 1) := cpl CCS Ab (-1) p01
noncomputable def CAA : Blk (V 1) (V 1) := cpl Cb AAS (-2) p10
noncomputable def CCAA : Blk (V 0) (V 1) := cpl CCS AAS (-2) p00

/-! ### Values -/

/-- The vacuum and one electron. -/
noncomputable abbrev vac : ⋀[ℂ]^0 (V 1) := ιMulti ℂ 0 ![]
noncomputable abbrev s1 (v : V 1) : ⋀[ℂ]^1 (V 1) := ιMulti ℂ 1 ![v]

lemma c0 (v : V 1) : Cb 0 1 (v ⊗ₜ vac) = s1 v := by
  change create (V 1) 0 _ = _
  rw [create_det]

lemma c1 (v w : V 1) : Cb 1 2 (v ⊗ₜ s1 w) = ιMulti ℂ 2 ![v, w] := by
  change create (V 1) 1 _ = _
  rw [create_det]

lemma a0 (w v : V 1) : Ab 1 0 (w ⊗ₜ s1 v) = bl 1 w v • vac := by
  change conT (bl 1) 0 _ = _
  rw [conT_tmul, con_det, Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_mul, Matrix.cons_val_zero]
  congr 1

lemma a1 (w u v : V 1) : Ab 2 1 (w ⊗ₜ ιMulti ℂ 2 ![u, v]) = bl 1 w u • s1 v + (-(bl 1 w v)) • s1 u := by
  change conT (bl 1) 1 _ = _
  rw [conT_tmul, con_det, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul, neg_one_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  have h1 : (ιMulti ℂ 1 fun j => ![u, v] (Fin.succAbove 0 j)) = s1 v := by congr 1
  have h2 : (ιMulti ℂ 1 fun j => ![u, v] (Fin.succAbove 1 j)) = s1 u := by congr 1; funext i; fin_cases i; rfl
  rw [h1, h2]

lemma e1v : cd (oneEquiv ℂ (V 1) (s1 (mono 1 0))) 0 = 1 := by
  rw [oneEquiv_ιMulti]; simp [cd_mono]

lemma blv00 : bl 1 (mono 1 0) (mono 1 0) = 0 := by rw [bil_mono]; norm_num
lemma blv01 : bl 1 (mono 1 0) (mono 1 1) = 1 / 2 := by rw [bil_mono]; norm_num [Nat.factorial]
lemma blv10 : bl 1 (mono 1 1) (mono 1 0) = -1 / 2 := by rw [bil_mono]; norm_num [Nat.factorial]

lemma c0s (v : V 1) (c : ℂ) : Cb 0 1 (v ⊗ₜ (c • vac)) = c • s1 v := by
  rw [TensorProduct.tmul_smul, map_smul, c0]

lemma kS_ne : ((kf 1 1 1 : ℚ) : ℂ) ≠ 0 := by exact_mod_cast (kf_pos 1 1 1).ne'

/-! ### The coupled products are nonzero in their lowest frames -/

lemma ccs_val : CCS 0 2 (mono 0 0 ⊗ₜ vac) =
    ((kf 1 1 1 : ℚ) : ℂ) • ιMulti ℂ 2 ![mono 1 0, mono 1 1] +
      (-((kf 1 1 1 : ℚ) : ℂ)) • ιMulti ℂ 2 ![mono 1 1, mono 1 0] := by
  rw [CCS, cpl_tmul, b_S, add_tmul, ← smul_tmul', ← smul_tmul', map_add, map_smul, map_smul, compBlk_tmul,
    compBlk_tmul]
  change _ • Cb 1 2 (mono 1 0 ⊗ₜ Cb 0 1 (mono 1 1 ⊗ₜ vac)) + _ • Cb 1 2 (mono 1 1 ⊗ₜ Cb 0 1 (mono 1 0 ⊗ₜ vac)) = _
  rw [c0, c0, c1, c1]

lemma ccs_ne : CCS 0 2 (mono 0 0 ⊗ₜ vac) ≠ 0 := fun h => by
  have e := congrArg θ0 h
  rw [ccs_val, map_add, map_smul, map_smul, θ0_det, θ0_det, map_zero] at e
  simp [cd_mono] at e
  exact (kf_pos 1 1 1).ne' e

/-- The value of `AAS` on `x ∧ y`. -/
noncomputable def cAAS : ℂ := ((kf 1 1 1 : ℚ) : ℂ) * (-1 / 2)

lemma aas_val : AAS 2 0 (mono 0 0 ⊗ₜ e12) = cAAS • vac := by
  rw [AAS, cpl_tmul, b_S, add_tmul, ← smul_tmul', ← smul_tmul', map_add, map_smul, map_smul, compBlk_tmul,
    compBlk_tmul]
  change _ • Ab 1 0 (mono 1 0 ⊗ₜ Ab 2 1 (mono 1 1 ⊗ₜ e12)) + _ • Ab 1 0 (mono 1 1 ⊗ₜ Ab 2 1 (mono 1 0 ⊗ₜ e12)) = _
  rw [e12, a1, a1]
  simp only [tmul_add, tmul_smul, map_add, map_smul, a0, blv00, blv01, blv10, bl11, smul_smul, cAAS, ← add_smul]
  congr 1
  ring

lemma cAAS_ne : cAAS ≠ 0 := mul_ne_zero kS_ne (by norm_num)

lemma oneCd (c : ℂ) (h : c • s1 (mono 1 0) = 0) : c = 0 := by
  have e := congrArg (fun w => cd (oneEquiv ℂ (V 1) w) 0) h
  simpa only [map_smul, Pi.smul_apply, e1v, map_zero, Pi.zero_apply, smul_eq_mul, mul_one] using e

lemma cas_ne : CAS 1 1 (mono 0 0 ⊗ₜ s1 (mono 1 0)) ≠ 0 := fun h => by
  rw [CAS, cpl_tmul, b_S, add_tmul, ← smul_tmul', ← smul_tmul', map_add, map_smul, map_smul, compBlk_tmul,
    compBlk_tmul] at h
  change _ • Cb 0 1 (mono 1 0 ⊗ₜ Ab 1 0 (mono 1 1 ⊗ₜ s1 (mono 1 0))) +
    _ • Cb 0 1 (mono 1 1 ⊗ₜ Ab 1 0 (mono 1 0 ⊗ₜ s1 (mono 1 0))) = 0 at h
  rw [a0, a0, c0s, c0s, blv10, blv00, zero_smul, smul_zero, add_zero, smul_smul] at h
  exact mul_ne_zero kS_ne (by norm_num) (oneCd _ h)

lemma cat_ne : CAT 1 1 (mono 2 0 ⊗ₜ s1 (mono 1 1)) ≠ 0 := fun h => by
  rw [CAT, cpl_tmul, b_T, ← smul_tmul', map_smul, compBlk_tmul] at h
  change _ • Cb 0 1 (mono 1 0 ⊗ₜ Ab 1 0 (mono 1 0 ⊗ₜ s1 (mono 1 1))) = 0 at h
  rw [a0, c0s, blv01, smul_smul] at h
  exact mul_ne_zero (by exact_mod_cast (kf_pos 1 1 0).ne') (by norm_num) (oneCd _ h)

lemma aas_ne : AAS 2 0 (mono 0 0 ⊗ₜ e12) ≠ 0 := fun h => by
  rw [aas_val] at h
  exact zero_ne ((smul_eq_zero.mp h).resolve_left cAAS_ne)

lemma cca_ne : CCA 1 2 (mono 1 0 ⊗ₜ s1 (mono 1 1)) ≠ 0 := fun h => by
  rw [CCA, cpl_tmul, b_l0, ← smul_tmul', map_smul, compBlk_tmul] at h
  change _ • CCS 0 2 (mono 0 0 ⊗ₜ Ab 1 0 (mono 1 0 ⊗ₜ s1 (mono 1 1))) = 0 at h
  rw [a0, blv01, TensorProduct.tmul_smul, map_smul, smul_smul] at h
  refine ccs_ne ((smul_eq_zero.mp h).resolve_left (mul_ne_zero ?_ (by norm_num)))
  exact_mod_cast mul_ne_zero (kf_pos 0 1 _).ne' (racah0 p01)

lemma caa_ne : CAA 2 1 (mono 1 0 ⊗ₜ e12) ≠ 0 := fun h => by
  rw [CAA, cpl_tmul, b_r0, ← smul_tmul', map_smul, compBlk_tmul] at h
  change _ • Cb 0 1 (mono 1 0 ⊗ₜ AAS 2 0 (mono 0 0 ⊗ₜ e12)) = 0 at h
  rw [aas_val, c0s, smul_smul] at h
  refine one_ne (mono 1 0) (mono_ne 0) ((smul_eq_zero.mp h).resolve_left (mul_ne_zero ?_ cAAS_ne))
  exact_mod_cast mul_ne_zero (kf_pos 1 0 _).ne' (racah0' p10)

lemma ccaa_ne : CCAA 2 2 (mono 0 0 ⊗ₜ e12) ≠ 0 := fun h => by
  rw [CCAA, cpl_tmul, b_l0, ← smul_tmul', map_smul, compBlk_tmul] at h
  change _ • CCS 0 2 (mono 0 0 ⊗ₜ AAS 2 0 (mono 0 0 ⊗ₜ e12)) = 0 at h
  rw [aas_val, TensorProduct.tmul_smul, map_smul, smul_smul] at h
  refine ccs_ne ((smul_eq_zero.mp h).resolve_left (mul_ne_zero ?_ cAAS_ne))
  exact_mod_cast mul_ne_zero (kf_pos 0 0 _).ne' (racah0 p00)

/-! ### Intertwining and shifts of the operators -/

lemma comm_zero' {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N] {ρ : Cor anti M}
    {σ : Cor anti N} : Comm ρ σ 0 := fun g v => by simp

lemma comm_Cb (k k' : ℕ) : Comm ((spin 1).tprod (ext1 k)) (ext1 k') (Cb k k') := by
  unfold Cb cBlk
  split_ifs with h
  · subst h; exact comm_create k
  · exact comm_zero'

lemma comm_Ab (k k' : ℕ) : Comm ((spin 1).tprod (ext1 k)) (ext1 k') (Ab k k') := by
  unfold Ab aBlk
  split_ifs with h
  · subst h; exact comm_conT (hg := grading) (bl 1) (sysSU2.bil_inv unit_SU2 1) k'
  · exact comm_zero'

lemma comm_Iop (k k' : ℕ) : Comm ((spin 0).tprod (ext1 k)) (ext1 k') (Iop k k') := by
  unfold Iop idBlk
  split_ifs with h
  · subst h
    refine comm_of_tmul fun g u x => ?_
    simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe, e0_op]
    change TensorProduct.lid ℂ _ (_ ⊗ₜ _) = (ext1 k).op g (TensorProduct.lid ℂ _ (_ ⊗ₜ _))
    rw [TensorProduct.lid_tmul, TensorProduct.lid_tmul, op_cj]
  · exact comm_zero'

lemma comm_cpl {a b z : ℕ} {O₁ : Blk (V a) (V 1)} {O₂ : Blk (V b) (V 1)}
    (h₁ : ∀ k k', Comm ((spin a).tprod (ext1 k)) (ext1 k') (O₁ k k'))
    (h₂ : ∀ k k', Comm ((spin b).tprod (ext1 k)) (ext1 k') (O₂ k k')) (d : ℤ) (p : Lab a b z) (k k' : ℕ) :
    Comm ((spin z).tprod (ext1 k)) (ext1 k') (cpl O₁ O₂ d p k k') :=
  comm_cplG (coup a b) z p h₁ h₂ d k k'

lemma isShift_cpl {a b z : ℕ} {O₁ : Blk (V a) (V 1)} {O₂ : Blk (V b) (V 1)} {d₁ d₂ : ℤ} (h₁ : IsShift O₁ d₁)
    (h₂ : IsShift O₂ d₂) (p : Lab a b z) : IsShift (cpl O₁ O₂ d₂ p) (d₁ + d₂) := fun k k' h => by
  unfold cpl
  by_cases hk : (k : ℤ) + d₂ < 0
  · rw [compBlk_zero h₂ hk, LinearMap.zero_comp]
  · unfold compBlk
    rw [h₁ _ _ (by omega)]
    simp

lemma cpl_zero {a b z : ℕ} (O₁ : Blk (V a) (V 1)) {O₂ : Blk (V b) (V 1)} {d : ℤ} (h₂ : IsShift O₂ d) (p : Lab a b z)
    {k : ℕ} (hk : (k : ℤ) + d < 0) (k' : ℕ) : cpl O₁ O₂ d p k k' = 0 := by
  unfold cpl; rw [compBlk_zero h₂ hk, LinearMap.zero_comp]

lemma isShift_Iop : IsShift Iop 0 := fun k k' h => by
  unfold Iop; rw [idBlk_ne (by omega), LinearMap.zero_comp]

lemma hCb : ∀ k k', Comm ((spin 1).tprod (ext1 k)) (ext1 k') (Cb k k') := comm_Cb
lemma hAb : ∀ k k', Comm ((spin 1).tprod (ext1 k)) (ext1 k') (Ab k k') := comm_Ab
lemma hCCS : ∀ k k', Comm ((spin 0).tprod (ext1 k)) (ext1 k') (CCS k k') := comm_cpl hCb hCb _ _
lemma hAAS : ∀ k k', Comm ((spin 0).tprod (ext1 k)) (ext1 k') (AAS k k') := comm_cpl hAb hAb _ _
lemma hCAS : ∀ k k', Comm ((spin 0).tprod (ext1 k)) (ext1 k') (CAS k k') := comm_cpl hCb hAb _ _
lemma hCAT : ∀ k k', Comm ((spin 2).tprod (ext1 k)) (ext1 k') (CAT k k') := comm_cpl hCb hAb _ _
lemma hCCA : ∀ k k', Comm ((spin 1).tprod (ext1 k)) (ext1 k') (CCA k k') := comm_cpl hCCS hAb _ _
lemma hCAA : ∀ k k', Comm ((spin 1).tprod (ext1 k)) (ext1 k') (CAA k k') := comm_cpl hCb hAAS _ _
lemma hCCAA : ∀ k k', Comm ((spin 0).tprod (ext1 k)) (ext1 k') (CCAA k k') := comm_cpl hCCS hAAS _ _

lemma sCb : IsShift Cb 1 := isShift_cBlk
lemma sAb : IsShift Ab (-1) := isShift_aBlk _
lemma sCCS : IsShift CCS 2 := isShift_cpl sCb sCb _
lemma sAAS : IsShift AAS (-2) := isShift_cpl sAb sAb _
lemma sCAS : IsShift CAS 0 := isShift_cpl sCb sAb _
lemma sCAT : IsShift CAT 0 := isShift_cpl sCb sAb _
lemma sCCA : IsShift CCA 1 := isShift_cpl sCCS sAb _
lemma sCAA : IsShift CAA (-1) := isShift_cpl sCb sAAS _
lemma sCCAA : IsShift CCAA 0 := isShift_cpl sCCS sAAS _

/-! ### The operators of the one-orbital Fock space -/

/-- **The operators of the Fock space of one orbital**: the nine frames `⋀ᵏ → ⋀ᵏ'`, `k, k' ≤ 2`. -/
abbrev FockOp := ∀ k k' : Fin 3, ⋀[ℂ]^(k : ℕ) (V 1) →ₗ[ℂ] ⋀[ℂ]^(k' : ℕ) (V 1)

/-- An operator of one frame. -/
noncomputable def Lf (k k' : Fin 3) : (⋀[ℂ]^(k : ℕ) (V 1) →ₗ[ℂ] ⋀[ℂ]^(k' : ℕ) (V 1)) →ₗ[ℂ] FockOp :=
  LinearMap.single ℂ (fun k : Fin 3 => ∀ k' : Fin 3, ⋀[ℂ]^(k : ℕ) (V 1) →ₗ[ℂ] ⋀[ℂ]^(k' : ℕ) (V 1)) k ∘ₗ
    LinearMap.single ℂ (fun k' : Fin 3 => ⋀[ℂ]^(k : ℕ) (V 1) →ₗ[ℂ] ⋀[ℂ]^(k' : ℕ) (V 1)) k'

lemma fock_sum (M : FockOp) : M = ∑ k, ∑ k', Lf k k' (M k k') := by
  funext k k'
  simp only [Finset.sum_apply, Lf, LinearMap.comp_apply, LinearMap.coe_single]
  rw [Finset.sum_eq_single k (fun b _ hb => Finset.sum_eq_zero fun c _ => by rw [Pi.single_eq_of_ne' hb]; rfl)
    (by simp), Finset.sum_eq_single k' (fun c _ hc => by rw [Pi.single_eq_same, Pi.single_eq_of_ne' hc]) (by simp),
    Pi.single_eq_same, Pi.single_eq_same]
/-- The component `e` of an operator of blocks. -/
noncomputable def comp {z : ℕ} (O : Blk (V z) (V 1)) (e : V z) : FockOp := fun k k' =>
  O k k' ∘ₗ TensorProduct.mk ℂ _ _ e

/-- hexpr's ten one-orbital operators. -/
noncomputable def ops16 : List (Σ z, Blk (V z) (V 1)) :=
  [⟨0, Iop⟩, ⟨1, Cb⟩, ⟨1, Ab⟩, ⟨0, CAS⟩, ⟨2, CAT⟩, ⟨0, CCS⟩, ⟨0, AAS⟩, ⟨1, CCA⟩, ⟨1, CAA⟩, ⟨0, CCAA⟩]

/-- Their components. -/
def H16 : Set FockOp := {M | ∃ O ∈ ops16, ∃ e : V O.1, M = comp O.2 e}

lemma memH {z : ℕ} {O : Blk (V z) (V 1)} (h : (⟨z, O⟩ : Σ z, Blk (V z) (V 1)) ∈ ops16) (e : V z) :
    comp O e ∈ Submodule.span ℂ H16 := Submodule.subset_span ⟨⟨z, O⟩, h, e, rfl⟩

/-- The tensor operators of channel `z` in the frame `(k, k')` are reached. -/
def Reach (k k' : Fin 3) (z : ℕ) : Prop :=
  ∀ (T : TOp spin z (ext1 k) (ext1 k')) (e : V z), Lf k k' (T.1 ∘ₗ TensorProduct.mk ℂ _ _ e) ∈ Submodule.span ℂ H16

lemma reach_triv {k k' : Fin 3} {z : ℕ} (hL : IsEmpty (Lab z (chOrb k) (chOrb k'))) : Reach k k' z := fun T e => by
  rw [orb_top_zero (by have := k.2; omega) (by have := k'.2; omega) hL T, LinearMap.zero_comp, map_zero]
  exact zero_mem _

lemma reach_lift {z : ℕ} (O : Blk (V z) (V 1)) (hO : ∀ k k', Comm ((spin z).tprod (ext1 k)) (ext1 k') (O k k'))
    (k k' : Fin 3) (p : Lab z (chOrb k) (chOrb k')) (hne : O k k' ≠ 0)
    (hm : ∀ e, Lf k k' (O k k' ∘ₗ TensorProduct.mk ℂ _ _ e) ∈ Submodule.span ℂ H16) : Reach k k' z := fun T e => by
  obtain ⟨d, hd⟩ := top_mult sysSU2 (DOrb k) (DOrb k') _ _ (orb_label (by have := k.2; omega))
    (orb_label (by have := k'.2; omega)) p T ⟨O k k', hO k k'⟩ hne
  rw [hd, LinearMap.smul_comp, map_smul]
  exact Submodule.smul_mem _ _ (hm e)

lemma cancel_aux {M : Type*} [AddCommMonoid M] [Module ℂ M] (a b : M) : a = (a + b) + (-1 : ℂ) • b := by
  calc a = a + ((1 : ℂ) + (-1)) • b := by rw [add_neg_cancel, zero_smul, add_zero]
    _ = _ := by rw [add_smul, one_smul, add_assoc]

/-- **The triangular step**: if the other frames of `O` are zero or reached, its frame `(k₀, k₀')` is reached. -/
lemma reach_iso {z : ℕ} (O : Blk (V z) (V 1)) (hO : ∀ k k', Comm ((spin z).tprod (ext1 k)) (ext1 k') (O k k'))
    (hmem : ∀ e, comp O e ∈ Submodule.span ℂ H16) (k₀ k₀' : Fin 3)
    (h : ∀ k k' : Fin 3, (k, k') ≠ (k₀, k₀') → O k k' = 0 ∨ Reach k k' z) (e : V z) :
    Lf k₀ k₀' (O k₀ k₀' ∘ₗ TensorProduct.mk ℂ _ _ e) ∈ Submodule.span ℂ H16 := by
  have hs : comp O e = ∑ q : Fin 3 × Fin 3, Lf q.1 q.2 (O q.1 q.2 ∘ₗ TensorProduct.mk ℂ _ _ e) := by
    rw [Fintype.sum_prod_type]
    exact fock_sum (comp O e)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (k₀, k₀'))] at hs
  have hr : ∑ q ∈ Finset.univ.erase (k₀, k₀'), Lf q.1 q.2 (O q.1 q.2 ∘ₗ TensorProduct.mk ℂ _ _ e) ∈
      Submodule.span ℂ H16 := Submodule.sum_mem _ fun q hq => by
    rcases h q.1 q.2 (Finset.ne_of_mem_erase hq) with h0 | hP
    · rw [h0, LinearMap.zero_comp, map_zero]; exact zero_mem _
    · exact hP ⟨_, hO _ _⟩ e
  have := add_mem (hmem e) (Submodule.smul_mem _ (-1 : ℂ) hr)
  rwa [hs, ← cancel_aux] at this

def pT11 : Lab 2 1 1 := ⟨⟨1, by decide⟩, rfl⟩

lemma iop_ne : Iop 0 0 ≠ 0 := fun h => zero_ne (by
  have e := LinearMap.congr_fun h (mono 0 0 ⊗ₜ vac)
  simpa [Iop, idBlk, e0_mono] using e)

/-- **The components of hexpr's ten one-orbital operators span all operators of the one-orbital Fock space.** -/
theorem ops16_span : Submodule.span ℂ H16 = ⊤ := by
  have mem : ∀ {z} {O : Blk (V z) (V 1)}, (⟨z, O⟩ : Σ z, Blk (V z) (V 1)) ∈ ops16 →
      ∀ e, comp O e ∈ Submodule.span ℂ H16 := fun h e => memH h e
  have R22 : Reach 2 2 0 := by
    refine reach_lift CCAA hCCAA 2 2 p00 (fun h => ccaa_ne (LinearMap.congr_fun h (mono 0 0 ⊗ₜ e12)))
      (reach_iso CCAA hCCAA (mem (by simp [ops16])) 2 2 ?_)
    intro k k' hne
    fin_cases k <;> fin_cases k' <;>
      first
      | exact absurd rfl hne
      | (left; exact sCCAA _ _ (by decide))
      | (left; exact cpl_zero _ sAAS _ (by decide) _)
  have R02 : Reach 0 2 0 := by
    refine reach_lift CCS hCCS 0 2 p00 (fun h => ccs_ne (LinearMap.congr_fun h (mono 0 0 ⊗ₜ vac)))
      (reach_iso CCS hCCS (mem (by simp [ops16])) 0 2 ?_)
    intro k k' hne
    fin_cases k <;> fin_cases k' <;>
      first
      | exact absurd rfl hne
      | (left; exact sCCS _ _ (by decide))
  have R20 : Reach 2 0 0 := by
    refine reach_lift AAS hAAS 2 0 p00 (fun h => aas_ne (LinearMap.congr_fun h (mono 0 0 ⊗ₜ e12)))
      (reach_iso AAS hAAS (mem (by simp [ops16])) 2 0 ?_)
    intro k k' hne
    fin_cases k <;> fin_cases k' <;>
      first
      | exact absurd rfl hne
      | (left; exact sAAS _ _ (by decide))
  have R11 : Reach 1 1 0 := by
    refine reach_lift CAS hCAS 1 1 p01 (fun h => cas_ne (LinearMap.congr_fun h (mono 0 0 ⊗ₜ s1 (mono 1 0))))
      (reach_iso CAS hCAS (mem (by simp [ops16])) 1 1 ?_)
    intro k k' hne
    fin_cases k <;> fin_cases k' <;>
      first
      | exact absurd rfl hne
      | (left; exact sCAS _ _ (by decide))
      | (left; exact cpl_zero _ sAb _ (by decide) _)
      | (right; assumption)
  have R00 : Reach 0 0 0 := by
    refine reach_lift Iop comm_Iop 0 0 p00 iop_ne (reach_iso Iop comm_Iop (mem (by simp [ops16])) 0 0 ?_)
    intro k k' hne
    fin_cases k <;> fin_cases k' <;>
      first
      | exact absurd rfl hne
      | (left; exact isShift_Iop _ _ (by decide))
      | (right; assumption)
  have R11' : Reach 1 1 2 := by
    refine reach_lift CAT hCAT 1 1 pT11 (fun h => cat_ne (LinearMap.congr_fun h (mono 2 0 ⊗ₜ s1 (mono 1 1))))
      (reach_iso CAT hCAT (mem (by simp [ops16])) 1 1 ?_)
    intro k k' hne
    fin_cases k <;> fin_cases k' <;>
      first
      | exact absurd rfl hne
      | (left; exact sCAT _ _ (by decide))
      | (left; exact cpl_zero _ sAb _ (by decide) _)
      | (right; exact reach_triv (Fintype.card_eq_zero_iff.mp (by decide)))
  have R12 : Reach 1 2 1 := by
    refine reach_lift CCA hCCA 1 2 pS (fun h => cca_ne (LinearMap.congr_fun h (mono 1 0 ⊗ₜ s1 (mono 1 1))))
      (reach_iso CCA hCCA (mem (by simp [ops16])) 1 2 ?_)
    intro k k' hne
    fin_cases k <;> fin_cases k' <;>
      first
      | exact absurd rfl hne
      | (left; exact sCCA _ _ (by decide))
      | (left; exact cpl_zero _ sAb _ (by decide) _)
  have R01 : Reach 0 1 1 := by
    refine reach_lift Cb hCb 0 1 p10 (cTOp_ne (k := 0) (by norm_num)) (reach_iso Cb hCb (mem (by simp [ops16])) 0 1 ?_)
    intro k k' hne
    fin_cases k <;> fin_cases k' <;>
      first
      | exact absurd rfl hne
      | (left; exact sCb _ _ (by decide))
      | (right; assumption)
  have R21 : Reach 2 1 1 := by
    refine reach_lift CAA hCAA 2 1 p10 (fun h => caa_ne (LinearMap.congr_fun h (mono 1 0 ⊗ₜ e12)))
      (reach_iso CAA hCAA (mem (by simp [ops16])) 2 1 ?_)
    intro k k' hne
    fin_cases k <;> fin_cases k' <;>
      first
      | exact absurd rfl hne
      | (left; exact sCAA _ _ (by decide))
      | (left; exact cpl_zero _ sAAS _ (by decide) _)
  have R10 : Reach 1 0 1 := by
    refine reach_lift Ab hAb 1 0 pS (aTOp_ne (k := 0) (by norm_num)) (reach_iso Ab hAb (mem (by simp [ops16])) 1 0 ?_)
    intro k k' hne
    fin_cases k <;> fin_cases k' <;>
      first
      | exact absurd rfl hne
      | (left; exact sAb _ _ (by decide))
      | (right; assumption)
  have hP : ∀ (k k' : Fin 3) (z : ℕ), Reach k k' z := by
    intro k k' z
    by_cases hz : 2 < z
    · exact reach_triv (lab_empty hz (chOrb_le _) (chOrb_le _))
    · interval_cases z <;> fin_cases k <;> fin_cases k' <;>
        first | assumption | exact reach_triv (Fintype.card_eq_zero_iff.mp (by decide))
  refine eq_top_iff.mpr fun M _ => ?_
  rw [fock_sum M]
  refine Submodule.sum_mem _ fun k _ => Submodule.sum_mem _ fun k' _ => ?_
  exact Submodule.span_induction (p := fun f _ => Lf k k' f ∈ Submodule.span ℂ H16)
    (fun f hf => by obtain ⟨z, T, e, rfl⟩ := hf; exact hP k k' z T e)
    (by rw [map_zero]; exact zero_mem _)
    (fun f g _ _ hf hg => by rw [map_add]; exact add_mem hf hg)
    (fun c f _ hf => by rw [map_smul]; exact Submodule.smul_mem _ c hf) (orb_span k k' (M k k'))

end Hexpr