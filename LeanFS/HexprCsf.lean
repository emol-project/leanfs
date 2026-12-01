import LeanFS.HexprOrb
import LeanFS.PhysNorm

/-!
# hexpr (2): one more orbital, and the physical normalization

`hexpr` builds a CSF one spatial orbital at a time, the new orbital on the left, `Φ_k = (f_k Φ_{k-1})^{S_k}`.
Here the orbitals below are any space `F` with conventions `DF` that are orthonormal for a form `βF`, and with
a physical Hermitian form `hF`, `βt hF = 2 βF` (as for orbitals of spin `1/2`, `βt_hStd`). Then:
* `gramOrb` : the Lean norms of the states of one orbital are `1, 1, 1/4` (`νOrb`); `DOrbN` : normalized.
* `stepN` : **the CSFs with one more orbital**, `Sys.csf` of `DOrbN` and `DF`, each divided by `√ν` of its
  coupling; `stepN_b` : a positive multiple of `x ∧ (b_F)` coupled by `coup`; `stepN_gram` : orthonormal for
  `prodForm (bl 1) βF`.
* `hSum`, `βt_hSum` : the physical form of `V 1 × F`, again `βt = 2 β`. So the hypotheses hold again for the
  CSFs with one more orbital, and the construction can be repeated (`gramOrbN`, `βt_hStd` start it).
* `phys_orthonormal`, `phys_orthogonal` : **the CSFs `Φ_t = √((2S+1)/2ⁿ) b_t` are orthonormal** for the Slater
  product of the physical form: this is the normalization of `hexpr`, every `M` component of norm `1`.
-/

open TensorProduct ComplexConjugate exteriorPower Corep Su2Corep RacahGeneral

namespace Hexpr

/-! ### The norms of one orbital -/

lemma co_e0 (u : V 0) : co 0 u = e0 u := by
  conv_lhs => rw [v0_eq u]
  rw [map_smul, co_mono, smul_eq_mul]
  simp

/-- The Lean norms of the states of one orbital: `1, 1, 1/4`. -/
noncomputable def νOrb : ℕ → ℝ
  | 2 => 1 / 4
  | _ => 1

lemma νOrb_pos (k : ℕ) : 0 < νOrb k := by
  unfold νOrb; split <;> norm_num

lemma cnt_le (k : ℕ) : cnt k ≤ 1 := by
  unfold cnt; split <;> omega

lemma rorb_eq {k J : ℕ} (r s : ROrb k J) : r = s :=
  Subtype.ext (Fin.ext (by have := r.1.2; have := s.1.2; have := cnt_le k; omega))

lemma b2_val (u : V 0) : b2 u = e0 u • ιMulti ℂ 2 ![mono 1 0, mono 1 1] := rfl

lemma gram0 (r s : ROrb 0 0) (u w : V 0) :
    extForm (bl 1) 0 ((DOrb 0).b 0 r u) ((DOrb 0).b 0 s w) = (νOrb 0 : ℂ) * bl 0 u w := by
  rw [rorb_eq r (r0 0 (by decide)), rorb_eq s (r0 0 (by decide))]
  change extForm (bl 1) 0 (b0 u) (b0 w) = _
  simp only [b0, LinearEquiv.coe_coe, LinearEquiv.trans_apply, zeroEquiv_symm_apply, map_smul,
    LinearMap.smul_apply, extForm_det, Matrix.det_isEmpty, smul_eq_mul]
  rw [bil_zero, co_e0, co_e0]
  simp [νOrb, mul_comm]

lemma gram1 (r s : ROrb 1 1) (u w : V 1) :
    extForm (bl 1) 1 ((DOrb 1).b 1 r u) ((DOrb 1).b 1 s w) = (νOrb 1 : ℂ) * bl 1 u w := by
  rw [rorb_eq r (r0 1 (by decide)), rorb_eq s (r0 1 (by decide))]
  change extForm (bl 1) 1 (b1 u) (b1 w) = _
  simp only [b1, LinearEquiv.coe_coe, oneEquiv_symm_apply, extForm_det, Matrix.det_unique]
  simp [νOrb]

lemma gram2 (r s : ROrb 2 0) (u w : V 0) :
    extForm (bl 1) 2 ((DOrb 2).b 0 r u) ((DOrb 2).b 0 s w) = (νOrb 2 : ℂ) * bl 0 u w := by
  rw [rorb_eq r (r0 2 (by decide)), rorb_eq s (r0 2 (by decide))]
  change extForm (bl 1) 2 (b2 u) (b2 w) = _
  rw [b2_val, b2_val]
  simp only [map_smul, LinearMap.smul_apply, extForm_det, Matrix.det_fin_two, smul_eq_mul]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, bil_mono]
  rw [bil_zero, co_e0, co_e0]
  simp [νOrb, Nat.factorial]
  ring

/-- **The Gram matrix of one orbital.** -/
theorem gramOrb (k : ℕ) : sysSU2.IsGram (co 0) (extForm (bl 1) k) (DOrb k) fun _ => Matrix.of fun _ _ => νOrb k := by
  refine ⟨fun J r s u w => ?_, fun J J' hJ r s u w => absurd (r.2.symm.trans s.2) hJ⟩
  obtain rfl := r.2
  rcases k with _ | _ | _ | k
  · exact gram0 r s u w
  · exact gram1 r s u w
  · exact gram2 r s u w
  · exact r.1.elim0

/-- The conventions of one orbital, normalized. -/
noncomputable def DOrbN (k : ℕ) : Decomp (extCor grading (spin 1) k) spin (ROrb k) :=
  (DOrb k).gauge (fun _ => Matrix.diagonal fun _ => (√(νOrb k))⁻¹) (fun _ => Matrix.diagonal fun _ => √(νOrb k))
    fun _ => by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      exact congrArg _ (funext fun _ => inv_mul_cancel₀ (Real.sqrt_pos.mpr (νOrb_pos k)).ne')

lemma DOrbN_b (k J : ℕ) (r : ROrb k J) (u : V J) :
    (DOrbN k).b J r u = (((√(νOrb k))⁻¹ : ℝ) : ℂ) • (DOrb k).b J r u := by
  simp only [DOrbN, Decomp.gauge, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [Finset.sum_eq_single r (fun s _ hs => absurd (rorb_eq s r) hs) (by simp), Matrix.diagonal_apply_eq]

theorem gramOrbN (k : ℕ) : sysSU2.IsGram (co 0) (extForm (bl 1) k) (DOrbN k) fun _ => 1 := by
  refine Sys.IsGram.gauge sysSU2 (gramOrb k) _ _ _ fun J => ?_
  ext r s
  rw [rorb_eq s r, Matrix.one_apply_eq, Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.of_apply]
  have h := Real.mul_self_sqrt (νOrb_pos k).le
  have h0 := (Real.sqrt_pos.mpr (νOrb_pos k)).ne'
  field_simp
  linarith

/-! ### One more orbital -/

variable {F : Type*} [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F] {σ : Cor anti F}
  {RF : ℕ → ℕ → Type} [∀ l x, Fintype (RF l x)] [∀ l x, DecidableEq (RF l x)] [∀ l, Fintype (Σ x, RF l x)]
  (DF : ∀ l, Decomp (extCor grading σ l) spin (RF l))

/-- `ν` of the coupling of a CSF (`nu_SU2`). -/
noncomputable def nuH {n z : ℕ} (t : Sys.CsfLab Lab ROrb RF n z) : ℝ := nuJ t.2.2.2.2.2

omit [∀ l x, Fintype (RF l x)] [∀ l x, DecidableEq (RF l x)] [∀ l, Fintype (Σ x, RF l x)] in
lemma nuH_pos {n z : ℕ} (t : Sys.CsfLab Lab ROrb RF n z) : 0 < nuH t := nuJ_pos _

/-- **The CSFs with one more orbital**, on the left, each divided by `√ν`. -/
noncomputable def stepN (n : ℕ) : Decomp (extCor grading (sumCor (spin 1) σ) n) spin (Sys.CsfLab Lab ROrb RF n) :=
  (sysSU2.csf DOrbN DF n).gauge (fun _ => Matrix.diagonal fun t => (√(nuH t))⁻¹)
    (fun _ => Matrix.diagonal fun t => √(nuH t)) fun _ => by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      exact congrArg _ (funext fun t => inv_mul_cancel₀ (Real.sqrt_pos.mpr (nuH_pos t)).ne')

/-- **The CSF with one more orbital** is a positive multiple of `hexpr`'s `(f_k Φ_{k-1})^S`: the state of the
new orbital wedged with the CSF below, coupled by `coup`. -/
theorem stepN_b (n z : ℕ) (i : Occ n) {x y : ℕ} (r : ROrb i.1.1 x) (s : RF i.1.2 y) (p : Lab x y z) (u : V z) :
    (stepN DF n).b z ⟨i, x, r, y, s, p⟩ u = ((((√(nuJ p))⁻¹ : ℝ) : ℂ) * (((√(νOrb i.1.1))⁻¹ : ℝ) : ℂ)) •
      wed (V 1) F i.h (TensorProduct.map ((DOrb i.1.1).b x r) ((DF i.1.2).b y s) ((coup x y).b z p u)) := by
  simp only [stepN, Decomp.gauge, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [Finset.sum_eq_single ⟨i, x, r, y, s, p⟩ (fun t _ ht => by rw [Matrix.diagonal_apply_ne _ ht]; simp)
    (by simp), Matrix.diagonal_apply_eq, sysSU2.gcsf_b]
  have e : TensorProduct.map ((DOrbN i.1.1).b x r) ((DF i.1.2).b y s) =
      (((√(νOrb i.1.1))⁻¹ : ℝ) : ℂ) • TensorProduct.map ((DOrb i.1.1).b x r) ((DF i.1.2).b y s) := by
    refine TensorProduct.ext' fun a b => ?_
    rw [map_tmul, DOrbN_b, LinearMap.smul_apply, map_tmul, smul_tmul']
  rw [e, LinearMap.smul_apply, map_smul, smul_smul]
  rfl

theorem stepN_b_pos {n : ℕ} (i : Occ n) {x y z : ℕ} (p : Lab x y z) : 0 < (√(nuJ p))⁻¹ * (√(νOrb i.1.1))⁻¹ := by
  have := Real.sqrt_pos.mpr (nuJ_pos p); have := Real.sqrt_pos.mpr (νOrb_pos i.1.1); positivity

variable {βF : Bil F} (hF : ∀ l, sysSU2.IsGram (co 0) (extForm βF l) (DF l) fun _ => 1)

include hF in
/-- **The CSFs with one more orbital are orthonormal** for `prodForm (bl 1) βF`. -/
theorem stepN_gram (n : ℕ) :
    sysSU2.IsGram (co 0) (extForm (prodForm (bl 1) βF) n) (stepN DF n) fun _ => 1 := by
  choose N hN using fun x y => sysSU2.exists_gram unit_SU2 (tForm_inv (sysSU2.bil_inv unit_SU2 x)
    (sysSU2.bil_inv unit_SU2 y)) (sysSU2.coup x y)
  have hG := sysSU2.csf_gram (DE := DOrbN) (DF := DF) gramOrbN hF hN n
  refine Sys.IsGram.gauge sysSU2 hG _ _ _ fun z => ?_
  ext t s
  rw [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : t = s
  · subst h
    rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, nu_SU2 (hN _ _)]
    have h1 := Real.mul_self_sqrt (nuH_pos t).le
    have h0 := (Real.sqrt_pos.mpr (nuH_pos t)).ne'
    change (√(nuH t))⁻¹ * nuH t * (√(nuH t))⁻¹ = 1
    field_simp
    linarith
  · rw [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]; simp

/-! ### The physical form -/

/-- The physical Hermitian form of `V 1 × F`. -/
noncomputable def hSum (hF' : F →ₗ⋆[ℂ] F →ₗ[ℂ] ℂ) : (V 1 × F) →ₗ⋆[ℂ] (V 1 × F) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun u w => hStd 1 u.1 w.1 + hF' u.2 w.2)
    (fun u u' w => by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; ring)
    (fun c u w => by simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.map_smulₛₗ₂, smul_eq_mul]; ring)
    (fun u w w' => by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring)
    (fun c u w => by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul, RingHom.id_apply]; ring)

omit [FiniteDimensional ℂ F] in
/-- **The physical form of `V 1 × F` has `βt = 2 β`** again. -/
theorem βt_hSum (hF' : F →ₗ⋆[ℂ] F →ₗ[ℂ] ℂ) (hβ : βt σ hF' tr anti_tr = (2 : ℂ) • βF) :
    βt (sumCor (spin 1) σ) (hSum hF') tr anti_tr = (2 : ℂ) • prodForm (bl 1) βF := by
  refine LinearMap.ext fun u => LinearMap.ext fun w => ?_
  rw [βt_apply, LinearMap.smul_apply, LinearMap.smul_apply, prodForm_apply]
  change hStd 1 ((spin 1).op tr u.1) w.1 + hF' (σ.op tr u.2) w.2 = _
  rw [show hStd 1 ((spin 1).op tr u.1) w.1 = βt (spin 1) (hStd 1) tr anti_tr u.1 w.1 from rfl,
    show hF' (σ.op tr u.2) w.2 = βt σ hF' tr anti_tr u.2 w.2 from rfl, βt_hStd, hβ]
  simp only [LinearMap.smul_apply, smul_eq_mul]
  norm_num
  ring

/-- The start: one orbital, `βt (hStd 1) = 2 (bl 1)`. -/
theorem βt_hStd1 : βt (spin 1) (hStd 1) tr anti_tr = (2 : ℂ) • bl 1 := by
  rw [βt_hStd]; norm_num

lemma anti_tr_inv : anti tr⁻¹ = true := by decide

omit [FiniteDimensional ℂ F] in
lemma hermN_smul_real (hF' : F →ₗ⋆[ℂ] F →ₗ[ℂ] ℂ) (n : ℕ) (r : ℝ) (x y : ⋀[ℂ]^n (V 1 × F)) :
    hermN (hg := grading) (ρ := sumCor (spin 1) σ) (hSum hF') tr anti_tr n ((r : ℂ) • x) y =
      r * hermN (hg := grading) (ρ := sumCor (spin 1) σ) (hSum hF') tr anti_tr n x y := by
  rw [hermN, hermN, Cor.semilinear]
  split_ifs <;> simp [Complex.conj_ofReal]

/-- `Φ_t = √((2S+1)/2ⁿ) b_t`. -/
noncomputable def phys (n : ℕ) {z : ℕ} (t : Sys.CsfLab Lab ROrb RF n z) (u : V z) : ⋀[ℂ]^n (V 1 × F) :=
  ((√(((z : ℝ) + 1) / 2 ^ n) : ℝ) : ℂ) • (stepN DF n).b z t u

variable {hF' : F →ₗ⋆[ℂ] F →ₗ[ℂ] ℂ} (hβ : βt σ hF' tr anti_tr = (2 : ℂ) • βF)

include hβ in
lemma herm_phys (n : ℕ) {z z' : ℕ} (t : Sys.CsfLab Lab ROrb RF n z) (s : Sys.CsfLab Lab ROrb RF n z')
    (u : V z) (w : V z') :
    hermN (hg := grading) (ρ := sumCor (spin 1) σ) (hSum hF') tr anti_tr n (phys DF n t u) (phys DF n s w) =
      ((√(((z : ℝ) + 1) / 2 ^ n) * √(((z' : ℝ) + 1) / 2 ^ n) : ℝ) : ℂ) * 2 ^ n *
        extForm (prodForm (bl 1) βF) n ((stepN DF n).b z t ((spin z).op tr⁻¹ u)) ((stepN DF n).b z' s w) := by
  have hb : (extCor grading (sumCor (spin 1) σ) n).op tr⁻¹ ((stepN DF n).b z t u) =
      (stepN DF n).b z t ((spin z).op tr⁻¹ u) := ((stepN DF n).hb z t tr⁻¹ u).symm
  rw [phys, phys, hermN_smul_real, hermN, βt_hSum hF' hβ, hb, map_smul, extForm_smul]
  simp only [smul_eq_mul]
  push_cast
  ring

include hF hβ in
/-- **`hexpr`'s CSFs are orthonormal** for the physical form: `h(Φ_t u, Φ_s w) = δ_ts h_S(u, w)`. -/
theorem phys_orthonormal (n : ℕ) {z : ℕ} (t s : Sys.CsfLab Lab ROrb RF n z) (u w : V z) :
    hermN (hg := grading) (ρ := sumCor (spin 1) σ) (hSum hF') tr anti_tr n (phys DF n t u) (phys DF n s w) =
      if t = s then hStd z u w else 0 := by
  rw [herm_phys DF hβ, (stepN_gram DF hF n).1, bl_tr]
  beta_reduce
  have hz : (0 : ℝ) < ((z : ℝ) + 1) / 2 ^ n := by positivity
  have h1 := Real.mul_self_sqrt hz.le
  have hz1 : (z : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero z
  split_ifs with h
  · subst h
    rw [Matrix.one_apply_eq]
    have e : ((√(((z : ℝ) + 1) / 2 ^ n) * √(((z : ℝ) + 1) / 2 ^ n) : ℝ) : ℂ) = ((z : ℂ) + 1) / 2 ^ n := by
      rw [h1]; push_cast; ring
    rw [e]
    field_simp
    push_cast
    ring
  · rw [Matrix.one_apply_ne h]; simp

include hF hβ in
/-- Different total spins are orthogonal. -/
theorem phys_orthogonal (n : ℕ) {z z' : ℕ} (hz : z ≠ z') (t : Sys.CsfLab Lab ROrb RF n z)
    (s : Sys.CsfLab Lab ROrb RF n z') (u : V z) (w : V z') :
    hermN (hg := grading) (ρ := sumCor (spin 1) σ) (hSum hF') tr anti_tr n (phys DF n t u) (phys DF n s w) = 0 := by
  rw [herm_phys DF hβ, (stepN_gram DF hF n).2 z z' hz, mul_zero]

end Hexpr
