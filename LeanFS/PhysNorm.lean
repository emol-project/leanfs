import LeanFS.TwoShellExplicit
import LeanFS.Hermitian

/-!
# Lean's orthonormal CSFs and the physical normalization (the factor `λ`)

* `hStd` : **the physical Hermitian form of a spin**, the standard basis `std` orthonormal (`hStd_std`).
* `tr_mono` : time reversal on monomials, `T(x^(e-q) y^q) = (-1)^q x^q y^(e-q)`.
* `βt_hStd` : `hStd(T u, w) = (e+1) bl(u, w)`: Lean's form `bl` is the physical one divided by `2j+1`.
* `hStd_inv` : `hStd` is invariant under SU(2) and time reversal.
* `hPhys`, `βt_hPhys` : the physical form of the orbitals of two shells.
* `extForm_smul`, `form_scale` : scaling the forms of the shells scales the form of `n` electrons by `c₁^n₁ c₂^n₂`.
* `ncsf_phys` : **a CSF of `j₁ⁿ¹ j₂ⁿ² J` has the physical norm `λ² = (e₁+1)^n₁ (e₂+1)^n₂ / (J+1)`**:
  `hₙ(b_t u, b_s w) = δ_ts λ_t² h_J(u, w)` for the Slater product `hₙ` of `hPhys` (`hermN`).
* `phys_element` : **the physical elements**: for `Φ_t = λ_t⁻¹ b_t` (orthonormal, `phys_orthonormal`) and an operator
  with Lean elements `M`, `hₙ(Φ_t u, O Φ_s w) = (λ_t / λ_s) M_t h_J(u, w)`.
* `coulomb_two_shell_physical` : `coulomb_two_shell_explicit` between physically normalized CSFs.
-/

open TensorProduct exteriorPower Corep ComplexConjugate

namespace RacahGeneral

open Finset Su2Coupling Su2Corep

/-! ### The physical form of a spin -/

/-- **The physical Hermitian form** of spin `e/2`: `∑_q conj(u_q) w_q` in the standard basis. -/
noncomputable def hStd (e : ℕ) : V e →ₗ⋆[ℂ] V e →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun u w => ∑ a : Fin (e + 1), ((e.choose a : ℂ))⁻¹ * (conj (co a u) * co a w))
    (fun u u' w => by simp only [map_add, add_mul, mul_add, Finset.sum_add_distrib])
    (fun c u w => by
      simp only [map_smul, smul_eq_mul, map_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring)
    (fun u w w' => by simp only [map_add, mul_add, Finset.sum_add_distrib])
    (fun c u w => by
      simp only [map_smul, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring)

lemma hStd_apply (e : ℕ) (u w : V e) :
    hStd e u w = ∑ a : Fin (e + 1), ((e.choose a : ℂ))⁻¹ * (conj (co a u) * co a w) := rfl

lemma hStd_mono (e : ℕ) (a b : Fin (e + 1)) :
    hStd e (mono e a) (mono e b) = if a = b then ((e.choose a : ℂ))⁻¹ else 0 := by
  rw [hStd_apply, Finset.sum_eq_single a]
  · simp only [co_mono, ↓reduceIte, map_one, one_mul]
    by_cases h : a = b
    · subst h; simp
    · rw [ite_eq_right (fun h' => h (Fin.ext h'.symm)), ite_eq_right h, mul_zero]
  · intro c _ hc
    rw [co_mono, ite_eq_right (fun h => hc (Fin.ext h.symm))]; simp
  · simp

/-- The standard basis is orthonormal. -/
lemma hStd_std (e : ℕ) (a b : Fin (e + 1)) : hStd e (std e a) (std e b) = if a = b then 1 else 0 := by
  rw [std, std, LinearMap.map_smulₛₗ₂, map_smul, hStd_mono]
  have hc : (0 : ℝ) < e.choose a := by exact_mod_cast Nat.choose_pos (by omega)
  split_ifs with h
  · subst h
    simp only [smul_eq_mul, Complex.conj_ofReal]
    rw [← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt hc.le]
    have : ((e.choose a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    push_cast at this ⊢
    field_simp
  · simp

lemma anti_tr : anti tr = true := by decide

/-- Time reversal on monomials: `T(x^(e-q) y^q) = (-1)^q x^q y^(e-q)`. -/
lemma tr_mono (e : ℕ) (a : Fin (e + 1)) : (spin e).op tr (mono e a) = ((-1 : ℂ) ^ (a : ℕ)) • mono e a.rev := by
  apply Subtype.ext
  have hr : (a.rev : ℕ) = e - a := by rw [Fin.val_rev]; omega
  rw [spin_op, act_tr, Submodule.coe_smul]
  simp only [mono, hr, show e - (e - (a : ℕ)) = a by omega]
  rw [Su2Corep.T, RingHom.comp_apply, kap, map_mul, map_pow, map_pow, MvPolynomial.map_X, MvPolynomial.map_X, map_mul,
    map_pow, map_pow, sub_X, sub_X]
  simp [eps, Fin.sum_univ_two, MvPolynomial.smul_eq_C_mul]
  ring

lemma mono_top (e : ℕ) : Submodule.span ℂ (Set.range (mono e)) = ⊤ :=
  eq_top_iff.mpr fun p _ => mono_span e p

/-- **Lean's form `bl` is the physical one divided by `2j + 1`**: `hStd(T u, w) = (e+1) bl(u, w)`. -/
theorem βt_hStd (e : ℕ) : βt (spin e) (hStd e) tr anti_tr = ((e : ℂ) + 1) • bl e := by
  refine LinearMap.ext_on_range (mono_top e) fun a => LinearMap.ext_on_range (mono_top e) fun b => ?_
  rw [βt_apply, tr_mono, LinearMap.map_smulₛₗ₂, hStd_mono, LinearMap.smul_apply, LinearMap.smul_apply, bil_mono]
  have hr : (a.rev : ℕ) = e - a := by rw [Fin.val_rev]; omega
  by_cases h : a.rev = b
  · subst h
    rw [ite_eq_left rfl, ite_eq_left (by omega), hr, Nat.choose_symm (by omega), Nat.cast_choose ℂ (by omega)]
    simp only [map_pow, map_neg, map_one, smul_eq_mul]
    have h1 : ((a : ℕ).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2 : ((e - (a : ℕ)).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h3 : ((e.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [Nat.factorial_succ]
    push_cast
    have h4 : (e : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero e
    field_simp
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (Fin.ext (by omega)))]
    simp

/-! ### Two shells and `n` electrons -/

/-- The physical Hermitian form of the orbitals of two shells. -/
noncomputable def hPhys (e₁ e₂ : ℕ) : (V e₁ × V e₂) →ₗ⋆[ℂ] (V e₁ × V e₂) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun u w => hStd e₁ u.1 w.1 + hStd e₂ u.2 w.2)
    (fun u u' w => by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; ring)
    (fun c u w => by simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.map_smulₛₗ₂, smul_eq_mul]; ring)
    (fun u w w' => by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring)
    (fun c u w => by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul, RingHom.id_apply]; ring)

theorem βt_hPhys (e₁ e₂ : ℕ) : βt (sumCor (spin e₁) (spin e₂)) (hPhys e₁ e₂) tr anti_tr =
    prodForm (((e₁ : ℂ) + 1) • bl e₁) (((e₂ : ℂ) + 1) • bl e₂) := by
  refine LinearMap.ext fun u => LinearMap.ext fun w => ?_
  rw [βt_apply, prodForm_apply]
  change hStd e₁ ((spin e₁).op tr u.1) w.1 + hStd e₂ ((spin e₂).op tr u.2) w.2 = _
  rw [show hStd e₁ ((spin e₁).op tr u.1) w.1 = βt (spin e₁) (hStd e₁) tr anti_tr u.1 w.1 from rfl,
    show hStd e₂ ((spin e₂).op tr u.2) w.2 = βt (spin e₂) (hStd e₂) tr anti_tr u.2 w.2 from rfl, βt_hStd, βt_hStd]

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

lemma extForm_smul (β : Bil E) (c : ℂ) (n : ℕ) (x y : ⋀[ℂ]^n E) :
    extForm (c • β) n x y = c ^ n * extForm β n x y := by
  refine det_induction₂ (P := fun x y => extForm (c • β) n x y = c ^ n * extForm β n x y) (fun v w => ?_)
    (fun x y z hx hy => by simp only [map_add, LinearMap.add_apply, hx, hy, mul_add])
    (fun a x z hx => by simp only [map_smul, LinearMap.smul_apply, hx, smul_eq_mul]; ring)
    (fun x y z hx hy => by simp only [map_add, hx, hy, mul_add])
    (fun a x z hx => by simp only [map_smul, hx, smul_eq_mul]; ring) x y
  rw [extForm_det, extForm_det, show (Matrix.of fun i j => (c • β) (v i) (w j)) = c • Matrix.of fun i j => β (v i) (w j)
    by ext i j; simp, Matrix.det_smul, Fintype.card_fin]

/-- **Scaling the forms of the shells scales the form of `n` electrons** by `c₁^k c₂^l`. -/
lemma form_scale (β : Bil E) (γ : Bil F) (c₁ c₂ : ℂ) {k l n : ℕ} (h : k + l = n) (t t' : ⋀[ℂ]^k E ⊗[ℂ] ⋀[ℂ]^l F) :
    extForm (prodForm (c₁ • β) (c₂ • γ)) n (wed E F h t) (wed E F h t') =
      c₁ ^ k * c₂ ^ l * extForm (prodForm β γ) n (wed E F h t) (wed E F h t') := by
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, mul_add]
  | tmul x y =>
    induction t' using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, ha, hb, mul_add]
    | tmul x' y' => rw [form_wed, form_wed, extForm_smul, extForm_smul]; ring

lemma form_scale_occ (β : Bil E) (γ : Bil F) (c₁ c₂ : ℂ) {n : ℕ} (i j : Occ n)
    (t : ⋀[ℂ]^i.1.1 E ⊗[ℂ] ⋀[ℂ]^i.1.2 F) (t' : ⋀[ℂ]^j.1.1 E ⊗[ℂ] ⋀[ℂ]^j.1.2 F) :
    extForm (prodForm (c₁ • β) (c₂ • γ)) n (wed E F i.h t) (wed E F j.h t') =
      c₁ ^ i.1.1 * c₂ ^ i.1.2 * extForm (prodForm β γ) n (wed E F i.h t) (wed E F j.h t') := by
  by_cases hij : i = j
  · subst hij; exact form_scale β γ c₁ c₂ i.h t t'
  · have hk : i.1.1 ≠ j.1.1 := fun hk => hij (Subtype.ext (Prod.ext hk (by have := i.h; have := j.h; omega)))
    rw [form_wed_ne _ _ i.h j.h hk, form_wed_ne _ _ i.h j.h hk, mul_zero]

variable {e₁ e₂ : ℕ} {RE RF : ℕ → ℕ → Type} [∀ k x, Fintype (RE k x)] [∀ k x, DecidableEq (RE k x)]
  [∀ k, Fintype (Σ x, RE k x)] [∀ k x, Fintype (RF k x)] [∀ k x, DecidableEq (RF k x)] [∀ k, Fintype (Σ x, RF k x)]
  {DE : ∀ k, Decomp (extCor grading (spin e₁) k) spin (RE k)}
  {DF : ∀ l, Decomp (extCor grading (spin e₂) l) spin (RF l)}
  {N : ∀ x y J, Matrix (Lab x y J) (Lab x y J) ℝ}
  (hN : ∀ x y, sysSU2.IsGram (co 0) (tForm (bl x) (bl y)) (sysSU2.coup x y) (N x y))

include hN in
lemma ncsf_scale (c₁ c₂ : ℂ) (n : ℕ) {z z' : ℕ} (t : Sys.CsfLab Lab RE RF n z) (s : Sys.CsfLab Lab RE RF n z')
    (u : V z) (w : V z') :
    extForm (prodForm (c₁ • bl e₁) (c₂ • bl e₂)) n ((sysSU2.ncsf N DE DF (nuC_pos hN) n).b z t u)
      ((sysSU2.ncsf N DE DF (nuC_pos hN) n).b z' s w) =
    c₁ ^ t.1.1.1 * c₂ ^ t.1.1.2 * extForm (prodForm (bl e₁) (bl e₂)) n ((sysSU2.ncsf N DE DF (nuC_pos hN) n).b z t u)
      ((sysSU2.ncsf N DE DF (nuC_pos hN) n).b z' s w) := by
  obtain ⟨i, x, r, y, s₁, p⟩ := t
  obtain ⟨j, x', r', y', s₂, p'⟩ := s
  simp only [Sys.ncsf_b, Sys.csf_b, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [form_scale_occ]
  ring

include hN in
/-- The Gram matrix of Lean's orthonormal CSFs for scaled forms of the shells. -/
theorem ncsf_gram_scale (hE : ∀ k, sysSU2.IsGram (co 0) (extForm (bl e₁) k) (DE k) fun _ => 1)
    (hF : ∀ l, sysSU2.IsGram (co 0) (extForm (bl e₂) l) (DF l) fun _ => 1) (c₁ c₂ : ℝ) (n : ℕ) :
    sysSU2.IsGram (co 0) (extForm (prodForm ((c₁ : ℂ) • bl e₁) ((c₂ : ℂ) • bl e₂)) n)
      (sysSU2.ncsf N DE DF (nuC_pos hN) n) fun _ => Matrix.diagonal fun t => c₁ ^ t.1.1.1 * c₂ ^ t.1.1.2 := by
  have hG := sysSU2.ncsf_gram (nuC_pos hN) hE hF hN n
  refine ⟨fun J t s u w => ?_, fun J J' hJ t s u w => ?_⟩
  · rw [ncsf_scale hN, hG.1]
    by_cases h : t = s
    · subst h; simp
    · simp [h, Matrix.one_apply_ne h]
  · rw [ncsf_scale hN, hG.2 J J' hJ, mul_zero]

/-- `λ²`: the physical norm of a Lean CSF of `j₁ⁿ¹ j₂ⁿ² J`. -/
noncomputable def lamSq (e₁ e₂ : ℕ) {n z : ℕ} (t : Sys.CsfLab Lab RE RF n z) : ℝ :=
  ((e₁ : ℝ) + 1) ^ t.1.1.1 * ((e₂ : ℝ) + 1) ^ t.1.1.2 / ((z : ℝ) + 1)

lemma bl_tr (z : ℕ) (u w : V z) : bl z ((spin z).op tr⁻¹ u) w = hStd z u w / ((z : ℂ) + 1) := by
  have h := LinearMap.congr_fun₂ (βt_hStd z) ((spin z).op tr⁻¹ u) w
  rw [βt_apply, op_inv, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul] at h
  rw [h]
  have : (z : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero z
  field_simp

/-- Time reversal commutes with every element of the group. -/
lemma tr_inv_comm (g : Gr) : tr⁻¹ * g = g * tr⁻¹ := by
  have h : tr * g = g * tr := Prod.ext (by rw [Prod.fst_mul, Prod.fst_mul]; simp [tr])
    (by rw [Prod.snd_mul, Prod.snd_mul, mul_comm])
  rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, h, mul_assoc, mul_inv_cancel, mul_one]

/-- **The physical Hermitian form is invariant**: `hStd(g u, g w) = hStd(u, w)` for the linear elements (SU(2)) and
the complex conjugate for the antilinear ones. It follows from `βt_hStd`, the invariance of `bl` and the fact that
time reversal commutes with the group. -/
theorem hStd_inv (e : ℕ) (g : Gr) (u w : V e) :
    hStd e ((spin e).op g u) ((spin e).op g w) = cj (anti g) (hStd e u w) := by
  have hb : ∀ u w : V e, hStd e u w = ((e : ℂ) + 1) * bl e ((spin e).op tr⁻¹ u) w := fun u w => by
    rw [bl_tr]
    have : (e : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero e
    field_simp
  have hc : (spin e).op tr⁻¹ ((spin e).op g u) = (spin e).op g ((spin e).op tr⁻¹ u) := by
    rw [← mul_apply_eq_comp, ← map_mul, tr_inv_comm, map_mul, mul_apply_eq_comp]
  have hr : ((e : ℂ) + 1) = (((e : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
  have hi : bl e ((spin e).op g ((spin e).op tr⁻¹ u)) ((spin e).op g w) =
      cj (anti g) (bl e ((spin e).op tr⁻¹ u) w) := sysSU2.bil_inv unit_SU2 e g _ _
  rw [hb ((spin e).op g u) ((spin e).op g w), hb u w, hc, hi, map_mul, hr, cj_real]

include hN in
/-- **The physical Hermitian product with a Lean CSF**: `hₙ(b_t u, y) = λ_t² h_J(u, a_t y)`. -/
theorem herm_ncsf (hE : ∀ k, sysSU2.IsGram (co 0) (extForm (bl e₁) k) (DE k) fun _ => 1)
    (hF : ∀ l, sysSU2.IsGram (co 0) (extForm (bl e₂) l) (DF l) fun _ => 1) (n : ℕ) {z : ℕ}
    (t : Sys.CsfLab Lab RE RF n z) (u : V z) (y : ⋀[ℂ]^n (V e₁ × V e₂)) :
    hermN (hg := grading) (ρ := sumCor (spin e₁) (spin e₂)) (hPhys e₁ e₂) tr anti_tr n
      ((sysSU2.ncsf N DE DF (nuC_pos hN) n).b z t u) y =
      (lamSq e₁ e₂ t : ℂ) * hStd z u ((sysSU2.ncsf N DE DF (nuC_pos hN) n).a z t y) := by
  have hG := ncsf_gram_scale hN hE hF ((e₁ : ℝ) + 1) ((e₂ : ℝ) + 1) n
  rw [hermN, ← (sysSU2.ncsf N DE DF (nuC_pos hN) n).hb, βt_hPhys]
  have e : ((e₁ : ℂ) + 1) = (((e₁ : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
  have e' : ((e₂ : ℂ) + 1) = (((e₂ : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [e, e', sysSU2.gram_right hG z t]
  rw [Finset.sum_eq_single t (fun s _ hs => by rw [Matrix.diagonal_apply_ne _ (Ne.symm hs)]; simp) (by simp),
    Matrix.diagonal_apply_eq]
  change _ * bl z ((spin z).op tr⁻¹ u) _ = _
  rw [bl_tr, lamSq]
  push_cast
  ring

lemma hermN_smul_left (n : ℕ) (r : ℝ) (x y : ⋀[ℂ]^n (V e₁ × V e₂)) :
    hermN (hg := grading) (ρ := sumCor (spin e₁) (spin e₂)) (hPhys e₁ e₂) tr anti_tr n ((r : ℂ) • x) y =
      r * hermN (hg := grading) (ρ := sumCor (spin e₁) (spin e₂)) (hPhys e₁ e₂) tr anti_tr n x y := by
  rw [hermN, hermN, Cor.semilinear]
  split_ifs <;> simp [Complex.conj_ofReal]

/-- The physically normalized CSF `Φ_t = λ_t⁻¹ b_t`. -/
noncomputable def phys (n : ℕ) {z : ℕ} (t : Sys.CsfLab Lab RE RF n z) (u : V z) : ⋀[ℂ]^n (V e₁ × V e₂) :=
  (((√(lamSq e₁ e₂ t))⁻¹ : ℝ) : ℂ) • (sysSU2.ncsf N DE DF (nuC_pos hN) n).b z t u

omit [∀ k x, Fintype (RE k x)] [∀ k x, DecidableEq (RE k x)] [∀ k, Fintype (Σ x, RE k x)] [∀ k x, Fintype (RF k x)]
  [∀ k x, DecidableEq (RF k x)] [∀ k, Fintype (Σ x, RF k x)] in
lemma lamSq_pos {n z : ℕ} (t : Sys.CsfLab Lab RE RF n z) : 0 < lamSq e₁ e₂ t := by unfold lamSq; positivity

include hN in
/-- **The physical elements**: if `a_t'(O b_s w) = M_t' w` for all `t'`, then
`hₙ(Φ_t u, O Φ_s w) = (λ_t / λ_s) M_t h_J(u, w)`. -/
theorem phys_element (hE : ∀ k, sysSU2.IsGram (co 0) (extForm (bl e₁) k) (DE k) fun _ => 1)
    (hF : ∀ l, sysSU2.IsGram (co 0) (extForm (bl e₂) l) (DF l) fun _ => 1) (n : ℕ) {z : ℕ}
    {O : ⋀[ℂ]^n (V e₁ × V e₂) →ₗ[ℂ] ⋀[ℂ]^n (V e₁ × V e₂)} (s : Sys.CsfLab Lab RE RF n z)
    {M : Sys.CsfLab Lab RE RF n z → ℂ}
    (hO : ∀ t' w, (sysSU2.ncsf N DE DF (nuC_pos hN) n).a z t' (O ((sysSU2.ncsf N DE DF (nuC_pos hN) n).b z s w)) =
      M t' • w) (t : Sys.CsfLab Lab RE RF n z) (u w : V z) :
    hermN (hg := grading) (ρ := sumCor (spin e₁) (spin e₂)) (hPhys e₁ e₂) tr anti_tr n
        (phys (DE := DE) (DF := DF) hN n t u) (O (phys (DE := DE) (DF := DF) hN n s w)) =
      ((√(lamSq e₁ e₂ t) / √(lamSq e₁ e₂ s) : ℝ) : ℂ) * M t * hStd z u w := by
  rw [phys, phys, map_smul, hermN_smul_left, herm_ncsf hN hE hF, map_smul, map_smul, hO, map_smul]
  have ht := lamSq_pos (e₁ := e₁) (e₂ := e₂) t
  have hs := lamSq_pos (e₁ := e₁) (e₂ := e₂) s
  have h1 := Real.mul_self_sqrt ht.le
  have h2 := (Real.sqrt_pos.mpr ht).ne'
  have h3 := (Real.sqrt_pos.mpr hs).ne'
  simp only [smul_eq_mul]
  have h1c : ((lamSq e₁ e₂ t : ℝ) : ℂ) = ((√(lamSq e₁ e₂ t) : ℝ) : ℂ) * ((√(lamSq e₁ e₂ t) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, h1]
  have h2c : ((√(lamSq e₁ e₂ t) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h2
  have h3c : ((√(lamSq e₁ e₂ s) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h3
  rw [h1c]
  push_cast
  field_simp

include hN in
/-- **The physically normalized CSFs are orthonormal** for the Slater product of the physical form: `phys_element`
for the identity. -/
theorem phys_orthonormal (hE : ∀ k, sysSU2.IsGram (co 0) (extForm (bl e₁) k) (DE k) fun _ => 1)
    (hF : ∀ l, sysSU2.IsGram (co 0) (extForm (bl e₂) l) (DF l) fun _ => 1) (n : ℕ) {z : ℕ}
    (t s : Sys.CsfLab Lab RE RF n z) (u w : V z) :
    hermN (hg := grading) (ρ := sumCor (spin e₁) (spin e₂)) (hPhys e₁ e₂) tr anti_tr n
        (phys (DE := DE) (DF := DF) hN n t u) (phys (DE := DE) (DF := DF) hN n s w) =
      (if t = s then 1 else 0) * hStd z u w := by
  refine (phys_element hN hE hF n (O := LinearMap.id) s (M := fun t' => if t' = s then 1 else 0)
    (fun t' w => by
      rw [LinearMap.id_apply, (sysSU2.ncsf N DE DF (nuC_pos hN) n).orth]
      split_ifs <;> simp) t u w).trans ?_
  split_ifs with h
  · rw [h, div_self (Real.sqrt_pos.mpr (lamSq_pos (e₁ := e₁) (e₂ := e₂) s)).ne']
    simp
  · simp

/-! ### The Coulomb element between physically normalized CSFs -/

include hN in
/-- **The Coulomb element between physically normalized CSFs of `j₁ⁿ¹ j₂ⁿ²`**: `(λ_t / λ_s)` times the right side of
`coulomb_two_shell_explicit`, `λ² = (e₁+1)^n₁ (e₂+1)^n₂ / (J+1)`. For `t`, `s` of the same occupations `λ_t = λ_s`, and
the element is that of `coulomb_two_shell_explicit` itself. As there, the operator is `twoBody` (`∑_{i≠j}`): for the
energy the `Rₐ` are half the Slater integrals. -/
theorem coulomb_two_shell_physical {n : ℕ} (hE : ∀ k, sysSU2.IsGram (co 0) (extForm (bl e₁) k) (DE k) fun _ => 1)
    (hF : ∀ l, sysSU2.IsGram (co 0) (extForm (bl e₂) l) (DF l) fun _ => 1)
    {fE : ∀ k x' x, RE (k + 1) x' → RE k x → ℝ} {fF : ∀ k x' x, RF (k + 1) x' → RF k x → ℝ}
    (hfE : IsCfpN DE fE) (hfF : IsCfpN DF fF)
    {A : Type} [Fintype A] (kk : A → ℕ) (hk : ∀ a, Even (kk a)) (Rt : A → ℝ) (ρ₁ ρ₂ : A → Bool → Bool → ℝ) {z : ℕ}
    (t s : Sys.CsfLab Lab RE RF (n + 2) z) (u w : V z) :
    hermN (hg := grading) (ρ := sumCor (spin e₁) (spin e₂)) (hPhys e₁ e₂) tr anti_tr (n + 2)
      (phys (DE := DE) (DF := DF) hN (n + 2) t u)
      (twoBody n (∑ a, (Rt a : ℂ) • dotStd (kk a) (sysSU2.shellT (kk a) (rShell e₁ e₂ (kk a) (ρ₁ a)))
        (sysSU2.shellT (kk a) (rShell e₁ e₂ (kk a) (ρ₂ a)))) (phys (DE := DE) (DF := DF) hN (n + 2) s w)) =
      ((√(lamSq e₁ e₂ t) / √(lamSq e₁ e₂ s) * coulombX e₁ e₂ fE fF kk Rt ρ₁ ρ₂ t s : ℝ) : ℂ) * hStd z u w := by
  rw [phys_element hN hE hF (n + 2) s (M := fun t' => (coulombX e₁ e₂ fE fF kk Rt ρ₁ ρ₂ t' s : ℂ))
    (fun t' w => coulomb_two_shell_explicit hN hE hF hfE hfF kk hk Rt ρ₁ ρ₂ t' s w) t u w]
  push_cast
  ring

end RacahGeneral
