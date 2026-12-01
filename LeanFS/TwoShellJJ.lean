import LeanFS.TwoShellSixJ
import LeanFS.OneLabel
import LeanFS.SixJZero

/-!
# One electron in each of two shells: direct minus exchange

For the CSF `j₁ j₂ J` (one electron in each shell, `n = 0` in `coulomb_two_shell_sixj`), in any orthonormal
conventions with time reversal:
* the labels of no electrons and of one electron are unique (`OneLabel`), so the sums over the states in between
  have one term;
* `cfp_sq` : the fractional parentage from no electrons is `±1`;
* `pairHat_val` : the coefficient of adding the pair is `c c' ε / √((e₁+1)(e₂+1))`, `ε = (-1)^((e₁+e₂+J)/2)` for
  `(j₁ j₂)`, `-(-1)^(e₁+e₂)` for `(j₂ j₁)`, and `0` for pairs in one shell;
* `coulomb_jj` : **the element is `Ḡ(12,12) + Ḡ(21,21) - σ (Ḡ(12,21) + Ḡ(21,12))`**,
  `σ = (-1)^(e₁+e₂+(e₁+e₂+J)/2)`, with `Ḡ = ∑ R r r yHat` the normalized pair matrix (`gBar`).
  For a two-body operator symmetric in the electrons this is `2 [Ḡ_direct - σ Ḡ_exchange]`, the textbook form.
-/

open TensorProduct exteriorPower Corep

namespace RacahGeneral

open Finset Su2Coupling Su2Corep

instance (a b c : ℕ) : Subsingleton (Lab a b c) := ⟨sysSU2.uniq⟩

lemma lab_r0 {a c : ℕ} (p : Lab a 0 c) : (p.1 : ℕ) = 0 ∧ c = a := by
  have := lab_le p; omega

lemma lab_l0 {a c : ℕ} (p : Lab 0 a c) : (p.1 : ℕ) = 0 ∧ c = a := by
  have := lab_le p; omega

/-- The label of `a ⊗ 0 → a`. -/
def labR (a : ℕ) : Lab a 0 a := ⟨⟨0, by omega⟩, by simp [chan]⟩

/-- The label of `0 ⊗ a → a`. -/
def labL (a : ℕ) : Lab 0 a a := ⟨⟨0, by omega⟩, by simp [chan]⟩

lemma mu_r0 {a c : ℕ} (p : Lab a 0 c) : mu a 0 p.1 = 1 := by
  rw [(lab_r0 p).1]
  have h₁ : kf a 0 0 = 1 := by unfold kf; simp [Nat.factorial_ne_zero]
  have h₂ : normK a 0 0 = 1 := by
    unfold normK; simp only [mul_zero, Nat.sub_zero, add_zero, Nat.factorial_zero, mul_one, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have : (a.factorial : ℚ) ≠ 0 := by positivity
    field_simp
  unfold mu; rw [h₁, h₂]; simp

lemma mu_l0 {a c : ℕ} (p : Lab 0 a c) : mu 0 a p.1 = 1 := by
  rw [mu_comm]; exact mu_r0 (labSwap p)

lemma nuJ_r0 {a c : ℕ} (p : Lab a 0 c) : nuJ p = 1 := by
  obtain ⟨-, rfl⟩ := lab_r0 p
  rw [nuJ_mu, mu_r0]; field_simp; norm_num

lemma nuJ_l0 {a c : ℕ} (p : Lab 0 a c) : nuJ p = 1 := by
  obtain ⟨-, rfl⟩ := lab_l0 p
  rw [nuJ_mu, mu_l0]; field_simp; norm_num

/-- The two labels of one channel have the same index. -/
lemma lab_swap_val {a b c : ℕ} (p : Lab b a c) (q : Lab a b c) : (p.1 : ℕ) = q.1 := by
  have := lab_le p; have := lab_le q; omega

/-! ### No electrons and one electron -/

/-- `⋀⁰ ≅ X 0`. -/
noncomputable def vacIso (e : ℕ) : V 0 ≃ₗ[ℂ] ⋀[ℂ]^0 (V e) :=
  (Classical.choose (sysSU2.exists_vacuum unit_SU2 unit₁ grading e)).isoOfOne

lemma comm_vacIso (e : ℕ) : Comm (spin 0) (extCor grading (spin e) 0) (vacIso e).toLinearMap :=
  (Classical.choose (sysSU2.exists_vacuum unit_SU2 unit₁ grading e)).comm_isoOfOne

lemma comm_oneIso (e : ℕ) : Comm (spin e) (extCor grading (spin e) 1) (oneEquiv ℂ (V e)).symm.toLinearMap :=
  Comm.symm (comm_one grading (spin e))

lemma sign_sqrt {X : ℝ} (hX : 0 < X) (a b : ℕ) : (-1 : ℝ) ^ a * √X * ((-1) ^ b / √X) = (-1) ^ (a + b) := by
  have := Real.sqrt_pos.mpr hX
  rw [pow_add]; field_simp

lemma neg_one_two (a : ℕ) : (-1 : ℝ) ^ (a + a) = 1 := Even.neg_one_pow ⟨a, rfl⟩

section Labels

variable {e : ℕ} {R : ℕ → Type} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]

lemma lab0_eq {D : Decomp (extCor grading (spin e) 0) spin R} {x : ℕ} (r : R x) : x = 0 :=
  D.label_eq distinct (vacIso e) (comm_vacIso e) r

lemma lab0_uniq {D : Decomp (extCor grading (spin e) 0) spin R} (r s : R 0) : r = s :=
  D.label_unique distinct (vacIso e) (comm_vacIso e) r s

lemma lab0_ne (D : Decomp (extCor grading (spin e) 0) spin R) : Nonempty (R 0) :=
  D.label_nonempty distinct (vacIso e) (comm_vacIso e)

lemma lab1_eq {D : Decomp (extCor grading (spin e) 1) spin R} {x : ℕ} (r : R x) : x = e :=
  D.label_eq distinct _ (comm_oneIso e) r

lemma lab1_uniq {D : Decomp (extCor grading (spin e) 1) spin R} (r s : R e) : r = s :=
  D.label_unique distinct _ (comm_oneIso e) r s

end Labels

/-- No electrons. -/
abbrev occ0 : Occ 0 := ⟨(0, 0), by simp⟩

variable {e₁ e₂ : ℕ} {RE RF : ℕ → ℕ → Type} [∀ k x, Fintype (RE k x)] [∀ k x, DecidableEq (RE k x)]
  [∀ k, Fintype (Σ x, RE k x)] [∀ k x, Fintype (RF k x)] [∀ k x, DecidableEq (RF k x)] [∀ k, Fintype (Σ x, RF k x)]
  {DE : ∀ k, Decomp (extCor grading (spin e₁) k) spin (RE k)}
  {DF : ∀ l, Decomp (extCor grading (spin e₂) l) spin (RF l)}

include DE DF in
/-- **The CSF of no electrons is unique.** -/
lemma csf0_eq (r0 : RE 0 0) (s0 : RF 0 0) (m : Σ x, Sys.CsfLab Lab RE RF 0 x) :
    m = ⟨0, occ0, 0, r0, 0, s0, labR 0⟩ := by
  obtain ⟨x, ⟨⟨a, b⟩, hab⟩, x', r, y, s, l⟩ := m
  obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by simpa using hab
  obtain rfl := lab0_eq (D := DE 0) r
  obtain rfl := lab0_eq (D := DF 0) s
  obtain ⟨-, rfl⟩ := lab_r0 l
  rw [lab0_uniq (D := DE 0) r r0, lab0_uniq (D := DF 0) s s0, Subsingleton.elim l (labR 0)]

include DE DF in
/-- **The CSFs of one electron**: in the first shell or in the second. -/
lemma csf1_cases (r0 : RE 0 0) (s0 : RF 0 0) (rE : RE 1 e₁) (sF : RF 1 e₂) (j : Σ x, Sys.CsfLab Lab RE RF 1 x) :
    j = ⟨e₁, Sys.succL occ0, e₁, rE, 0, s0, labR e₁⟩ ∨ j = ⟨e₂, Sys.succR occ0, 0, r0, e₂, sF, labL e₂⟩ := by
  obtain ⟨x, ⟨⟨a, b⟩, hab⟩, x', r, y, s, l⟩ := j
  have hab' : a + b = 1 := by simpa using hab
  rcases (by omega : a = 1 ∧ b = 0 ∨ a = 0 ∧ b = 1) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left
    obtain rfl := lab1_eq (D := DE 1) r
    obtain rfl := lab0_eq (D := DF 0) s
    obtain ⟨-, rfl⟩ := lab_r0 l
    rw [lab1_uniq (D := DE 1) r rE, lab0_uniq (D := DF 0) s s0, Subsingleton.elim l (labR _)]
    rfl
  · right
    obtain rfl := lab0_eq (D := DE 0) r
    obtain rfl := lab1_eq (D := DF 1) s
    obtain ⟨-, rfl⟩ := lab_l0 l
    rw [lab0_uniq (D := DE 0) r r0, lab1_uniq (D := DF 1) s sF, Subsingleton.elim l (labL _)]
    rfl

variable {N : ∀ x y J, Matrix (Lab x y J) (Lab x y J) ℝ}
  (hN : ∀ x y, sysSU2.IsGram (co 0) (tForm (bl x) (bl y)) (sysSU2.coup x y) (N x y))

include hN in
/-- **The fractional parentage from no electrons is `±1`.** -/
lemma cfp_sq (hE : ∀ k, sysSU2.IsGram (co 0) (extForm (bl e₁) k) (DE k) fun _ => 1) (r0 : RE 0 0) (rE : RE 1 e₁)
    {c : ∀ J₀, Lab e₁ J₀ e₁ → Matrix (RE 1 e₁) (RE 0 J₀) ℝ} (hc : ∀ J₀ p, sysSU2.IsCfp (DE 0) (DE 1) J₀ e₁ p (c J₀ p)) :
    c 0 (labR e₁) rE r0 ^ 2 = 1 := by
  have h := sysSU2.cfp_normalized (hE 0) (hE 1) (hN e₁) unit_SU2 (Q₀ := fun _ => 1) (fun _ => by simp) hc rE rE
  rw [(DE 0).sum_one distinct (vacIso e₁) (comm_vacIso e₁) _ r0, Fintype.sum_subsingleton _ (labR e₁),
    nu_SU2 (hN e₁ 0), nuJ_r0] at h
  simp only [inv_one, one_mul, Matrix.one_mul, Matrix.mul_one, Matrix.transpose_apply, ↓reduceIte,
    CharP.cast_eq_zero, zero_add] at h
  rw [sq]; exact h

include hN in
/-- Adding to the first shell, from no electrons. -/
lemma c_vac_left (r0 : RE 0 0) (s0 : RF 0 0) (rE : RE 1 e₁) {cE : Matrix (RE 1 e₁) (RE 0 0) ℝ}
    (hcE : sysSU2.IsCfp (DE 0) (DE 1) 0 e₁ (labR e₁) cE) {p : Lab e₁ 0 e₁}
    {c : Matrix (Sys.CsfLab Lab RE RF 1 e₁) (Sys.CsfLab Lab RE RF 0 0) ℝ}
    (hc : sysSU2.IsCreate (LinearMap.inl ℂ _ _) (sysSU2.ncsf N DE DF (nuC_pos hN) 0)
      (sysSU2.ncsf N DE DF (nuC_pos hN) 1) 0 e₁ p c) :
    c ⟨Sys.succL occ0, e₁, rE, 0, s0, labR e₁⟩ ⟨occ0, 0, r0, 0, s0, labR 0⟩ = cE rE r0 := by
  obtain ⟨κ, hκ⟩ := sysSU2.exists_recL (labR e₁) (labR e₁) (labR 0) p
  rw [sysSU2.ncsf_left (nuC_pos hN) occ0 r0 rE s0 s0 (labR e₁) (labR 0) hcE hκ hc, recL_sixj hκ,
    sixj_zero (u := 0) (v := e₁) (w := 0) (by omega) (by omega) (by omega)]
  simp only [Sys.nuC, nu_SU2 (hN _ _), nuJ_r0, mu_r0, Real.sqrt_one, inv_one, one_mul, div_one, mul_one]
  rw [sign_sqrt (by positivity), show (e₁ + 0 + 0 + e₁) / 2 + (0 + e₁ + 0) = e₁ + e₁ by omega, neg_one_two, mul_one]
  simp

include hN in
/-- Adding to the second shell, from no electrons. -/
lemma c_vac_right (r0 : RE 0 0) (s0 : RF 0 0) (sF : RF 1 e₂) {cF : Matrix (RF 1 e₂) (RF 0 0) ℝ}
    (hcF : sysSU2.IsCfp (DF 0) (DF 1) 0 e₂ (labR e₂) cF) {p : Lab e₂ 0 e₂}
    {c : Matrix (Sys.CsfLab Lab RE RF 1 e₂) (Sys.CsfLab Lab RE RF 0 0) ℝ}
    (hc : sysSU2.IsCreate (LinearMap.inr ℂ _ _) (sysSU2.ncsf N DE DF (nuC_pos hN) 0)
      (sysSU2.ncsf N DE DF (nuC_pos hN) 1) 0 e₂ p c) :
    c ⟨Sys.succR occ0, 0, r0, e₂, sF, labL e₂⟩ ⟨occ0, 0, r0, 0, s0, labR 0⟩ = cF sF s0 := by
  obtain ⟨κ, hκ⟩ := sysSU2.exists_recR (labR e₂) (labL e₂) (labR 0) p
  rw [sysSU2.ncsf_right (nuC_pos hN) occ0 r0 r0 s0 sF (labL e₂) (labR 0) hcF hκ hc, recR_sixj hκ,
    sixj_zero (u := 0) (v := e₂) (w := 0) (by omega) (by omega) (by omega)]
  simp only [Sys.nuC, nu_SU2 (hN _ _), nuJ_r0, nuJ_l0, mu_r0, mu_l0, ↓reduceIte, Real.sqrt_one, inv_one, one_mul,
    div_one, mul_one, occ0, pow_zero]
  rw [sign_sqrt (by positivity), show (e₂ + 0 + e₂ + 0) / 2 + (0 + e₂ + 0) = e₂ + e₂ by omega, neg_one_two, mul_one]

include hN in
/-- Adding to the first shell, after one electron in the second. -/
lemma c_one_left (r0 : RE 0 0) (rE : RE 1 e₁) (sF : RF 1 e₂) {z : ℕ} (q : Lab e₁ e₂ z)
    {cE : Matrix (RE 1 e₁) (RE 0 0) ℝ} (hcE : sysSU2.IsCfp (DE 0) (DE 1) 0 e₁ (labR e₁) cE) {p : Lab e₁ e₂ z}
    {c : Matrix (Sys.CsfLab Lab RE RF 2 z) (Sys.CsfLab Lab RE RF 1 e₂) ℝ}
    (hc : sysSU2.IsCreate (LinearMap.inl ℂ _ _) (sysSU2.ncsf N DE DF (nuC_pos hN) 1)
      (sysSU2.ncsf N DE DF (nuC_pos hN) 2) e₂ z p c) :
    c ⟨Sys.succL (Sys.succR occ0), e₁, rE, e₂, sF, q⟩ ⟨Sys.succR occ0, 0, r0, e₂, sF, labL e₂⟩ =
      cE rE r0 * √(nuJ q) := by
  obtain ⟨κ, hκ⟩ := sysSU2.exists_recL (labR e₁) q (labL e₂) p
  have hq := lab_le q
  refine (sysSU2.ncsf_left (nuC_pos hN) (Sys.succR occ0) r0 rE sF sF q (labL e₂) hcE hκ hc).trans ?_
  rw [recL_sixj hκ, sixj_zero (u := q.1) (v := e₁ - q.1) (w := e₂ - q.1) (by omega) (by omega) (by omega),
    Subsingleton.elim p q]
  simp only [Sys.nuC, nu_SU2 (hN _ _), nuJ_l0, mu_r0, mu_l0, Real.sqrt_one, inv_one, mul_one, one_mul]
  have := mu_pos e₁ e₂ q.1
  split_ifs with h
  swap; · exact absurd rfl h
  rw [sign_sqrt (by positivity),
    show (e₁ + 0 + e₂ + z) / 2 + (q.1 + (e₁ - q.1) + (e₂ - q.1)) = (e₁ + e₂ - q.1) + (e₁ + e₂ - q.1) by omega,
    neg_one_two, div_self this.ne']
  ring

include hN in
/-- Adding to the second shell, after one electron in the first: the sign `(-1)¹`. -/
lemma c_one_right (rE : RE 1 e₁) (s0 : RF 0 0) (sF : RF 1 e₂) {z : ℕ} (q : Lab e₁ e₂ z)
    {cF : Matrix (RF 1 e₂) (RF 0 0) ℝ} (hcF : sysSU2.IsCfp (DF 0) (DF 1) 0 e₂ (labR e₂) cF) {p : Lab e₂ e₁ z}
    {c : Matrix (Sys.CsfLab Lab RE RF 2 z) (Sys.CsfLab Lab RE RF 1 e₁) ℝ}
    (hc : sysSU2.IsCreate (LinearMap.inr ℂ _ _) (sysSU2.ncsf N DE DF (nuC_pos hN) 1)
      (sysSU2.ncsf N DE DF (nuC_pos hN) 2) e₁ z p c) :
    c ⟨Sys.succL (Sys.succR occ0), e₁, rE, e₂, sF, q⟩ ⟨Sys.succL occ0, e₁, rE, 0, s0, labR e₁⟩ =
      -(-1) ^ (e₁ + e₂ + (e₁ + e₂ + z) / 2) * cF sF s0 * √(nuJ q) := by
  obtain ⟨κ, hκ⟩ := sysSU2.exists_recR (labR e₂) q (labR e₁) p
  have hq := lab_le q
  refine (sysSU2.ncsf_right (nuC_pos hN) (Sys.succL occ0) rE rE s0 sF q (labR e₁) hcF hκ hc).trans ?_
  rw [recR_sixj hκ, sixj_zero (u := q.1) (v := e₂ - q.1) (w := e₁ - q.1) (by omega) (by omega) (by omega),
    mu_comm e₂ e₁, lab_swap_val p q]
  simp only [Sys.nuC, nu_SU2 (hN _ _), nuJ_r0, mu_r0, Real.sqrt_one, inv_one, mul_one, one_mul]
  have := mu_pos e₁ e₂ q.1
  split_ifs with h
  swap; · exact absurd rfl h
  rw [sign_sqrt (by positivity),
    show (e₂ + e₁ + e₂ + e₁) / 2 + (q.1 + (e₂ - q.1) + (e₁ - q.1)) = e₁ + e₂ + (e₁ + e₂ + z) / 2 by omega,
    div_self this.ne']
  simp only [Sys.succL, zero_add, pow_one]
  ring

/-- The sign of the pair `(b₁ b₂)` in the CSF `j₁ j₂ J`. -/
def epsB (e₁ e₂ z : ℕ) : Bool → Bool → ℝ
  | false, true => (-1) ^ ((e₁ + e₂ + z) / 2)
  | true, false => -(-1) ^ (e₁ + e₂)
  | _, _ => 0

/-- **The normalized pair matrix** between the pairs of orbitals `(b₁ b₂)` and `(b₃ b₄)`, coupled to `J`. -/
noncomputable def gBar {A : Type} [Fintype A] (e₁ e₂ z : ℕ) (kk : A → ℕ) (Rk : A → ℝ) (r₁ r₂ : A → Bool → Bool → ℝ)
    (b₁ b₂ b₃ b₄ : Bool) : ℝ :=
  ∑ a, Rk a * ∑ p₁ : Lab (kk a) (Sys.shellOf e₁ e₂ b₃) (Sys.shellOf e₁ e₂ b₁),
    ∑ p₂ : Lab (kk a) (Sys.shellOf e₁ e₂ b₄) (Sys.shellOf e₁ e₂ b₂), r₁ a b₁ b₃ * r₂ a b₂ b₄ * yHat z p₁ p₂

/-- The sign of a pair coupled to `π`, zero unless `π = J`. -/
noncomputable def epsP (e₁ e₂ z : ℕ) (i : Σ π, OrbPair e₁ e₂ π) : ℝ :=
  if i.1 = z then epsB e₁ e₂ z i.2.2.1.1 i.2.2.2.2.1.1 else 0

/-- Only the pairs `(j₁ j₂)` and `(j₂ j₁)` have a sign. -/
lemma epsP_zero {z : ℕ} (q : Lab e₁ e₂ z) (i : Σ π, OrbPair e₁ e₂ π)
    (h₁ : i ≠ ⟨z, Sys.shellOf e₁ e₂ false, ⟨false, 0, rfl⟩, Sys.shellOf e₁ e₂ true, ⟨true, 0, rfl⟩, q⟩)
    (h₂ : i ≠ ⟨z, Sys.shellOf e₁ e₂ true, ⟨true, 0, rfl⟩, Sys.shellOf e₁ e₂ false, ⟨false, 0, rfl⟩, labSwap q⟩) :
    epsP e₁ e₂ z i = 0 := by
  obtain ⟨π, x, ⟨b₁, k₁, hx⟩, y, ⟨b₂, k₂, hy⟩, l⟩ := i
  obtain rfl := Subsingleton.elim k₁ 0
  obtain rfl := Subsingleton.elim k₂ 0
  unfold epsP
  split_ifs with hπ
  · dsimp only at hπ; subst hπ
    cases b₁ <;> cases b₂
    · rfl
    · subst hx hy; exact absurd (by rw [Subsingleton.elim l q]) h₁
    · subst hx hy; exact absurd (by rw [Subsingleton.elim l (labSwap q)]) h₂
    · rfl
  · rfl

lemma epsB_ne {z : ℕ} (a : OrbPair e₁ e₂ z) (h : epsB e₁ e₂ z a.2.1.1 a.2.2.2.1.1 ≠ 0) :
    a.1 + a.2.2.1 = e₁ + e₂ ∧ ((a.1 : ℝ) + 1) * ((a.2.2.1 : ℝ) + 1) = ((e₁ : ℝ) + 1) * ((e₂ : ℝ) + 1) := by
  obtain ⟨x, ⟨b₁, k₁, hx⟩, y, ⟨b₂, k₂, hy⟩, l⟩ := a
  subst hx hy
  cases b₁ <;> cases b₂ <;> simp only [epsB, ne_eq, not_true_eq_false] at h
  · exact ⟨rfl, rfl⟩
  · exact ⟨Nat.add_comm _ _, mul_comm _ _⟩

include hN in
/-- **One electron in each of two shells, `j₁ j₂ J`: the Coulomb element is direct minus exchange**,
`Ḡ(12,12) + Ḡ(21,21) - σ (Ḡ(12,21) + Ḡ(21,12))`, `σ = (-1)^(e₁+e₂+(e₁+e₂+J)/2)`, in any orthonormal conventions with
time reversal, for any radial numbers `Rₐ` and reduced elements `r`. -/
theorem coulomb_jj (hE : ∀ k, sysSU2.IsGram (co 0) (extForm (bl e₁) k) (DE k) fun _ => 1)
    (hF : ∀ l, sysSU2.IsGram (co 0) (extForm (bl e₂) l) (DF l) fun _ => 1)
    {A : Type} [Fintype A] (kk : A → ℕ) (Rk : A → ℝ) (r₁ r₂ : A → Bool → Bool → ℝ) {z : ℕ}
    {c₁ : ∀ x, (Σ b : Bool, {_j : Fin 1 // Sys.shellOf e₁ e₂ b = x}) → ∀ z₁, Lab x z₁ z →
      Matrix (Sys.CsfLab Lab RE RF 2 z) (Sys.CsfLab Lab RE RF 1 z₁) ℝ}
    (hc₁ : ∀ x o z₁ p, sysSU2.IsCreate ((Sys.orbDecomp (τ := spin) e₁ e₂).b x o)
      (sysSU2.ncsf N DE DF (nuC_pos hN) 1) (sysSU2.ncsf N DE DF (nuC_pos hN) 2) z₁ z p (c₁ x o z₁ p))
    {c₂ : ∀ x, (Σ b : Bool, {_j : Fin 1 // Sys.shellOf e₁ e₂ b = x}) → ∀ z₀ z₁, Lab x z₀ z₁ →
      Matrix (Sys.CsfLab Lab RE RF 1 z₁) (Sys.CsfLab Lab RE RF 0 z₀) ℝ}
    (hc₂ : ∀ x o z₀ z₁ p, sysSU2.IsCreate ((Sys.orbDecomp (τ := spin) e₁ e₂).b x o)
      (sysSU2.ncsf N DE DF (nuC_pos hN) 0) (sysSU2.ncsf N DE DF (nuC_pos hN) 1) z₀ z₁ p (c₂ x o z₀ z₁ p))
    (rE : RE 1 e₁) (sF : RF 1 e₂) (q : Lab e₁ e₂ z) (w : V z) :
    (sysSU2.ncsf N DE DF (nuC_pos hN) 2).a z ⟨Sys.succL (Sys.succR occ0), e₁, rE, e₂, sF, q⟩
      (twoBody 0 (∑ a, (Rk a : ℂ) • sysSU2.spΩ (mono 0 0) (sysSU2.shellT (kk a) (r₁ a)) (sysSU2.shellT (kk a) (r₂ a)))
        ((sysSU2.ncsf N DE DF (nuC_pos hN) 2).b z ⟨Sys.succL (Sys.succR occ0), e₁, rE, e₂, sF, q⟩ w)) =
      ((gBar e₁ e₂ z kk Rk r₁ r₂ false true false true + gBar e₁ e₂ z kk Rk r₁ r₂ true false true false -
        (-1) ^ (e₁ + e₂ + (e₁ + e₂ + z) / 2) * (gBar e₁ e₂ z kk Rk r₁ r₂ false true true false +
          gBar e₁ e₂ z kk Rk r₁ r₂ true false false true) : ℝ) : ℂ) • w := by
  set T : Sys.CsfLab Lab RE RF 2 z := ⟨Sys.succL (Sys.succR occ0), e₁, rE, e₂, sF, q⟩
  obtain ⟨r0⟩ := lab0_ne (DE 0)
  obtain ⟨s0⟩ := lab0_ne (DF 0)
  choose cE hcE using fun J₀ p => sysSU2.exists_cfp (DE 0) (DE 1) J₀ e₁ p
  choose cF hcF using fun J₀ p => sysSU2.exists_cfp (DF 0) (DF 1) J₀ e₂ p
  have hE2 := cfp_sq hN hE r0 rE hcE
  have hF2 := cfp_sq (DE := DF) hN hF s0 sF hcF
  have hL₁ : ∀ z₁ p, _ := fun z₁ p => (Sys.orb_left (τ := spin) (e₁ := e₁) (e₂ := e₂)) ▸ hc₁ e₁ ⟨false, 0, rfl⟩ z₁ p
  have hR₁ : ∀ z₁ p, _ := fun z₁ p => (Sys.orb_right (τ := spin) (e₁ := e₁) (e₂ := e₂)) ▸ hc₁ e₂ ⟨true, 0, rfl⟩ z₁ p
  have hL₂ : ∀ z₀ z₁ p, _ := fun z₀ z₁ p =>
    (Sys.orb_left (τ := spin) (e₁ := e₁) (e₂ := e₂)) ▸ hc₂ e₁ ⟨false, 0, rfl⟩ z₀ z₁ p
  have hR₂ : ∀ z₀ z₁ p, _ := fun z₀ z₁ p =>
    (Sys.orb_right (τ := spin) (e₁ := e₁) (e₂ := e₂)) ▸ hc₂ e₂ ⟨true, 0, rfl⟩ z₀ z₁ p
  have hne : ∀ (i j : Occ 1), i.1.1 ≠ j.1.1 → i ≠ j := fun i j h e => h (by rw [e])
  have hne2 : ∀ (i j : Occ 2), i.1.1 ≠ j.1.1 → i ≠ j := fun i j h e => h (by rw [e])
  have hq := lab_le q
  have hs : ∀ x y : ℕ, √(((x : ℝ) + 1) * ((y : ℝ) + 1)) = √((x : ℝ) + 1) * √((y : ℝ) + 1) :=
    fun x y => Real.sqrt_mul (by positivity) _
  have hmu := mu_pos e₁ e₂ q.1
  have h1 : (0 : ℝ) < √((e₁ : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have h2 : (0 : ℝ) < √((e₂ : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have h3 : (0 : ℝ) < √((z : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  -- the coefficient of adding a pair
  have hP : ∀ a : OrbPair e₁ e₂ z, pairHat c₁ c₂ a T ⟨0, occ0, 0, r0, 0, s0, labR 0⟩ =
      cE 0 (labR e₁) rE r0 * cF 0 (labR e₂) sF s0 / √(((e₁ : ℝ) + 1) * ((e₂ : ℝ) + 1)) *
        epsB e₁ e₂ z a.2.1.1 a.2.2.2.1.1 := by
    rintro ⟨x, ⟨b₁, k₁, hx⟩, y, ⟨b₂, k₂, hy⟩, l⟩
    obtain rfl := Subsingleton.elim k₁ 0
    obtain rfl := Subsingleton.elim k₂ 0
    cases b₁ <;> cases b₂
    · change e₁ = x at hx; change e₁ = y at hy; subst hx hy; unfold pairHat; dsimp only
      rw [show epsB e₁ e₂ z false false = 0 from rfl, mul_zero]
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun p' _ => Finset.sum_eq_zero fun p _ => ?_
      rcases csf1_cases (DE := DE) (DF := DF) r0 s0 rE sF j with rfl | rfl
      · rw [sysSU2.ncsf_left_occ (nuC_pos hN) (hL₁ _ p) (Sys.succL occ0) _ _ _ (hne2 _ _ (by decide)), zero_mul,
          zero_mul]
      · rw [sysSU2.ncsf_left_occ (nuC_pos hN) (hL₂ _ _ p') occ0 _ _ _ (hne _ _ (by decide)), mul_zero, zero_mul]
    · change e₁ = x at hx; change e₂ = y at hy; subst hx hy; unfold pairHat; dsimp only
      rw [Fintype.sum_eq_single ⟨e₂, Sys.succR occ0, 0, r0, e₂, sF, labL e₂⟩ fun j hj => by
        rcases csf1_cases (DE := DE) (DF := DF) r0 s0 rE sF j with rfl | rfl
        · refine Finset.sum_eq_zero fun p' _ => Finset.sum_eq_zero fun p _ => ?_
          rw [sysSU2.ncsf_right_occ (nuC_pos hN) (hR₂ _ _ p') occ0 _ _ _ (hne _ _ (by decide)), mul_zero, zero_mul]
        · exact absurd rfl hj]
      rw [Fintype.sum_subsingleton _ (labR e₂), Fintype.sum_subsingleton _ q, c_one_left hN r0 rE sF q (hcE 0 _)
          (hL₁ e₂ q),
        c_vac_right hN r0 s0 sF (hcF 0 _) (hR₂ _ _ (labR e₂)), mu_r0,
        sixj_zero' (u := q.1) (v := e₁ - q.1) (w := e₂ - q.1) (by omega) (by omega) (by omega), sqrt_nuJ,
        show q.1.1 + (e₁ - q.1) + (e₂ - q.1) = (e₁ + e₂ + z) / 2 by omega]
      simp only [epsB]
      push_cast
      simp only [hs]
      field_simp
    · change e₂ = x at hx; change e₁ = y at hy; subst hx hy; unfold pairHat; dsimp only
      rw [Fintype.sum_eq_single ⟨e₁, Sys.succL occ0, e₁, rE, 0, s0, labR e₁⟩ fun j hj => by
        rcases csf1_cases (DE := DE) (DF := DF) r0 s0 rE sF j with rfl | rfl
        · exact absurd rfl hj
        · refine Finset.sum_eq_zero fun p' _ => Finset.sum_eq_zero fun p _ => ?_
          rw [sysSU2.ncsf_left_occ (nuC_pos hN) (hL₂ _ _ p') occ0 _ _ _ (hne _ _ (by decide)), mul_zero, zero_mul]]
      rw [Fintype.sum_subsingleton _ (labR e₁), Fintype.sum_subsingleton _ (labSwap q),
        c_one_right hN rE s0 sF q (hcF 0 _) (hR₁ _ _), c_vac_left hN r0 s0 rE (hcE 0 _) (hL₂ _ _ (labR e₁)), mu_r0,
        sixj_zero' (u := q.1) (v := e₂ - q.1) (w := e₁ - q.1) (by omega) (by omega) (by omega), sqrt_nuJ,
        mu_comm e₂ e₁, lab_swap_val (labSwap q) q,
        show q.1.1 + (e₂ - q.1) + (e₁ - q.1) = (e₁ + e₂ + z) / 2 by omega]
      simp only [epsB]
      push_cast
      simp only [hs]
      rw [pow_add]
      have h4 : ((-1 : ℝ) ^ ((e₁ + e₂ + z) / 2)) ^ 2 = 1 := by rw [← pow_mul]; exact Even.neg_one_pow ⟨_, by ring⟩
      field_simp
      rw [h4, one_mul]
    · change e₂ = x at hx; change e₂ = y at hy; subst hx hy; unfold pairHat; dsimp only
      rw [show epsB e₁ e₂ z true true = 0 from rfl, mul_zero]
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun p' _ => Finset.sum_eq_zero fun p _ => ?_
      rcases csf1_cases (DE := DE) (DF := DF) r0 s0 rE sF j with rfl | rfl
      · rw [sysSU2.ncsf_right_occ (nuC_pos hN) (hR₂ _ _ p') occ0 _ _ _ (hne _ _ (by decide)), mul_zero, zero_mul]
      · rw [sysSU2.ncsf_right_occ (nuC_pos hN) (hR₁ _ p) (Sys.succR occ0) _ _ _ (hne2 _ _ (by decide)), zero_mul,
          zero_mul]
  have hterm : ∀ (i : Σ π, OrbPair e₁ e₂ π) (j : OrbPair e₁ e₂ i.1),
      (∑ m : Σ x, Sys.CsfLab Lab RE RF 0 x, ∑ _q : Lab i.1 m.1 z,
        (-1) ^ ((i.2.1 + i.2.2.2.1 + m.1 + z) / 2 + (j.1 + j.2.2.1 + m.1 + z) / 2) * ((i.1 : ℝ) + 1) *
          ((m.1 : ℝ) + 1) * ((j.1 : ℝ) + 1) * ((j.2.2.1 : ℝ) + 1) / ((z : ℝ) + 1) *
          pairHat c₁ c₂ i.2 T m * pairHat c₁ c₂ j T m : ℝ) = epsP e₁ e₂ z i * epsP e₁ e₂ z ⟨i.1, j⟩ := by
    rintro ⟨π, a⟩ j
    rw [Fintype.sum_eq_single ⟨0, occ0, 0, r0, 0, s0, labR 0⟩ fun m hm => absurd
        (csf0_eq (DE := DE) (DF := DF) r0 s0 m) hm]
    by_cases hπ : π = z
    · subst hπ
      dsimp only
      rw [Fintype.sum_subsingleton _ (labR π), hP, hP]
      simp only [epsP, ite_true]
      by_cases ha : epsB e₁ e₂ π a.2.1.1 a.2.2.2.1.1 = 0
      · rw [ha]; ring
      by_cases hb : epsB e₁ e₂ π j.2.1.1 j.2.2.2.1.1 = 0
      · rw [hb]; ring
      obtain ⟨ha₁, -⟩ := epsB_ne a ha
      obtain ⟨hb₁, hb₂⟩ := epsB_ne j hb
      rw [show a.1 + a.2.2.1 + 0 + π = e₁ + e₂ + 0 + π by omega, show j.1 + j.2.2.1 + 0 + π = e₁ + e₂ + 0 + π by omega,
        neg_one_two, mul_assoc _ ((j.1 : ℝ) + 1), hb₂]
      have hX : (0 : ℝ) < ((e₁ : ℝ) + 1) * ((e₂ : ℝ) + 1) := by positivity
      have hK := Real.sq_sqrt hX.le
      field_simp
      simp only [hE2, hF2]
      ring_nf
      rw [Real.sq_sqrt (by positivity)]
    · have : IsEmpty (Lab π 0 z) := ⟨fun l => hπ (lab_r0 l).2.symm⟩
      simp [epsP, hπ]
  refine (coulomb_two_shell_sixj (n := 0) hE hF hN kk Rk r₁ r₂ hc₁ hc₂ T T w).trans ?_
  refine congrArg (fun x : ℝ => (x : ℂ) • w) ?_
  simp_rw [hterm]
  set iA : Σ π, OrbPair e₁ e₂ π := ⟨z, Sys.shellOf e₁ e₂ false, ⟨false, 0, rfl⟩, Sys.shellOf e₁ e₂ true,
      ⟨true, 0, rfl⟩, q⟩
  set iB : Σ π, OrbPair e₁ e₂ π :=
    ⟨z, Sys.shellOf e₁ e₂ true, ⟨true, 0, rfl⟩, Sys.shellOf e₁ e₂ false, ⟨false, 0, rfl⟩, labSwap q⟩
  have hAB : iA ≠ iB := fun h => Bool.false_ne_true (congrArg (fun i : Σ π, OrbPair e₁ e₂ π => i.2.2.1.1) h)
  have hne' : ∀ (i : Σ π, OrbPair e₁ e₂ π) (j : OrbPair e₁ e₂ i.1), j ≠ i.2 → (⟨i.1, j⟩ : Σ π, OrbPair e₁ e₂ π) ≠ i :=
    fun i j hj h => hj (eq_of_heq (Sigma.mk.inj h).2)
  have hBA : iB.2 ≠ iA.2 := fun h => Bool.false_ne_true (congrArg (fun a : OrbPair e₁ e₂ z => a.2.1.1) h).symm
  rw [Fintype.sum_eq_add iA iB hAB fun i hi => Finset.sum_eq_zero fun j _ => by
    rw [epsP_zero q i hi.1 hi.2]; ring]
  rw [Fintype.sum_eq_add (f := fun j : OrbPair e₁ e₂ z => _) iA.2 iB.2 hBA.symm fun j hj => by
      rw [epsP_zero q ⟨z, j⟩ (hne' iA j hj.1) fun h => hj.2 (eq_of_heq (Sigma.mk.inj h).2)]; ring,
    Fintype.sum_eq_add (f := fun j : OrbPair e₁ e₂ z => _) iA.2 iB.2 hBA.symm fun j hj => by
      rw [epsP_zero q ⟨z, j⟩ (fun h => hj.1 (eq_of_heq (Sigma.mk.inj h).2)) (hne' iB j hj.2)]; ring]
  have eA : epsP e₁ e₂ z iA = (-1) ^ ((e₁ + e₂ + z) / 2) := by simp [iA, epsP, epsB]
  have eB : epsP e₁ e₂ z iB = -(-1) ^ (e₁ + e₂) := by simp [iB, epsP, epsB]
  change gBar e₁ e₂ z kk Rk r₁ r₂ false true false true * (epsP e₁ e₂ z iA * epsP e₁ e₂ z iA) +
      gBar e₁ e₂ z kk Rk r₁ r₂ false true true false * (epsP e₁ e₂ z iA * epsP e₁ e₂ z iB) +
      (gBar e₁ e₂ z kk Rk r₁ r₂ true false false true * (epsP e₁ e₂ z iB * epsP e₁ e₂ z iA) +
        gBar e₁ e₂ z kk Rk r₁ r₂ true false true false * (epsP e₁ e₂ z iB * epsP e₁ e₂ z iB)) = _
  rw [eA, eB]
  have h4 : ((-1 : ℝ) ^ ((e₁ + e₂ + z) / 2)) ^ 2 = 1 := by rw [← pow_mul]; exact Even.neg_one_pow ⟨_, by ring⟩
  have h5 : ((-1 : ℝ) ^ (e₁ + e₂)) ^ 2 = 1 := by rw [← pow_mul]; exact Even.neg_one_pow ⟨e₁ + e₂, by ring⟩
  linear_combination gBar e₁ e₂ z kk Rk r₁ r₂ false true false true * h4 +
    gBar e₁ e₂ z kk Rk r₁ r₂ true false true false * h5
end RacahGeneral
