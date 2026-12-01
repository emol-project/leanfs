import LeanFS.TwoShellEdmonds

/-!
# The Coulomb interaction of two shells with the coefficients written out

* `cfp_empty`, `ncsf_left_empty`, `ncsf_right_empty` : no coupling label, no coefficient.
* `IsCfpN`, `cfpN_orthonormal` : **the normalized (textbook) cfp** `f`, Lean's being `c = f √((k+1) ν)`;
  `∑ f f = δ`; `exists_cfpN`.
* `cLeft`, `cRight`, `cLeft_eq`, `cRight_eq` : **the coefficients of adding one electron between orthonormal CSFs**,
  normalized (`c / √ν(e,J₀;J)`): `√(n₁+1) (-1)^((e₁+x+y+J)/2) √((x'+1)(J₀+1)) {e₁ x x'; y J J₀} f` and
  `√(n₂+1) (-1)^n₁ (-1)^((e₂+x+y'+J₀)/2) √((y'+1)(J₀+1)) {e₂ y y'; x J J₀} f`, zero otherwise.
* `pairE`, `pairHat_eq` : the coefficient of adding a pair, from those.
* `coulombX`, **`coulomb_two_shell_explicit`** : the Coulomb element between orthonormal CSFs of `j₁ⁿ¹ j₂ⁿ²` with only
  the normalized cfp, Edmonds' reduced elements, the radial numbers and 6j symbols.

Lean's orthonormal CSFs are orthonormal for the forms `bl`, which are the Hermitian ones divided by `2j+1` on
each shell:
a CSF of `j₁ⁿ¹ j₂ⁿ² J` is `√((e₁+1)^n₁ (e₂+1)^n₂ / (J+1))` times a unit vector. Between CSFs of the same occupations the
elements are the physical ones; between different occupations they differ by the ratio of these factors (checked in
`check_explicit.py`).
-/

open TensorProduct exteriorPower Corep

namespace Sys

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} [DecidableEq C] {X : C → Type*}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {L : C → C → C → Type*} [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)]
variable [∀ x y, Fintype (Σ z, L x y z)] (S : Sys τ L) {hg : IsGrading anti} {n : ℕ}

include S in
/-- **No coupling label, no cfp.** -/
lemma cfp_empty {e : C} {k : ℕ} {R R' : C → Type*} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)]
    [Fintype (Σ x, R x)] [∀ x, Fintype (R' x)] [∀ x, DecidableEq (R' x)] [Fintype (Σ x, R' x)]
    (D₀ : Decomp (extCor hg (τ e) k) τ R) (D : Decomp (extCor hg (τ e) (k + 1)) τ R') {J₀ J : C}
    (h : IsEmpty (L e J₀ J)) (t : R' J) (r : R J₀) (v : X e) (u : X J₀) :
    D.a J t (create (X e) k (v ⊗ₜ D₀.b J₀ r u)) = 0 := by
  have := (S.coup e J₀).expand S.distinct J (D.a J t ∘ₗ create (X e) k ∘ₗ (D₀.b J₀ r).lTensor (X e))
    (Comm.comp (D.ha J t) (Comm.comp (comm_create k) (comm_lTensor (τ e) (D₀.hb J₀ r)))) (v ⊗ₜ u)
  rw [Finset.univ_eq_empty, Finset.sum_empty] at this
  exact this

variable {e₁ e₂ : C} [FiniteDimensional ℂ (X e₁)] [FiniteDimensional ℂ (X e₂)]
variable {RE RF : ℕ → C → Type*} [∀ k x, Fintype (RE k x)] [∀ k x, DecidableEq (RE k x)] [∀ k, Fintype (Σ x, RE k x)]
variable [∀ k x, Fintype (RF k x)] [∀ k x, DecidableEq (RF k x)] [∀ k, Fintype (Σ x, RF k x)]
variable {DE : ∀ k, Decomp (extCor hg (τ e₁) k) τ (RE k)} {DF : ∀ l, Decomp (extCor hg (τ e₂) l) τ (RF l)}
variable {N : ∀ x y J, Matrix (L x y J) (L x y J) ℝ} (hν : ∀ (n : ℕ) z (i : CsfLab L RE RF n z), 0 < nuC N i)

/-- Adding to the first shell, no coefficient without a coupling label. -/
theorem create_left_empty (i : Occ n) {x x' y z₀ z : C} (hl : IsEmpty (L e₁ x x')) {r : RE i.1.1 x}
    {r' : RE (i.1.1 + 1) x'} {s s' : RF i.1.2 y} {q : L x' y z} {p₀ : L x y z₀} (v : X e₁) (u : X z₀) :
    (S.csf DE DF (n + 1)).a z ⟨succL i, x', r', y, s', q⟩
      (create (X e₁ × X e₂) n ((v, 0) ⊗ₜ (S.csf DE DF n).b z₀ ⟨i, x, r, y, s, p₀⟩ u)) = 0 := by
  rw [S.csf_b, create_wed_left]
  refine (S.csf_a_wed (succL i) r' s' q _).trans ?_
  have h : ∀ t : X x ⊗[ℂ] X y, TensorProduct.map ((DE (i.1.1 + 1)).a x' r') ((DF i.1.2).a y s')
      ((create (X e₁) i.1.1 ∘ₗ TensorProduct.mk ℂ _ _ v).rTensor _
        (TensorProduct.map ((DE i.1.1).b x r) ((DF i.1.2).b y s) t)) = 0 := fun t => by
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, ha, hb, add_zero]
    | tmul a b =>
      rw [map_tmul, LinearMap.rTensor_tmul, map_tmul]
      change (DE (i.1.1 + 1)).a x' r' (create (X e₁) i.1.1 (v ⊗ₜ _)) ⊗ₜ _ = 0
      rw [cfp_empty S _ _ hl, TensorProduct.zero_tmul]
  exact (congrArg ((S.coup x' y).a z q) (h _)).trans (map_zero _)

/-- Adding to the second shell, no coefficient without a coupling label. -/
theorem create_right_empty (i : Occ n) {x y y' z₀ z : C} (hl : IsEmpty (L e₂ y y')) {r r' : RE i.1.1 x}
    {s : RF i.1.2 y} {s' : RF (i.1.2 + 1) y'} {q : L x y' z} {p₀ : L x y z₀} (v : X e₂) (u : X z₀) :
    (S.csf DE DF (n + 1)).a z ⟨succR i, x, r', y', s', q⟩
      (create (X e₁ × X e₂) n ((0, v) ⊗ₜ (S.csf DE DF n).b z₀ ⟨i, x, r, y, s, p₀⟩ u)) = 0 := by
  rw [S.csf_b, create_wed_right, map_smul]
  refine (congrArg _ (S.csf_a_wed (succR i) r' s' q _)).trans ?_
  have h : ∀ t : X x ⊗[ℂ] X y, TensorProduct.map ((DE i.1.1).a x r') ((DF (i.1.2 + 1)).a y' s')
      ((create (X e₂) i.1.2 ∘ₗ TensorProduct.mk ℂ _ _ v).lTensor _
        (TensorProduct.map ((DE i.1.1).b x r) ((DF i.1.2).b y s) t)) = 0 := fun t => by
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, ha, hb, add_zero]
    | tmul a b =>
      rw [map_tmul, LinearMap.lTensor_tmul, map_tmul]
      change _ ⊗ₜ (DF (i.1.2 + 1)).a y' s' (create (X e₂) i.1.2 (v ⊗ₜ _)) = 0
      rw [cfp_empty S _ _ hl, TensorProduct.tmul_zero]
  refine (congrArg (fun t => (-1 : ℂ) ^ i.1.1 • (S.coup x y').a z q t) (h _)).trans ?_
  simp

include hν in
theorem ncsf_left_empty (i : Occ n) {x x' y z₀ z : C} (hl : IsEmpty (L e₁ x x')) (r : RE i.1.1 x)
    (r' : RE (i.1.1 + 1) x') (s s' : RF i.1.2 y) (q : L x' y z) (p₀ : L x y z₀) {p : L e₁ z₀ z}
    {cL : Matrix (CsfLab L RE RF (n + 1) z) (CsfLab L RE RF n z₀) ℝ}
    (hcL : S.IsCreate (LinearMap.inl ℂ _ _) (S.ncsf N DE DF hν n) (S.ncsf N DE DF hν (n + 1)) z₀ z p cL) :
    cL ⟨succL i, x', r', y, s', q⟩ ⟨i, x, r, y, s, p₀⟩ = 0 :=
  S.ncsf_zero hν hcL _ _ fun v u => S.create_left_empty i hl v u

include hν in
theorem ncsf_right_empty (i : Occ n) {x y y' z₀ z : C} (hl : IsEmpty (L e₂ y y')) (r r' : RE i.1.1 x)
    (s : RF i.1.2 y) (s' : RF (i.1.2 + 1) y') (q : L x y' z) (p₀ : L x y z₀) {p : L e₂ z₀ z}
    {cR : Matrix (CsfLab L RE RF (n + 1) z) (CsfLab L RE RF n z₀) ℝ}
    (hcR : S.IsCreate (LinearMap.inr ℂ _ _) (S.ncsf N DE DF hν n) (S.ncsf N DE DF hν (n + 1)) z₀ z p cR) :
    cR ⟨succR i, x, r', y', s', q⟩ ⟨i, x, r, y, s, p₀⟩ = 0 :=
  S.ncsf_zero hν hcR _ _ fun v u => S.create_right_empty i hl v u

end Sys

namespace RacahGeneral

open Finset Su2Coupling Su2Corep

/-! ### the normalized cfp -/

section C1

variable {e : ℕ} {R : ℕ → ℕ → Type} [∀ k x, Fintype (R k x)] [∀ k x, DecidableEq (R k x)] [∀ k, Fintype (Σ x, R k x)]

/-- **`f` are the normalized (textbook) cfp** `⟨jᵏ⁺¹ J t|}jᵏ J₀ r⟩` of the conventions `D`: Lean's cfp
(relative to `coup`) are `f √((k+1) ν(e,J₀;J))`.

Order and phase: the new electron stands first in the wedge product (`create`, `v ∧ w`) and is coupled first,
`(j, J₀) → J` (`IsCfp`, `coup e J₀`). Tables that couple the parent first, `(J₀, j) → J`, differ by
`(-1)^(j + J₀ - J)` (`cg_swap`), and those that add the new electron as the last one by a further `(-1)^k`. -/
def IsCfpN (D : ∀ k, Decomp (extCor grading (spin e) k) spin (R k))
    (f : ∀ k x' x, R (k + 1) x' → R k x → ℝ) : Prop :=
  ∀ k x x' (p : Lab e x x'), sysSU2.IsCfp (D k) (D (k + 1)) x x' p
    (Matrix.of fun t r => f k x' x t r * √(((k : ℝ) + 1) * nuJ p))

/-- Normalized cfp exist, in every convention. -/
theorem exists_cfpN (D : ∀ k, Decomp (extCor grading (spin e) k) spin (R k)) : ∃ f, IsCfpN D f := by
  choose c hc using fun k x x' (p : Lab e x x') => sysSU2.exists_cfp (D k) (D (k + 1)) x x' p
  have hp : ∀ (k : ℕ) x x' (p : Lab e x x'), 0 < √(((k : ℝ) + 1) * nuJ p) := fun k x x' p =>
    Real.sqrt_pos.mpr (mul_pos (by positivity) (nuJ_pos p))
  refine ⟨fun k x' x t r => ∑ p : Lab e x x', c k x x' p t r / √(((k : ℝ) + 1) * nuJ p), fun k x x' p => ?_⟩
  convert hc k x x' p using 1
  ext t r
  rw [Matrix.of_apply]
  dsimp only
  rw [Fintype.sum_subsingleton _ p, div_mul_cancel₀ _ (hp k x x' p).ne']

/-- **The normalized cfp are orthonormal**: `∑_(J₀ r) f(t; J₀ r) f(s; J₀ r) = δ_ts`. -/
theorem cfpN_orthonormal {D : ∀ k, Decomp (extCor grading (spin e) k) spin (R k)}
    (hD : ∀ k, sysSU2.IsGram (co 0) (extForm (bl e) k) (D k) fun _ => 1)
        {Nn : ∀ x y J, Matrix (Lab x y J) (Lab x y J) ℝ}
    (hN : ∀ x y, sysSU2.IsGram (co 0) (tForm (bl x) (bl y)) (sysSU2.coup x y) (Nn x y))
        {f : ∀ k x' x, R (k + 1) x' → R k x → ℝ}
    (hf : IsCfpN D f) (k : ℕ) {J : ℕ} (t s : R (k + 1) J) :
    ∑ i : Σ x, R k x, ∑ _p : Lab e i.1 J, f k J i.1 t i.2 * f k J i.1 s i.2 = if t = s then 1 else 0 := by
  have h := sysSU2.cfp_orthonormal (hD k) (hD (k + 1)) (hN e) unit_SU2 (fun J₀ p => hf k J₀ J p) t s
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have e1 : ∀ i : Σ x, R k x, ∀ p : Lab e i.1 J, (Nn e i.1 J p p)⁻¹ *
      ((Matrix.of fun t r => f k J i.1 t r * √(((k : ℝ) + 1) * nuJ p)) t i.2 *
        (Matrix.of fun t r => f k J i.1 t r * √(((k : ℝ) + 1) * nuJ p)) s i.2) =
      ((k : ℝ) + 1) * (f k J i.1 t i.2 * f k J i.1 s i.2) := fun i p => by
    rw [nu_SU2 (hN e i.1) p, Matrix.of_apply, Matrix.of_apply]
    have := nuJ_pos p
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (mul_pos hk this).le]
    field_simp
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => e1 i p] at h
  have e2 : ∑ i : Σ x, R k x, ∑ p : Lab e i.1 J, ((k : ℝ) + 1) * (f k J i.1 t i.2 * f k J i.1 s i.2) =
      ((k : ℝ) + 1) * ∑ i : Σ x, R k x, ∑ _p : Lab e i.1 J, f k J i.1 t i.2 * f k J i.1 s i.2 := by
    simp only [Finset.mul_sum]
  rw [e2] at h
  rw [← mul_right_inj' hk.ne', h]
  split_ifs <;> simp

end C1

/-! ### the coefficients of adding one electron -/

section C2

variable {R : ℕ → ℕ → Type}

/-- A normalized cfp between labels carrying their electron numbers (zero unless `k' = k + 1`). -/
noncomputable def cfpS (f : ∀ k x' x, R (k + 1) x' → R k x → ℝ) (a b : Σ k, Σ x, R k x) : ℝ :=
  if h : a.1 = b.1 + 1 then f b.1 a.2.1 b.2.1 (h ▸ a.2.2) b.2.2 else 0

lemma cfpS_mk (f : ∀ k x' x, R (k + 1) x' → R k x → ℝ) {k x x' : ℕ} (r' : R (k + 1) x') (r : R k x) :
    cfpS f ⟨k + 1, x', r'⟩ ⟨k, x, r⟩ = f k x' x r' r := by
  simp [cfpS]

lemma cfpS_succL (f : ∀ k x' x, R (k + 1) x' → R k x → ℝ) {n : ℕ} (i : Occ n) {x x' : ℕ}
    (r' : R (Sys.succL i).1.1 x') (r : R i.1.1 x) :
    cfpS f ⟨(Sys.succL i).1.1, x', r'⟩ ⟨i.1.1, x, r⟩ = f i.1.1 x' x r' r := cfpS_mk f r' r

lemma cfpS_succR (f : ∀ k x' x, R (k + 1) x' → R k x → ℝ) {n : ℕ} (i : Occ n) {x x' : ℕ}
    (r' : R (Sys.succR i).1.2 x') (r : R i.1.2 x) :
    cfpS f ⟨(Sys.succR i).1.2, x', r'⟩ ⟨i.1.2, x, r⟩ = f i.1.2 x' x r' r := cfpS_mk f r' r

lemma cfpS_ne (f : ∀ k x' x, R (k + 1) x' → R k x → ℝ) {a b : Σ k, Σ x, R k x} (h : a.1 ≠ b.1 + 1) :
    cfpS f a b = 0 := by
  simp [cfpS, h]

end C2

variable {e₁ e₂ : ℕ} {RE RF : ℕ → ℕ → Type} [∀ k x, Fintype (RE k x)] [∀ k x, DecidableEq (RE k x)]
  [∀ k, Fintype (Σ x, RE k x)] [∀ k x, Fintype (RF k x)] [∀ k x, DecidableEq (RF k x)] [∀ k, Fintype (Σ x, RF k x)]

/-- **The normalized coefficient of adding an electron to the first shell** (`c / √ν(e₁,J₀;J)`):
`√(n₁+1) (-1)^((e₁+x+y+J)/2) √((x'+1)(J₀+1)) {e₁ x x'; y J J₀} ⟨x'|}x⟩`, the state `y` of the second shell unchanged
(zero otherwise, and zero unless `(e₁ x x')` is a triangle). -/
noncomputable def cLeft (e₁ : ℕ) (fE : ∀ k x' x, RE (k + 1) x' → RE k x → ℝ) {n z₀ z : ℕ}
    (t : Sys.CsfLab Lab RE RF (n + 1) z) (m : Sys.CsfLab Lab RE RF n z₀) : ℝ :=
  if (⟨t.1.1.2, t.2.2.2.1, t.2.2.2.2.1⟩ : Σ k, Σ y, RF k y) = ⟨m.1.1.2, m.2.2.2.1, m.2.2.2.2.1⟩ then
    ∑ _p₁ : Lab e₁ m.2.1 t.2.1, √((m.1.1.1 : ℝ) + 1) * (-1) ^ ((e₁ + m.2.1 + m.2.2.2.1 + z) / 2) *
      √(((t.2.1 + 1) * (z₀ + 1) : ℕ) : ℝ) * sixj e₁ m.2.1 t.2.1 m.2.2.2.1 z z₀ *
        cfpS fE ⟨t.1.1.1, t.2.1, t.2.2.1⟩ ⟨m.1.1.1, m.2.1, m.2.2.1⟩
  else 0

/-- **The normalized coefficient of adding an electron to the second shell**:
`√(n₂+1) (-1)^n₁ (-1)^((e₂+x+y'+J₀)/2) √((y'+1)(J₀+1)) {e₂ y y'; x J J₀} ⟨y'|}y⟩`, the state `x` of the first shell
unchanged. -/
noncomputable def cRight (e₂ : ℕ) (fF : ∀ k x' x, RF (k + 1) x' → RF k x → ℝ) {n z₀ z : ℕ}
    (t : Sys.CsfLab Lab RE RF (n + 1) z) (m : Sys.CsfLab Lab RE RF n z₀) : ℝ :=
  if (⟨t.1.1.1, t.2.1, t.2.2.1⟩ : Σ k, Σ x, RE k x) = ⟨m.1.1.1, m.2.1, m.2.2.1⟩ then
    ∑ _p₁ : Lab e₂ m.2.2.2.1 t.2.2.2.1, √((m.1.1.2 : ℝ) + 1) * (-1) ^ m.1.1.1 *
      (-1) ^ ((e₂ + m.2.1 + t.2.2.2.1 + z₀) / 2) * √(((t.2.2.2.1 + 1) * (z₀ + 1) : ℕ) : ℝ) *
        sixj e₂ m.2.2.2.1 t.2.2.2.1 m.2.1 z z₀ *
          cfpS fF ⟨t.1.1.2, t.2.2.2.1, t.2.2.2.2.1⟩ ⟨m.1.1.2, m.2.2.2.1, m.2.2.2.2.1⟩
  else 0

variable {DE : ∀ k, Decomp (extCor grading (spin e₁) k) spin (RE k)}
  {DF : ∀ l, Decomp (extCor grading (spin e₂) l) spin (RF l)}
  {N : ∀ x y J, Matrix (Lab x y J) (Lab x y J) ℝ}
  (hN : ∀ x y, sysSU2.IsGram (co 0) (tForm (bl x) (bl y)) (sysSU2.coup x y) (N x y))

include hN in
/-- **The coefficient of adding an electron to the first shell, written out.** -/
theorem cLeft_eq {fE : ∀ k x' x, RE (k + 1) x' → RE k x → ℝ} (hfE : IsCfpN DE fE) {n z₀ z : ℕ} {p : Lab e₁ z₀ z}
    {cL : Matrix (Sys.CsfLab Lab RE RF (n + 1) z) (Sys.CsfLab Lab RE RF n z₀) ℝ}
    (hcL : sysSU2.IsCreate (LinearMap.inl ℂ _ _) (sysSU2.ncsf N DE DF (nuC_pos hN) n)
      (sysSU2.ncsf N DE DF (nuC_pos hN) (n + 1)) z₀ z p cL)
    (t : Sys.CsfLab Lab RE RF (n + 1) z) (m : Sys.CsfLab Lab RE RF n z₀) :
    cL t m = √(nuJ p) * cLeft e₁ fE t m := by
  obtain ⟨it, xt, rt, yt, st, qt⟩ := t
  obtain ⟨im, xm, rm, ym, sm, pm⟩ := m
  by_cases ho : it = Sys.succL im
  · subst ho
    by_cases hy : yt = ym
    · subst hy
      by_cases hl : Nonempty (Lab e₁ xm xt)
      · obtain ⟨p₁⟩ := hl
        obtain ⟨κ, hκ⟩ := sysSU2.exists_recL p₁ qt pm p
        rw [sysSU2.ncsf_left (nuC_pos hN) im rm rt sm st qt pm (hfE im.1.1 xm xt p₁) hκ hcL]
        unfold cLeft
        dsimp only
        split_ifs with h1 h2 h2
        · subst h1
          rw [Fintype.sum_subsingleton _ p₁, cfpS_succL, recL_sixj hκ]
          erw [Matrix.of_apply]
          simp only [Sys.nuC, nu_SU2 (hN _ _)]
          rw [Real.sqrt_mul (by positivity), sqrt_nuJ, sqrt_nuJ, sqrt_nuJ, sqrt_nuJ]
          have := mu_pos e₁ xm p₁.1; have := mu_pos xt yt qt.1; have := mu_pos xm yt pm.1
          have := mu_pos e₁ z₀ p.1
          have : (0 : ℝ) < √((xt : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
          have : (0 : ℝ) < √((xm : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
          have : (0 : ℝ) < √((yt : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
          have : (0 : ℝ) < √((z₀ : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
          have : (0 : ℝ) < √((e₁ : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
          field_simp
        · exact absurd (by subst h1; rfl) h2
        · exfalso
          have h3 := eq_of_heq (Sigma.mk.inj h2).2
          exact h1 (eq_of_heq (Sigma.mk.inj h3).2)
        · simp
      · have hl' : IsEmpty (Lab e₁ xm xt) := not_nonempty_iff.mp hl
        rw [Sys.ncsf_left_empty sysSU2 (nuC_pos hN) im hl' rm rt sm st qt pm hcL]
        unfold cLeft
        split_ifs <;> simp
    · rw [Sys.ncsf_left_ne sysSU2 (nuC_pos hN) im hy rm rt sm st qt pm hcL]
      unfold cLeft
      dsimp only
      split_ifs with h
      · exact absurd (congrArg (fun a : Σ k, Σ y, RF k y => a.2.1) h) hy
      · simp
  · rw [Sys.ncsf_left_occ sysSU2 (nuC_pos hN) hcL im it _ _ ho]
    unfold cLeft
    dsimp only
    split_ifs with h
    · have h2 : it.1.2 = im.1.2 := congrArg (fun a : Σ k, Σ y, RF k y => a.1) h
      have h1 : it.1.1 ≠ im.1.1 + 1 := fun h1 => ho (Subtype.ext (Prod.ext h1 h2))
      simp only [cfpS_ne fE (a := ⟨it.1.1, xt, rt⟩) (b := ⟨im.1.1, xm, rm⟩) h1, mul_zero, Finset.sum_const_zero]
    · simp

include hN in
/-- **The coefficient of adding an electron to the second shell, written out.** -/
theorem cRight_eq {fF : ∀ k x' x, RF (k + 1) x' → RF k x → ℝ} (hfF : IsCfpN DF fF) {n z₀ z : ℕ} {p : Lab e₂ z₀ z}
    {cR : Matrix (Sys.CsfLab Lab RE RF (n + 1) z) (Sys.CsfLab Lab RE RF n z₀) ℝ}
    (hcR : sysSU2.IsCreate (LinearMap.inr ℂ _ _) (sysSU2.ncsf N DE DF (nuC_pos hN) n)
      (sysSU2.ncsf N DE DF (nuC_pos hN) (n + 1)) z₀ z p cR)
    (t : Sys.CsfLab Lab RE RF (n + 1) z) (m : Sys.CsfLab Lab RE RF n z₀) :
    cR t m = √(nuJ p) * cRight e₂ fF t m := by
  obtain ⟨it, xt, rt, yt, st, qt⟩ := t
  obtain ⟨im, xm, rm, ym, sm, pm⟩ := m
  by_cases ho : it = Sys.succR im
  · subst ho
    by_cases hx : xt = xm
    · subst hx
      by_cases hl : Nonempty (Lab e₂ ym yt)
      · obtain ⟨p₁⟩ := hl
        obtain ⟨κ, hκ⟩ := sysSU2.exists_recR p₁ qt pm p
        rw [sysSU2.ncsf_right (nuC_pos hN) im rm rt sm st qt pm (hfF im.1.2 ym yt p₁) hκ hcR]
        unfold cRight
        dsimp only
        split_ifs with h1 h2 h2
        · subst h1
          rw [Fintype.sum_subsingleton _ p₁, cfpS_succR, recR_sixj hκ]
          erw [Matrix.of_apply]
          simp only [Sys.nuC, nu_SU2 (hN _ _)]
          rw [Real.sqrt_mul (by positivity), sqrt_nuJ, sqrt_nuJ, sqrt_nuJ, sqrt_nuJ]
          have := mu_pos e₂ ym p₁.1; have := mu_pos xt yt qt.1; have := mu_pos xt ym pm.1
          have := mu_pos e₂ z₀ p.1
          have : (0 : ℝ) < √((xt : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
          have : (0 : ℝ) < √((ym : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
          have : (0 : ℝ) < √((yt : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
          have : (0 : ℝ) < √((z₀ : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
          have : (0 : ℝ) < √((e₂ : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
          field_simp
        · exact absurd (by subst h1; rfl) h2
        · exfalso
          have h3 := eq_of_heq (Sigma.mk.inj h2).2
          exact h1 (eq_of_heq (Sigma.mk.inj h3).2)
        · simp
      · have hl' : IsEmpty (Lab e₂ ym yt) := not_nonempty_iff.mp hl
        rw [Sys.ncsf_right_empty sysSU2 (nuC_pos hN) im hl' rm rt sm st qt pm hcR]
        unfold cRight
        split_ifs <;> simp
    · rw [Sys.ncsf_right_ne sysSU2 (nuC_pos hN) im hx rm rt sm st qt pm hcR]
      unfold cRight
      dsimp only
      split_ifs with h
      · exact absurd (congrArg (fun a : Σ k, Σ x, RE k x => a.2.1) h) hx
      · simp
  · rw [Sys.ncsf_right_occ sysSU2 (nuC_pos hN) hcR im it _ _ ho]
    unfold cRight
    dsimp only
    split_ifs with h
    · have h2 : it.1.1 = im.1.1 := congrArg (fun a : Σ k, Σ x, RE k x => a.1) h
      have h1 : it.1.2 ≠ im.1.2 + 1 := fun h1 => ho (Subtype.ext (Prod.ext h2 h1))
      simp only [cfpS_ne fF (a := ⟨it.1.2, yt, st⟩) (b := ⟨im.1.2, ym, sm⟩) h1, mul_zero, Finset.sum_const_zero]
    · simp

/-! ### the coefficient of adding a pair -/

/-- The normalized coefficient of adding an electron to shell `b` (`false`: the first, `true`: the second). -/
noncomputable def cOne (e₁ e₂ : ℕ) (fE : ∀ k x' x, RE (k + 1) x' → RE k x → ℝ)
    (fF : ∀ k x' x, RF (k + 1) x' → RF k x → ℝ)
    {n z₀ z : ℕ} : Bool → Sys.CsfLab Lab RE RF (n + 1) z → Sys.CsfLab Lab RE RF n z₀ → ℝ
  | false => cLeft e₁ fE
  | true => cRight e₂ fF

include hN in
/-- **The coefficient of adding an orbital**, written out. -/
theorem create_orb {fE : ∀ k x' x, RE (k + 1) x' → RE k x → ℝ} {fF : ∀ k x' x, RF (k + 1) x' → RF k x → ℝ}
    (hfE : IsCfpN DE fE) (hfF : IsCfpN DF fF) {n z₀ z x : ℕ} (o : Σ b : Bool, {_j : Fin 1 // Sys.shellOf e₁ e₂ b = x})
    {p : Lab x z₀ z} {c : Matrix (Sys.CsfLab Lab RE RF (n + 1) z) (Sys.CsfLab Lab RE RF n z₀) ℝ}
    (hc : sysSU2.IsCreate ((Sys.orbDecomp (τ := spin) e₁ e₂).b x o) (sysSU2.ncsf N DE DF (nuC_pos hN) n)
      (sysSU2.ncsf N DE DF (nuC_pos hN) (n + 1)) z₀ z p c) (t : Sys.CsfLab Lab RE RF (n + 1) z)
    (m : Sys.CsfLab Lab RE RF n z₀) : c t m = √(nuJ p) * cOne e₁ e₂ fE fF o.1 t m := by
  obtain ⟨b, j, rfl⟩ := o
  obtain rfl := Subsingleton.elim j 0
  cases b
  · have hc' := hc
    erw [Sys.orb_left] at hc'
    exact cLeft_eq hN hfE hc' t m
  · have hc' := hc
    erw [Sys.orb_right] at hc'
    exact cRight_eq hN hfF hc' t m

/-- **The coefficient of adding the pair `a = (x b, y b'; π)`** to the CSF `m` of `n` electrons, giving `t`, written
out: `∑ ĉ(t; j) ĉ(j; m) √((J+1)(J₁+1)/((x+1)(y+1)(J₀+1))) {x y π; J₀ J J₁}` over the CSFs `j` of `n + 1` electrons. -/
noncomputable def pairE (e₁ e₂ : ℕ) (fE : ∀ k x' x, RE (k + 1) x' → RE k x → ℝ)
    (fF : ∀ k x' x, RF (k + 1) x' → RF k x → ℝ) {n z π : ℕ} (a : OrbPair e₁ e₂ π) (t : Sys.CsfLab Lab RE RF (n + 2) z)
    (m : Σ x, Sys.CsfLab Lab RE RF n x) : ℝ :=
  ∑ j : Σ x, Sys.CsfLab Lab RE RF (n + 1) x, ∑ _p' : Lab a.2.2.1 m.1 j.1, ∑ _p : Lab a.1 j.1 z,
    cOne e₁ e₂ fE fF a.2.1.1 t j.2 * cOne e₁ e₂ fE fF a.2.2.2.1.1 j.2 m.2 *
      (√((z : ℝ) + 1) * √((j.1 : ℝ) + 1) / (√((a.1 : ℝ) + 1) * √((a.2.2.1 : ℝ) + 1) * √((m.1 : ℝ) + 1)) *
        sixj a.1 a.2.2.1 π m.1 z j.1)

include hN in
theorem pairHat_eq {fE : ∀ k x' x, RE (k + 1) x' → RE k x → ℝ} {fF : ∀ k x' x, RF (k + 1) x' → RF k x → ℝ}
    (hfE : IsCfpN DE fE) (hfF : IsCfpN DF fF) {n z : ℕ}
    {c₁ : ∀ x, (Σ b : Bool, {_j : Fin 1 // Sys.shellOf e₁ e₂ b = x}) → ∀ z₁, Lab x z₁ z →
      Matrix (Sys.CsfLab Lab RE RF (n + 2) z) (Sys.CsfLab Lab RE RF (n + 1) z₁) ℝ}
    (hc₁ : ∀ x o z₁ p, sysSU2.IsCreate ((Sys.orbDecomp (τ := spin) e₁ e₂).b x o)
      (sysSU2.ncsf N DE DF (nuC_pos hN) (n + 1)) (sysSU2.ncsf N DE DF (nuC_pos hN) (n + 2)) z₁ z p (c₁ x o z₁ p))
    {c₂ : ∀ x, (Σ b : Bool, {_j : Fin 1 // Sys.shellOf e₁ e₂ b = x}) → ∀ z₀ z₁, Lab x z₀ z₁ →
      Matrix (Sys.CsfLab Lab RE RF (n + 1) z₁) (Sys.CsfLab Lab RE RF n z₀) ℝ}
    (hc₂ : ∀ x o z₀ z₁ p, sysSU2.IsCreate ((Sys.orbDecomp (τ := spin) e₁ e₂).b x o)
      (sysSU2.ncsf N DE DF (nuC_pos hN) n) (sysSU2.ncsf N DE DF (nuC_pos hN) (n + 1)) z₀ z₁ p (c₂ x o z₀ z₁ p))
    {π : ℕ} (a : OrbPair e₁ e₂ π) (t : Sys.CsfLab Lab RE RF (n + 2) z) (m : Σ x, Sys.CsfLab Lab RE RF n x) :
    pairHat c₁ c₂ a t m = pairE e₁ e₂ fE fF a t m := by
  unfold pairHat pairE
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p' _ => Finset.sum_congr rfl fun p _ => ?_
  rw [create_orb hN hfE hfF _ (hc₁ _ _ _ _), create_orb hN hfE hfF _ (hc₂ _ _ _ _ _), sqrt_nuJ, sqrt_nuJ]
  have := mu_pos a.1 j.1 p.1
  have := mu_pos a.2.2.1 m.1 p'.1
  have : (0 : ℝ) < √((a.1 : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have : (0 : ℝ) < √((a.2.2.1 : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have : (0 : ℝ) < √((m.1 : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have : (0 : ℝ) < √((j.1 : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  field_simp

/-! ### the element written out -/

/-- **The Coulomb element of two shells written out**: `∑_(i,j) G(i,j) ∑_m (-1)^… (π+1)(J₀+1)(j₃+1)(j₄+1)/(J+1)
Ê_i(t; m) Ê_j(s; m)`, over the pairs of orbitals `i = (b₁ b₂; π)`, `j = (b₃ b₄; π)` and the CSFs `m` of `n` electrons,
with Edmonds' pair element `G(i,j) = ∑ₐ Rₐ ρ₁ₐ(b₁ b₃) ρ₂ₐ(b₂ b₄) (-1)^(j₃+j₂+π) {j₁ j₂ π; j₄ j₃ k}` and the
coefficients `Ê = pairE` of adding a pair. -/
noncomputable def coulombX (e₁ e₂ : ℕ) (fE : ∀ k x' x, RE (k + 1) x' → RE k x → ℝ)
    (fF : ∀ k x' x, RF (k + 1) x' → RF k x → ℝ) {A : Type} [Fintype A] (kk : A → ℕ) (Rt : A → ℝ)
    (ρ₁ ρ₂ : A → Bool → Bool → ℝ) {n z : ℕ} (t s : Sys.CsfLab Lab RE RF (n + 2) z) : ℝ :=
  ∑ i : Σ π, OrbPair e₁ e₂ π, ∑ j : OrbPair e₁ e₂ i.1,
    (∑ a, Rt a * ∑ _p₁ : Lab (kk a) j.1 i.2.1, ∑ _p₂ : Lab (kk a) j.2.2.1 i.2.2.2.1,
      ρ₁ a i.2.2.1.1 j.2.1.1 * ρ₂ a i.2.2.2.2.1.1 j.2.2.2.1.1 *
        ((-1) ^ ((j.1 + i.2.2.2.1 + i.1) / 2) * sixj i.2.1 i.2.2.2.1 i.1 j.2.2.1 j.1 (kk a))) *
    ∑ m : Σ x, Sys.CsfLab Lab RE RF n x, ∑ _q : Lab i.1 m.1 z,
      (-1) ^ ((i.2.1 + i.2.2.2.1 + m.1 + z) / 2 + (j.1 + j.2.2.1 + m.1 + z) / 2) * ((i.1 : ℝ) + 1) *
        ((m.1 : ℝ) + 1) * ((j.1 : ℝ) + 1) * ((j.2.2.1 : ℝ) + 1) / ((z : ℝ) + 1) *
        pairE e₁ e₂ fE fF i.2 t m * pairE e₁ e₂ fE fF j s m

include hN in
/-- **The Coulomb interaction between orthonormal CSFs of two shells `j₁ⁿ¹ j₂ⁿ²`, written out**: only the normalized
cfp `fE`, `fF` of the two shells (`IsCfpN`), Edmonds' reduced elements `ρ`, the radial numbers `R` and 6j symbols
enter. `V = ∑ₐ Rₐ Tₐ·Uₐ` (textbook scalar products; `kk a` is twice the rank and even, i.e. integer rank), any
orthonormal conventions with time reversal. The operator is `twoBody`, the sum over ordered pairs `∑_{i≠j}`: for the
energy `⟨∑_{i<j} 1/r_ij⟩` the `Rₐ` are half the Slater integrals (`twoBody`, `TwoShellCoulomb`). The hypotheses can be
satisfied: orthonormal conventions for all `k` by `Su2Corep.orthonormal_family`, normalized cfp by `exists_cfpN`, the
matrices `N` by `Sys.exists_gram`. -/
theorem coulomb_two_shell_explicit {n : ℕ} (hE : ∀ k, sysSU2.IsGram (co 0) (extForm (bl e₁) k) (DE k) fun _ => 1)
    (hF : ∀ l, sysSU2.IsGram (co 0) (extForm (bl e₂) l) (DF l) fun _ => 1)
    {fE : ∀ k x' x, RE (k + 1) x' → RE k x → ℝ} {fF : ∀ k x' x, RF (k + 1) x' → RF k x → ℝ}
    (hfE : IsCfpN DE fE) (hfF : IsCfpN DF fF)
    {A : Type} [Fintype A] (kk : A → ℕ) (hk : ∀ a, Even (kk a)) (Rt : A → ℝ) (ρ₁ ρ₂ : A → Bool → Bool → ℝ) {z : ℕ}
    (t s : Sys.CsfLab Lab RE RF (n + 2) z) (w : V z) :
    (sysSU2.ncsf N DE DF (nuC_pos hN) (n + 2)).a z t (twoBody n (∑ a, (Rt a : ℂ) •
      dotStd (kk a) (sysSU2.shellT (kk a) (rShell e₁ e₂ (kk a) (ρ₁ a)))
        (sysSU2.shellT (kk a) (rShell e₁ e₂ (kk a) (ρ₂ a))))
        ((sysSU2.ncsf N DE DF (nuC_pos hN) (n + 2)).b z s w)) =
      ((coulombX e₁ e₂ fE fF kk Rt ρ₁ ρ₂ t s : ℝ) : ℂ) • w := by
  choose c₁ hc₁ using fun x o z₁ (p : Lab x z₁ z) => sysSU2.exists_create ((Sys.orbDecomp (τ := spin) e₁ e₂).hb x o)
    (sysSU2.ncsf N DE DF (nuC_pos hN) (n + 1)) (sysSU2.ncsf N DE DF (nuC_pos hN) (n + 2)) z₁ z p
  choose c₂ hc₂ using fun x o z₀ z₁ (p : Lab x z₀ z₁) =>
    sysSU2.exists_create ((Sys.orbDecomp (τ := spin) e₁ e₂).hb x o)
      (sysSU2.ncsf N DE DF (nuC_pos hN) n) (sysSU2.ncsf N DE DF (nuC_pos hN) (n + 1)) z₀ z₁ p
  rw [coulomb_two_shell_edmonds hN hE hF kk hk Rt ρ₁ ρ₂ hc₁ hc₂ t s w]
  simp only [pairHat_eq hN hfE hfF hc₁ hc₂]
  rfl

end RacahGeneral
