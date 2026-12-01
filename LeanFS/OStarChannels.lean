import LeanFS.OStarTwist
import LeanFS.SeniorityConv

/-!
# The channel `E` of `O*`, and the eight channels

* `mem_closure_fd` : a subspace invariant under `C4`, `C3` and `T` is invariant under `O* × Z₄` (in finite dimension
  the inverses come for free).
* `pE` : the span of `x⁴ + y⁴` and `x²y²` in `V 4` (spin `2`). `C4` acts by `diag(-1, 1)`, `C3` by
  `x⁴ + y⁴ ↦ -(x⁴ + y⁴)/2 - 3x²y²`, `x²y² ↦ (x⁴ + y⁴)/4 - x²y²/2`, `T` trivially (`d4_e1`, `r3_e1`, `T_e1`, …).
* `cE` : **the channel `E`**: irreducible (`irr_E`), `D = ℝ` (`endo_E`), dimension `2` (`finrank_pE`), `T² = 1`.
* `ineq_tw`, `ineq_tw'` : for spin `n/2`, `n ≤ 2`, **`ρ` and `χ ⊗ ρ` are inequivalent** (`C4` has an eigenvalue `λ`
  with `-λ` not an eigenvalue).
* `Ch`, `XO`, `τO` : **the eight channels `A₁, A₂, E, T₁, T₂, E₁, E₂, U`** of `O* × Z₄`. `distinct` : irreducible
  and pairwise inequivalent (dimension; `T² = ±1` for `E` against `E₁`, `E₂`; `ineq_tw` for `A₁, A₂`, `E₁, E₂`,
  `T₁, T₂`). `endo_real` : `D = ℝ` for all eight.
-/

open ComplexConjugate MvPolynomial

namespace OStar

open Corep Su2Corep SpinRestrict

/-- **A subspace invariant under `C4`, `C3` and `T` is invariant under `O* × Z₄`.** -/
theorem mem_closure_fd {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (ρ : Cor (antiT (G₀ := Ostar)) E) (p : Submodule ℂ E)
    (h4 : ∀ v ∈ p, ρ.op (d4, 1) v ∈ p) (h3 : ∀ v ∈ p, ρ.op (r3, 1) v ∈ p)
    (hT : ∀ v ∈ p, ρ.op (1, Multiplicative.ofAdd 1) v ∈ p) : ∀ g, ∀ v ∈ p, ρ.op g v ∈ p :=
  inv_of_closure (s := {C4, C3}) ρ p (by
    rintro g (rfl | rfl)
    exacts [h4, h3]) hT

/-! ### The polynomials `x⁴ + y⁴`, `x²y²` -/

/-- `x⁴ + y⁴`. -/
noncomputable def q1 : P := X 0 ^ 4 + X 1 ^ 4
/-- `x²y²`. -/
noncomputable def q2 : P := X 0 ^ 2 * X 1 ^ 2

lemma sub_d4_q1 : sub d4.1.1 q1 = -q1 := by
  apply MvPolynomial.funext
  intro x
  simp only [q1, map_add, map_pow, map_neg, eval_sub0, eval_sub1, eval_X, d4_00, d4_01, d4_10, d4_11]
  linear_combination x 0 ^ 4 * zz4 + x 1 ^ 4 * zz4'

lemma sub_d4_q2 : sub d4.1.1 q2 = q2 := by
  apply MvPolynomial.funext
  intro x
  simp only [q2, map_mul, map_pow, eval_sub0, eval_sub1, eval_X, d4_00, d4_01, d4_10, d4_11]
  linear_combination (x 0 ^ 2 * x 1 ^ 2) * (zz 3 * conj (zz 3) + 1) * zz_conj 3

lemma sub_r3_q1 : sub r3.1.1 q1 = (-1 / 2 : ℂ) • q1 + (-3 : ℂ) • q2 := by
  apply MvPolynomial.funext
  intro x
  simp only [q1, q2, map_add, map_mul, map_pow, smul_eval, eval_sub0, eval_sub1, eval_X, r3_00, r3_01, r3_10,
    r3_11]
  linear_combination (x 0 + x 1) ^ 4 * ca4 + (x 1 - x 0) ^ 4 * cb4

lemma sub_r3_q2 : sub r3.1.1 q2 = (1 / 4 : ℂ) • q1 + (-1 / 2 : ℂ) • q2 := by
  apply MvPolynomial.funext
  intro x
  simp only [q1, q2, map_add, map_mul, map_pow, smul_eval, eval_sub0, eval_sub1, eval_X, r3_00, r3_01, r3_10,
    r3_11]
  linear_combination ((x 0 + x 1) ^ 2 * (x 1 - x 0) ^ 2) * (ca * cb + 1 / 2) * cab

lemma T_q1 : Su2Corep.T q1 = q1 := by
  simp only [q1, map_add, map_pow, T_X0, T_X1]
  ring

lemma T_q2 : Su2Corep.T q2 = q2 := by
  simp only [q2, map_mul, map_pow, T_X0, T_X1]
  ring

/-- `x⁴ + y⁴` and `x²y²` in `V 4`. -/
noncomputable def e1 : V 4 := ⟨q1, (isHomogeneous_X_pow (0 : Fin 2) 4).add (isHomogeneous_X_pow (1 : Fin 2) 4)⟩
noncomputable def e2 : V 4 := ⟨q2, (isHomogeneous_X_pow (0 : Fin 2) 2).mul (isHomogeneous_X_pow (1 : Fin 2) 2)⟩

lemma d4_e1 : (spinH Ostar 4).op (d4, 1) e1 = (-1 : ℂ) • e1 :=
  Subtype.ext ((spinH_lin d4 e1).trans (sub_d4_q1.trans (neg_one_smul ℂ q1).symm))
lemma d4_e2 : (spinH Ostar 4).op (d4, 1) e2 = (1 : ℂ) • e2 :=
  Subtype.ext ((spinH_lin d4 e2).trans (sub_d4_q2.trans (one_smul ℂ q2).symm))
lemma r3_e1 : (spinH Ostar 4).op (r3, 1) e1 = (-1 / 2 : ℂ) • e1 + (-3 : ℂ) • e2 :=
  Subtype.ext ((spinH_lin r3 e1).trans sub_r3_q1)
lemma r3_e2 : (spinH Ostar 4).op (r3, 1) e2 = (1 / 4 : ℂ) • e1 + (-1 / 2 : ℂ) • e2 :=
  Subtype.ext ((spinH_lin r3 e2).trans sub_r3_q2)
lemma T_e1 : (spinH Ostar 4).op (1, Multiplicative.ofAdd 1) e1 = e1 := Subtype.ext (by
  rw [spinH_T, spin_op, act_tr]
  exact T_q1)
lemma T_e2 : (spinH Ostar 4).op (1, Multiplicative.ofAdd 1) e2 = e2 := Subtype.ext (by
  rw [spinH_T, spin_op, act_tr]
  exact T_q2)

lemma e1_ne : e1 ≠ 0 := fun h => by
  have := congrArg (fun v : V 4 => eval ![1, 1] v.1) h
  norm_num [e1, q1] at this

lemma e2_ne : e2 ≠ 0 := fun h => by
  have := congrArg (fun v : V 4 => eval ![1, 1] v.1) h
  norm_num [e2, q2] at this

/-! ### The channel `E` -/

/-- The basis `x⁴ + y⁴`, `x²y²` of `E`. -/
noncomputable def eB : Fin 2 → V 4 := ![e1, e2]

/-- **The space of `E`**: the span of `x⁴ + y⁴` and `x²y²` in spin `2`. -/
noncomputable def pE : Submodule ℂ (V 4) := Submodule.span ℂ (Set.range eB)

lemma e1_mem : e1 ∈ pE := Submodule.subset_span ⟨0, rfl⟩
lemma e2_mem : e2 ∈ pE := Submodule.subset_span ⟨1, rfl⟩

/-- An element of `O* × Z₄` that keeps `e1`, `e2` in `pE` keeps `pE`. -/
lemma inv_pE (g : Ostar × Multiplicative (ZMod 4)) (h1 : (spinH Ostar 4).op g e1 ∈ pE)
    (h2 : (spinH Ostar 4).op g e2 ∈ pE) : ∀ v ∈ pE, (spinH Ostar 4).op g v ∈ pE := by
  intro v hv
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hv
  rw [Fin.sum_univ_two, map_add, (spinH Ostar 4).semilinear, (spinH Ostar 4).semilinear]
  exact pE.add_mem (pE.smul_mem _ h1) (pE.smul_mem _ h2)

/-- **`pE` is invariant under `O* × Z₄`.** -/
theorem pE_inv : ∀ g, ∀ v ∈ pE, (spinH Ostar 4).op g v ∈ pE :=
  mem_closure_fd (spinH Ostar 4) pE
    (inv_pE _ (by rw [d4_e1]; exact pE.smul_mem _ e1_mem) (by rw [d4_e2]; exact pE.smul_mem _ e2_mem))
    (inv_pE _ (by rw [r3_e1]; exact pE.add_mem (pE.smul_mem _ e1_mem) (pE.smul_mem _ e2_mem))
      (by rw [r3_e2]; exact pE.add_mem (pE.smul_mem _ e1_mem) (pE.smul_mem _ e2_mem)))
    (inv_pE _ (by rw [T_e1]; exact e1_mem) (by rw [T_e2]; exact e2_mem))

/-- **The channel `E`.** -/
noncomputable def cE : Cor (antiT (G₀ := Ostar)) pE := subCor (spinH Ostar 4) pE pE_inv

lemma cE_op (g : Ostar × Multiplicative (ZMod 4)) (v : pE) : (cE.op g v).1 = (spinH Ostar 4).op g v.1 := rfl

/-- The components along `x⁴ + y⁴` and `x²y²` (eigenvalues `-1`, `1` of `C4`) stay in a `C4`-invariant subspace. -/
lemma split_pE (q : Submodule ℂ (V 4)) (hq : ∀ v ∈ q, (spinH Ostar 4).op (d4, 1) v ∈ q) (c₁ c₂ : ℂ)
    (h : c₁ • e1 + c₂ • e2 ∈ q) : c₁ • e1 ∈ q ∧ c₂ • e2 ∈ q := by
  have hl : Function.Injective (![-1, 1] : Fin 2 → ℂ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | (norm_num at hij)
  have key := LS.extract q ((spinH Ostar 4).op (d4, 1)) hq (fun t x => map_sum _ x t) hl Finset.univ
    ![c₁ • e1, c₂ • e2] (fun i c => by fin_cases i <;> simp [spinH_smul, d4_e1, d4_e2, smul_smul])
    (by simpa [Fin.sum_univ_two] using h)
  exact ⟨key 0 (Finset.mem_univ _), key 1 (Finset.mem_univ _)⟩

lemma eB_li : LinearIndependent ℂ eB := LinearIndependent.pair_iff.mpr fun s t h => by
  have h0 : ∀ v ∈ (⊥ : Submodule ℂ (V 4)), (spinH Ostar 4).op (d4, 1) v ∈ (⊥ : Submodule ℂ (V 4)) :=
    fun v hv => by rw [(Submodule.mem_bot ℂ).mp hv, map_zero]; exact Submodule.zero_mem _
  obtain ⟨h1, h2⟩ := split_pE ⊥ h0 s t (by rw [h]; exact Submodule.zero_mem _)
  exact ⟨(smul_eq_zero.mp ((Submodule.mem_bot ℂ).mp h1)).resolve_right e1_ne,
    (smul_eq_zero.mp ((Submodule.mem_bot ℂ).mp h2)).resolve_right e2_ne⟩

/-- **`E` has dimension `2`.** -/
theorem finrank_pE : Module.finrank ℂ pE = 2 := by
  rw [pE, finrank_span_eq_card eB_li, Fintype.card_fin]

instance : Nontrivial pE := ⟨⟨⟨e2, e2_mem⟩, 0, fun h => e2_ne (congrArg Subtype.val h)⟩⟩

/-- **`E` is irreducible already on `O*`**: `C4` separates the two lines, `C3` mixes them. -/
theorem irrE_lin (q : Submodule ℂ pE) (hq : ∀ h : Ostar, ∀ v ∈ q, cE.op (h, 1) v ∈ q) : q = ⊥ ∨ q = ⊤ := by
  refine or_iff_not_imp_left.mpr fun hbot => ?_
  set q' := q.map pE.subtype
  have hq' : ∀ h : Ostar, ∀ v ∈ q', (spinH Ostar 4).op (h, 1) v ∈ q' := by
    rintro h _ ⟨u, hu, rfl⟩
    exact ⟨cE.op (h, 1) u, hq h u hu, rfl⟩
  have h12 : e1 ∈ q' → e2 ∈ q' := fun h => by
    have := hq' r3 _ h
    rw [r3_e1] at this
    exact (Submodule.smul_mem_iff q' (by norm_num : (-3 : ℂ) ≠ 0)).mp (split_pE q' (hq' d4) _ _ this).2
  have h21 : e2 ∈ q' → e1 ∈ q' := fun h => by
    have := hq' r3 _ h
    rw [r3_e2] at this
    exact (Submodule.smul_mem_iff q' (by norm_num : (1 / 4 : ℂ) ≠ 0)).mp (split_pE q' (hq' d4) _ _ this).1
  obtain ⟨u, hu, hu0⟩ := q.ne_bot_iff.mp hbot
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp u.2
  rw [Fin.sum_univ_two] at hc
  have hmem : c 0 • e1 + c 1 • e2 ∈ q' := by
    rw [show c 0 • e1 + c 1 • e2 = u.1 from hc]
    exact ⟨u, hu, rfl⟩
  obtain ⟨m1, m2⟩ := split_pE q' (hq' d4) _ _ hmem
  have hboth : e1 ∈ q' ∧ e2 ∈ q' := by
    by_cases h0 : c 0 = 0
    · have h1 : c 1 ≠ 0 := fun h1 => hu0 (Subtype.ext (by
        rw [← hc, h0, h1]
        simp))
      have := (Submodule.smul_mem_iff q' h1).mp m2
      exact ⟨h21 this, this⟩
    · have := (Submodule.smul_mem_iff q' h0).mp m1
      exact ⟨this, h12 this⟩
  rw [eq_top_iff]
  intro w _
  have hw : w.1 ∈ q' := by
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp w.2
    rw [← hd, Fin.sum_univ_two]
    exact q'.add_mem (q'.smul_mem _ hboth.1) (q'.smul_mem _ hboth.2)
  obtain ⟨w', hw', e⟩ := hw
  have : w' = w := Subtype.ext e
  rwa [← this]

theorem irr_E : Irreducible cE := ⟨inferInstance, fun p hp => irrE_lin p fun h => hp (h, 1)⟩

/-- **`D = ℝ` for `E`.** -/
theorem endo_E {f : pE →ₗ[ℂ] pE} (hf : Comm cE cE f) : ∃ x : ℝ, ∀ v, f v = (x : ℂ) • v :=
  endo_real_of_lin irrE_lin hf

/-! ### Inequivalence -/

/-- The eigenvalue `ζⁿ⁻ᵏ ζ̄ᵏ` of `C4` on `xⁿ⁻ᵏ yᵏ`. -/
noncomputable def evd (n : ℕ) (k : Fin (n + 1)) : ℂ := d4.1.1 0 0 ^ (n - k) * d4.1.1 1 1 ^ (k : ℕ)

lemma op_d4 (n : ℕ) (k : Fin (n + 1)) : (spinH Ostar n).op (d4, 1) (mono n k) = evd n k • mono n k :=
  op_diagH d4 k d4_01 d4_10

/-- No nonzero eigenvector of `C4` on `V n` for a value that is not one of its eigenvalues. -/
lemma no_eig {n : ℕ} (hn : n ≤ 3) (μ : ℂ) (hμ : ∀ k, evd n k ≠ μ) (w : V n)
    (hw : (spinH Ostar n).op (d4, 1) w = μ • w) : w = 0 := by
  by_contra hw0
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (mono_span n w)
  obtain ⟨k, hk⟩ : ∃ k, c k ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hw0 (by rw [← hc]; simp [hall])
  have hp : ∀ v ∈ Submodule.span ℂ {w}, (spinH Ostar n).op (d4, 1) v ∈ Submodule.span ℂ {w} := fun v hv => by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [spinH_smul, hw, smul_smul]
    exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
  have hx := LS.extract _ ((spinH Ostar n).op (d4, 1)) hp (fun t x => map_sum _ x t) (hev hn : Function.Injective
    (evd n)) Finset.univ (fun i => c i • mono n i) (fun i c' => by
      rw [smul_smul, spinH_smul, op_d4, smul_smul, smul_smul]
      congr 1
      unfold evd
      ring)
    (by rw [hc]; exact Submodule.mem_span_singleton_self w) k (Finset.mem_univ k)
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hx
  have e := congrArg ((spinH Ostar n).op (d4, 1)) ha
  rw [spinH_smul, hw, spinH_smul, op_d4] at e
  have e2 : (μ - evd n k) • (c k • mono n k) = 0 := by
    linear_combination (norm := module) e - μ • ha
  exact hμ k (sub_eq_zero.mp ((smul_eq_zero.mp e2).resolve_right (smul_ne_zero hk (mono_ne n k)))).symm

/-- For `n ≤ 2`, `C4` has an eigenvalue `λ` on `V n` such that `-λ` is not one. -/
lemma tw_eig {n : ℕ} (hn : n ≤ 2) : ∃ q, ∀ k, evd n k ≠ -evd n q := by
  simp only [evd, d4_00, d4_11]
  have hz : zz 3 ≠ 0 := Complex.exp_ne_zero _
  have hc := zz_conj 3
  have h2 : zz 3 ^ 2 ≠ -1 := fun h => by
    have := zz4
    rw [show zz 3 ^ 4 = (zz 3 ^ 2) ^ 2 by ring, h] at this
    norm_num at this
  have h2' : conj (zz 3) ^ 2 ≠ -1 := fun h => by
    have := zz4'
    rw [show conj (zz 3) ^ 4 = (conj (zz 3) ^ 2) ^ 2 by ring, h] at this
    norm_num at this
  interval_cases n
  · exact ⟨0, fun k => by fin_cases k; norm_num⟩
  · refine ⟨0, fun k => ?_⟩
    fin_cases k
    · intro h
      norm_num at h
      exact hz (by linear_combination h / 2)
    · intro h
      norm_num at h
      exact h2 (by linear_combination (zz 3) * h - hc)
  · refine ⟨1, fun k => ?_⟩
    fin_cases k
    · intro h
      norm_num at h
      exact h2 (by linear_combination h - hc)
    · intro h
      norm_num at h
      have : (1 : ℂ) = -1 := by linear_combination h - 2 * hc
      norm_num at this
    · intro h
      norm_num at h
      exact h2' (by linear_combination h - hc)

/-- **Spin `n/2` and its twist by `χ` are inequivalent**, `n ≤ 2` (`A₁, A₂`; `E₁, E₂`; `T₁, T₂`). -/
theorem ineq_tw {n : ℕ} (hn : n ≤ 2) (f : V n →ₗ[ℂ] V n)
    (hf : Comm (spinH Ostar n) ((spinH Ostar n).twist chiT) f) : ¬ Function.Bijective f := by
  intro hb
  obtain ⟨q, hq⟩ := tw_eig hn
  have h1 := hf (d4, 1) (mono n q)
  rw [op_d4, map_smul, twist_lin, chi_d4, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul] at h1
  have h2 : (spinH Ostar n).op (d4, 1) (f (mono n q)) = (-evd n q) • f (mono n q) := by
    linear_combination (norm := module) h1
  exact mono_ne n q (hb.1 ((no_eig (by omega) _ hq _ h2).trans (map_zero f).symm))

theorem ineq_tw' {n : ℕ} (hn : n ≤ 2) (f : V n →ₗ[ℂ] V n)
    (hf : Comm ((spinH Ostar n).twist chiT) (spinH Ostar n) f) : ¬ Function.Bijective f := by
  intro hb
  obtain ⟨q, hq⟩ := tw_eig hn
  have h1 := hf (d4, 1) (mono n q)
  rw [twist_lin, chi_d4, op_d4, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, map_neg, map_smul] at h1
  have h2 : (spinH Ostar n).op (d4, 1) (f (mono n q)) = (-evd n q) • f (mono n q) := by
    rw [← h1]
    module
  exact mono_ne n q (hb.1 ((no_eig (by omega) _ hq _ h2).trans (map_zero f).symm))

/-- Different values of `T²` exclude an equivalence. -/
lemma ineq_Tsq {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F] [Nontrivial E]
    {ρ : Cor (antiT (G₀ := Ostar)) E} {σ : Cor (antiT (G₀ := Ostar)) F} {s s' : ℂ} (hs : s ≠ s')
    (hρ : ∀ v, ρ.op (1, Multiplicative.ofAdd 1) (ρ.op (1, Multiplicative.ofAdd 1) v) = s • v)
    (hσ : ∀ w, σ.op (1, Multiplicative.ofAdd 1) (σ.op (1, Multiplicative.ofAdd 1) w) = s' • w)
    (f : E →ₗ[ℂ] F) (hf : Comm ρ σ f) : ¬ Function.Bijective f := by
  intro hb
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have h := congrArg f (hρ v)
  rw [hf, hf, hσ, map_smul] at h
  have h0 : (s' - s) • f v = 0 := by rw [sub_smul, h, sub_self]
  rcases smul_eq_zero.mp h0 with h0 | h0
  · exact hs (sub_eq_zero.mp h0).symm
  · exact hv (hb.1 (h0.trans (map_zero f).symm))

lemma Tsq_E (v : pE) : cE.op (1, Multiplicative.ofAdd 1) (cE.op (1, Multiplicative.ofAdd 1) v) = (1 : ℂ) • v :=
  Subtype.ext (by
    rw [cE_op, cE_op, T_sq_O 4 v.1]
    norm_num)

lemma Tsq_spin (n : ℕ) (v : V n) :
    (spinH Ostar n).op (1, Multiplicative.ofAdd 1) ((spinH Ostar n).op (1, Multiplicative.ofAdd 1) v) =
      (-1 : ℂ) ^ n • v := T_sq_O n v

lemma Tsq_tw (n : ℕ) (v : V n) :
    ((spinH Ostar n).twist chiT).op (1, Multiplicative.ofAdd 1)
      (((spinH Ostar n).twist chiT).op (1, Multiplicative.ofAdd 1) v) = (-1 : ℂ) ^ n • v := by
  rw [twist_T, twist_T]
  exact T_sq_O n v

lemma one_ne_neg : (1 : ℂ) ≠ (-1) ^ 1 := by norm_num
lemma neg_ne_one : (-1 : ℂ) ^ 1 ≠ 1 := by norm_num

/-! ### The eight channels -/

/-- **The channels of `O* × Z₄`**: `A₁, A₂, E, T₁, T₂` and the spinors `E₁ = Γ₆, E₂ = Γ₇, U = Γ₈`. -/
inductive Ch | a1 | a2 | e | t1 | t2 | e1 | e2 | u
  deriving DecidableEq

/-- The spaces of the channels. -/
abbrev XO : Ch → Type
  | .a1 => V 0
  | .a2 => V 0
  | .e => pE
  | .t1 => V 2
  | .t2 => V 2
  | .e1 => V 1
  | .e2 => V 1
  | .u => V 3

noncomputable instance instACG : ∀ x, AddCommGroup (XO x)
  | .a1 | .a2 => inferInstanceAs (AddCommGroup (V 0))
  | .e => inferInstanceAs (AddCommGroup pE)
  | .t1 | .t2 => inferInstanceAs (AddCommGroup (V 2))
  | .e1 | .e2 => inferInstanceAs (AddCommGroup (V 1))
  | .u => inferInstanceAs (AddCommGroup (V 3))

noncomputable instance instMod : ∀ x, Module ℂ (XO x)
  | .a1 | .a2 => inferInstanceAs (Module ℂ (V 0))
  | .e => inferInstanceAs (Module ℂ pE)
  | .t1 | .t2 => inferInstanceAs (Module ℂ (V 2))
  | .e1 | .e2 => inferInstanceAs (Module ℂ (V 1))
  | .u => inferInstanceAs (Module ℂ (V 3))

instance instFin : ∀ x, FiniteDimensional ℂ (XO x)
  | .a1 | .a2 => inferInstanceAs (FiniteDimensional ℂ (V 0))
  | .e => inferInstanceAs (FiniteDimensional ℂ pE)
  | .t1 | .t2 => inferInstanceAs (FiniteDimensional ℂ (V 2))
  | .e1 | .e2 => inferInstanceAs (FiniteDimensional ℂ (V 1))
  | .u => inferInstanceAs (FiniteDimensional ℂ (V 3))

/-- **The eight channels.** -/
noncomputable def τO : ∀ x, Cor (antiT (G₀ := Ostar)) (XO x)
  | .a1 => cA1
  | .a2 => cA2
  | .e => cE
  | .t1 => cT1
  | .t2 => cT2
  | .e1 => cE1
  | .e2 => cE2
  | .u => cU

/-- The dimensions `1, 1, 2, 3, 3, 2, 2, 4`. -/
def dimO : Ch → ℕ
  | .a1 | .a2 => 1
  | .e | .e1 | .e2 => 2
  | .t1 | .t2 => 3
  | .u => 4

lemma finrank_XO : ∀ x, Module.finrank ℂ (XO x) = dimO x
  | .a1 | .a2 => finrank_V 0
  | .e => finrank_pE
  | .t1 | .t2 => finrank_V 2
  | .e1 | .e2 => finrank_V 1
  | .u => finrank_V 3

theorem irrO : ∀ x, Irreducible (τO x)
  | .a1 => irr_A1
  | .a2 => irr_A2
  | .e => irr_E
  | .t1 => irr_T1
  | .t2 => irr_T2
  | .e1 => irr_E1
  | .e2 => irr_E2
  | .u => irr_U

/-- **The eight channels are irreducible and pairwise inequivalent.** -/
theorem distinct : Distinct τO := by
  refine ⟨irrO, fun x y hxy f hf hb => ?_⟩
  have hd := (LinearEquiv.ofBijective f hb).finrank_eq
  rw [finrank_XO, finrank_XO] at hd
  cases x <;> cases y <;> first
    | exact hxy rfl
    | exact absurd hd (by decide)
    | exact ineq_tw (by norm_num) f hf hb
    | exact ineq_tw' (by norm_num) f hf hb
    | exact ineq_Tsq one_ne_neg Tsq_E (Tsq_spin 1) f hf hb
    | exact ineq_Tsq one_ne_neg Tsq_E (Tsq_tw 1) f hf hb
    | exact ineq_Tsq neg_ne_one (Tsq_spin 1) Tsq_E f hf hb
    | exact ineq_Tsq neg_ne_one (Tsq_tw 1) Tsq_E f hf hb

/-- **`D = ℝ` for all eight channels.** -/
theorem endo_real : ∀ (x : Ch) {f : XO x →ₗ[ℂ] XO x}, Comm (τO x) (τO x) f → ∃ r : ℝ, ∀ v, f v = (r : ℂ) • v
  | .a1, _, hf => endo_O (by norm_num) hf
  | .a2, _, hf => endo_tw (by norm_num) hf
  | .e, _, hf => endo_E hf
  | .t1, _, hf => endo_O (by norm_num) hf
  | .t2, _, hf => endo_tw (by norm_num) hf
  | .e1, _, hf => endo_O (by norm_num) hf
  | .e2, _, hf => endo_tw (by norm_num) hf
  | .u, _, hf => endo_O (by norm_num) hf

end OStar
