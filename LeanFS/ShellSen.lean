import LeanFS.ShellQS
import LeanFS.HexprNorm

/-!
# Seniority-adapted normalized conventions below half filling (stage 165, F4b-2)

From conventions `DP0`, `DP1` of the states of `0` and `1` electrons and `DPs m` of the primitive states of `m + 2`
electrons (`Prim`), the conventions `senConv n` of all `n ≤ N/2` electrons: `senDecomp` repeated, with the part `L`
divided by `√(2(d + 1)(A - 2d))` (`senC`, `d` the depth, `A = N - 2·seniority`). The labels are
`senLab (m + 2) = RPs m ⊕ senLab m`; `senLab.dep` is the depth and `senLab.up t k` the label `k` steps up the
multiplet of `t`. They satisfy the hypotheses of `ShellQS`:

* `senConv_prim` (H0) : the states of depth `0` are primitive;
* `senConv_b_up` (H1) : **the coupling of `up t k` is `f_k = Lᵏ p / √(P_A(k))` over the coupling `p` of `t`**;
* `senConv_a_up` (H2) : the dual map of `up r₀ k` on `f_k(q₀)` is that of `r₀` on `q₀`;
* `senConv_a_zero` (H3) : the dual map of a label of depth `≠ k` vanishes on `f_k(q')`, `q'` primitive.

So `Sys.cre_same_sen`, `Sys.cre_down_sen` : **in these conventions the quasi-spin factors `√((A - 2k)/A)` and
`√(k + 1)` of `a†` hold with no further hypothesis.** Not done: above half filling (holes), annihilation `ã`.
-/

open TensorProduct exteriorPower

namespace Corep

universe u

/-! ### Labels -/

section Labels

variable {C : Type*} (RP0 RP1 : C → Type u) (RPs : ℕ → C → Type u)

/-- The labels of the seniority conventions: `RE 0 = RP0`, `RE 1 = RP1`, `RE (m + 2) = RPs m ⊕ RE m` (the primitive
states of `m + 2` electrons, and `L` of the states of `m` electrons). -/
def senLab : ℕ → C → Type u
  | 0 => RP0
  | 1 => RP1
  | m + 2 => fun x => RPs m x ⊕ senLab m x

variable {RP0 RP1 RPs}

/-- The depth `k` of a label: the state is `f_k` over a primitive state. -/
def senLab.dep : (n : ℕ) → {x : C} → senLab RP0 RP1 RPs n x → ℕ
  | 0, _, _ => 0
  | 1, _, _ => 0
  | m + 2, _, r => Sum.elim (fun _ => 0) (fun r => senLab.dep m r + 1) r

/-- `k` steps up the multiplet. -/
def senLab.up {m : ℕ} {x : C} (r : senLab RP0 RP1 RPs m x) : (k : ℕ) → senLab RP0 RP1 RPs (m + 2 * k) x
  | 0 => r
  | k + 1 => (Sum.inr (senLab.up r k) : RPs (m + 2 * k) x ⊕ senLab RP0 RP1 RPs (m + 2 * k) x)

lemma senLab.dep_up {m : ℕ} {x : C} (r : senLab RP0 RP1 RPs m x) (k : ℕ) :
    senLab.dep (m + 2 * k) (senLab.up r k) = senLab.dep m r + k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change senLab.dep (m + 2 * k) (senLab.up r k) + 1 = _
    rw [ih]; rfl

/-- The normalization of `L` of a label `r` of `m` electrons at depth `d`: `√(2(d + 1)(A - 2d))`, `A = N - 2(m - 2d)`
four times the quasi-spin. -/
noncomputable def senC (N m : ℕ) (x : C) : RPs m x ⊕ senLab RP0 RP1 RPs m x → ℝ :=
  Sum.elim (fun _ => 1) fun r => Real.sqrt (2 * ((senLab.dep m r : ℝ) + 1) * ((N : ℝ) - 2 * m + 2 * senLab.dep m r))

lemma senC_ne {N m : ℕ} (hm : 2 * m < N) (x : C) (r : RPs m x ⊕ senLab RP0 RP1 RPs m x) : senC N m x r ≠ 0 := by
  rcases r with r | r
  · exact one_ne_zero
  · refine (Real.sqrt_pos.mpr ?_).ne'
    have : (2 * m : ℝ) < N := by exact_mod_cast hm
    have : (0 : ℝ) ≤ senLab.dep m r := Nat.cast_nonneg _
    have : (0 : ℝ) < N - 2 * m + 2 * senLab.dep m r := by linarith
    positivity

lemma senC_up {M k : ℕ} {x : C} (t : senLab RP0 RP1 RPs M x) (ht : senLab.dep M t = 0) :
    senC N (M + 2 * k) x (Sum.inr (senLab.up t k) : RPs (M + 2 * k) x ⊕ senLab RP0 RP1 RPs (M + 2 * k) x) =
      Real.sqrt (2 * ((k : ℝ) + 1) * ((N : ℝ) - 2 * M - 2 * k)) := by
  change Real.sqrt (2 * ((senLab.dep (M + 2 * k) (senLab.up t k) : ℝ) + 1) *
    ((N : ℝ) - 2 * ((M + 2 * k : ℕ) : ℝ) + 2 * senLab.dep (M + 2 * k) (senLab.up t k))) = _
  rw [senLab.dep_up, ht]
  congr 1
  push_cast
  ring

lemma sqrt_lad_ne {N M j : ℕ} (hj : 2 * (j : ℝ) < N - 2 * M) :
    Real.sqrt (2 * ((j : ℝ) + 1) * ((N : ℝ) - 2 * M - 2 * j)) ≠ 0 := by
  have : (0 : ℝ) < N - 2 * M - 2 * j := by linarith
  exact (Real.sqrt_pos.mpr (by positivity)).ne'

variable (RP0 RP1 RPs)
variable [∀ x, Fintype (RP0 x)] [∀ x, Fintype (RP1 x)] [∀ m x, Fintype (RPs m x)]
  [∀ x, DecidableEq (RP0 x)] [∀ x, DecidableEq (RP1 x)] [∀ m x, DecidableEq (RPs m x)]
  [Fintype (Σ x, RP0 x)] [Fintype (Σ x, RP1 x)] [∀ m, Fintype (Σ x, RPs m x)]

instance senLab.fintype : ∀ n x, Fintype (senLab RP0 RP1 RPs n x)
  | 0, x => inferInstanceAs (Fintype (RP0 x))
  | 1, x => inferInstanceAs (Fintype (RP1 x))
  | m + 2, x => by haveI := senLab.fintype m x; exact (inferInstance : Fintype (RPs m x ⊕ senLab RP0 RP1 RPs m x))

instance senLab.decEq : ∀ n x, DecidableEq (senLab RP0 RP1 RPs n x)
  | 0, x => inferInstanceAs (DecidableEq (RP0 x))
  | 1, x => inferInstanceAs (DecidableEq (RP1 x))
  | m + 2, x => by
    haveI := senLab.decEq m x; exact (inferInstance : DecidableEq (RPs m x ⊕ senLab RP0 RP1 RPs m x))

instance senLab.fintypeSigma : ∀ n, Fintype (Σ x, senLab RP0 RP1 RPs n x)
  | 0 => inferInstanceAs (Fintype (Σ x, RP0 x))
  | 1 => inferInstanceAs (Fintype (Σ x, RP1 x))
  | m + 2 => by
    haveI := senLab.fintypeSigma m; exact (inferInstance : Fintype (Σ x, RPs m x ⊕ senLab RP0 RP1 RPs m x))

end Labels

/-- States of different degrees are independent. -/
lemma ext_deg_zero {E : Type*} [AddCommGroup E] [Module ℂ E] {i j : ℕ} (hij : i ≠ j) {x : ExteriorAlgebra ℂ E}
    (hi : x ∈ ⋀[ℂ]^i E) (hj : x ∈ ⋀[ℂ]^j E) : x = 0 :=
  Submodule.disjoint_def.mp ((DirectSum.Decomposition.isInternal (fun i : ℕ => ⋀[ℂ]^i E)).submodule_iSupIndep
    |>.pairwiseDisjoint hij) x hi hj

/-! ### The conventions -/

section Conv

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] {β : Bil E} {N : ℕ}
  (e : Module.Basis (Fin N) ℂ E) (bs : Fin N → E)
  (hβ : ∀ u w, β w u = -β u w) (hn : Nondeg β) (hd : ∀ i j, β (bs i) (e j) = if i = j then 1 else 0)
variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} {X : C → Type*}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {hg : IsGrading anti} {ρ : Cor anti E} (hinv : Inv ρ β)
variable {RP0 RP1 : C → Type u} {RPs : ℕ → C → Type u}
  [∀ x, Fintype (RP0 x)] [∀ x, Fintype (RP1 x)] [∀ m x, Fintype (RPs m x)]
  [∀ x, DecidableEq (RP0 x)] [∀ x, DecidableEq (RP1 x)] [∀ m x, DecidableEq (RPs m x)]
  [Fintype (Σ x, RP0 x)] [Fintype (Σ x, RP1 x)] [∀ m, Fintype (Σ x, RPs m x)]
variable (DP0 : Decomp (extCor hg ρ 0) τ RP0) (DP1 : Decomp (extCor hg ρ 1) τ RP1)
  (DPs : ∀ m, Decomp (subCor (extCor hg ρ (m + 2)) _ (prim_inv e bs hβ hn hd hinv (m := m))) τ (RPs m))

/-- **The seniority-adapted normalized conventions** of `n ≤ N/2` electrons: `senDecomp` of the primitive conventions
and of the conventions of `n - 2` electrons, with `L` normalized by `senC`. -/
noncomputable def senConv : ∀ n, 2 * n ≤ N → Decomp (extCor hg ρ n) τ (senLab RP0 RP1 RPs n)
  | 0, _ => DP0
  | 1, _ => DP1
  | m + 2, h => (senDecomp e bs hβ hn hd hinv (by omega : 2 * m < N) (DPs m) (senConv m (by omega))).scale
      (senC N m) (senC_ne (by omega))

set_option hygiene false in
local notation "DE" => senConv e bs hβ hn hd hinv DP0 DP1 DPs

lemma senConv_a_inl {m : ℕ} (h : 2 * (m + 2) ≤ N) {x : C} (t : RPs m x) (q : ⋀[ℂ]^(m + 2) E) :
    (DE (m + 2) h).a x (Sum.inl t : RPs m x ⊕ senLab RP0 RP1 RPs m x) q =
      (DPs m).a x t (p₀ e bs hβ hn hd (by omega : 2 * m < N) q) := by
  rw [senConv, Decomp.scale_a, LinearMap.smul_apply]
  change ((1 : ℝ) : ℂ) • _ = _
  rw [Complex.ofReal_one, one_smul]; rfl

lemma senConv_a_inr {m : ℕ} (h : 2 * (m + 2) ≤ N) {x : C} (r : senLab RP0 RP1 RPs m x) (q : ⋀[ℂ]^(m + 2) E) :
    (DE (m + 2) h).a x (Sum.inr r : RPs m x ⊕ senLab RP0 RP1 RPs m x) q =
      ((senC N m x (Sum.inr r) : ℝ) : ℂ) • (DE m (by omega)).a x r (p₁ e bs hβ hn hd (by omega : 2 * m < N) q) := by
  rw [senConv, Decomp.scale_a, LinearMap.smul_apply]; rfl

lemma senConv_b_inl {m : ℕ} (h : 2 * (m + 2) ≤ N) {x : C} (t : RPs m x) (v : X x) :
    ((DE (m + 2) h).b x (Sum.inl t : RPs m x ⊕ senLab RP0 RP1 RPs m x) v : ExteriorAlgebra ℂ E) =
      (((DPs m).b x t v : ⋀[ℂ]^(m + 2) E) : ExteriorAlgebra ℂ E) := by
  rw [senConv, Decomp.scale_b, LinearMap.smul_apply, Submodule.coe_smul]
  change (((1 : ℝ)⁻¹ : ℝ) : ℂ) • _ = _
  rw [inv_one, Complex.ofReal_one, one_smul]; rfl

lemma senConv_b_inr {m : ℕ} (h : 2 * (m + 2) ≤ N) {x : C} (r : senLab RP0 RP1 RPs m x) (v : X x) :
    ((DE (m + 2) h).b x (Sum.inr r : RPs m x ⊕ senLab RP0 RP1 RPs m x) v : ExteriorAlgebra ℂ E) =
      (((senC N m x (Sum.inr r))⁻¹ : ℝ) : ℂ) • Lp e bs ((DE m (by omega)).b x r v) := by
  rw [senConv, Decomp.scale_b, LinearMap.smul_apply, Submodule.coe_smul, ← Lsub_coe]; rfl

omit [FiniteDimensional ℂ E] in
/-- `f_{j+1} = L (f_j / √(2(j + 1)(A - 2j)))`. -/
lemma fst_succ_L {M j : ℕ} {q' : ExteriorAlgebra ℂ E} (hq' : q' ∈ ⋀[ℂ]^M E) (hj : 2 * (j : ℝ) < N - 2 * M)
    (q : ⋀[ℂ]^(M + 2 * j + 2) E) (hq : (q : ExteriorAlgebra ℂ E) = fst e bs (N - 2 * M) (j + 1) q') :
    q = Lsub e bs (M + 2 * j) ((((Real.sqrt (2 * ((j : ℝ) + 1) * ((N : ℝ) - 2 * M - 2 * j)))⁻¹ : ℝ) : ℂ) •
      ⟨_, fst_mem e bs hq' (N - 2 * M) j⟩) := by
  refine Subtype.ext ?_
  rw [Lsub_coe, hq, Submodule.coe_smul, ← LpL_apply, map_smul, LpL_apply, Lp_fst e bs _ j hj, smul_smul,
    ← Complex.ofReal_mul, inv_mul_cancel₀ (sqrt_lad_ne hj), Complex.ofReal_one, one_smul]

lemma p₀_Lsub {m : ℕ} (hm : 2 * m < N) (z : ⋀[ℂ]^m E) : p₀ e bs hβ hn hd hm (Lsub e bs m z) = 0 :=
  Subtype.ext (by simp [p₀, p₁_L])

lemma p₁_prim {m : ℕ} (hm : 2 * m < N) (q : ⋀[ℂ]^(m + 2) E) (hq : Λp e bs β q = 0) :
    p₁ e bs hβ hn hd hm q = 0 := by
  apply (T_bij e bs hβ hn hd hm).1
  rw [LinearMap.comp_apply, T_p₁, map_zero]
  exact Subtype.ext (by rw [Λsub_coe, hq, ZeroMemClass.coe_zero])

/-- **H0**: the states of depth `0` are primitive. -/
theorem senConv_prim : ∀ {n : ℕ} (h : 2 * n ≤ N) {x : C} (t : senLab RP0 RP1 RPs n x), senLab.dep n t = 0 →
    ∀ v, Λp e bs β ((DE n h).b x t v) = 0
  | 0, _, _, _, _, v => (Λp_mem e bs ((DE 0 _).b _ _ v).2).2 (by omega)
  | 1, _, _, _, _, v => (Λp_mem e bs ((DE 1 _).b _ _ v).2).2 (by omega)
  | m + 2, h, x, t, ht, v => by
    rcases t with t | t
    · rw [senConv_b_inl, ← Λsub_coe, LinearMap.mem_ker.mp ((DPs m).b x t v).2, ZeroMemClass.coe_zero]
    · exact absurd ht (Nat.succ_ne_zero _)

/-- **H1**: the state `up t k` over a primitive label `t` of `M` electrons is the normalized multiplet state
`f_k = Lᵏ p / √(P_A(k))`, `A = N - 2M`. -/
theorem senConv_b_up {M : ℕ} (hM : 2 * M ≤ N) {x : C} (t : senLab RP0 RP1 RPs M x) (ht : senLab.dep M t = 0)
    (v : X x) : ∀ (k : ℕ) (h : 2 * (M + 2 * k) ≤ N),
      ((DE (M + 2 * k) h).b x (senLab.up t k) v : ExteriorAlgebra ℂ E) = fst e bs (N - 2 * M) k ((DE M hM).b x t v)
  | 0, _ => (fst_zero e bs _ _).symm
  | k + 1, h => by
    have ih := senConv_b_up hM t ht v k (by omega)
    have hj : 2 * (k : ℝ) < N - 2 * M := by
      have : (2 * (M + 2 * (k + 1)) : ℝ) ≤ N := by exact_mod_cast h
      linarith
    change ((DE (M + 2 * k + 2) h).b x (Sum.inr (senLab.up t k) : RPs (M + 2 * k) x ⊕ _) v :
      ExteriorAlgebra ℂ E) = _
    rw [senConv_b_inr, ih, Lp_fst e bs _ k hj, smul_smul, senC_up t ht, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (sqrt_lad_ne hj), Complex.ofReal_one, one_smul]

/-- **H2**: the dual map of `up r₀ k` reads the primitive part of `f_k(q₀)`. -/
theorem senConv_a_up {M : ℕ} (hM : 2 * M ≤ N) {x : C} (r₀ : senLab RP0 RP1 RPs M x) (hr : senLab.dep M r₀ = 0)
    (q₀ : ⋀[ℂ]^M E) : ∀ (k : ℕ) (h : 2 * (M + 2 * k) ≤ N) (q : ⋀[ℂ]^(M + 2 * k) E),
      (q : ExteriorAlgebra ℂ E) = fst e bs (N - 2 * M) k q₀ → (DE (M + 2 * k) h).a x (senLab.up r₀ k) q =
        (DE M hM).a x r₀ q₀
  | 0, _, q, hq => congrArg _ (Subtype.ext (hq.trans (fst_zero e bs _ _)))
  | k + 1, h, q, hq => by
    have ih := senConv_a_up hM r₀ hr q₀ k (by omega)
    have hj : 2 * (k : ℝ) < N - 2 * M := by
      have : (2 * (M + 2 * (k + 1)) : ℝ) ≤ N := by exact_mod_cast h
      linarith
    change (DE (M + 2 * k + 2) h).a x (Sum.inr (senLab.up r₀ k) : RPs (M + 2 * k) x ⊕ _) q = _
    rw [senConv_a_inr, fst_succ_L e bs q₀.2 hj q hq, p₁_L, map_smul, ih ⟨_, fst_mem e bs q₀.2 _ k⟩ rfl,
      smul_smul, senC_up r₀ hr, ← Complex.ofReal_mul, mul_inv_cancel₀ (sqrt_lad_ne hj), Complex.ofReal_one,
      one_smul]

/-- **H3**: the dual map of a label of depth `≠ k` vanishes on `f_k(q')`, `q'` primitive. -/
theorem senConv_a_zero {M' : ℕ} {q' : ExteriorAlgebra ℂ E} (hq' : q' ∈ ⋀[ℂ]^M' E) (hΛ : Λp e bs β q' = 0) :
    ∀ (n : ℕ) (h : 2 * n ≤ N) {x : C} (r : senLab RP0 RP1 RPs n x) (k : ℕ), n = M' + 2 * k →
      senLab.dep n r ≠ k → ∀ q : ⋀[ℂ]^n E, (q : ExteriorAlgebra ℂ E) = fst e bs (N - 2 * M') k q' →
        (DE n h).a x r q = 0
  | 0, _, _, _, k, hk, hr, _, _ => by
    have : (0 : ℕ) ≠ k := hr
    omega
  | 1, _, _, _, k, hk, hr, _, _ => by
    have : (0 : ℕ) ≠ k := hr
    omega
  | m + 2, h, x, r, k, hk, hr, q, hq => by
    have ih := fun (r : senLab RP0 RP1 RPs m x) => senConv_a_zero hq' hΛ m (by omega) r
    rcases r with t | r
    · have hr' : (0 : ℕ) ≠ k := hr
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      obtain rfl : m = M' + 2 * j := by omega
      have hj : 2 * (j : ℝ) < N - 2 * M' := by
        have : (2 * (M' + 2 * j + 2) : ℝ) ≤ N := by exact_mod_cast h
        linarith
      rw [senConv_a_inl, fst_succ_L e bs hq' hj q hq, p₀_Lsub, map_zero]
    · have hr' : senLab.dep m r + 1 ≠ k := hr
      rcases k with _ | j
      · rw [senConv_a_inr, p₁_prim e bs hβ hn hd _ q (by rw [hq, fst_zero, hΛ]), map_zero, smul_zero]
      · obtain rfl : m = M' + 2 * j := by omega
        have hj : 2 * (j : ℝ) < N - 2 * M' := by
          have : (2 * (M' + 2 * j + 2) : ℝ) ≤ N := by exact_mod_cast h
          linarith
        rw [senConv_a_inr, fst_succ_L e bs hq' hj q hq, p₁_L, map_smul,
          ih r j rfl (by omega) ⟨_, fst_mem e bs hq' _ j⟩ rfl, smul_zero, smul_zero]

end Conv

end Corep

namespace Sys

open Corep

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] {β : Bil E} {N : ℕ}
  (e : Module.Basis (Fin N) ℂ E) (bs : Fin N → E)
  (hβ : ∀ u w, β w u = -β u w) (hn : Nondeg β) (hd : ∀ i j, β (bs i) (e j) = if i = j then 1 else 0)
variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} {X : C → Type*}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {hg : IsGrading anti} {ρ : Cor anti E} (hinv : Inv ρ β)
variable {RP0 RP1 : C → Type u} {RPs : ℕ → C → Type u}
  [∀ x, Fintype (RP0 x)] [∀ x, Fintype (RP1 x)] [∀ m x, Fintype (RPs m x)]
  [∀ x, DecidableEq (RP0 x)] [∀ x, DecidableEq (RP1 x)] [∀ m x, DecidableEq (RPs m x)]
  [Fintype (Σ x, RP0 x)] [Fintype (Σ x, RP1 x)] [∀ m, Fintype (Σ x, RPs m x)]
variable (DP0 : Decomp (extCor hg ρ 0) τ RP0) (DP1 : Decomp (extCor hg ρ 1) τ RP1)
  (DPs : ∀ m, Decomp (subCor (extCor hg ρ (m + 2)) _ (prim_inv e bs hβ hn hd hinv (m := m))) τ (RPs m))

set_option hygiene false in
local notation "DE" => senConv e bs hβ hn hd hinv DP0 DP1 DPs

/-- H3 in the form of `cre_same`: `f_{k+1}` over a primitive state of `m - 1` electrons. -/
lemma senConv_a_low {m k : ℕ} (h : 2 * (m + 1 + 2 * k) ≤ N) {g : C} (r : senLab RP0 RP1 RPs (m + 1 + 2 * k) g)
    (hr : senLab.dep _ r ≠ k + 1) (q : ⋀[ℂ]^(m + 1 + 2 * k) E) (q' : ExteriorAlgebra ℂ E)
    (hq' : q' ∈ ⋀[ℂ]^(m - 1) E) (hΛ : Λp e bs β q' = 0)
    (hq : (q : ExteriorAlgebra ℂ E) = fst e bs ((N : ℝ) - 2 * m + 2) (k + 1) q') : (DE _ h).a g r q = 0 := by
  rcases m with _ | m
  · have h0 : (q : ExteriorAlgebra ℂ E) = 0 := ext_deg_zero (by omega) q.2
      (hq ▸ fst_mem e bs hq' ((N : ℝ) - 2 * ((0 : ℕ) : ℝ) + 2) (k + 1))
    rw [show q = 0 from Subtype.ext h0, map_zero]
  · refine senConv_a_zero e bs hβ hn hd hinv DP0 DP1 DPs (M' := m) hq' hΛ _ h r (k + 1) (by omega) hr q
      (hq.trans ?_)
    congr 1
    push_cast
    ring

variable {a : C} {φ : X a →ₗ[ℂ] E} {A : Blk (X a) E}
  (hcre : ∀ n u (x : ⋀[ℂ]^n E), (A n (n + 1) (u ⊗ₜ x) : ExteriorAlgebra ℂ E) = ExteriorAlgebra.ι ℂ (φ u) * x)
variable [DecidableEq C] {L : C → C → C → Type*} [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)]
variable [∀ x y, Fintype (Σ z, L x y z)] (S : Sys τ L)
variable (hA : ∀ k k', Comm ((τ a).tprod (extCor hg ρ k)) (extCor hg ρ k') (A k k'))

include hcre in
/-- **Seniority up in the seniority conventions**: the reduced element of `a†` from `(m, k)` to `(m + 1, k)` is
`√((A - 2k)/A)` times that from `m` to `m + 1` electrons, `A = N - 2m`, with no further hypothesis. -/
theorem cre_same_sen {m k : ℕ} (h : 2 * (m + 1 + 2 * k) ≤ N) {f g : C} (t₀ : senLab RP0 RP1 RPs m f)
    (ht : senLab.dep m t₀ = 0) (r₀ : senLab RP0 RP1 RPs (m + 1) g) (hr : senLab.dep (m + 1) r₀ = 0)
    (ta : L a f g) (w : X g) :
    (rmat ((DE (m + 2 * k) (by omega)).rtree S.distinct fun x => S.coup a x) (DE (m + 1 + 2 * k) h)
      ⟨A (m + 2 * k) (m + 1 + 2 * k), hA _ _⟩ g (senLab.up r₀ k) ⟨f, senLab.up t₀ k, ta⟩).1 w =
      ((Real.sqrt (((N : ℝ) - 2 * m - 2 * k) / (N - 2 * m)) : ℝ) : ℂ) •
        (rmat ((DE m (by omega)).rtree S.distinct fun x => S.coup a x) (DE (m + 1) (by omega))
          ⟨A m (m + 1), hA _ _⟩ g r₀ ⟨f, t₀, ta⟩).1 w := by
  have hk : 2 * (k : ℝ) < N - 2 * m := by
    have : (2 * (m + 1 + 2 * k) : ℝ) ≤ N := by exact_mod_cast h
    linarith
  refine S.cre_same e bs hβ hn hd hcre hA rfl (by omega) _ rfl hk
    (fun v => senConv_prim e bs hβ hn hd hinv DP0 DP1 DPs _ t₀ ht v)
    (fun v => senConv_b_up e bs hβ hn hd hinv DP0 DP1 DPs _ t₀ ht v k _)
    (fun q q₀ _ hq => senConv_a_up e bs hβ hn hd hinv DP0 DP1 DPs _ r₀ hr q₀ k h q (hq.trans ?_))
    (fun q q' hq' hΛ hq => senConv_a_low e bs hβ hn hd hinv DP0 DP1 DPs h _ (by rw [senLab.dep_up, hr]; omega)
      q q' hq' hΛ hq)
    (fun q q' hq' hΛ hq => senConv_a_low e bs hβ hn hd hinv DP0 DP1 DPs (k := 0) _ r₀ (by simp [hr])
      q q' hq' hΛ hq) ta w
  congr 1
  push_cast
  ring

include hcre in
/-- **Seniority down in the seniority conventions**: the reduced element of `a†` from `(m + 1, k)` to
`(m, k + 1)` is `√(k + 1)` times that from `(m + 1, 0)` to `(m, 1)`, with no further hypothesis. -/
theorem cre_down_sen {m k : ℕ} (h : 2 * (m + 2 * (k + 1)) ≤ N) {f g : C} (t₀ : senLab RP0 RP1 RPs (m + 1) f)
    (ht : senLab.dep (m + 1) t₀ = 0) (r₀ : senLab RP0 RP1 RPs m g) (hr : senLab.dep m r₀ = 0)
    (ta : L a f g) (w : X g) :
    (rmat ((DE (m + 1 + 2 * k) (by omega)).rtree S.distinct fun x => S.coup a x) (DE (m + 2 * (k + 1)) h)
      ⟨A (m + 1 + 2 * k) (m + 2 * (k + 1)), hA _ _⟩ g (senLab.up r₀ (k + 1)) ⟨f, senLab.up t₀ k, ta⟩).1 w =
      ((Real.sqrt ((k : ℝ) + 1) : ℝ) : ℂ) •
        (rmat ((DE (m + 1) (by omega)).rtree S.distinct fun x => S.coup a x) (DE (m + 2 * 1) (by omega))
          ⟨A (m + 1) (m + 2 * 1), hA _ _⟩ g (senLab.up r₀ 1) ⟨f, t₀, ta⟩).1 w := by
  have hk : 2 * (k : ℝ) < N - 2 * ((m + 1 : ℕ) : ℝ) := by
    have : (2 * (m + 2 * (k + 1)) : ℝ) ≤ N := by exact_mod_cast h
    push_cast
    linarith
  have e2 : (N : ℝ) - 2 * ((m + 1 : ℕ) : ℝ) + 2 = N - 2 * m := by push_cast; ring
  have e3 : (N : ℝ) - 2 * ((m + 1 : ℕ) : ℝ) - 2 = N - 2 * ((m + 1 + 1 : ℕ) : ℝ) := by push_cast; ring
  refine S.cre_down e bs hβ hn hd hcre hA rfl (by omega) _ rfl hk
    (fun v => senConv_prim e bs hβ hn hd hinv DP0 DP1 DPs _ t₀ ht v)
    (fun v => senConv_b_up e bs hβ hn hd hinv DP0 DP1 DPs _ t₀ ht v k _)
    (fun q q₁ q' hq' _ hq hq₁ =>
      (senConv_a_up e bs hβ hn hd hinv DP0 DP1 DPs (by omega) r₀ hr ⟨q', hq'⟩ (k + 1) h q (by rw [hq, e2])).trans
        (senConv_a_up e bs hβ hn hd hinv DP0 DP1 DPs (by omega) r₀ hr ⟨q', hq'⟩ 1 (by omega) q₁
          (by rw [hq₁, e2])).symm)
    (fun q q₀ hΛ hq => senConv_a_zero e bs hβ hn hd hinv DP0 DP1 DPs q₀.2 hΛ _ h _ k (by omega)
      (by rw [senLab.dep_up, hr]; omega) q (by rw [hq, e3]))
    (fun q hΛ => senConv_a_zero e bs hβ hn hd hinv DP0 DP1 DPs q.2 hΛ _ (by omega) _ 0 rfl
      (by change senLab.dep (m + 2 * 1) (senLab.up r₀ 1) ≠ 0; rw [senLab.dep_up, hr]; omega) q
      (fst_zero e bs _ _).symm) ta w

end Sys
