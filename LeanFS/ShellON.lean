import LeanFS.ShellSen
import LeanFS.GramON
import LeanFS.HermPos

/-!
# A degenerate shell as one orbital: creation, and orthonormal seniority conventions (stage 166, G)

* `creBlk`, `creBlk_coe`, `comm_creBlk` : **creation in a shell** `E` from the channel `X a` through an intertwiner
  `φ : X a → E`, as blocks between exterior powers that commute with the group; it is the `A` of `ShellQS`, so
  `Sys.cre_same_shell`, `Sys.cre_down_shell` give the quasi-spin factors of `a†_(φ u)` in `senConv`.
* `extForm_anti` : `extForm β n y x = (-1)ⁿ extForm β n x y` for antisymmetric `β`.
* `senQ`, `senConv_ΛL` : **`Λ L b_r = -c² b_r`** on the couplings of `senConv`, `c² = 2(d + 1)(A - 2d)`.
* **`senConv_on`** : if the conventions of `0`, `1` electrons and of the primitive states are orthonormal (bilinear
  Gram matrices `1`), so are all `senConv n` (`L` normalized by `c` is an isometry; `L` is orthogonal to primitive).
* `exists_gramOne`, `exists_gramOne_sub` : orthonormal gauges for `γ(x, y) = H(t x, y)`, `H` positive invariant, also
  on an invariant subspace.
* **`exists_senConv_on`** : for a shell with an orthonormal basis of a positive form and `β = β_t`, **orthonormal
  seniority conventions exist** for all `n ≤ N/2`.
-/

open TensorProduct exteriorPower
open Su2Corep (create_coe)

namespace Corep

universe u

/-! ### Creation in a shell -/

section Blk

variable {G : Type*} [Group G] {anti : G → Bool} {E Y : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup Y]
  [Module ℂ Y] {hg : IsGrading anti} {ρ : Cor anti E} {υ : Cor anti Y}

/-- **Creation in a shell** `E` from an index space `Y` through `φ : Y → E`: `u ⊗ x ↦ a†_(φ u) x`. -/
noncomputable def creBlk (φ : Y →ₗ[ℂ] E) : Blk Y E := fun k k' => cBlk E k k' ∘ₗ φ.rTensor (⋀[ℂ]^k E)

lemma creBlk_coe (φ : Y →ₗ[ℂ] E) (n : ℕ) (u : Y) (x : ⋀[ℂ]^n E) :
    (creBlk φ n (n + 1) (u ⊗ₜ x) : ExteriorAlgebra ℂ E) = ExteriorAlgebra.ι ℂ (φ u) * x := by
  rw [creBlk, LinearMap.comp_apply, LinearMap.rTensor_tmul, cBlk_succ, create_coe]

lemma comm_cBlk (k k' : ℕ) : Comm (ρ.tprod (extCor hg ρ k)) (extCor hg ρ k') (cBlk E k k') := by
  unfold cBlk
  split_ifs with h
  · subst h; exact comm_create k
  · exact fun g v => by simp

lemma comm_creBlk {φ : Y →ₗ[ℂ] E} (hφ : Comm υ ρ φ) (k k' : ℕ) :
    Comm (υ.tprod (extCor hg ρ k)) (extCor hg ρ k') (creBlk φ k k') :=
  Comm.comp (comm_cBlk k k') (comm_rTensor _ hφ)

end Blk

/-! ### The form of `n` electrons -/

/-- **`extForm β n y x = (-1)ⁿ extForm β n x y`** for antisymmetric `β`. -/
lemma extForm_anti {E : Type*} [AddCommGroup E] [Module ℂ E] {β : Bil E} (hβ : ∀ u w, β w u = -β u w) (n : ℕ)
    (x y : ⋀[ℂ]^n E) : extForm β n y x = (-1) ^ n * extForm β n x y := by
  refine det_induction₂ (P := fun x y => extForm β n y x = (-1) ^ n * extForm β n x y) (fun v w => ?_)
    (fun x y z hx hy => by simp only [map_add, LinearMap.add_apply, hx, hy, mul_add])
    (fun a x z hx => by simp only [map_smul, LinearMap.smul_apply, hx, smul_eq_mul]; ring)
    (fun x y z hx hy => by simp only [map_add, LinearMap.add_apply, hx, hy, mul_add])
    (fun a x z hx => by simp only [map_smul, LinearMap.smul_apply, hx, smul_eq_mul]; ring) x y
  have e : (Matrix.of fun i j => β (w i) (v j)) = -(Matrix.of fun i j => β (v i) (w j)).transpose := by
    ext i j
    simp only [Matrix.of_apply, Matrix.neg_apply, Matrix.transpose_apply]
    exact hβ _ _
  rw [extForm_det, extForm_det, e, Matrix.det_neg, Matrix.det_transpose, Fintype.card_fin]

/-! ### Orthonormal seniority conventions -/

section ON

variable {C : Type*} {RP0 RP1 : C → Type u} {RPs : ℕ → C → Type u}

/-- `c² = 2(d + 1)(A - 2d)` of a label of `n` electrons at depth `d`, `A = N - 2(n - 2d)`: `Λ L` is `-c²` on it. -/
noncomputable def senQ (N n : ℕ) {x : C} (r : senLab RP0 RP1 RPs n x) : ℝ :=
  2 * ((senLab.dep n r : ℝ) + 1) * ((N : ℝ) - 2 * n + 2 * senLab.dep n r)

lemma senQ_pos {N n : ℕ} (hn : 2 * n < N) {x : C} (r : senLab RP0 RP1 RPs n x) : 0 < senQ N n r := by
  have : (2 * n : ℝ) < N := by exact_mod_cast hn
  have : (0 : ℝ) ≤ senLab.dep n r := Nat.cast_nonneg _
  have : (0 : ℝ) < N - 2 * n + 2 * senLab.dep n r := by linarith
  unfold senQ
  positivity

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] {β : Bil E} {N : ℕ}
  (e : Module.Basis (Fin N) ℂ E) (bs : Fin N → E)
  (hβ : ∀ u w, β w u = -β u w) (hn : Nondeg β) (hd : ∀ i j, β (bs i) (e j) = if i = j then 1 else 0)
variable {G : Type*} [Group G] {anti : G → Bool} {X : C → Type*}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {hg : IsGrading anti} {ρ : Cor anti E} (hinv : Inv ρ β)
variable [∀ x, Fintype (RP0 x)] [∀ x, Fintype (RP1 x)] [∀ m x, Fintype (RPs m x)]
  [∀ x, DecidableEq (RP0 x)] [∀ x, DecidableEq (RP1 x)] [∀ m x, DecidableEq (RPs m x)]
  [Fintype (Σ x, RP0 x)] [Fintype (Σ x, RP1 x)] [∀ m, Fintype (Σ x, RPs m x)]
variable (DP0 : Decomp (extCor hg ρ 0) τ RP0) (DP1 : Decomp (extCor hg ρ 1) τ RP1)
  (DPs : ∀ m, Decomp (subCor (extCor hg ρ (m + 2)) _ (prim_inv e bs hβ hn hd hinv (m := m))) τ (RPs m))

set_option hygiene false in
local notation "DE" => senConv e bs hβ hn hd hinv DP0 DP1 DPs

omit [FiniteDimensional ℂ E] in
include hβ hn hd in
lemma ΛL_prim {n : ℕ} {y : ExteriorAlgebra ℂ E} (hy : y ∈ ⋀[ℂ]^n E) (hΛ : Λp e bs β y = 0) :
    Λp e bs β (Lp e bs y) = -((2 * ((N : ℝ) - 2 * n) : ℝ) : ℂ) • y := by
  rw [quasispin' e bs hβ hn hd hy, hΛ, ← LpL_apply, map_zero, zero_add]
  congr 1
  push_cast
  ring

/-- **`Λ L = -c²`** on the couplings of the seniority conventions. -/
theorem senConv_ΛL : ∀ {n : ℕ} (h : 2 * n ≤ N) {x : C} (r : senLab RP0 RP1 RPs n x) (v : X x),
    Λp e bs β (Lp e bs ((DE n h).b x r v)) = -((senQ N n r : ℝ) : ℂ) • ((DE n h).b x r v : ExteriorAlgebra ℂ E)
  | 0, h, x, r, v => by
    rw [ΛL_prim e bs hβ hn hd ((DE 0 h).b x r v).2
      (senConv_prim e bs hβ hn hd hinv DP0 DP1 DPs h r rfl v)]
    congr 3
    simp [senQ, senLab.dep]
  | 1, h, x, r, v => by
    rw [ΛL_prim e bs hβ hn hd ((DE 1 h).b x r v).2
      (senConv_prim e bs hβ hn hd hinv DP0 DP1 DPs h r rfl v)]
    congr 3
    simp [senQ, senLab.dep]
  | m + 2, h, x, r, v => by
    rcases r with t | r
    · rw [ΛL_prim e bs hβ hn hd ((DE (m + 2) h).b x (Sum.inl t) v).2
        (senConv_prim e bs hβ hn hd hinv DP0 DP1 DPs h (Sum.inl t) rfl v)]
      congr 3
      simp [senQ, senLab.dep]
    · have ih := senConv_ΛL (n := m) (by omega) r v
      set y : ExteriorAlgebra ℂ E := ((DE m (by omega)).b x r v : ExteriorAlgebra ℂ E) with hy
      have lin : ∀ (c : ℂ) z, Λp e bs β (Lp e bs (c • z)) = c • Λp e bs β (Lp e bs z) := fun c z => by
        rw [← LpL_apply, map_smul, ← ΛpL_apply, map_smul, ΛpL_apply, LpL_apply]
      have h1 : Λp e bs β (Lp e bs (Lp e bs y)) =
          (-((senQ N m r : ℝ) : ℂ) + ((4 * ((m + 2 : ℕ) : ℂ)) - 2 * N)) • Lp e bs y := by
        rw [quasispin' e bs hβ hn hd (Lp_mem e bs ((DE m (by omega)).b x r v).2), ← hy, ih, ← LpL_apply,
          map_smul, LpL_apply, add_smul]
      rw [senConv_b_inr, lin, h1, smul_smul, smul_smul, mul_comm]
      congr 1
      have hd' : senLab.dep (m + 2) (Sum.inr r : RPs m x ⊕ senLab RP0 RP1 RPs m x) = senLab.dep m r + 1 := rfl
      simp only [senQ, hd']
      push_cast
      ring

lemma senConv_bL_inl {m : ℕ} (h : 2 * (m + 2) ≤ N) {x : C} (t : RPs m x) (v : X x) :
    (DE (m + 2) h).b x (Sum.inl t : RPs m x ⊕ senLab RP0 RP1 RPs m x) v = ((DPs m).b x t v : ⋀[ℂ]^(m + 2) E) :=
  Subtype.ext (senConv_b_inl e bs hβ hn hd hinv DP0 DP1 DPs h t v)

lemma senConv_bL_inr {m : ℕ} (h : 2 * (m + 2) ≤ N) {x : C} (r : senLab RP0 RP1 RPs m x) (v : X x) :
    (DE (m + 2) h).b x (Sum.inr r : RPs m x ⊕ senLab RP0 RP1 RPs m x) v =
      (((Real.sqrt (senQ N m r))⁻¹ : ℝ) : ℂ) • Lsub e bs m ((DE m (by omega)).b x r v) :=
  Subtype.ext (by rw [senConv_b_inr, Submodule.coe_smul, Lsub_coe]; rfl)

lemma senConv_ΛLsub {n : ℕ} (h : 2 * n ≤ N) {x : C} (r : senLab RP0 RP1 RPs n x) (v : X x) :
    Λsub e bs β n (Lsub e bs n ((DE n h).b x r v)) = -((senQ N n r : ℝ) : ℂ) • (DE n h).b x r v :=
  Subtype.ext (by rw [Λsub_coe, Lsub_coe, senConv_ΛL e bs hβ hn hd hinv DP0 DP1 DPs, Submodule.coe_smul])

omit [FiniteDimensional ℂ E] in
lemma form_LL {m : ℕ} (y z : ⋀[ℂ]^m E) :
    extForm β (m + 2) (Lsub e bs m y) (Lsub e bs m z) = -extForm β m y (Λsub e bs β m (Lsub e bs m z)) := by
  rw [Λ_adjoint, neg_neg]

omit [FiniteDimensional ℂ E] in
include hβ in
lemma form_LP {m : ℕ} (y : ⋀[ℂ]^m E) {p : ⋀[ℂ]^(m + 2) E} (hp : Λsub e bs β m p = 0) :
    extForm β (m + 2) (Lsub e bs m y) p = 0 ∧ extForm β (m + 2) p (Lsub e bs m y) = 0 := by
  have h0 : extForm β (m + 2) (Lsub e bs m y) p = 0 := by
    rw [← neg_eq_zero, ← Λ_adjoint, hp, map_zero]
  exact ⟨h0, by rw [extForm_anti hβ, h0, mul_zero]⟩

variable {βc : ∀ J, Bil (X J)}

omit [∀ x, Fintype (RP0 x)] [∀ x, Fintype (RP1 x)] [∀ m x, Fintype (RPs m x)] [Fintype (Σ x, RP0 x)]
  [Fintype (Σ x, RP1 x)] [∀ m, Fintype (Σ x, RPs m x)] in
lemma one_senLab {m : ℕ} {J : C} (a b : RPs m J ⊕ senLab RP0 RP1 RPs m J) :
    (1 : Matrix (senLab RP0 RP1 RPs (m + 2) J) (senLab RP0 RP1 RPs (m + 2) J) ℝ) a b =
      (1 : Matrix (RPs m J ⊕ senLab RP0 RP1 RPs m J) (RPs m J ⊕ senLab RP0 RP1 RPs m J) ℝ) a b := rfl

/-- **The seniority conventions are orthonormal** (for the bilinear forms `extForm β n` and `βc`) if the conventions
of `0` and `1` electrons and of the primitive states are. -/
theorem senConv_on (h0 : IsGramM βc (extForm β 0) DP0 fun _ => 1) (h1 : IsGramM βc (extForm β 1) DP1 fun _ => 1)
    (hP : ∀ m, IsGramM βc ((extForm β (m + 2)).compl₁₂ (Prim e bs (β := β) m).subtype (Prim e bs m).subtype) (DPs m)
      fun _ => 1) : ∀ n (h : 2 * n ≤ N), IsGramM βc (extForm β n) (DE n h) fun _ => 1
  | 0, _ => h0
  | 1, _ => h1
  | m + 2, h => by
    have ih := senConv_on h0 h1 hP m (by omega)
    have hq : ∀ {x : C} (r : senLab RP0 RP1 RPs m x),
        (((Real.sqrt (senQ N m r))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (senQ N m r))⁻¹ : ℝ) : ℂ) * (senQ N m r : ℂ) = 1 :=
      fun r => by
        have hp := senQ_pos (show 2 * m < N by omega) r
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hp.le,
          inv_mul_cancel₀ hp.ne', Complex.ofReal_one]
    -- the four kinds of pairs, for any channels
    have kLL : ∀ {J J' : C} (r : senLab RP0 RP1 RPs m J) (s : senLab RP0 RP1 RPs m J') u w,
        extForm β (m + 2) ((DE (m + 2) h).b J (Sum.inr r) u) ((DE (m + 2) h).b J' (Sum.inr s) w) =
          (((Real.sqrt (senQ N m r))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (senQ N m s))⁻¹ : ℝ) : ℂ) * (senQ N m s : ℂ) *
            extForm β m ((DE m (by omega)).b J r u) ((DE m (by omega)).b J' s w) := fun r s u w => by
      rw [senConv_bL_inr, senConv_bL_inr]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [form_LL, senConv_ΛLsub]
      simp only [map_smul, smul_eq_mul]
      ring
    have kLP : ∀ {J J' : C} (r : senLab RP0 RP1 RPs m J) (t : RPs m J') u w,
        extForm β (m + 2) ((DE (m + 2) h).b J (Sum.inr r) u) ((DE (m + 2) h).b J' (Sum.inl t) w) = 0 ∧
          extForm β (m + 2) ((DE (m + 2) h).b J' (Sum.inl t) w) ((DE (m + 2) h).b J (Sum.inr r) u) = 0 :=
      fun r t u w => by
        have hp : Λsub e bs β m ((DPs m).b _ t w : ⋀[ℂ]^(m + 2) E) = 0 := ((DPs m).b _ t w).2
        obtain ⟨a1, a2⟩ := form_LP e bs hβ ((DE m (by omega)).b _ r u) hp
        rw [senConv_bL_inr, senConv_bL_inl]
        simp only [map_smul, LinearMap.smul_apply, a1, a2, smul_eq_mul, mul_zero, and_self]
    have kPP : ∀ {J J' : C} (t : RPs m J) (t' : RPs m J') u w,
        extForm β (m + 2) ((DE (m + 2) h).b J (Sum.inl t) u) ((DE (m + 2) h).b J' (Sum.inl t') w) =
          (extForm β (m + 2)).compl₁₂ (Prim e bs (β := β) m).subtype (Prim e bs m).subtype ((DPs m).b J t u)
            ((DPs m).b J' t' w) := fun t t' u w => by
      rw [senConv_bL_inl, senConv_bL_inl]; rfl
    refine ⟨fun J r s u w => ?_, fun J J' hJ r s u w => ?_⟩
    · rcases r with t | r <;> rcases s with t' | s
      · rw [kPP, (hP m).1]
        simp [one_senLab, Matrix.one_apply]
      · rw [(kLP s t w u).2]
        simp [one_senLab]
      · rw [(kLP r t' u w).1]
        simp [one_senLab]
      · rw [kLL, ih.1]
        by_cases e' : r = s
        · subst e'
          rw [← mul_assoc, hq, one_mul]
          simp [one_senLab]
        · simp [one_senLab, e']
    · rcases r with t | r <;> rcases s with t' | s
      · rw [kPP, (hP m).2 J J' hJ]
      · exact (kLP s t w u).2
      · exact (kLP r t' u w).1
      · rw [kLL, ih.2 J J' hJ, mul_zero]

end ON

/-! ### Orthonormal gauges -/

section Exist

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} {X : C → Type*} [∀ x, AddCommGroup (X x)]
  [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)} [∀ J, FiniteDimensional ℂ (X J)]
variable {W : Type*} [AddCommGroup W] [Module ℂ W] {ω : Cor anti W}
variable {R : C → Type*} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]
variable (hτ : Distinct τ) (hD : ∀ J {f : X J →ₗ[ℂ] X J}, Comm (τ J) (τ J) f → ∃ r : ℝ, ∀ v, f v = (r : ℂ) • v)
  {h : ∀ J, X J →ₗ⋆[ℂ] X J →ₗ[ℂ] ℂ} (hp : ∀ J, IsPosHerm (h J)) (hih : ∀ J, InvS (τ J) (h J))
  {t : G} (ht : anti t = true) (hc : ∀ g, t * g = g * t)

include hτ hD hp hih hc in
/-- **An orthonormal gauge** for a bilinear form `γ(x, y) = H(t x, y)`, `H` positive and invariant. -/
theorem exists_gramOne (D : Decomp ω τ R) {γ : Bil W} {H : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ} (hH : IsPosHerm H)
    (hiH : InvS ω H) (hγ : ∀ x y, γ x y = H (ω.op t x) y) :
    ∃ D' : Decomp ω τ R, IsGramM (fun J => βt (τ J) (h J) t ht) γ D' fun _ => 1 := by
  obtain ⟨D', h1, h2⟩ := exists_orthonormalH D hτ hD hH hiH hp hih ht hc
  exact ⟨D', isGramM_of_herm ht hγ (fun J r s u w => by rw [h1, Matrix.one_apply]; split_ifs <;> simp) h2⟩

include hτ hD hp hih hc in
/-- The same on an invariant subspace, with the restricted forms. -/
theorem exists_gramOne_sub (p : Submodule ℂ W) (hpω : ∀ g, ∀ v ∈ p, ω.op g v ∈ p) (D : Decomp (subCor ω p hpω) τ R)
    {γ : Bil W} {H : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ} (hH : IsPosHerm H) (hiH : InvS ω H) (hγ : ∀ x y, γ x y = H (ω.op t x) y) :
    ∃ D' : Decomp (subCor ω p hpω) τ R,
      IsGramM (fun J => βt (τ J) (h J) t ht) (γ.compl₁₂ p.subtype p.subtype) D' fun _ => 1 :=
  exists_gramOne hτ hD hp hih ht hc D (H := (H.compl₂ p.subtype).comp p.subtype)
    ⟨fun u w => hH.1 u w, fun u hu => hH.2 u fun h0 => hu (Subtype.ext h0)⟩ (fun g u w => hiH g u w)
    (fun x y => hγ x y)

end Exist

section ShellExist

variable {C : Type*} {RP0 RP1 : C → Type u} {RPs : ℕ → C → Type u}
variable {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] {β : Bil E} {N : ℕ}
  (e : Module.Basis (Fin N) ℂ E) (bs : Fin N → E)
  (hβ : ∀ u w, β w u = -β u w) (hn : Nondeg β) (hd : ∀ i j, β (bs i) (e j) = if i = j then 1 else 0)
variable {G : Type*} [Group G] {anti : G → Bool} {X : C → Type*}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)} [∀ J, FiniteDimensional ℂ (X J)]
variable {hg : IsGrading anti} {ρ : Cor anti E} (hinv : Inv ρ β)
variable [∀ x, Fintype (RP0 x)] [∀ x, Fintype (RP1 x)] [∀ m x, Fintype (RPs m x)]
  [∀ x, DecidableEq (RP0 x)] [∀ x, DecidableEq (RP1 x)] [∀ m x, DecidableEq (RPs m x)]
  [Fintype (Σ x, RP0 x)] [Fintype (Σ x, RP1 x)] [∀ m, Fintype (Σ x, RPs m x)]
variable (DP0 : Decomp (extCor hg ρ 0) τ RP0) (DP1 : Decomp (extCor hg ρ 1) τ RP1)
  (DPs : ∀ m, Decomp (subCor (extCor hg ρ (m + 2)) _ (prim_inv e bs hβ hn hd hinv (m := m))) τ (RPs m))

include DP0 DP1 DPs in
/-- **Orthonormal seniority conventions exist**: for a shell with an orthonormal basis for a positive form `hE`, with
`β = β_t` (`β_t(u, w) = hE(t u, w)`), the conventions of `0`, `1` electrons and of the primitive states have orthonormal
gauges, and with them all the conventions `senConv n`, `2n ≤ N`, are orthonormal. -/
theorem exists_senConv_on {ι : Type*} [Fintype ι] [LinearOrder ι] (b : Module.Basis ι ℂ E)
    {hE : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ} (hb : ∀ i j, hE (b i) (b j) = if i = j then 1 else 0) {t : G} (ht : anti t = true)
    (hc : ∀ g, t * g = g * t) (hβt : β = βt ρ hE t ht) (hτ : Distinct τ)
    (hD : ∀ J {f : X J →ₗ[ℂ] X J}, Comm (τ J) (τ J) f → ∃ r : ℝ, ∀ v, f v = (r : ℂ) • v)
    {h : ∀ J, X J →ₗ⋆[ℂ] X J →ₗ[ℂ] ℂ} (hp : ∀ J, IsPosHerm (h J)) (hih : ∀ J, InvS (τ J) (h J)) :
    ∃ (DP0' : Decomp (extCor hg ρ 0) τ RP0) (DP1' : Decomp (extCor hg ρ 1) τ RP1)
      (DPs' : ∀ m, Decomp (subCor (extCor hg ρ (m + 2)) _ (prim_inv e bs hβ hn hd hinv (m := m))) τ (RPs m)),
      ∀ n (h2 : 2 * n ≤ N), IsGramM (fun J => βt (τ J) (h J) t ht) (extForm β n)
        (senConv e bs hβ hn hd hinv DP0' DP1' DPs' n h2) fun _ => 1 := by
  have hHp : ∀ n, IsPosHerm (hermOf (extCor hg ρ n) (extForm β n) t⁻¹ (anti_inv hg ht)) := fun n => by
    subst hβt; exact posHerm_ext b hb ht n
  have hHi : ∀ n, InvS (extCor hg ρ n) (hermOf (extCor hg ρ n) (extForm β n) t⁻¹ (anti_inv hg ht)) := fun n =>
    hermOf_inv (ext_inv hinv n) _ hc
  have hγ : ∀ n x y, extForm β n x y = hermOf (extCor hg ρ n) (extForm β n) t⁻¹ (anti_inv hg ht)
      ((extCor hg ρ n).op t x) y := fun n x y => hermOf_op _ _ _ x y
  obtain ⟨DP0', h0⟩ := exists_gramOne hτ hD hp hih ht hc DP0 (hHp 0) (hHi 0) (hγ 0)
  obtain ⟨DP1', h1⟩ := exists_gramOne hτ hD hp hih ht hc DP1 (hHp 1) (hHi 1) (hγ 1)
  choose DPs' hP using fun m => exists_gramOne_sub hτ hD hp hih ht hc (Prim e bs (β := β) m)
    (prim_inv e bs hβ hn hd hinv) (DPs m) (hHp (m + 2)) (hHi (m + 2)) (hγ (m + 2))
  exact ⟨DP0', DP1', DPs', senConv_on e bs hβ hn hd hinv DP0' DP1' DPs' h0 h1 hP⟩

end ShellExist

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
variable [DecidableEq C] {L : C → C → C → Type*} [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)]
variable [∀ x y, Fintype (Σ z, L x y z)] (S : Sys τ L) {a : C} {φ : X a →ₗ[ℂ] E} (hφ : Comm (τ a) ρ φ)

set_option hygiene false in
local notation "DE" => senConv e bs hβ hn hd hinv DP0 DP1 DPs

/-- **Creation of `φ(u)` in the shell, seniority up**: `√((A - 2k)/A)` times the element from `m` to `m + 1`. -/
theorem cre_same_shell {m k : ℕ} (h : 2 * (m + 1 + 2 * k) ≤ N) {f g : C} (t₀ : senLab RP0 RP1 RPs m f)
    (ht : senLab.dep m t₀ = 0) (r₀ : senLab RP0 RP1 RPs (m + 1) g) (hr : senLab.dep (m + 1) r₀ = 0)
    (ta : L a f g) (w : X g) :
    (rmat ((DE (m + 2 * k) (by omega)).rtree S.distinct fun x => S.coup a x) (DE (m + 1 + 2 * k) h)
      ⟨creBlk φ (m + 2 * k) (m + 1 + 2 * k), comm_creBlk hφ _ _⟩ g (senLab.up r₀ k) ⟨f, senLab.up t₀ k, ta⟩).1 w =
      ((Real.sqrt (((N : ℝ) - 2 * m - 2 * k) / (N - 2 * m)) : ℝ) : ℂ) •
        (rmat ((DE m (by omega)).rtree S.distinct fun x => S.coup a x) (DE (m + 1) (by omega))
          ⟨creBlk φ m (m + 1), comm_creBlk hφ _ _⟩ g r₀ ⟨f, t₀, ta⟩).1 w :=
  S.cre_same_sen e bs hβ hn hd hinv DP0 DP1 DPs (creBlk_coe φ) (comm_creBlk hφ) h t₀ ht r₀ hr ta w

/-- **Creation of `φ(u)` in the shell, seniority down**: `√(k + 1)` times the element from `(m + 1, 0)` to
`(m, 1)`. -/
theorem cre_down_shell {m k : ℕ} (h : 2 * (m + 2 * (k + 1)) ≤ N) {f g : C} (t₀ : senLab RP0 RP1 RPs (m + 1) f)
    (ht : senLab.dep (m + 1) t₀ = 0) (r₀ : senLab RP0 RP1 RPs m g) (hr : senLab.dep m r₀ = 0)
    (ta : L a f g) (w : X g) :
    (rmat ((DE (m + 1 + 2 * k) (by omega)).rtree S.distinct fun x => S.coup a x) (DE (m + 2 * (k + 1)) h)
      ⟨creBlk φ (m + 1 + 2 * k) (m + 2 * (k + 1)), comm_creBlk hφ _ _⟩ g (senLab.up r₀ (k + 1))
        ⟨f, senLab.up t₀ k, ta⟩).1 w =
      ((Real.sqrt ((k : ℝ) + 1) : ℝ) : ℂ) •
        (rmat ((DE (m + 1) (by omega)).rtree S.distinct fun x => S.coup a x) (DE (m + 2 * 1) (by omega))
          ⟨creBlk φ (m + 1) (m + 2 * 1), comm_creBlk hφ _ _⟩ g (senLab.up r₀ 1) ⟨f, t₀, ta⟩).1 w :=
  S.cre_down_sen e bs hβ hn hd hinv DP0 DP1 DPs (creBlk_coe φ) (comm_creBlk hφ) h t₀ ht r₀ hr ta w

end Sys