import LeanFS.IStarHole
import LeanFS.OStarON

/-!
# Hermitian forms, orthonormal conventions and fractional parentage for `I*`

* `tI` : time reversal `(1, i)` of `I* × Z₄`, antilinear and central.
* `hI` : the physical forms `hStd` of the spins, and `hStd 6`, `hStd 6`, `hStd 7` restricted to `T₂`, `G`, `E₂′`.
* `bI` : orthonormal bases (`hbI`): the standard bases of the spins; the bases `eT2`, `eG`, `eE2` divided by their
  norms (`√(1/20), √(5/2), √(5/2)`; `√(1/15), √(1/15), √(5/3), √(5/3)`; `√(10/3), √(10/3)`, `nv_on`).
* **`hI_inv`, `hI_pos`** : the nine forms are invariant and positive.
* **`cfp_shell e`** : for a shell `e` (`G′` or `I′`, or any channel), any conventions of `⋀ᵏ e`, `⋀ᵏ⁺¹ e` and any
  couplings `K` of `e ⊗ J₀` (with multiplicity) have orthonormal gauges, and in them the coefficients of fractional
  parentage satisfy `∑_(parents, p) c_p(t) c_p(s) = (k + 1) δ_ts`. They exist (`exists_cfp_shell`).
-/

open MvPolynomial ComplexConjugate TensorProduct

namespace IStar

open Corep Su2Corep SpinRestrict RacahGeneral

/-- **Time reversal** of `I* × Z₄`. -/
noncomputable def tI : Istar × Multiplicative (ZMod 4) := (1, Multiplicative.ofAdd 1)

lemma tI_anti : antiT tI = true := rfl

lemma tI_comm (g : Istar × Multiplicative (ZMod 4)) : tI * g = g * tI :=
  Prod.ext (by simp [tI]) (mul_comm _ _)

/-! ### The forms -/

/-- The form of a subspace: `hStd m` restricted. -/
noncomputable def hSub {m : ℕ} (p : Submodule ℂ (V m)) : p →ₗ⋆[ℂ] p →ₗ[ℂ] ℂ :=
  ((hStd m).comp p.subtype).compl₂ p.subtype

lemma hSub_apply {m : ℕ} (p : Submodule ℂ (V m)) (u w : p) : hSub p u w = hStd m u.1 w.1 := rfl

/-- **The forms of the channels.** -/
noncomputable def hI : ∀ x, XI x →ₗ⋆[ℂ] XI x →ₗ[ℂ] ℂ
  | .a => hStd 0
  | .e1 => hStd 1
  | .t1 => hStd 2
  | .g' => hStd 3
  | .h => hStd 4
  | .i' => hStd 5
  | .t2 => hSub pT2
  | .g => hSub pG
  | .e2 => hSub pE2

lemma inv_spinI (n : ℕ) : InvS (spinH Istar n) (hStd n) := fun g u w => hStd_inv n (inclH Istar g) u w

lemma inv_sub {m : ℕ} (p : Submodule ℂ (V m)) (hp : ∀ g, ∀ v ∈ p, (spinH Istar m).op g v ∈ p) :
    InvS (subCor (spinH Istar m) p hp) (hSub p) := fun g u w => inv_spinI m g u.1 w.1

/-- **The nine forms are invariant.** -/
theorem hI_inv : ∀ x, InvS (τI x) (hI x)
  | .a => inv_spinI 0
  | .e1 => inv_spinI 1
  | .t1 => inv_spinI 2
  | .g' => inv_spinI 3
  | .h => inv_spinI 4
  | .i' => inv_spinI 5
  | .t2 => inv_sub pT2 inv_T2
  | .g => inv_sub pG inv_G
  | .e2 => inv_sub pE2 inv_E2

/-! ### Orthonormal bases -/

/-- A family in a subspace divided by the square roots `√(s i)`. -/
noncomputable def nv {m k : ℕ} (p : Submodule ℂ (V m)) (e : Fin k → V m) (he : ∀ i, e i ∈ p) (s : Fin k → ℝ)
    (i : Fin k) : p :=
  ⟨(((√(s i))⁻¹ : ℝ) : ℂ) • e i, p.smul_mem _ (he i)⟩

/-- **An orthogonal family with norms `s i > 0`, divided by `√(s i)`, is orthonormal.** -/
lemma nv_on {m k : ℕ} (p : Submodule ℂ (V m)) (e : Fin k → V m) (he : ∀ i, e i ∈ p) (s : Fin k → ℝ)
    (hs : ∀ i, 0 < s i) (hg : ∀ i j, hStd m (e i) (e j) = if i = j then (s i : ℂ) else 0) (i j : Fin k) :
    hSub p (nv p e he s i) (nv p e he s j) = if i = j then 1 else 0 := by
  rw [hSub_apply]
  change hStd m ((((√(s i))⁻¹ : ℝ) : ℂ) • e i) ((((√(s j))⁻¹ : ℝ) : ℂ) • e j) = _
  rw [LinearMap.map_smulₛₗ₂, map_smul, hg, Complex.conj_ofReal, smul_eq_mul, smul_eq_mul]
  split_ifs with h
  · subst h
    have hsq : (√(s i))⁻¹ * ((√(s i))⁻¹ * s i) = 1 := by
      rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt (hs i).le, inv_mul_cancel₀ (hs i).ne']
    exact_mod_cast hsq
  · rw [mul_zero, mul_zero]

/-- The squared norms of `eT2`, `eG`, `eE2`. -/
noncomputable def sqT : Fin 3 → ℝ := ![1 / 20, 5 / 2, 5 / 2]
noncomputable def sqG : Fin 4 → ℝ := ![1 / 15, 1 / 15, 5 / 3, 5 / 3]
noncomputable def sqE : Fin 2 → ℝ := ![10 / 3, 10 / 3]

lemma gT : ∀ i j, hStd 6 (eT2 i) (eT2 j) = if i = j then (sqT i : ℂ) else 0 := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [eT2, sqT, map_add, LinearMap.add_apply, hStd_mono, Fin.ext_iff, map_ofNat] <;>
    norm_num [Nat.choose]

lemma gG : ∀ i j, hStd 6 (eG i) (eG j) = if i = j then (sqG i : ℂ) else 0 := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [eG, sqG, map_add, LinearMap.add_apply, hStd_mono, Fin.ext_iff, map_ofNat] <;>
    norm_num [Nat.choose]

lemma gE : ∀ i j, hStd 7 (eE2 i) (eE2 j) = if i = j then (sqE i : ℂ) else 0 := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [eE2, sqE, map_add, LinearMap.add_apply, hStd_mono, Fin.ext_iff, map_ofNat] <;>
    norm_num [Nat.choose]

lemma memT : ∀ i, eT2 i ∈ pT2 := fun i => Submodule.subset_span ⟨i, rfl⟩
lemma memG : ∀ i, eG i ∈ pG := fun i => Submodule.subset_span ⟨i, rfl⟩
lemma memE : ∀ i, eE2 i ∈ pE2 := fun i => Submodule.subset_span ⟨i, rfl⟩

lemma onT : ∀ i j, hSub pT2 (nv pT2 eT2 memT sqT i) (nv pT2 eT2 memT sqT j) = if i = j then 1 else 0 :=
  nv_on pT2 eT2 memT sqT (fun i => by fin_cases i <;> norm_num [sqT]) gT
lemma onG : ∀ i j, hSub pG (nv pG eG memG sqG i) (nv pG eG memG sqG j) = if i = j then 1 else 0 :=
  nv_on pG eG memG sqG (fun i => by fin_cases i <;> norm_num [sqG]) gG
lemma onE : ∀ i j, hSub pE2 (nv pE2 eE2 memE sqE i) (nv pE2 eE2 memE sqE j) = if i = j then 1 else 0 :=
  nv_on pE2 eE2 memE sqE (fun i => by fin_cases i <;> norm_num [sqE]) gE

/-- The orthonormal bases of `T₂`, `G`, `E₂′`. -/
noncomputable def bTo : Module.Basis (Fin 3) ℂ pT2 := basisON (F := pT2) (nv pT2 eT2 memT sqT) onT
  (by rw [Fintype.card_fin, finrank_T2])
noncomputable def bGo : Module.Basis (Fin 4) ℂ pG := basisON (F := pG) (nv pG eG memG sqG) onG
  (by rw [Fintype.card_fin, finrank_G])
noncomputable def bEo : Module.Basis (Fin 2) ℂ pE2 := basisON (F := pE2) (nv pE2 eE2 memE sqE) onE
  (by rw [Fintype.card_fin, finrank_E2])

lemma bTo_on (i j : Fin 3) : hSub pT2 (bTo i) (bTo j) = if i = j then 1 else 0 := by
  rw [bTo, basisON_apply, basisON_apply, onT]
lemma bGo_on (i j : Fin 4) : hSub pG (bGo i) (bGo j) = if i = j then 1 else 0 := by
  rw [bGo, basisON_apply, basisON_apply, onG]
lemma bEo_on (i j : Fin 2) : hSub pE2 (bEo i) (bEo j) = if i = j then 1 else 0 := by
  rw [bEo, basisON_apply, basisON_apply, onE]

/-- **Orthonormal bases of the nine channels.** -/
noncomputable def bI : ∀ x, Module.Basis (Fin (dimI x)) ℂ (XI x)
  | .a => OStar.stdB 0
  | .e1 => OStar.stdB 1
  | .t1 => OStar.stdB 2
  | .g' => OStar.stdB 3
  | .h => OStar.stdB 4
  | .i' => OStar.stdB 5
  | .t2 => bTo
  | .g => bGo
  | .e2 => bEo

theorem hbI : ∀ x i j, hI x (bI x i) (bI x j) = if i = j then 1 else 0
  | .a => OStar.stdB_on 0
  | .e1 => OStar.stdB_on 1
  | .t1 => OStar.stdB_on 2
  | .g' => OStar.stdB_on 3
  | .h => OStar.stdB_on 4
  | .i' => OStar.stdB_on 5
  | .t2 => bTo_on
  | .g => bGo_on
  | .e2 => bEo_on

/-- **The nine forms are positive.** -/
theorem hI_pos (x : Ch) : IsPosHerm (hI x) := posHerm_of_basis (bI x) (hbI x)

/-! ### Orthonormal conventions and fractional parentage -/

/-- The bilinear forms `β_t` of the channels. -/
noncomputable abbrev βI (J : Ch) : Bil (XI J) := βt (τI J) (hI J) tI tI_anti

/-- The Hermitian form of `n` electrons in a shell `e`. -/
noncomputable abbrev HNI (e : Ch) (n : ℕ) : ⋀[ℂ]^n (XI e) →ₗ⋆[ℂ] ⋀[ℂ]^n (XI e) →ₗ[ℂ] ℂ :=
  hermOf (extCor gradingT (τI e) n) (extForm (βI e) n) tI⁻¹ (anti_inv gradingT tI_anti)

/-- The Hermitian form of `e ⊗ J₀`. -/
noncomputable abbrev HPI (e J₀ : Ch) :=
  hermOf ((τI e).tprod (τI J₀)) (tForm (βI e) (βI J₀)) tI⁻¹ (anti_inv gradingT tI_anti)

lemma βI_inv (J : Ch) : Inv (τI J) (βI J) := βt_inv tI_anti (hI_inv J) tI_comm

theorem HNI_pos (e : Ch) (n : ℕ) : IsPosHerm (HNI e n) := posHerm_ext (bI e) (hbI e) tI_anti n

theorem HNI_inv (e : Ch) (n : ℕ) : InvS (extCor gradingT (τI e) n) (HNI e n) :=
  hermOf_inv (ext_inv (βI_inv e) n) _ tI_comm

theorem HPI_pos (e J₀ : Ch) : IsPosHerm (HPI e J₀) :=
  posHerm_tprod (hg := gradingT) (bI e) (bI J₀) (hbI e) (hbI J₀) tI_anti

theorem HPI_inv (e J₀ : Ch) : InvS ((τI e).tprod (τI J₀)) (HPI e J₀) :=
  hermOf_inv (tForm_inv (βI_inv e) (βI_inv J₀)) _ tI_comm

/-- **Orthonormal gauges exist** for a positive invariant form. -/
theorem exists_onI {W : Type*} [AddCommGroup W] [Module ℂ W] {ω : Cor (antiT (G₀ := Istar)) W}
    {H : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ} (hH : IsPosHerm H) (hiH : InvS ω H) {R : Ch → Type*} [∀ x, Fintype (R x)]
    [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)] (D : Decomp ω τI R) : ∃ D' : Decomp ω τI R, IsONH hI H D' :=
  exists_orthonormalH D distinct endo_real hH hiH hI_pos hI_inv tI_anti tI_comm

lemma βI_ne (J : Ch) : ∃ u w, βI J u w ≠ 0 := by
  have := (irrI J).1
  obtain ⟨i⟩ : Nonempty (Fin (dimI J)) := (bI J).index_nonempty
  refine ⟨(τI J).op tI⁻¹ (bI J i), bI J i, ?_⟩
  rw [βt_apply, op_inv, hbI]
  simp

/-- **Fractional parentage of a shell `e` of `I*` with multiplicity** (`e = G′, I′`): in orthonormal gauges of any
conventions, `∑_(parents, p) c_p(t) c_p(s) = (k + 1) δ_ts`. -/
theorem cfp_shell (e : Ch) (k : ℕ) {R R' : Ch → Type*} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)]
    [Fintype (Σ x, R x)] [∀ x, Fintype (R' x)] [∀ x, DecidableEq (R' x)] [Fintype (Σ x, R' x)]
    {M : Ch → Ch → Type*} [∀ x y, Fintype (M x y)] [∀ x y, DecidableEq (M x y)] [∀ x, Fintype (Σ y, M x y)]
    (D₀ : Decomp (extCor gradingT (τI e) k) τI R) (D₁ : Decomp (extCor gradingT (τI e) (k + 1)) τI R')
    (K : ∀ J₀, Decomp ((τI e).tprod (τI J₀)) τI (M J₀)) :
    ∃ (D₀' : Decomp (extCor gradingT (τI e) k) τI R) (D₁' : Decomp (extCor gradingT (τI e) (k + 1)) τI R')
      (P : ∀ J₀, Decomp ((τI e).tprod (τI J₀)) τI (M J₀)),
      IsONH hI (HNI e k) D₀' ∧ IsONH hI (HNI e (k + 1)) D₁' ∧ (∀ J₀, IsONH hI (HPI e J₀) (P J₀)) ∧
      ∀ J (c : ∀ J₀, M J₀ J → Matrix (R' J) (R J₀) ℝ), (∀ J₀, IsCfpM P D₀' D₁' J₀ J (c J₀)) → ∀ t s,
        ∑ i : Σ x, R x, ∑ p, c i.1 p t i.2 * c i.1 p s i.2 = if t = s then (k : ℝ) + 1 else 0 := by
  obtain ⟨D₀', h₀⟩ := exists_onI (HNI_pos e k) (HNI_inv e k) D₀
  obtain ⟨D₁', h₁⟩ := exists_onI (HNI_pos e (k + 1)) (HNI_inv e (k + 1)) D₁
  choose P hP using fun J₀ => exists_onI (HPI_pos e J₀) (HPI_inv e J₀) (K J₀)
  refine ⟨D₀', D₁', P, h₀, h₁, hP, fun J c hc t s => ?_⟩
  have := (irrI J).1
  exact cfpM_orthonormal endo_real (h₀.isGramM tI_anti (hermOf_op _ _ _))
    (h₁.isGramM tI_anti (hermOf_op _ _ _)) (fun J₀ => (hP J₀).isGramM tI_anti (hermOf_op _ _ _)) (βI_ne J) hc t s

/-- The coefficients exist (real). -/
theorem exists_cfp_shell {e : Ch} {k : ℕ} {R R' : Ch → Type*} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)]
    [Fintype (Σ x, R x)] [∀ x, Fintype (R' x)] [∀ x, DecidableEq (R' x)] [Fintype (Σ x, R' x)]
    {M : Ch → Ch → Type*} [∀ x y, Fintype (M x y)] [∀ x y, DecidableEq (M x y)] [∀ x, Fintype (Σ y, M x y)]
    (D₀ : Decomp (extCor gradingT (τI e) k) τI R) (D₁ : Decomp (extCor gradingT (τI e) (k + 1)) τI R')
    (P : ∀ J₀, Decomp ((τI e).tprod (τI J₀)) τI (M J₀)) (J₀ J : Ch) : ∃ c, IsCfpM P D₀ D₁ J₀ J c :=
  exists_cfpM P D₀ D₁ endo_real distinct J₀ J

end IStar
