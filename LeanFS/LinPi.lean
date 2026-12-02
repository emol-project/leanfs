import LeanFS.ShellON
import LeanFS.LinSix
import LeanFS.ProdLin
import LeanFS.ElectronsExist
import LeanFS.Vacuum

/-!
# The spin-orbital shell of a linear molecule, with quasi-spin (stage 169, L1)

The shell of a channel `Λ = j + 1 ≥ 1` with spin `1/2` is `E_{2Λ} ⊗ E₁` (`ρπ j`; through `embEq`, `E₁ = spin 1/2`,
and `chans_half` gives `E_{2Λ+1} + E_{2Λ-1}`), four spin-orbitals; `j = 0` is the `π` shell.

* `invS_ofLinT` : a form invariant under `ρ₀` with `T` antiunitary is invariant under `Cor.ofLinT`.
* `βt_anti` : **`β_t` is antisymmetric when `t² = -1`**; `βt_dual` : `t⁻¹` of an orthonormal basis is the dual basis.
* `hL`, **`hL_inv`, `hL_pos`** : the physical Hermitian forms of the channels (`conj u · w`, and the standard form of
  `ℂ²`), invariant and positive; `tr_comm` : time reversal is central.
* `hπ`, `βπ`, `bπ`, `bsπ` : the form of the shell (the product of the `β_t`), its orthonormal basis and the dual basis;
  `Tsq_π` (`T² = -1`), `βπ_anti`, `βπ_nondeg`, `βπ_dual`, `βπ_inv` : the hypotheses of the quasi-spin theorems.
* `DP0`, `DP1`, `DPs` : conventions of `0` electrons (`0⁺`), of one electron (the couplings `E_{2Λ} ⊗ E₁`) and of the
  primitive states (they exist, `exP`).
* **`exists_senConv_pi`** : **orthonormal seniority conventions of `Λⁿ`, `n ≤ 2`, exist** (`exists_senConv_on`);
  `senQ_pi` : the state `L|0⟩` of two electrons is normalized by `c² = 8`.

`check_linear_pi.py`: the channels of `Λ²` by seniority (`0⁺` from `L|0⟩`; primitive `0⁺, E_2, E_{4Λ}`), and the 9-Γ
of `sysLin` from the three formulas of `LinSix` in `nine_sum` against a direct computation.
-/

open ComplexConjugate TensorProduct exteriorPower

namespace Corep

section OfLinT

variable {G₀ : Type*} [Group G₀] {E : Type*} [AddCommGroup E] [Module ℂ E]
variable (ρ₀ : G₀ →* Module.End ℝ E) (T : Module.End ℝ E)
  (hl : ∀ g (c : ℂ) v, ρ₀ g (c • v) = c • ρ₀ g v) (hT : ∀ (c : ℂ) v, T (c • v) = conj c • T v)
  (hc : ∀ g, Commute T (ρ₀ g)) (h4 : T ^ 4 = 1)
variable {hl hT hc h4}

/-- **An invariant form for `Cor.ofLinT`**: invariant under `ρ₀`, with `T` antiunitary. -/
theorem invS_ofLinT {h : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ} (h0 : ∀ g u w, h (ρ₀ g u) (ρ₀ g w) = h u w)
    (h1 : ∀ u w, h (T u) (T w) = conj (h u w)) : InvS (Cor.ofLinT ρ₀ T hl hT hc h4) h := by
  have hp : ∀ k u w, h ((T ^ k) u) ((T ^ k) w) = if k % 2 = 1 then conj (h u w) else h u w := by
    intro k
    induction k with
    | zero => intro u w; simp
    | succ k ih =>
      intro u w
      rw [pow_succ']
      change h (T ((T ^ k) u)) (T ((T ^ k) w)) = _
      rw [h1, ih]
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk
      · have : (k + 1) % 2 = 1 := by omega
        simp [hk, this]
      · have : (k + 1) % 2 = 0 := by omega
        simp [hk, this]
  intro g u w
  change h (ρ₀ g.1 ((T ^ (Multiplicative.toAdd g.2).val) u)) (ρ₀ g.1 ((T ^ (Multiplicative.toAdd g.2).val) w)) = _
  rw [h0, hp]
  by_cases hk : (Multiplicative.toAdd g.2).val % 2 = 1 <;> simp [hk, cj, antiT]

end OfLinT

section Anti

variable {G : Type*} [Group G] {anti : G → Bool} {E : Type*} [AddCommGroup E] [Module ℂ E] {ρ : Cor anti E}

/-- **`β_t` is antisymmetric when `t² = -1`.** -/
theorem βt_anti {h : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ} (hp : IsPosHerm h) (hi : InvS ρ h) {t : G} (ht : anti t = true)
    (hT : ∀ v, ρ.op t (ρ.op t v) = -v) (u w : E) : βt ρ h t ht w u = -βt ρ h t ht u w := by
  rw [βt_apply, βt_apply]
  have e := hi t (ρ.op t w) u
  rw [hT, ht, map_neg, LinearMap.neg_apply, hp.1 (ρ.op t u) w] at e
  have e2 : conj (h (ρ.op t w) u) = -conj (h (ρ.op t u) w) := e.symm
  simpa using congrArg (starRingEnd ℂ) e2

/-- `t⁻¹` of an orthonormal basis is the dual basis for `β_t`. -/
lemma βt_dual {h : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ} {t : G} (ht : anti t = true) {ι : Type*} [DecidableEq ι] (b : ι → E)
    (hb : ∀ i j, h (b i) (b j) = if i = j then 1 else 0) (i j : ι) :
    βt ρ h t ht (ρ.op t⁻¹ (b i)) (b j) = if i = j then 1 else 0 := by
  rw [βt_apply, op_inv, hb]

/-- The inclusion of an invariant subspace commutes with the group. -/
lemma comm_subCor {W : Type*} [AddCommGroup W] [Module ℂ W] (ω : Cor anti W) (p : Submodule ℂ W)
    (hp : ∀ g, ∀ v ∈ p, ω.op g v ∈ p) : Comm (subCor ω p hp) ω p.subtype := fun _ _ => rfl

variable (hg : IsGrading anti) (ρ)

lemma vac_ne : (ιMulti ℂ 0 0 : ⋀[ℂ]^0 E) ≠ 0 := fun h => by
  have := extForm_det (0 : Bil E) 0 0 0
  rw [h, map_zero, Matrix.det_fin_zero] at this
  exact zero_ne_one this

/-- **No electrons**: `ℂ ≅ ⋀⁰ E`. -/
noncomputable def vacEquiv : ℂ ≃ₗ[ℂ] ⋀[ℂ]^0 E :=
  LinearEquiv.ofBijective (LinearMap.id.smulRight (ιMulti ℂ 0 0))
    ⟨(injective_iff_map_eq_zero _).mpr fun v hv => (smul_eq_zero.mp hv).resolve_right (vac_ne (E := E)),
      fun w => by
        obtain ⟨c, rfl⟩ := Sys.vac_span w
        exact ⟨c, rfl⟩⟩

lemma comm_vac : Comm (triv hg) (extCor hg ρ 0) (vacEquiv (E := E)).toLinearMap := fun g v => by
  change cj (anti g) v • ιMulti ℂ 0 0 = (extCor hg ρ 0).op g (v • ιMulti ℂ 0 0)
  rw [op_cj, ext_det, show (fun i => ρ.op g ((0 : Fin 0 → E) i)) = 0 from Subsingleton.elim _ _]

end Anti

end Corep

namespace LinMol

open Corep

/-! ### The Hermitian forms of the channels -/

/-- The standard Hermitian form of `ℂ²`. -/
noncomputable def hS : (Fin 2 → ℂ) →ₗ⋆[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun u w => conj (u 0) * w 0 + conj (u 1) * w 1)
    (fun u u' w => by simp; ring) (fun c u w => by simp; ring) (fun u w w' => by simp; ring)
    (fun c u w => by simp; ring)

lemma hS_apply (u w : Fin 2 → ℂ) : hS u w = conj (u 0) * w 0 + conj (u 1) * w 1 := rfl

/-- The Hermitian form of `ℂ`. -/
noncomputable def hC : ℂ →ₗ⋆[ℂ] ℂ →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun u w => conj u * w)
    (fun u u' w => by simp; ring) (fun c u w => by simp; ring) (fun u w w' => by ring) (fun c u w => by simp; ring)

lemma hC_apply (u w : ℂ) : hC u w = conj u * w := rfl

/-- **The Hermitian forms of the channels.** -/
noncomputable def hL : ∀ x, X x →ₗ⋆[ℂ] X x →ₗ[ℂ] ℂ
  | .zp => hC
  | .zm => hC
  | .e _ => hS

/-- The elements of `axial` are diagonal or antidiagonal with entries of modulus `1`. -/
lemma axial_unit (g : axial) :
    (g.1.1 0 1 = 0 ∧ g.1.1 1 0 = 0 ∧ conj (g.1.1 0 0) * g.1.1 0 0 = 1 ∧ conj (g.1.1 1 1) * g.1.1 1 1 = 1) ∨
      (g.1.1 0 0 = 0 ∧ g.1.1 1 1 = 0 ∧ conj (g.1.1 0 1) * g.1.1 0 1 = 1 ∧ conj (g.1.1 1 0) * g.1.1 1 0 = 1) := by
  have hu : star g.1.1 * g.1.1 = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp (Matrix.mem_specialUnitaryGroup_iff.mp g.1.2).1
  have h00 := congrFun (congrFun hu 0) 0
  have h11 := congrFun (congrFun hu 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.one_apply_eq, Complex.star_def] at h00 h11
  rcases axial_cases g with ⟨a, b⟩ | ⟨a, b⟩
  · refine Or.inl ⟨a, b, ?_, ?_⟩
    · simpa [b] using h00
    · simpa [a] using h11
  · refine Or.inr ⟨a, b, ?_, ?_⟩
    · simpa [b] using h11
    · simpa [a] using h00

lemma hS_rho (k : ℕ) (g : axial) (u w : Fin 2 → ℂ) : hS (rho k g u) (rho k g w) = hS u w := by
  change hS (Matrix.toLin' (pw (k + 1) g.1.1) u) (Matrix.toLin' (pw (k + 1) g.1.1) w) = _
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, hS_apply, hS_apply]
  rcases axial_unit g with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
  · have c' : conj (g.1.1 0 0) ^ (k + 1) * g.1.1 0 0 ^ (k + 1) = 1 := by rw [← mul_pow, c, one_pow]
    have d' : conj (g.1.1 1 1) ^ (k + 1) * g.1.1 1 1 ^ (k + 1) = 1 := by rw [← mul_pow, d, one_pow]
    simp [pw, Matrix.mulVec, dotProduct, Fin.sum_univ_two, a, b]
    linear_combination (conj (u 0) * w 0) * c' + (conj (u 1) * w 1) * d'
  · have c' : conj (g.1.1 0 1) ^ (k + 1) * g.1.1 0 1 ^ (k + 1) = 1 := by rw [← mul_pow, c, one_pow]
    have d' : conj (g.1.1 1 0) ^ (k + 1) * g.1.1 1 0 ^ (k + 1) = 1 := by rw [← mul_pow, d, one_pow]
    simp [pw, Matrix.mulVec, dotProduct, Fin.sum_univ_two, a, b]
    linear_combination (conj (u 1) * w 1) * c' + (conj (u 0) * w 0) * d'

lemma hS_tE (m : ℕ) (u w : Fin 2 → ℂ) : hS (tE m u) (tE m w) = conj (hS u w) := by
  have h : ((-1 : ℂ) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; norm_num
  rw [tE_apply, tE_apply, hS_apply, hS_apply]
  simp
  linear_combination (u 1 * conj (w 1)) * h

lemma eps_unit (g : axial) : conj (eps g.1.1) * eps g.1.1 = 1 := by
  rcases axial_unit g with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ <;> simp only [eps, a, b, mul_zero, add_zero,
    zero_add, map_mul]
  · linear_combination (conj (g.1.1 1 1) * g.1.1 1 1) * c + d
  · linear_combination (conj (g.1.1 1 0) * g.1.1 1 0) * c + d

/-- **The forms of the channels are invariant.** -/
theorem hL_inv : ∀ x, InvS (τ x) (hL x)
  | .zp => fun g u w => by
    change conj (cj (antiT g) u) * cj (antiT g) w = cj (antiT g) (conj u * w)
    cases antiT g <;> simp [cj]
  | .zm => invS_ofLinT (h := hC) rhoM Complex.conjAe.toLinearMap
    (hl := fun g c z => by change eps g.1.1 * (c * z) = c * (eps g.1.1 * z); ring) (hT := fun c z => by simp)
    (fun g u w => by
      change conj (eps g.1.1 * u) * (eps g.1.1 * w) = conj u * w
      rw [map_mul]
      linear_combination (conj u * w) * eps_unit g)
    (fun u w => by
      change conj (conj u) * conj w = conj (conj u * w)
      simp)
  | .e k => invS_ofLinT (h := hS) (rho k) (tE (k + 1))
    (hl := fun _ c v => lin_smul _ c v) (hT := tE_anti (k + 1)) (fun g u w => hS_rho k g u w)
    (fun u w => hS_tE (k + 1) u w)

lemma hS_std (i j : Fin 2) :
    hS (Pi.basisFun ℂ (Fin 2) i) (Pi.basisFun ℂ (Fin 2) j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [hS_apply]

lemma hC_one (i j : Fin 1) :
    hC (Module.Basis.singleton (Fin 1) ℂ i) (Module.Basis.singleton (Fin 1) ℂ j) = if i = j then 1 else 0 := by
  simp [hC_apply, Subsingleton.elim i j]

/-- **The forms of the channels are positive.** -/
theorem hL_pos : ∀ x, IsPosHerm (hL x)
  | .zp => posHerm_of_basis (Module.Basis.singleton (Fin 1) ℂ) hC_one
  | .zm => posHerm_of_basis (Module.Basis.singleton (Fin 1) ℂ) hC_one
  | .e _ => posHerm_of_basis (Pi.basisFun ℂ (Fin 2)) hS_std

/-- **Time reversal is central.** -/
lemma tr_comm (g : axial × Multiplicative (ZMod 4)) : tr * g = g * tr :=
  Prod.ext (by simp) (mul_comm _ _)

/-- The bilinear forms `β_t` of the channels. -/
noncomputable abbrev βL (x : Ch) : Bil (X x) := βt (τ x) (hL x) tr anti_tr

/-! ### The shell `E_{2Λ} ⊗ E₁` -/

variable (j : ℕ)

/-- **The spin-orbitals of `Λ = j + 1`**: `E_{2Λ} ⊗ E₁`. -/
noncomputable abbrev ρπ := (τ (.e (2 * j + 1))).tprod (τ (.e 0))

/-- `β_t` of `E_m` for the standard form. -/
noncomputable abbrev βS (k : ℕ) : Bil (X (.e k)) := βt (τ (.e k)) hS tr anti_tr

/-- **The Hermitian form of the shell.** -/
noncomputable abbrev hπ := hermOf (ρπ j) (tForm (βS (2 * j + 1)) (βS 0)) tr⁻¹ (anti_inv gradingT anti_tr)

/-- **The bilinear form of the shell**, `β_t` for `hπ`. -/
noncomputable abbrev βπ := βt (ρπ j) (hπ j) tr anti_tr

/-- The orthonormal basis of the shell. -/
noncomputable def bπ : Module.Basis (Fin 4) ℂ (X (.e (2 * j + 1)) ⊗[ℂ] X (.e 0)) :=
  ((Pi.basisFun ℂ (Fin 2)).tensorProduct (Pi.basisFun ℂ (Fin 2))).reindex finProdFinEquiv

/-- The dual basis for `βπ`. -/
noncomputable def bsπ (i : Fin 4) : X (.e (2 * j + 1)) ⊗[ℂ] X (.e 0) := (ρπ j).op tr⁻¹ (bπ j i)

lemma hbπ (a b : Fin 4) : hπ j (bπ j a) (bπ j b) = if a = b then 1 else 0 := by
  rw [bπ, Module.Basis.reindex_apply, Module.Basis.reindex_apply]
  refine (herm_tprod_basis (hg := gradingT) _ _ hS_std hS_std anti_tr _ _).trans ?_
  simp [finProdFinEquiv.symm.injective.eq_iff]

lemma hπ_pos : IsPosHerm (hπ j) := posHerm_of_basis (bπ j) (hbπ j)

lemma hπ_inv : InvS (ρπ j) (hπ j) :=
  hermOf_inv (tForm_inv (βt_inv anti_tr (hL_inv (.e _)) tr_comm) (βt_inv anti_tr (hL_inv (.e 0)) tr_comm)) _ tr_comm

lemma Tsq_e0 (w : X (.e 0)) : (τ (.e 0)).op tr ((τ (.e 0)).op tr w) = -w := by
  rw [op_T, op_T]
  funext i
  fin_cases i <;> simp

/-- **`T² = -1` on the spin-orbitals.** -/
lemma Tsq_π (v : X (.e (2 * j + 1)) ⊗[ℂ] X (.e 0)) : (ρπ j).op tr ((ρπ j).op tr v) = -v := by
  induction v using TensorProduct.inductionOn with
  | tmul u w => rw [tprod_tmul, tprod_tmul, Tsq_e j u, Tsq_e0, one_smul, tmul_neg]
  | add x y hx hy => rw [map_add, map_add, hx, hy, neg_add]

lemma βπ_anti (u w : X (.e (2 * j + 1)) ⊗[ℂ] X (.e 0)) : βπ j w u = -βπ j u w :=
  βt_anti (hπ_pos j) (hπ_inv j) anti_tr (Tsq_π j) u w

lemma βπ_nondeg : Nondeg (βπ j) := fun w hw =>
  βt_nondeg (ρ := ρπ j) (hπ_pos j) anti_tr w fun u => by rw [βπ_anti, hw u, neg_zero]

lemma βπ_dual (a b : Fin 4) : βπ j (bsπ j a) (bπ j b) = if a = b then 1 else 0 :=
  βt_dual anti_tr (bπ j) (hbπ j) a b

lemma βπ_inv : Inv (ρπ j) (βπ j) := βt_inv anti_tr (hπ_inv j) tr_comm

/-! ### Conventions -/

/-- **No electrons**: the channel `0⁺`. -/
noncomputable def DP0 : Decomp (extCor gradingT (ρπ j) 0) τ (fun x => {_i : Fin 1 // Ch.zp = x}) :=
  (Decomp.self τ .zp).pull (vacEquiv (E := X (.e (2 * j + 1)) ⊗[ℂ] X (.e 0))).symm
    (Comm.symm (f := vacEquiv) (comm_vac (ρπ j) gradingT))

/-- **One electron**: the couplings `E_{2Λ} ⊗ E₁ → E_{2Λ+1}, E_{2Λ-1}`. -/
noncomputable def DP1 : Decomp (extCor gradingT (ρπ j) 1) τ (L (.e (2 * j + 1)) (.e 0)) :=
  (coup (.e (2 * j + 1)) (.e 0)).pull (oneEquiv ℂ _) (comm_one gradingT (ρπ j))

/-- Conventions of the primitive states exist. -/
theorem exP (m : ℕ) : ∃ (k : ℕ) (cls : Fin k → Ch), Nonempty (Decomp (subCor (extCor gradingT (ρπ j) (m + 2)) _
    (prim_inv (bπ j) (bsπ j) (βπ_anti j) (βπ_nondeg j) (βπ_dual j) (βπ_inv j) (m := m))) τ
      (fun x => {i : Fin k // cls i = x})) := by
  obtain ⟨k, cls, ⟨D⟩⟩ := exists_ext gradingT distinct (coup (.e (2 * j + 1)) (.e 0))
    (fun x => (coup (.e (2 * j + 1)) (.e 0)).tree distinct fun y => coup y x) (m + 1)
  exact exists_sub D distinct _ (comm_subCor _ _ _) Subtype.val_injective

/-- The labels of the primitive states. -/
noncomputable def kP (m : ℕ) : ℕ := (exP j m).choose

/-- The channels of the primitive states. -/
noncomputable def clsP (m : ℕ) : Fin (kP j m) → Ch := (exP j m).choose_spec.choose

/-- **Conventions of the primitive states.** -/
noncomputable def DPs (m : ℕ) : Decomp (subCor (extCor gradingT (ρπ j) (m + 2)) _
    (prim_inv (bπ j) (bsπ j) (βπ_anti j) (βπ_nondeg j) (βπ_dual j) (βπ_inv j) (m := m))) τ
      (fun x => {i : Fin (kP j m) // clsP j m i = x}) :=
  (exP j m).choose_spec.choose_spec.some

/-- **Orthonormal seniority conventions of `Λⁿ` exist**, `n ≤ 2` (`Λ = j + 1`; `j = 0` is `π`): gauges of `DP0`, `DP1`,
`DPs` such that all `senConv n` have the Gram matrices `1` for `extForm βπ n` and the forms `βL` of the channels. -/
theorem exists_senConv_pi :
    type_of% (exists_senConv_on (bπ j) (bsπ j) (βπ_anti j) (βπ_nondeg j) (βπ_dual j) (βπ_inv j) (DP0 j) (DP1 j)
      (DPs j) (bπ j) (hbπ j) anti_tr tr_comm rfl distinct endo_real hL_pos hL_inv) :=
  exists_senConv_on (bπ j) (bsπ j) (βπ_anti j) (βπ_nondeg j) (βπ_dual j) (βπ_inv j) (DP0 j) (DP1 j)
    (DPs j) (bπ j) (hbπ j) anti_tr tr_comm rfl distinct endo_real hL_pos hL_inv

/-- In a shell of four spin-orbitals, `L|0⟩` (two electrons, depth `1`) is normalized by `c² = 8`. -/
lemma senQ_pi {C : Type*} {RP0 RP1 : C → Type} {RPs : ℕ → C → Type} {x : C}
    (r : senLab RP0 RP1 RPs 0 x) : senQ 4 0 r = 8 := by
  simp [senQ, senLab.dep]
  norm_num

end LinMol
