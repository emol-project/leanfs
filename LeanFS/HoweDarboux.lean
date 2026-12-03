import LeanFS.HoweLef
import LeanFS.QuasiSpin

/-!
# Howe duality, the symplectic side, S1: Darboux bases (stage 192)

The irreducibility of the primitive states `P_m` under `SpG β` (later stages) is proved in a basis adapted to `β`.
Mathlib has the symplectic group as matrices but not the existence of such a basis, so it is proved here.

* `Darboux β Ω` : vectors `e₁, …, e_Ω`, `f₁, …, f_Ω` with **`β(eᵢ, fⱼ) = δᵢⱼ`, `β(eᵢ, eⱼ) = β(fᵢ, fⱼ) = 0`**;
  `Darboux.vec` (`e` then `f`) and `Darboux.dualv` (`-f` then `e`) are dual for `β` (`dualv_vec`), so `vec` is
  linearly independent (`linIndep_of_dual`, `Darboux.linIndep`) and a basis when `dim E = 2Ω` (`Darboux.basis`).
* **`exists_darboux`** : **every nondegenerate antisymmetric form on a finite-dimensional space has a Darboux basis**,
  and `dim E = 2Ω` (induction on the dimension: a pair `u, w` with `β(u, w) = 1` and the joint kernel of `β(u, ·)`,
  `β(w, ·)`, on which `β` is again nondegenerate); `exists_darboux_of` : `Ω = Ωo` when `N = 2Ωo`.
* `Darboux.basisN`, `Darboux.bsN`, `Darboux.hdN` : the same basis indexed by `Fin N`, with its dual, in the form used by
  `Lp`, `Λp` and `primS`.
* **`Lp_darboux`**, **`Λp_darboux`** : in any basis with its dual, **`L x = -2 ∑ᵢ eᵢ ∧ fᵢ ∧ x`** and
  **`Λ x = -2 ∑ᵢ ι(eᵢ) ι(fᵢ) x`** (`Lp_indep`, `Λp_indep`); `primS_indep` : `P_m` does not depend on the basis.
-/

open TensorProduct

namespace Corep

section Darboux

universe u

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- `β(u, u) = 0` for an antisymmetric form. -/
lemma self_zero {β : Bil E} (hβ : ∀ u w, β w u = -β u w) (u : E) : β u u = 0 := by
  have h : (2 : ℂ) * β u u = 0 := by linear_combination hβ u u
  exact (mul_eq_zero.mp h).resolve_left two_ne_zero

/-- A family with a dual family for `β` is linearly independent. -/
lemma linIndep_of_dual {β : Bil E} {ι : Type*} [Fintype ι] [DecidableEq ι] (v g : ι → E)
    (h : ∀ a b, β (g a) (v b) = if a = b then 1 else 0) : LinearIndependent ℂ v := by
  rw [Fintype.linearIndependent_iff]
  intro c hc a
  have := congrArg (β (g a)) hc
  simpa only [map_sum, map_smul, smul_eq_mul, h, map_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true] using this

/-- **A Darboux basis** of `β`: `β(eᵢ, fⱼ) = δᵢⱼ`, `β(eᵢ, eⱼ) = β(fᵢ, fⱼ) = 0`. -/
structure Darboux (β : Bil E) (Ω : ℕ) where
  /-- The first half (a Lagrangian subspace). -/
  e : Fin Ω → E
  /-- The second half. -/
  f : Fin Ω → E
  ef : ∀ i j, β (e i) (f j) = if i = j then 1 else 0
  ee : ∀ i j, β (e i) (e j) = 0
  ff : ∀ i j, β (f i) (f j) = 0

namespace Darboux

variable {β : Bil E} {Ω : ℕ} (D : Darboux β Ω)

lemma fe (hβ : ∀ u w, β w u = -β u w) (i j : Fin Ω) : β (D.f i) (D.e j) = if i = j then -1 else 0 := by
  rw [hβ (D.e j) (D.f i), D.ef]
  by_cases h : i = j
  · simp [h]
  · simp [h, Ne.symm h]

/-- The basis vectors, `e` then `f`. -/
def vec : Fin Ω ⊕ Fin Ω → E := Sum.elim D.e D.f

/-- The dual vectors, `-f` then `e`. -/
def dualv : Fin Ω ⊕ Fin Ω → E := Sum.elim (fun i => -D.f i) D.e

variable (hβ : ∀ u w, β w u = -β u w)
include hβ

lemma dualv_vec (a b : Fin Ω ⊕ Fin Ω) : β (D.dualv a) (D.vec b) = if a = b then 1 else 0 := by
  rcases a with i | i <;> rcases b with j | j
  · simp only [dualv, vec, Sum.elim_inl, map_neg, LinearMap.neg_apply, D.fe hβ, Sum.inl.injEq]
    split_ifs <;> simp
  · simp [dualv, vec, D.ff]
  · simp [dualv, vec, D.ee]
  · simp [dualv, vec, D.ef]

lemma linIndep : LinearIndependent ℂ D.vec := linIndep_of_dual D.vec D.dualv (D.dualv_vec hβ)

/-- **The Darboux basis**, when `dim E = 2Ω`. -/
noncomputable def basis [FiniteDimensional ℂ E] (h : Module.finrank ℂ E = 2 * Ω) :
    Module.Basis (Fin Ω ⊕ Fin Ω) ℂ E :=
  basisOfLinearIndependentOfCardEqFinrank' D.vec (D.linIndep hβ) (by simp [h, two_mul])

lemma basis_apply [FiniteDimensional ℂ E] (h : Module.finrank ℂ E = 2 * Ω) (a : Fin Ω ⊕ Fin Ω) :
    D.basis hβ h a = D.vec a := by
  simp only [basis, basisOfLinearIndependentOfCardEqFinrank', Module.Basis.mk_apply]

end Darboux

/-- The step of the induction: a nondegenerate antisymmetric form has a Darboux basis. -/
theorem exists_darboux_aux (n : ℕ) : ∀ (F : Type u) [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    (γ : Bil F), (∀ u w, γ w u = -γ u w) → Nondeg γ → Module.finrank ℂ F = n →
    ∃ Ω, n = 2 * Ω ∧ Nonempty (Darboux γ Ω) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro F _ _ _ γ hγ hn hF
  by_cases hz : n = 0
  · exact ⟨0, by omega, ⟨⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩⟩⟩
  have : Nontrivial F := Module.finrank_pos_iff.mp (show 0 < Module.finrank ℂ F by omega)
  obtain ⟨u, hu⟩ := exists_ne (0 : F)
  obtain ⟨w0, hw0⟩ : ∃ w0, γ u w0 ≠ 0 := by
    by_contra h
    simp only [not_exists, ne_eq, not_not] at h
    exact hu (hn u fun x => by rw [hγ u x, h x, neg_zero])
  set w := (γ u w0)⁻¹ • w0 with hw
  have huw : γ u w = 1 := by simp [hw, map_smul, inv_mul_cancel₀ hw0]
  have hwu : γ w u = -1 := by rw [hγ u w, huw]
  have huu := self_zero hγ u
  have hww := self_zero hγ w
  let φ : F →ₗ[ℂ] (Fin 2 → ℂ) := LinearMap.pi ![γ u, γ w]
  have hK : ∀ x : F, x ∈ LinearMap.ker φ ↔ γ u x = 0 ∧ γ w x = 0 := fun x => by
    simp [φ, funext_iff, Fin.forall_fin_two]
  have hsurj : Function.Surjective φ := fun y => ⟨y 0 • w - y 1 • u, by
    funext i
    fin_cases i <;> simp [φ, huw, huu, hww, hwu]⟩
  have hrank := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun, hF] at hrank
  let K := LinearMap.ker φ
  let γ' : Bil K := γ.compl₁₂ K.subtype K.subtype
  have hγ' : ∀ a b, γ' b a = -γ' a b := fun a b => hγ (a : F) b
  have hn' : Nondeg γ' := fun x hx => by
    have hxK := (hK x).mp x.2
    have hz : ∀ z : F, γ z x = 0 := fun z => by
      have hz' : z - γ u z • w + γ w z • u ∈ K := (hK _).mpr ⟨by simp [huw, huu], by simp [hww, hwu]⟩
      have h0 := hx ⟨_, hz'⟩
      simp only [γ', LinearMap.compl₁₂_apply, Submodule.subtype_apply, map_add, map_sub, map_smul,
        LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hxK.1, hxK.2,
        mul_zero, sub_zero, add_zero] at h0
      exact h0
    exact Subtype.ext (hn (x : F) hz)
  have hKr : Module.finrank ℂ K = n - 2 := by
    show Module.finrank ℂ (LinearMap.ker φ) = n - 2
    omega
  obtain ⟨Ω', hΩ', ⟨D'⟩⟩ := ih (n - 2) (by omega) K γ' hγ' hn' hKr
  have mK : ∀ x : K, γ u x = 0 ∧ γ w x = 0 := fun x => (hK x).mp x.2
  have mK' : ∀ x : K, γ (x : F) u = 0 ∧ γ (x : F) w = 0 := fun x => by
    rw [hγ u (x : F), hγ w (x : F), (mK x).1, (mK x).2, neg_zero]
    exact ⟨rfl, rfl⟩
  refine ⟨Ω' + 1, by omega, ⟨⟨Fin.cons u fun i => (D'.e i : F), Fin.cons w fun i => (D'.f i : F), ?_, ?_, ?_⟩⟩⟩
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simp [huw]
    · simp [(mK _).1, (Fin.succ_ne_zero j).symm]
    · simp [(mK' _).2, Fin.succ_ne_zero i]
    · simpa [γ', Fin.succ_inj] using D'.ef i j
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simp [huu]
    · simp [(mK _).1]
    · simp [(mK' _).1]
    · simpa [γ'] using D'.ee i j
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simp [hww]
    · simp [(mK _).2]
    · simp [(mK' _).2]
    · simpa [γ'] using D'.ff i j

/-- **Every nondegenerate antisymmetric form on a finite-dimensional space has a Darboux basis**, `dim E = 2Ω`. -/
theorem exists_darboux [FiniteDimensional ℂ E] {β : Bil E} (hβ : ∀ u w, β w u = -β u w) (hn : Nondeg β) :
    ∃ Ω, Module.finrank ℂ E = 2 * Ω ∧ Nonempty (Darboux β Ω) :=
  exists_darboux_aux _ E β hβ hn rfl

variable {β : Bil E} {N : ℕ}

/-- With a basis of `N = 2Ωo` vectors, a Darboux basis of `Ωo` pairs. -/
theorem exists_darboux_of (e : Module.Basis (Fin N) ℂ E) (hβ : ∀ u w, β w u = -β u w) (hn : Nondeg β) {Ωo : ℕ}
    (hN : N = 2 * Ωo) : Nonempty (Darboux β Ωo) := by
  have : Module.Finite ℂ E := Module.Finite.of_basis e
  obtain ⟨Ω, hΩ, hD⟩ := exists_darboux hβ hn
  have : Ω = Ωo := by rw [Module.finrank_eq_card_basis e, Fintype.card_fin] at hΩ; omega
  exact this ▸ hD

namespace Darboux

variable {Ω : ℕ} (D : Darboux β Ω)

/-- `Fin Ω ⊕ Fin Ω ≃ Fin N`. -/
def idxN (hN : N = 2 * Ω) : Fin Ω ⊕ Fin Ω ≃ Fin N := finSumFinEquiv.trans (finCongr (by omega))

variable (hβ : ∀ u w, β w u = -β u w)

/-- The Darboux basis indexed by `Fin N`. -/
noncomputable def basisN (e : Module.Basis (Fin N) ℂ E) (hN : N = 2 * Ω) : Module.Basis (Fin N) ℂ E :=
  have : Module.Finite ℂ E := Module.Finite.of_basis e
  (D.basis hβ (by rw [Module.finrank_eq_card_basis e, Fintype.card_fin, hN])).reindex (idxN hN)

/-- Its dual vectors. -/
def bsN (hN : N = 2 * Ω) : Fin N → E := D.dualv ∘ (idxN hN).symm

lemma basisN_apply (e : Module.Basis (Fin N) ℂ E) (hN : N = 2 * Ω) (i : Fin N) :
    D.basisN hβ e hN i = D.vec ((idxN hN).symm i) := by
  simp only [basisN, Module.Basis.reindex_apply, basis_apply]

lemma hdN (e : Module.Basis (Fin N) ℂ E) (hN : N = 2 * Ω) (i j : Fin N) :
    β (D.bsN hN i) (D.basisN hβ e hN j) = if i = j then 1 else 0 := by
  rw [basisN_apply, bsN, Function.comp_apply, D.dualv_vec hβ]
  simp only [EmbeddingLike.apply_eq_iff_eq]

end Darboux

variable (e : Module.Basis (Fin N) ℂ E) (bs : Fin N → E) (hβ : ∀ u w, β w u = -β u w)
  (hd : ∀ i j, β (bs i) (e j) = if i = j then 1 else 0)
include hβ hd

/-- **`L x = -2 ∑ᵢ eᵢ ∧ fᵢ ∧ x`** in a Darboux basis. -/
theorem Lp_darboux {Ω : ℕ} (D : Darboux β Ω) (hN : N = 2 * Ω) (x : ExteriorAlgebra ℂ E) :
    Lp e bs x = -2 • ∑ i, ExteriorAlgebra.ι ℂ (D.e i) * (ExteriorAlgebra.ι ℂ (D.f i) * x) := by
  rw [Lp_indep hβ e bs hd (D.basisN hβ e hN) (D.bsN hN) (D.hdN hβ e hN), Lp,
    ← (Darboux.idxN hN).sum_comp, Fintype.sum_sum_type]
  simp only [Darboux.basisN_apply, Darboux.bsN, Function.comp_apply, Equiv.symm_apply_apply, Darboux.vec,
    Darboux.dualv, Sum.elim_inl, Sum.elim_inr, map_neg, neg_mul]
  have h : ∀ i, ExteriorAlgebra.ι ℂ (D.f i) * (ExteriorAlgebra.ι ℂ (D.e i) * x)
      = -(ExteriorAlgebra.ι ℂ (D.e i) * (ExteriorAlgebra.ι ℂ (D.f i) * x)) := fun i => by
    rw [← mul_assoc, ← mul_assoc, ι_swap, neg_mul]
  simp only [mul_neg, h, Finset.sum_neg_distrib]
  rw [neg_smul, two_smul, neg_add]

/-- **`Λ x = -2 ∑ᵢ ι(eᵢ) ι(fᵢ) x`** in a Darboux basis. -/
theorem Λp_darboux {Ω : ℕ} (D : Darboux β Ω) (hN : N = 2 * Ω) (x : ExteriorAlgebra ℂ E) :
    Λp e bs β x = -2 • ∑ i, iw β (D.e i) (iw β (D.f i) x) := by
  rw [Λp_indep hβ e bs hd (D.basisN hβ e hN) (D.bsN hN) (D.hdN hβ e hN), Λp,
    ← (Darboux.idxN hN).sum_comp, Fintype.sum_sum_type]
  simp only [Darboux.basisN_apply, Darboux.bsN, Function.comp_apply, Equiv.symm_apply_apply, Darboux.vec,
    Darboux.dualv, Sum.elim_inl, Sum.elim_inr]
  have hneg : ∀ i, iw β (D.e i) (iw β (-D.f i) x) = -iw β (D.e i) (iw β (D.f i) x) := fun i => by
    simp [iw]
  have hc : ∀ i, iw β (D.f i) (iw β (D.e i) x) = -iw β (D.e i) (iw β (D.f i) x) := fun i => by
    simp only [iw]
    exact CliffordAlgebra.contractLeft_comm _ _ _
  simp only [hneg, hc, Finset.sum_neg_distrib]
  rw [neg_smul, two_smul, neg_add]

/-- `P_m` does not depend on the basis. -/
theorem primS_indep {N' : ℕ} (e' : Module.Basis (Fin N') ℂ E) (bs' : Fin N' → E)
    (hd' : ∀ i j, β (bs' i) (e' j) = if i = j then 1 else 0) (m : ℕ) :
    primS e bs β m = primS e' bs' β m := by
  ext x
  simp only [mem_primS, Λp_indep hβ e bs hd e' bs' hd']

end Darboux

end Corep
