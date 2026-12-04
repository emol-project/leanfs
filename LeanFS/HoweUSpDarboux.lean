import LeanFS.HoweUSp

/-!
# Howe duality: a Darboux basis adapted to time reversal (stage 213)

`irr_primS_usp` and `hom_primS_eq_zero_usp` (stages 211, 212) assume a Darboux basis with `t eᵢ = fᵢ`. This file
proves that one exists when the Hermitian form `H(u, w) = β(u, t w)` is positive definite, the physical case
(`β(eᵢ, t eᵢ) = β(eᵢ, fᵢ) = 1`):

* `tform_conj` : **`H` is Hermitian**, `β(w, t u) = conj β(u, t w)`; `tform_real` : `β(u, t u)` is real.
* `exists_tfam` : for `k ≤ Ω` there are `e₁, …, e_k` with `β(eᵢ, eⱼ) = 0` and `β(eᵢ, t eⱼ) = δᵢⱼ`: the joint kernel of
  the `2k` forms `β(·, eᵢ)`, `β(·, t eᵢ)` has dimension `≥ 2Ω - 2k > 0`, and a vector `u ≠ 0` in it, divided by
  `√β(u, t u)`, extends the family (Gram–Schmidt, no induction on subspaces).
* **`exists_darboux_t`** : **a Darboux basis with `t eᵢ = fᵢ` exists** (`fᵢ = t eᵢ`).
* **`irr_primS_usp_pos`**, **`hom_primS_eq_zero_usp_pos`** : the `P_m` are irreducible and pairwise non-isomorphic
  under `USp` when `H` is positive definite.
-/

open ComplexConjugate

namespace Corep

section TDarboux

variable {E : Type} [AddCommGroup E] [Module ℂ E] {β : Bil E} (hβ : ∀ u w, β w u = -β u w)
variable {t : E →ₗ⋆[ℂ] E} (htt : ∀ u, t (t u) = -u) (htβ : ∀ u w, β (t u) (t w) = conj (β u w))

include hβ htt htβ in
/-- **`H(u, w) = β(u, t w)` is Hermitian.** -/
lemma tform_conj (u w : E) : β w (t u) = conj (β u (t w)) := by
  rw [← htβ, htt, map_neg]
  exact hβ (t u) w

include hβ htt htβ in
/-- `β(u, t u)` is real. -/
lemma tform_real (u : E) : conj (β u (t u)) = β u (t u) := (tform_conj hβ htt htβ u u).symm

include hβ htt htβ in
/-- For `k ≤ Ω`, a family `e₁, …, e_k` with `β(eᵢ, eⱼ) = 0` and `β(eᵢ, t eⱼ) = δᵢⱼ`, when `β(u, t u) > 0` for
`u ≠ 0`. -/
theorem exists_tfam [FiniteDimensional ℂ E] {Ω : ℕ} (hdim : Module.finrank ℂ E = 2 * Ω)
    (hpos : ∀ u, u ≠ 0 → 0 < (β u (t u)).re) : ∀ k ≤ Ω, ∃ e : Fin k → E,
      (∀ i j, β (e i) (e j) = 0) ∧ ∀ i j, β (e i) (t (e j)) = if i = j then 1 else 0 := by
  intro k
  induction k with
  | zero => intro _; exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    intro hk
    obtain ⟨e, hee, het⟩ := ih (by omega)
    let Φ : E →ₗ[ℂ] (Fin k ⊕ Fin k → ℂ) := LinearMap.pi fun s => β.flip (Sum.elim e (fun i => t (e i)) s)
    have hker : LinearMap.ker Φ ≠ ⊥ := by
      intro h
      have h1 := LinearMap.finrank_range_add_finrank_ker Φ
      rw [h, finrank_bot, add_zero, hdim] at h1
      have h2 := Submodule.finrank_le (LinearMap.range Φ)
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at h2
      omega
    obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    have hu1 : ∀ i, β u (e i) = 0 := fun i => by
      simpa [Φ] using congrFun (LinearMap.mem_ker.mp hu) (Sum.inl i)
    have hu2 : ∀ i, β u (t (e i)) = 0 := fun i => by
      simpa [Φ] using congrFun (LinearMap.mem_ker.mp hu) (Sum.inr i)
    set c := (β u (t u)).re with hcdef
    have hc : 0 < c := hpos u hu0
    have hz : β u (t u) = (c : ℂ) := Complex.ext rfl (by
      rw [Complex.ofReal_im]; exact Complex.conj_eq_iff_im.mp (tform_real hβ htt htβ u))
    set r : ℝ := (Real.sqrt c)⁻¹
    set v : E := (r : ℂ) • u
    have hr : r * (r * c) = 1 := by
      rw [← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hc.le, inv_mul_cancel₀ hc.ne']
    have hvv : β v (t v) = 1 := by
      simp only [v, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, Complex.conj_ofReal, RingHom.id_apply, hz]
      exact_mod_cast hr
    have hv1 : ∀ i, β v (e i) = 0 := fun i => by
      simp only [v, map_smul, LinearMap.smul_apply, hu1, smul_zero]
    have hv2 : ∀ i, β v (t (e i)) = 0 := fun i => by
      simp only [v, map_smul, LinearMap.smul_apply, hu2, smul_zero]
    refine ⟨Fin.cons v e, fun i j => ?_, fun i j => ?_⟩
    · cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ]
      · exact self_zero hβ v
      · exact hv1 _
      · rw [hβ, hv1, neg_zero]
      · exact hee _ _
    · cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ]
      · simpa using hvv
      · rw [hv2]; simp [(Fin.succ_ne_zero _).symm]
      · rw [tform_conj hβ htt htβ, hv2, map_zero]; simp [Fin.succ_ne_zero]
      · rw [het]; simp [Fin.succ_inj]

include hβ htt htβ in
/-- **A Darboux basis adapted to time reversal exists**: `t eᵢ = fᵢ`, when `β(u, t u) > 0` for `u ≠ 0`. -/
theorem exists_darboux_t [FiniteDimensional ℂ E] {Ω : ℕ} (hdim : Module.finrank ℂ E = 2 * Ω)
    (hpos : ∀ u, u ≠ 0 → 0 < (β u (t u)).re) : ∃ D : Darboux β Ω, ∀ i, t (D.e i) = D.f i := by
  obtain ⟨e, hee, het⟩ := exists_tfam hβ htt htβ hdim hpos Ω le_rfl
  exact ⟨⟨e, fun i => t (e i), het, hee, fun i j => by rw [htβ, hee, map_zero]⟩, fun i => rfl⟩

variable {Ω N : ℕ} (eb : Module.Basis (Fin N) ℂ E) (hN : N = 2 * Ω) (bs : Fin N → E)
  (hd : ∀ i j, β (bs i) (eb j) = if i = j then 1 else 0) (hn : Nondeg β)

include hβ htt htβ hn hN hd in
/-- **`P_m` is irreducible under `USp`** (`m ≤ Ω`) when `β(u, t u) > 0` for `u ≠ 0`. -/
theorem irr_primS_usp_pos (hpos : ∀ u, u ≠ 0 → 0 < (β u (t u)).re) {m : ℕ} (hm : m ≤ Ω)
    {U : Submodule ℂ (ExteriorAlgebra ℂ E)} (hUP : U ≤ primS eb bs β m)
    (hU : ∀ g ∈ USp β t, ∀ x ∈ U, ExteriorAlgebra.map (g : E →ₗ[ℂ] E) x ∈ U) : U = ⊥ ∨ U = primS eb bs β m := by
  have : FiniteDimensional ℂ E := Module.Finite.of_basis eb
  have hdim : Module.finrank ℂ E = 2 * Ω := by rw [Module.finrank_eq_card_basis eb, Fintype.card_fin, hN]
  obtain ⟨D, htD⟩ := exists_darboux_t hβ htt htβ hdim hpos
  exact irr_primS_usp hβ htt htβ eb hN bs hd hn D htD hm hUP hU

include hβ htt htβ hn hN hd in
/-- **`P_m` and `P_m'` are not isomorphic under `USp`** for `m ≠ m'` (`m, m' ≤ Ω`) when `β(u, t u) > 0` for
`u ≠ 0`: a linear map `P_m → P_m'` that commutes with `USp` is zero. -/
theorem hom_primS_eq_zero_usp_pos (hpos : ∀ u, u ≠ 0 → 0 < (β u (t u)).re) {m m' : ℕ} (hm : m ≤ Ω)
    (hm' : m' ≤ Ω) (hmm : m ≠ m') (φ : primS eb bs β m →ₗ[ℂ] primS eb bs β m')
    (hφ : ∀ g ∈ USp β t, ∀ x y : primS eb bs β m, (y : ExteriorAlgebra ℂ E) =
      ExteriorAlgebra.map (g : E →ₗ[ℂ] E) x →
      (φ y : ExteriorAlgebra ℂ E) = ExteriorAlgebra.map (g : E →ₗ[ℂ] E) (φ x)) : φ = 0 := by
  have : FiniteDimensional ℂ E := Module.Finite.of_basis eb
  have hdim : Module.finrank ℂ E = 2 * Ω := by rw [Module.finrank_eq_card_basis eb, Fintype.card_fin, hN]
  obtain ⟨D, htD⟩ := exists_darboux_t hβ htt htβ hdim hpos
  exact hom_primS_eq_zero_usp hβ htt htβ eb hN bs hd hn D htD hm hm' hmm φ hφ

end TDarboux

end Corep
