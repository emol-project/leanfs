import LeanFS.GramON

/-!
# Positive Hermitian forms of many electrons and of products

* `hermOf` : the Hermitian form `H(x, y) = γ(t⁻¹ x, y)` of a bilinear form `γ`; `γ(x, y) = H(t x, y)`
  (`hermOf_op`); invariant if `γ` is and `t` is central (`hermOf_inv`). `hermN` is `hermOf` of `extForm`.
* `posHerm_of_basis` : a form with an orthonormal basis is a positive Hermitian form.
* **`posHerm_ext`** : if the orbitals have an orthonormal basis, the form of `n` electrons is positive; the products
  `b_(i₁) ∧ … ∧ b_(iₙ)`, `i₁ < … < iₙ`, are orthonormal (`hermN_basis`).
* **`posHerm_tprod`** : the same for the form of a product `E ⊗ F` (`herm_tprod_basis`).
-/

open TensorProduct exteriorPower ComplexConjugate Set.powersetCard

namespace Corep

variable {G : Type*} [Group G] {anti : G → Bool}
variable {F : Type*} [AddCommGroup F] [Module ℂ F]

lemma anti_inv (hg : IsGrading anti) {t : G} (ht : anti t = true) : anti t⁻¹ = true := by
  have h := hg t t⁻¹
  rw [mul_inv_cancel, hg.one, ht] at h
  cases h' : anti t⁻¹ <;> simp_all

/-- The Hermitian form `H(x, y) = γ(s x, y)` for an antilinear `s` (`s = t⁻¹`). -/
noncomputable def hermOf (σ : Cor anti F) (γ : Bil F) (s : G) (hs : anti s = true) : F →ₗ⋆[ℂ] F →ₗ[ℂ] ℂ where
  toFun x := γ (σ.op s x)
  map_add' a b := by rw [map_add, map_add]
  map_smul' c x := by
    rw [σ.semilinear, hs, ite_eq_left rfl, map_smul]

lemma hermOf_apply (σ : Cor anti F) (γ : Bil F) (s : G) (hs : anti s = true) (x y : F) :
    hermOf σ γ s hs x y = γ (σ.op s x) y := rfl

/-- `γ(x, y) = H(t x, y)`. -/
lemma hermOf_op (σ : Cor anti F) (γ : Bil F) {t : G} (hs : anti t⁻¹ = true) (x y : F) :
    γ x y = hermOf σ γ t⁻¹ hs (σ.op t x) y := by
  rw [hermOf_apply]
  congr 2
  simp

/-- **Invariant** if `γ` is and `t` is central. -/
theorem hermOf_inv {σ : Cor anti F} {γ : Bil F} (hγ : Inv σ γ) {t : G} (hs : anti t⁻¹ = true)
    (hc : ∀ g, t * g = g * t) : InvS σ (hermOf σ γ t⁻¹ hs) := fun g x y => by
  have hc' : t⁻¹ * g = g * t⁻¹ := ((Commute.inv_left (hc g)))
  rw [hermOf_apply, hermOf_apply, ← mul_apply_eq_comp, ← map_mul, hc', map_mul, mul_apply_eq_comp, hγ]

/-- **A form with an orthonormal basis is a positive Hermitian form.** -/
theorem posHerm_of_basis {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℂ F) {H : F →ₗ⋆[ℂ] F →ₗ[ℂ] ℂ}
    (hb : ∀ i j, H (b i) (b j) = if i = j then 1 else 0) : IsPosHerm H := by
  have he : ∀ u w, H u w = ∑ i, conj (b.repr u i) * b.repr w i := fun u w => by
    conv_lhs => rw [← b.sum_repr u, ← b.sum_repr w]
    simp only [map_sum, LinearMap.sum_apply, LinearMap.map_smulₛₗ, map_smul, LinearMap.smul_apply, hb,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  refine ⟨fun u w => ?_, fun u hu => ?_⟩
  · simp only [he, map_sum, map_mul, Complex.conj_conj]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · obtain ⟨i, hi⟩ : ∃ i, b.repr u i ≠ 0 := by
      by_contra! h0
      exact hu (b.repr.injective (by ext i; simp [h0]))
    rw [he, Complex.re_sum]
    have : ∀ j, (conj (b.repr u j) * b.repr u j).re = Complex.normSq (b.repr u j) := fun j => by
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
    simp only [this]
    exact lt_of_lt_of_le (Complex.normSq_pos.mpr hi)
      (Finset.single_le_sum (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i))

variable {E : Type*} [AddCommGroup E] [Module ℂ E] {ρ : Cor anti E} {hg : IsGrading anti}

/-- `hermN` is the Hermitian form of `extForm`. -/
lemma hermOf_ext (h : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ) {t : G} (ht : anti t = true) (n : ℕ) (x y : ⋀[ℂ]^n E) :
    hermOf (extCor hg ρ n) (extForm (βt ρ h t ht) n) t⁻¹ (anti_inv hg ht) x y
      = hermN (hg := hg) (ρ := ρ) h t ht n x y := rfl

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

omit [Fintype ι] in
/-- The products of an orthonormal basis, in increasing order, are orthonormal. -/
theorem hermN_basis (b : Module.Basis ι ℂ E) {h : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ}
    (hb : ∀ i j, h (b i) (b j) = if i = j then 1 else 0) {t : G} (ht : anti t = true) (n : ℕ)
    (s s' : Set.powersetCard ι n) :
    hermN (hg := hg) (ρ := ρ) h t ht n (b.exteriorPower n s) (b.exteriorPower n s') = if s = s' then 1 else 0 := by
  rw [basis_apply, basis_apply, ιMulti_family, ιMulti_family, hermN_det]
  have hm : (Matrix.of fun i j => h ((b ∘ ofFinEmbEquiv.symm s) i) ((b ∘ ofFinEmbEquiv.symm s') j))
      = (Matrix.of fun i j => b.coord (ofFinEmbEquiv.symm s j) ((b ∘ ofFinEmbEquiv.symm s') i)).transpose := by
    ext i j
    simp only [Matrix.of_apply, Matrix.transpose_apply, Function.comp_apply, hb, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply]
    by_cases hij : ofFinEmbEquiv.symm s i = ofFinEmbEquiv.symm s' j
    · simp [hij]
    · simp [hij, Ne.symm hij]
  rw [hm, Matrix.det_transpose, ← ιMultiDual_apply_ιMulti, ← ιMulti_family]
  split_ifs with hs
  · subst hs; exact ιMultiDual_apply_diag ℂ n b s
  · exact ιMultiDual_apply_nondiag ℂ n b s s' hs

/-- **The form of `n` electrons is positive** if the orbitals have an orthonormal basis. -/
theorem posHerm_ext (b : Module.Basis ι ℂ E) {h : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ}
    (hb : ∀ i j, h (b i) (b j) = if i = j then 1 else 0) {t : G} (ht : anti t = true) (n : ℕ) :
    IsPosHerm (hermOf (extCor hg ρ n) (extForm (βt ρ h t ht) n) t⁻¹ (anti_inv hg ht)) :=
  posHerm_of_basis (b.exteriorPower n) fun s s' => by rw [hermOf_ext]; exact hermN_basis b hb ht n s s'

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {σ : Cor anti F}

omit [Fintype ι] [Fintype κ] in
/-- The products of orthonormal bases are orthonormal for the form of `E ⊗ F`. -/
theorem herm_tprod_basis (b : Module.Basis ι ℂ E) (c : Module.Basis κ ℂ F) {h : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ}
    {h' : F →ₗ⋆[ℂ] F →ₗ[ℂ] ℂ} (hb : ∀ i j, h (b i) (b j) = if i = j then 1 else 0)
    (hc : ∀ i j, h' (c i) (c j) = if i = j then 1 else 0) {t : G} (ht : anti t = true) (p q : ι × κ) :
    hermOf (ρ.tprod σ) (tForm (βt ρ h t ht) (βt σ h' t ht)) t⁻¹ (anti_inv hg ht) (b.tensorProduct c p)
      (b.tensorProduct c q) = if p = q then 1 else 0 := by
  rw [hermOf_apply, Module.Basis.tensorProduct_apply', Module.Basis.tensorProduct_apply', tprod_tmul, tForm_tmul,
    βt_apply, βt_apply, op_inv, op_inv, hb, hc]
  obtain ⟨i, j⟩ := p
  obtain ⟨i', j'⟩ := q
  by_cases h1 : i = i' <;> by_cases h2 : j = j' <;> simp [h1, h2]

/-- **The form of a product is positive** if both factors have orthonormal bases. -/
theorem posHerm_tprod (b : Module.Basis ι ℂ E) (c : Module.Basis κ ℂ F) {h : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ}
    {h' : F →ₗ⋆[ℂ] F →ₗ[ℂ] ℂ} (hb : ∀ i j, h (b i) (b j) = if i = j then 1 else 0)
    (hc : ∀ i j, h' (c i) (c j) = if i = j then 1 else 0) {t : G} (ht : anti t = true) :
    IsPosHerm (hermOf (ρ.tprod σ) (tForm (βt ρ h t ht) (βt σ h' t ht)) t⁻¹ (anti_inv hg ht)) :=
  posHerm_of_basis (b.tensorProduct c) (herm_tprod_basis (hg := hg) b c hb hc ht)

end Corep
