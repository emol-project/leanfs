import LeanFS.OStarON
import LeanFS.Orthonormal

/-!
# Conventions that diagonalize an invariant operator in the multiplicity space (stage 227)

When a channel `J` occurs several times in `W` (labels `R J`, the multiplicity space: states not fixed by seniority,
`(9/2)⁴` with `J = 4, 6`, `check_j92.py`), the labels are any orthonormal basis of the multiplicity space. Here:
**the labels can be chosen so that a given invariant self-adjoint operator `f` (an interaction) is diagonal.**

* `IsONH.H_b` : in an orthonormal convention, `H (b_r u) x = h (u, a_r x)`.
* `IsONH.gauge_orth` : an orthogonal real gauge keeps a convention orthonormal.
* **`exists_diagH`** : for an orthonormal convention `D` (Hermitian forms `H`, `h`) and an invariant `f` with
  `H (f x) y = H x (f y)`, the matrix `M` of `f` (`a_t f b_s = M_ts`, real by `hD`) is symmetric, and its eigenvectors
  (`Matrix.IsHermitian.eigenvectorUnitary`) give an orthonormal convention `D'` with **`a'_t f b'_s = δ_ts λ_t`**.
* `OStar.exists_diag_U` : the same for any corepresentation of `O* × Z₄` with a positive invariant form, from any
  convention (with `exists_onO`).
-/

open ComplexConjugate

namespace Corep

variable {G : Type*} [Group G] {anti : G → Bool}
variable {C : Type*} {X : C → Type*} [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {W : Type*} [AddCommGroup W] [Module ℂ W] {ω : Cor anti W}
variable {R : C → Type*} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]
variable {h : ∀ J, X J →ₗ⋆[ℂ] X J →ₗ[ℂ] ℂ} {H : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ} {D : Decomp ω τ R}

/-- In an orthonormal convention, `H (b_r u) x = h (u, a_r x)`. -/
lemma IsONH.H_b (hON : IsONH h H D) (J : C) (r : R J) (u : X J) (x : W) :
    H (D.b J r u) x = h J u (D.a J r x) := by
  conv_lhs => rw [← D.complete x]
  rw [map_sum, Finset.sum_eq_single ⟨J, r⟩]
  · rw [hON.1]; simp
  · rintro ⟨J', r'⟩ _ hne
    by_cases hJ : J = J'
    · subst hJ
      rw [hON.1]
      have : r ≠ r' := fun e => hne (e ▸ rfl)
      simp [this]
    · exact hON.2 J J' hJ r r' u _
  · intro hn; exact absurd (Finset.mem_univ _) hn

/-- **An orthogonal real gauge keeps a convention orthonormal.** -/
lemma IsONH.gauge_orth (hON : IsONH h H D) (O : ∀ J, Matrix (R J) (R J) ℝ) (hOO : ∀ J, O J * (O J).transpose = 1)
    (hOO' : ∀ J, (O J).transpose * O J = 1) : IsONH h H (D.gauge O (fun J => (O J).transpose) hOO) := by
  constructor
  · intro J r s u w
    simp only [Decomp.gauge, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smulₛₗ, Complex.conj_ofReal,
      RingHom.id_apply, hON.1, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have := congrFun (congrFun (hOO' J) r) s
    rw [Matrix.mul_apply] at this
    simp only [Matrix.transpose_apply, Matrix.one_apply] at this
    have e : ∀ x, (O J x s : ℂ) * ((O J x r : ℂ) * h J u w) = ((O J x r * O J x s : ℝ) : ℂ) * h J u w :=
      fun x => by push_cast; ring
    simp only [e, ← Finset.sum_mul, ← Complex.ofReal_sum, this]
    split_ifs <;> simp
  · intro J J' hJ r s u w
    simp only [Decomp.gauge, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smulₛₗ, hON.2 J J' hJ,
      LinearMap.smul_apply, smul_zero, Finset.sum_const_zero]

variable (hD : ∀ J {f : X J →ₗ[ℂ] X J}, Comm (τ J) (τ J) f → ∃ r : ℝ, ∀ v, f v = (r : ℂ) • v)

include hD in
/-- **A convention diagonalizing an invariant self-adjoint operator**: from an orthonormal convention, an orthogonal
gauge of each multiplicity space makes `f` diagonal, `a'_t f b'_s = δ_ts λ_t`, and keeps it orthonormal. -/
theorem exists_diagH (hON : IsONH h H D) (hH : ∀ x y, H y x = conj (H x y))
    (hh : ∀ J u w, h J w u = conj (h J u w)) (hne : ∀ J, ∃ u, h J u u ≠ 0) {f : W →ₗ[ℂ] W} (hf : Comm ω ω f)
    (hsa : ∀ x y, H (f x) y = H x (f y)) :
    ∃ (D' : Decomp ω τ R) (lam : ∀ J, R J → ℝ), IsONH h H D' ∧
      ∀ J t s w, D'.a J t (f (D'.b J s w)) = ((if t = s then lam J t else 0 : ℝ) : ℂ) • w := by
  choose M hM using fun J (t s : R J) => hD J (Comm.comp (D.ha J t) (Comm.comp hf (D.hb J s)))
  have hM' : ∀ J t s v, D.a J t (f (D.b J s v)) = (M J t s : ℂ) • v := fun J t s v => hM J t s v
  have hsym : ∀ J, (Matrix.of fun t s => M J t s).IsHermitian := fun J => by
    ext t s
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    obtain ⟨u, hu⟩ := hne J
    have e1 : H (D.b J t u) (f (D.b J s u)) = (M J t s : ℂ) * h J u u := by
      rw [hON.H_b, hM', map_smul, smul_eq_mul]
    have e2 : H (f (D.b J t u)) (D.b J s u) = (M J s t : ℂ) * h J u u := by
      rw [hH, hON.H_b, hM', map_smul, smul_eq_mul, map_mul, Complex.conj_ofReal, ← hh]
    rw [hsa, e1] at e2
    exact_mod_cast (mul_right_cancel₀ hu e2).symm
  set O : ∀ J, Matrix (R J) (R J) ℝ := fun J => ((hsym J).eigenvectorUnitary : Matrix (R J) (R J) ℝ) with hOdef
  set lam : ∀ J, R J → ℝ := fun J => (hsym J).eigenvalues
  have hOO : ∀ J, O J * (O J).transpose = 1 := fun J => by
    have := Matrix.mem_unitaryGroup_iff.mp (hsym J).eigenvectorUnitary.2
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hOO' : ∀ J, (O J).transpose * O J = 1 := fun J => by
    have := Matrix.mem_unitaryGroup_iff'.mp (hsym J).eigenvectorUnitary.2
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hev : ∀ J (r s : R J), ∑ q, M J r q * O J q s = lam J s * O J r s := fun J r s => by
    have := congrFun ((hsym J).mulVec_eigenvectorBasis s) r
    simpa [Matrix.mulVec, dotProduct, O, lam] using this
  have key : ∀ J (t s : R J), ∑ r, ∑ q, O J r t * O J q s * M J r q = if t = s then lam J t else 0 :=
    fun J t s => by
    have e : ∀ r, ∑ q, O J r t * O J q s * M J r q = lam J s * (O J r t * O J r s) := fun r => by
      have := hev J r s
      rw [show lam J s * (O J r t * O J r s) = O J r t * (lam J s * O J r s) by ring, ← this, Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by ring
    simp only [e, ← Finset.mul_sum]
    have := congrFun (congrFun (hOO' J) t) s
    rw [Matrix.mul_apply] at this
    simp only [Matrix.transpose_apply, Matrix.one_apply] at this
    rw [this]
    split_ifs with hts
    · subst hts; ring
    · ring
  refine ⟨D.gauge O (fun J => (O J).transpose) hOO, lam, hON.gauge_orth O hOO hOO', fun J t s w => ?_⟩
  rw [← key J t s]
  simp only [Decomp.gauge, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, hM', smul_smul,
    Finset.smul_sum, Matrix.transpose_apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun q _ => ?_
  congr 1; ring

end Corep

namespace OStar

open Corep Su2Corep SpinRestrict RacahGeneral

/-- **In any corepresentation of `O* × Z₄` with a positive invariant form `H`, from any convention, an orthonormal
convention diagonalizing a given invariant `H`-self-adjoint operator.** -/
theorem exists_diag_U {W : Type*} [AddCommGroup W] [Module ℂ W] {ω : Cor (antiT (G₀ := Ostar)) W}
    {H : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ} (hH : IsPosHerm H) (hiH : InvS ω H) {R : Ch → Type*} [∀ x, Fintype (R x)]
    [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)] (D : Decomp ω τO R) {f : W →ₗ[ℂ] W} (hf : Comm ω ω f)
    (hsa : ∀ x y, H (f x) y = H x (f y)) :
    ∃ (D' : Decomp ω τO R) (lam : ∀ J, R J → ℝ), IsONH hO H D' ∧
      ∀ J t s w, D'.a J t (f (D'.b J s w)) = ((if t = s then lam J t else 0 : ℝ) : ℂ) • w := by
  obtain ⟨D₁, h₁⟩ := exists_onO hH hiH D
  refine exists_diagH (fun J _ hg => endo_real J hg) h₁ (fun x y => hH.1 x y) (fun J u w => (hO_pos J).1 u w)
    (fun J => ?_) hf hsa
  have := (irrO J).1
  obtain ⟨i⟩ : Nonempty (Fin (dimO J)) := (bO J).index_nonempty
  exact ⟨bO J i, fun h0 => by
    have := (hO_pos J).2 _ ((bO J).ne_zero i)
    rw [h0, Complex.zero_re] at this
    exact lt_irrefl _ this⟩

end OStar
