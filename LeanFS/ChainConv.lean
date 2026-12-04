import LeanFS.ProdRes
import LeanFS.DiagConv

/-!
# Conventions adapted to a chain of groups `K → G` (stage 229, step C2 of `notes/PLAN_fshell_20261203.md`)

Racah's labels of the `f` shell come from a chain `SO(7) ⊃ G₂ ⊃ SO(3)`: a state is labelled by a channel of the
larger group (`W`), its multiplicity, and then the channel and branching label of the smaller group (`U`, `L`).
In LeanFS a convention of the larger group `G` followed by the branching of each channel to the smaller group `K`
(along `δ : K →* G`) is `Decomp.branch` (`ProdRes`): its labels of a `K`-channel `y` are `⟨⟨x, r⟩, s⟩`, the
`G`-channel `x`, the `G`-multiplicity `r` and the branching label `s`. Here:

* `Decomp.branch_a`, `Decomp.branch_b` : the couplings of the chain are the composites.
* **`IsONH.branch`** : orthonormal for `G` and orthonormal branchings give an orthonormal chain convention.
* **`branch_inv_cross`, `branch_inv`** : the `G`-labels are good quantum numbers: for an operator commuting with
  `G`, the matrix in the chain convention vanishes between different `G`-channels and, for branchings depending on
  the channel only, is `δ_st M_rr'` with `M` the matrix in the `G`-multiplicity space, the same for every
  `K`-channel `y` and branching label `s` (Racah: a `G`-scalar depends on `W` and its multiplicity, not on `U, L`).
* **`exists_chain_diag`** : from orthonormal conventions, a chain convention, orthonormal, in which a given
  `G`-invariant self-adjoint operator is diagonal (`exists_diagH` in the `G`-multiplicity spaces).

Numerics of the `f` shell (the Casimirs of `SO(7)`, `G₂` are such operators): `checks/check_fshell.py`.
-/

open ComplexConjugate

namespace Corep

section Chain

variable {G K : Type*} [Group G] [Group K] {aG : G → Bool} {aK : K → Bool} (δ : K →* G)
  (hδ : ∀ k, aG (δ k) = aK k)
variable {C : Type*} [DecidableEq C] {X : C → Type*} [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)]
  {τ : ∀ x, Cor aG (X x)}
variable {W : Type*} [AddCommGroup W] [Module ℂ W] {ω : Cor aG W}
variable {R : C → Type*} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]
variable {C' : Type*} {Z : C' → Type*} [∀ y, AddCommGroup (Z y)] [∀ y, Module ℂ (Z y)]
  {κ : ∀ y, Cor aK (Z y)}
variable {S : (Σ x, R x) → C' → Type*} [∀ i y, Fintype (S i y)] [∀ i y, DecidableEq (S i y)]
  [∀ i, Fintype (Σ y, S i y)]

lemma Decomp.branch_a (hτ : Distinct τ) (D : Decomp ω τ R) (B : ∀ i : Σ x, R x, Decomp (LS.pull δ hδ (τ i.1)) κ (S i))
    (y : C') (i : Σ x, R x) (s : S i y) :
    (D.branch δ hδ hτ B).a y ⟨i, s⟩ = (B i).a y s ∘ₗ D.a i.1 i.2 := rfl

lemma Decomp.branch_b (hτ : Distinct τ) (D : Decomp ω τ R) (B : ∀ i : Σ x, R x, Decomp (LS.pull δ hδ (τ i.1)) κ (S i))
    (y : C') (i : Σ x, R x) (s : S i y) :
    (D.branch δ hδ hτ B).b y ⟨i, s⟩ = D.b i.1 i.2 ∘ₗ (B i).b y s := rfl

/-- **Orthonormal for `G` and orthonormal branchings give an orthonormal chain convention.** -/
theorem IsONH.branch (hτ : Distinct τ) {h : ∀ x, X x →ₗ⋆[ℂ] X x →ₗ[ℂ] ℂ} {H : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ}
    {D : Decomp ω τ R} (hON : IsONH h H D) {k : ∀ y, Z y →ₗ⋆[ℂ] Z y →ₗ[ℂ] ℂ}
    {B : ∀ i : Σ x, R x, Decomp (LS.pull δ hδ (τ i.1)) κ (S i)} (hB : ∀ i, IsONH k (h i.1) (B i)) :
    IsONH k H (D.branch δ hδ hτ B) := by
  constructor
  · rintro y ⟨⟨x, r⟩, s⟩ ⟨⟨x', r'⟩, t⟩ u w
    simp only [Decomp.branch_b, LinearMap.comp_apply]
    by_cases hx : x = x'
    · subst hx
      rw [hON.1]
      by_cases hr : r = r'
      · subst hr
        simp only [↓reduceIte]
        rw [(hB ⟨x, r⟩).1]
        by_cases hst : s = t
        · subst hst; simp
        · simp [hst]
      · simp [hr]
    · rw [hON.2 x x' hx]
      simp [hx]
  · rintro y y' hy ⟨⟨x, r⟩, s⟩ ⟨⟨x', r'⟩, t⟩ u w
    simp only [Decomp.branch_b, LinearMap.comp_apply]
    by_cases hx : x = x'
    · subst hx
      rw [hON.1]
      by_cases hr : r = r'
      · subst hr
        simp only [↓reduceIte]
        rw [(hB ⟨x, r⟩).2 y y' hy]
      · simp [hr]
    · exact hON.2 x x' hx _ _ _ _

/-- **Different `G`-channels do not mix** under an operator commuting with `G`, in the chain convention. -/
theorem branch_inv_cross (hτ : Distinct τ) (D : Decomp ω τ R)
    (B : ∀ i : Σ x, R x, Decomp (LS.pull δ hδ (τ i.1)) κ (S i)) {f : W →ₗ[ℂ] W} (hf : Comm ω ω f) (y y' : C')
    (i j : Σ x, R x) (hij : i.1 ≠ j.1) (s : S i y) (t : S j y') (v : Z y') :
    (D.branch δ hδ hτ B).a y ⟨i, s⟩ (f ((D.branch δ hδ hτ B).b y' ⟨j, t⟩ v)) = 0 := by
  simp only [Decomp.branch_a, Decomp.branch_b, LinearMap.comp_apply]
  have := cross_zero hτ D D ⟨f, hf⟩ (Ne.symm hij) i.2 j.2
  rw [show D.a i.1 i.2 (f (D.b j.1 j.2 ((B j).b y' t v))) = 0 from LinearMap.congr_fun this _, map_zero]

variable {S₀ : C → C' → Type*} [∀ x y, Fintype (S₀ x y)] [∀ x y, DecidableEq (S₀ x y)] [∀ x, Fintype (Σ y, S₀ x y)]

/-- **A `G`-invariant operator in the chain convention is `δ_st M_rr'`**: for branchings depending on the channel
only, its matrix within a `G`-channel `x` is the matrix `M x` of the `G`-multiplicity space, the same for every
`K`-channel `y` and branching label. -/
theorem branch_inv (hτ : Distinct τ) (D : Decomp ω τ R) (B₀ : ∀ x, Decomp (LS.pull δ hδ (τ x)) κ (S₀ x))
    {f : W →ₗ[ℂ] W} (M : ∀ x, R x → R x → ℂ) (hM : ∀ x r r' u, D.a x r (f (D.b x r' u)) = M x r r' • u)
    (y : C') (x : C) (r r' : R x) (s t : S₀ x y) (v : Z y) :
    (D.branch δ hδ hτ (fun i => B₀ i.1)).a y ⟨⟨x, r⟩, s⟩ (f ((D.branch δ hδ hτ (fun i => B₀ i.1)).b y ⟨⟨x, r'⟩, t⟩ v))
      = if s = t then M x r r' • v else 0 := by
  simp only [Decomp.branch_a, Decomp.branch_b, LinearMap.comp_apply, hM, map_smul, (B₀ x).orth]
  split_ifs <;> simp

include hδ in
/-- **A chain convention diagonalizing a `G`-invariant self-adjoint operator**: from an orthonormal convention of
`G` and orthonormal branchings, an orthonormal chain convention with `a_p f b_q = δ_pq λ` (the eigenvalue depends on
the `G`-label only). -/
theorem exists_chain_diag (hτ : Distinct τ)
    (hD : ∀ x {g : X x →ₗ[ℂ] X x}, Comm (τ x) (τ x) g → ∃ c : ℝ, ∀ v, g v = (c : ℂ) • v)
    {h : ∀ x, X x →ₗ⋆[ℂ] X x →ₗ[ℂ] ℂ} {H : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ} {D : Decomp ω τ R} (hON : IsONH h H D)
    (hH : ∀ u w, H w u = conj (H u w)) (hh : ∀ x u w, h x w u = conj (h x u w)) (hne : ∀ x, ∃ u, h x u u ≠ 0)
    {k : ∀ y, Z y →ₗ⋆[ℂ] Z y →ₗ[ℂ] ℂ} (B₀ : ∀ x, Decomp (LS.pull δ hδ (τ x)) κ (S₀ x))
    (hB : ∀ x, IsONH k (h x) (B₀ x)) {f : W →ₗ[ℂ] W} (hf : Comm ω ω f) (hsa : ∀ u w, H (f u) w = H u (f w)) :
    ∃ (D' : Decomp ω τ R) (lam : ∀ x, R x → ℝ), IsONH k H (D'.branch δ hδ hτ (fun i => B₀ i.1)) ∧
      ∀ y (p q : Σ i : (Σ x, R x), S₀ i.1 y) v,
        (D'.branch δ hδ hτ (fun i => B₀ i.1)).a y p (f ((D'.branch δ hδ hτ (fun i => B₀ i.1)).b y q v)) =
          if p = q then (lam p.1.1 p.1.2 : ℂ) • v else 0 := by
  obtain ⟨D', lam, hON', hdiag⟩ := exists_diagH hD hON hH hh hne hf hsa
  refine ⟨D', lam, hON'.branch δ hδ hτ (fun i => hB i.1), ?_⟩
  rintro y ⟨⟨x, r⟩, s⟩ ⟨⟨x', r'⟩, t⟩ v
  by_cases hx : x = x'
  · subst hx
    rw [branch_inv δ hδ hτ D' B₀ (fun x t s => ((if t = s then lam x t else 0 : ℝ) : ℂ)) hdiag]
    by_cases hr : r = r'
    · subst hr
      by_cases hst : s = t
      · subst hst; simp
      · simp [hst]
    · simp [hr]
  · rw [branch_inv_cross δ hδ hτ D' _ hf y y ⟨x, r⟩ ⟨x', r'⟩ hx]
    simp [hx]

end Chain

end Corep
