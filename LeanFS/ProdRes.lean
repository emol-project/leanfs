import LeanFS.ProdOrb
import LeanFS.OStarBranch
import LeanFS.Covariance

/-!
# Restriction to the double group: the two ways agree (stage 162, F5)

A double group `K₀` (for example `O* ⊂ SU(2)`) maps to the spatial group (`φ : K₀ → G₀`, the rotation of an element)
and to the spin group (`ψ : K₀ → H₀`, the inclusion). Along the diagonal `diag φ ψ : K₀ × Z₄ → G₀ × H₀ × Z₄` a
corepresentation of spatial group × spin restricts to one of the double group.

* `diag`, `res_outer_tmul` : **the restriction of an outer product acts factorwise**: `(k, Tᵗ)` acts as
  `ρ (φ k, Tᵗ) ⊗ σ (ψ k, Tᵗ)`.
* `Decomp.res`, `Hom.res` : couplings and intertwiners restrict (the same maps).
* `Decomp.branch` : **spin-adapted couplings followed by the branching of each product channel** to the channels of
  the double group (`Decomp.refine`; the channels of the product do not mix, `cross_zero`), `branch_a`.
* `two_ways` : **any convention of the double group is a gauge transform of the spin-adapted one followed by the
  branching**, over `D` of the channels of the double group (`any_convention`), and `two_ways_rmat` : the matrices
  of every operator commuting with the double group are related by these gauge matrices (`rmat_covariant`). So
  computing with the spin `SU(2)` kept apart (hexpr) and computing in the double group give the same matrix elements
  up to the gauge; the gauge is the branching.
-/

open TensorProduct

namespace Corep

/-! ### The diagonal -/

section Diag

variable {K₀ G₀ H₀ : Type*} [Group K₀] [Group G₀] [Group H₀]

/-- The diagonal `(k, Tᵗ) ↦ (φ k, ψ k, Tᵗ)`. -/
def diag (φ : K₀ →* G₀) (ψ : K₀ →* H₀) : K₀ × Multiplicative (ZMod 4) →* Pr G₀ H₀ :=
  (φ.comp (MonoidHom.fst _ _)).prod ((ψ.comp (MonoidHom.fst _ _)).prod (MonoidHom.snd _ _))

lemma diag_anti (φ : K₀ →* G₀) (ψ : K₀ →* H₀) (k : K₀ × Multiplicative (ZMod 4)) :
    antiPr (diag φ ψ k) = antiT k := rfl

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

/-- **The restriction of an outer product acts factorwise.** -/
theorem res_outer_tmul (φ : K₀ →* G₀) (ψ : K₀ →* H₀) (ρ : Cor (antiT (G₀ := G₀)) E)
    (σ : Cor (antiT (G₀ := H₀)) F) (k : K₀ × Multiplicative (ZMod 4)) (v : E) (w : F) :
    (LS.pull (diag φ ψ) (diag_anti φ ψ) (ρ.outer σ)).op k (v ⊗ₜ w) =
      ρ.op (φ k.1, k.2) v ⊗ₜ σ.op (ψ k.1, k.2) w :=
  outer_tmul ρ σ (diag φ ψ k) v w

end Diag

/-! ### Restricting couplings and intertwiners -/

section Res

variable {G K : Type*} [Group G] [Group K] {aG : G → Bool} {aK : K → Bool} (δ : K →* G)
  (hδ : ∀ k, aG (δ k) = aK k)
variable {C : Type*} [DecidableEq C] {X : C → Type*} [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)]
  {τ : ∀ x, Cor aG (X x)}
variable {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  {ω : Cor aG W} {ω' : Cor aG W'}
variable {R : C → Type*} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]

/-- Couplings restrict: the same maps. -/
def Decomp.res (D : Decomp ω τ R) : Decomp (LS.pull δ hδ ω) (fun x => LS.pull δ hδ (τ x)) R where
  a := D.a
  b := D.b
  ha x r := fun k v => D.ha x r (δ k) v
  hb x r := fun k v => D.hb x r (δ k) v
  complete := D.complete
  orth := D.orth

/-- Intertwiners restrict. -/
def Hom.res (f : Hom ω ω') : Hom (LS.pull δ hδ ω) (LS.pull δ hδ ω') :=
  ⟨f.1, fun k v => f.2 (δ k) v⟩

variable {C' : Type*} [DecidableEq C'] {Z : C' → Type*} [∀ y, AddCommGroup (Z y)] [∀ y, Module ℂ (Z y)]
  {κ : ∀ y, Cor aK (Z y)}
variable {S : (Σ x, R x) → C' → Type*} [∀ i y, Fintype (S i y)] [∀ i y, DecidableEq (S i y)]
  [∀ i, Fintype (Σ y, S i y)]

/-- **Spin-adapted couplings followed by the branching** of each channel to the channels of the double group. -/
noncomputable def Decomp.branch (hτ : Distinct τ) (D : Decomp ω τ R)
    (B : ∀ i : Σ x, R x, Decomp (LS.pull δ hδ (τ i.1)) κ (S i)) :
    Decomp (LS.pull δ hδ ω) κ (fun y => Σ i : (Σ x, R x), S i y) :=
  (D.res δ hδ).refine (fun x x' h r s v => by
    have := cross_zero hτ D D (Hom.one ω) (Ne.symm h) r s
    exact LinearMap.congr_fun this v) B

variable {T : C' → Type*} [∀ y, Fintype (T y)] [∀ y, DecidableEq (T y)] [Fintype (Σ y, T y)]

omit [DecidableEq C'] in
/-- **The two ways agree**: a convention of the double group is the gauge transform of the spin-adapted couplings
followed by the branching, with gauge matrices over `D` of the channels of the double group. -/
theorem two_ways (hτ : Distinct τ) (hκ : Distinct κ) (D : Decomp ω τ R)
    (B : ∀ i : Σ x, R x, Decomp (LS.pull δ hδ (τ i.1)) κ (S i)) (Ddg : Decomp (LS.pull δ hδ ω) κ T) (y : C') :
    (∀ t w, Ddg.a y t w = ∑ s, (gaugeMat (D.branch δ hδ hτ B) Ddg y t s : Module.End ℂ (Z y))
      ((D.branch δ hδ hτ B).a y s w)) ∧
    gaugeMat (D.branch δ hδ hτ B) Ddg y * gaugeMat Ddg (D.branch δ hδ hτ B) y = 1 ∧
    gaugeMat Ddg (D.branch δ hδ hτ B) y * gaugeMat (D.branch δ hδ hτ B) Ddg y = 1 :=
  any_convention (D.branch δ hδ hτ B) Ddg hκ y

variable {R' : C → Type*} [∀ x, Fintype (R' x)] [∀ x, DecidableEq (R' x)] [Fintype (Σ x, R' x)]
variable {S' : (Σ x, R' x) → C' → Type*} [∀ i y, Fintype (S' i y)] [∀ i y, DecidableEq (S' i y)]
  [∀ i, Fintype (Σ y, S' i y)]
variable {T' : C' → Type*} [∀ y, Fintype (T' y)] [∀ y, DecidableEq (T' y)] [Fintype (Σ y, T' y)]

omit [DecidableEq C'] in
/-- **Matrices of operators in the two ways**: for an operator commuting with spatial group × spin, the matrix in
the conventions of the double group is the gauge transform of the matrix in the spin-adapted conventions followed by
the branching. -/
theorem two_ways_rmat (hτ : Distinct τ) (hκ : Distinct κ) (D : Decomp ω τ R) (D' : Decomp ω' τ R')
    (B : ∀ i : Σ x, R x, Decomp (LS.pull δ hδ (τ i.1)) κ (S i))
    (B' : ∀ i : Σ x, R' x, Decomp (LS.pull δ hδ (τ i.1)) κ (S' i))
    (Ddg : Decomp (LS.pull δ hδ ω) κ T) (Ddg' : Decomp (LS.pull δ hδ ω') κ T') (f : Hom ω ω') (y : C') :
    rmat Ddg Ddg' (Hom.res δ hδ f) y = gaugeMat (D'.branch δ hδ hτ B') Ddg' y *
      rmat (D.branch δ hδ hτ B) (D'.branch δ hδ hτ B') (Hom.res δ hδ f) y *
      gaugeMat Ddg (D.branch δ hδ hτ B) y :=
  rmat_covariant hκ (D.branch δ hδ hτ B) Ddg (D'.branch δ hδ hτ B') Ddg' (Hom.res δ hδ f) y

end Res

end Corep
