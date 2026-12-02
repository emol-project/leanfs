import LeanFS.ProdNine
import LeanFS.OrbStep

/-!
# One step of Sasaki's recursion for spatial group × spin (stage 161, F4a)

* `Sys.orb_step_real` : for any multiplicity-free system with `D = ℝ`, when the entry of the 9-Γ is the number
  `c`, **one step of the recursion multiplies the reduced elements by `(-1)^(p_B k) r_A r_B c`**.
* `Sys.data9_outer` : the couplings of the 9-Γ of a product system are the products of those of the factors.
* `Sys.nine_sys_outer` : **the entry of the 9-Γ of the product system is the spatial entry times the spin entry**
  (`nine_outer_real`).

Together: in a product system `S₁ ⊠ S₂` (spatial group × spin, `Sys.outer`) the factor of one step is
**`L_j = (-1)^(p_B k) r_A r_B c₁ c₂`** with `c₁` the spatial 9-Γ and `c₂` the spin 9-Γ (for SU(2) the 9j with the norms,
`orb_step_su2`, `nineU_ninej`). The reduced elements `r_A`, `r_B` of the operators of one orbital (a degenerate
shell) carry the quasi-spin factors (`create_norm`, `annihilate_norm`, `QuasiSpinOps`); tying them to the couplings
`DE` of the shell is the next step.
-/

open TensorProduct exteriorPower Corep

namespace Sys

section Real

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} [DecidableEq C] {X : C → Type*}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {L : C → C → C → Type*} [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)]
variable [∀ x y, Fintype (Σ z, L x y z)] (S : Sys τ L)
variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
variable {hg : IsGrading anti} {ρ : Cor anti E} {σ : Cor anti F}
variable {RE RF : ℕ → C → Type*} [∀ k x, Fintype (RE k x)] [∀ k x, DecidableEq (RE k x)]
variable [∀ k, Fintype (Σ x, RE k x)] [∀ k x, Fintype (RF k x)] [∀ k x, DecidableEq (RF k x)]
variable [∀ k, Fintype (Σ x, RF k x)]
variable {DE : ∀ k, Decomp (extCor hg ρ k) τ (RE k)} {DF : ∀ l, Decomp (extCor hg σ l) τ (RF l)}
variable {a b : C} {A : Blk (X a) E} {B : Blk (X b) F}
variable (hA : ∀ k k', Comm ((τ a).tprod (extCor hg ρ k)) (extCor hg ρ k') (A k k'))
variable (hB : ∀ l l', Comm ((τ b).tprod (extCor hg σ l)) (extCor hg σ l') (B l l'))

/-- **One step with a real 9-Γ entry**: the reduced element is `(-1)^(p_B k) r_A r_B c`. -/
theorem orb_step_real {θ f Φ g Ψ' Φk Ψk : C} {n n' : ℕ} (pB : ℕ) (i : Occ n) (j : Occ n') (s : L a b θ)
    (ta : L a f g) (tb : L b Φ Ψ') (tk : L f Φ Φk) (top : L θ Φk Ψk) (t' : L g Ψ' Ψk)
    (s₀ : RE i.1.1 f) (s₂ : RF i.1.2 Φ) (r' : RE j.1.1 g) (s' : RF j.1.2 Ψ') {rA rB c : ℝ}
    (hrA : ∀ w, (rmat ((DE i.1.1).rtree S.distinct fun x => S.coup a x) (DE j.1.1) ⟨A i.1.1 j.1.1, hA _ _⟩ g r'
      ⟨f, s₀, ta⟩).1 w = (rA : ℂ) • w)
    (hrB : ∀ w, (rmat ((DF i.1.2).rtree S.distinct fun x => S.coup b x) (DF j.1.2) ⟨B i.1.2 j.1.2, hB _ _⟩ Ψ' s'
      ⟨Φ, s₂, tb⟩).1 w = (rB : ℂ) • w)
    (hc : ∀ w, (nine S.distinct (S.data9 a b f Φ) Ψk ⟨g, ta, Ψ', tb, t'⟩ ⟨θ, s, Φk, tk, top⟩).1 w = (c : ℂ) • w)
    (v : X Ψk) :
    (rmat ((S.csf DE DF n).rtree S.distinct fun x => S.coup θ x) (S.csf DE DF n') (S.orbOp hA hB θ s pB n n') Ψk
      ⟨j, g, r', Ψ', s', t'⟩ ⟨Φk, ⟨i, f, s₀, Φ, s₂, tk⟩, top⟩).1 v
      = ((((-1 : ℤ) ^ (pB * i.1.1) : ℤ) : ℂ) * ((rA * rB * c : ℝ) : ℂ)) • v := by
  rw [S.orb_step hA hB pB i j s ta tb tk top t' s₀ s₂ r' s' hrA hrB v, hc, smul_smul]
  congr 1
  push_cast; ring

end Real

section Outer

variable {G₀ H₀ : Type*} [Group G₀] [Group H₀]
variable {C C' : Type*} [DecidableEq C] [DecidableEq C']
variable {X : C → Type*} [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)]
  {Y : C' → Type*} [∀ s, AddCommGroup (Y s)] [∀ s, Module ℂ (Y s)]
  {τ : ∀ x, Cor (antiT (G₀ := G₀)) (X x)} {σ : ∀ s, Cor (antiT (G₀ := H₀)) (Y s)}
variable {L : C → C → C → Type*} [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)]
  [∀ x y, Fintype (Σ z, L x y z)]
  {L' : C' → C' → C' → Type*} [∀ x y z, Fintype (L' x y z)] [∀ x y z, DecidableEq (L' x y z)]
  [∀ x y, Fintype (Σ z, L' x y z)]
variable (S : Sys τ L) (S' : Sys σ L') (hτl : ∀ x, IrrLin (τ x)) (hσl : ∀ s, IrrLin (σ s))
  (c : ℂ) (hc0 : c ≠ 0) (hcτ : ∀ x v, (τ x).op trT ((τ x).op trT v) = c • v)
  (ε : C' → ℂ) (hε0 : ∀ s, ε s ≠ 0) (hεσ : ∀ s w, (σ s).op trT ((σ s).op trT w) = ε s • w)

/-- The couplings of the 9-Γ of a product system are the products of those of the factors. -/
theorem data9_outer (e₁ e₂ e₃ e₄ : C × C') :
    (S.outer S' hτl hσl c hc0 hcτ ε hε0 hεσ).data9 e₁ e₂ e₃ e₄ =
      (S.data9 e₁.1 e₂.1 e₃.1 e₄.1).outer (S'.data9 e₁.2 e₂.2 e₃.2 e₄.2) := rfl

/-- **The entry of the 9-Γ of a product system is the spatial entry times the spin entry.** -/
theorem nine_sys_outer (e₁ e₂ e₃ e₄ u x z x' z' : C × C')
    (r : L e₁.1 e₂.1 x.1 × L' e₁.2 e₂.2 x.2) (s : L e₃.1 e₄.1 z.1 × L' e₃.2 e₄.2 z.2)
    (t : L x.1 z.1 u.1 × L' x.2 z.2 u.2) (r' : L e₁.1 e₃.1 x'.1 × L' e₁.2 e₃.2 x'.2)
    (s' : L e₂.1 e₄.1 z'.1 × L' e₂.2 e₄.2 z'.2) (t' : L x'.1 z'.1 u.1 × L' x'.2 z'.2 u.2) {c₁ c₂ : ℝ}
    (h₁ : ∀ v, (nine S.distinct (S.data9 e₁.1 e₂.1 e₃.1 e₄.1) u.1 ⟨x'.1, r'.1, z'.1, s'.1, t'.1⟩
      ⟨x.1, r.1, z.1, s.1, t.1⟩).1 v = (c₁ : ℂ) • v)
    (h₂ : ∀ v, (nine S'.distinct (S'.data9 e₁.2 e₂.2 e₃.2 e₄.2) u.2 ⟨x'.2, r'.2, z'.2, s'.2, t'.2⟩
      ⟨x.2, r.2, z.2, s.2, t.2⟩).1 v = (c₂ : ℂ) • v) (w : X u.1 ⊗[ℂ] Y u.2) :
    (nine (S.outer S' hτl hσl c hc0 hcτ ε hε0 hεσ).distinct
      ((S.outer S' hτl hσl c hc0 hcτ ε hε0 hεσ).data9 e₁ e₂ e₃ e₄) u ⟨x', r', z', s', t'⟩ ⟨x, r, z, s, t⟩).1 w
      = ((c₁ * c₂ : ℝ) : ℂ) • w :=
  nine_outer_real S.distinct S'.distinct (S.outer S' hτl hσl c hc0 hcτ ε hε0 hεσ).distinct
    (S.data9 e₁.1 e₂.1 e₃.1 e₄.1) (S'.data9 e₁.2 e₂.2 e₃.2 e₄.2) u x z x' z' r s t r' s' t' h₁ h₂ w

end Outer

end Sys
