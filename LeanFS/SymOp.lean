import LeanFS.SymChain

/-!
# Symbolic orbitals: operators placed on shells, and the labels of the integrals (hexpr R32, step 3)

An operator of the Hamiltonian, or of any operator with a rank, is one fixed expression `Z` in the orbitals of a few
**positions** `K` (`Fin 2` for `(a⁺_a ã_d)`, `Fin 4` for `Z^κ(a, c, d, b)` of `docs/SHELL_ENGINE.md` section 5),
placed on shells by a map `f : K → P` (`opAt f Z`). The map need not be injective: coinciding shells are the same
expression placed with a map that is not. The coefficient of the integral with the label `f` in `⟨A| H |B⟩` is
`⟨A| opAt f Z |B⟩` summed over the maps with that label.

* `ren_comp` : renaming twice is renaming by the composition.
* `ren_opAt` : renaming an operator placed by `f` places it by `π ∘ f`; `ren_sum_opAt` for a sum over labels.
* **`coef_label`**, **`coef_label_sorted`** : under the conditions of `coef_rename` (`coef_rename_sorted`), the element
  of the operator placed by `π ∘ f` between the renamed CSFs equals that of the operator placed by `f`: the coefficient
  of every integral label moves with the label, for every `Z` and every component of bra and ket.

**Operators with a rank** (section 19). A tensor operator is a family `Z q μ` of such expressions, one per component.
`coef_label` holds for each component and each component `g`, `g'` of bra and ket, so all components of the renamed
element are equal, and so is the reduced element (the Wigner–Eckart form of section 1 divides one component by a
number of the couplings, which the renaming does not change). Nothing else is needed.

**Not here:** the representative of a label (`X^κ(ba; cd) = s X^κ(ab; cd)`, section 5) and its sign under a renaming:
these are relations between integrals, not between operators; they are in the contract and checked by
`checks/check_symbolic.py` (control: the sign left out fails).
-/

open scoped InnerProductSpace
namespace CfpCar
namespace Fock
variable {F F' : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedAddCommGroup F'] [InnerProductSpace ℂ F']

lemma ren_comp {ι ι' ι'' : Type*} (σ : ι'' → ι') (τ : ι' → ι) (X : Alg ι'') :
    ren τ (ren σ X) = ren (τ ∘ σ) X := by
  have : (ren τ).comp (ren σ) = ren (τ ∘ σ) := by
    apply FreeAlgebra.hom_ext; funext q; simp [ren]
  exact DFunLike.congr_fun this X

variable {P P' Q K : Type*}

/-- The expression `Z` of the positions `K`, placed on the shells by `f`. -/
noncomputable def opAt (f : K → P) (Z : Alg (K × Q)) : Alg (P × Q) := ren (Prod.map f id) Z

lemma ren_opAt (π : P' → P) (f : K → P') (Z : Alg (K × Q)) :
    ren (Prod.map π id) (opAt f Z) = opAt (π ∘ f) Z := by
  rw [opAt, opAt, ren_comp, Prod.map_comp_map]; rfl

lemma ren_sum_opAt (π : P' → P) (s : Finset (K → P')) (c : (K → P') → ℂ) (Z : Alg (K × Q)) :
    ren (Prod.map π id) (∑ f ∈ s, c f • opAt f Z) = ∑ f ∈ s, c f • opAt (π ∘ f) Z := by
  simp only [map_sum, map_smul, ren_opAt]

variable [DecidableEq P] [DecidableEq P'] [DecidableEq Q]

/-- **The coefficient of an integral label moves with the label** (the conditions of `coef_rename`). -/
theorem coef_label (S : Fock F (P × Q)) (S' : Fock F' (P' × Q)) (π : P' → P) (hπ : Function.Injective π)
    {A B : List (P' × Step Q)} {A' B' : List (P × Step Q)} {n m g g' : ℕ}
    (hA : Fit A n) (hA' : Fit A' n) (hB : Fit B m) (hB' : Fit B' m) (hg : g < n) (hg' : g' < m)
    (cA : AllCr A) (cA' : AllCr A') (cB : AllCr B) (cB' : AllCr B')
    (oA : opens A' = (opens A).map (Prod.map π id)) (oB : opens B' = (opens B).map (Prod.map π id))
    (lA : (live A').Perm ((live A).map (Prod.map π id))) (lB : (live B').Perm ((live B).map (Prod.map π id)))
    (f : K → P') (Z : Alg (K × Q)) :
    ⟪S.st (chain A' g), S.ev (opAt (π ∘ f) Z) (S.st (chain B' g'))⟫_ℂ =
      ⟪S'.st (chain A g), S'.ev (opAt f Z) (S'.st (chain B g'))⟫_ℂ := by
  rw [← ren_opAt]
  exact coef_rename S S' π hπ hA hA' hB hB' hg hg' cA cA' cB cB' oA oB lA lB _

/-- **`coef_label` for CSFs sorted by shell** (the conditions of `coef_rename_sorted`). -/
theorem coef_label_sorted [LinearOrder P] [LinearOrder P'] (S : Fock F (P × Q)) (S' : Fock F' (P' × Q))
    (π : P' → P) (hπ : Function.Injective π)
    {A B : List (P' × Step Q)} {A' B' : List (P × Step Q)} {n m g g' : ℕ}
    (hA : Fit A n) (hA' : Fit A' n) (hB : Fit B m) (hB' : Fit B' m) (hg : g < n) (hg' : g' < m)
    (cA : AllCr A) (cA' : AllCr A') (cB : AllCr B) (cB' : AllCr B')
    (sA : A.Pairwise fun a b => b.1 < a.1) (sA' : A'.Pairwise fun a b => b.1 < a.1)
    (sB : B.Pairwise fun a b => b.1 < a.1) (sB' : B'.Pairwise fun a b => b.1 < a.1)
    (mA : ∀ x ∈ opens A, ∀ y ∈ opens A, x.1 < y.1 → π x.1 < π y.1)
    (mB : ∀ x ∈ opens B, ∀ y ∈ opens B, x.1 < y.1 → π x.1 < π y.1)
    (pA : (full A').Perm ((full A).map (Prod.map π id))) (pB : (full B').Perm ((full B).map (Prod.map π id)))
    (f : K → P') (Z : Alg (K × Q)) :
    ⟪S.st (chain A' g), S.ev (opAt (π ∘ f) Z) (S.st (chain B' g'))⟫_ℂ =
      ⟪S'.st (chain A g), S'.ev (opAt f Z) (S'.st (chain B g'))⟫_ℂ := by
  rw [← ren_opAt]
  exact coef_rename_sorted S S' π hπ hA hA' hB hB' hg hg' cA cA' cB cB' sA sA' sB sB' mA mB pA pB _
end Fock
end CfpCar
