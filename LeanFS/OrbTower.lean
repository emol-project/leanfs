import LeanFS.OrbChain

/-!
# CSFs of `m + 1` orbitals and the product over the orbitals (stage D, the induction)

The orbitals are added one at a time on the left: the space `Sp E m = E × (E × … E)` (`m + 1` copies), its
corepresentation `corS`, the CSF labels `RS` and conventions `DS` (`Sys.csf` of one orbital over the CSFs below).
An operator is given by its parts on the orbitals: a base `B₀` on the last orbital and `A j` on the orbital added at
step `j`, coupled to `θ (m+1)` by `s m`; `towerOp` is the operator on `m + 1` orbitals (`orbBlk` repeated).
* `towerVal` : the product of the factors of the steps (`stepVal`), from the reduced elements on one orbital.
* `tower_red` : **the reduced elements of the operator between the CSFs of `m + 1` orbitals are `towerVal m`**, for
  every `m`: Sasaki's recursion `⟨Ψ‖Θ‖Φ⟩ = ∏ L_j` as a theorem, by induction over the orbitals (`red_step`).
-/

open TensorProduct exteriorPower Corep

namespace Sys

universe uG uX uE

variable {G : Type uG} [Group G] {anti : G → Bool} {C : Type} [DecidableEq C] {X : C → Type uX}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {L : C → C → C → Type} [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)]
variable [∀ x y, Fintype (Σ z, L x y z)] (S : Sys τ L)
variable {E : Type uE} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]

/-- `m + 1` orbitals, the new one on the left. -/
def Sp (E : Type uE) : ℕ → Type uE
  | 0 => E
  | m + 1 => E × Sp E m

@[instance_reducible] noncomputable def spACG : ∀ m, AddCommGroup (Sp E m)
  | 0 => ‹AddCommGroup E›
  | m + 1 => letI := spACG m; (inferInstance : AddCommGroup (E × Sp E m))

noncomputable instance (m : ℕ) : AddCommGroup (Sp E m) := spACG m

@[instance_reducible] noncomputable def spMod : ∀ m, Module ℂ (Sp E m)
  | 0 => ‹Module ℂ E›
  | m + 1 => letI := spMod m; (inferInstance : Module ℂ (E × Sp E m))

noncomputable instance (m : ℕ) : Module ℂ (Sp E m) := spMod m

lemma spFD : ∀ m, FiniteDimensional ℂ (Sp E m)
  | 0 => ‹FiniteDimensional ℂ E›
  | m + 1 => haveI := spFD m; (inferInstance : FiniteDimensional ℂ (E × Sp E m))

instance (m : ℕ) : FiniteDimensional ℂ (Sp E m) := spFD m

variable {hg : IsGrading anti} (ρ : Cor anti E)

/-- The corepresentation on `m + 1` orbitals. -/
noncomputable def corS : ∀ m, Cor anti (Sp E m)
  | 0 => ρ
  | m + 1 => sumCor ρ (corS m)

variable (RE : ℕ → C → Type)

/-- The CSF labels of `m + 1` orbitals. -/
def RS : ℕ → ℕ → C → Type
  | 0 => RE
  | m + 1 => CsfLab L RE (RS m)

/-- The instances a family of labels needs. -/
structure LabInst (R : ℕ → C → Type) where
  ft : ∀ k x, Fintype (R k x)
  de : ∀ k x, DecidableEq (R k x)
  sg : ∀ k, Fintype (Σ x, R k x)

variable [hRE : ∀ k x, Fintype (RE k x)] [hRE' : ∀ k x, DecidableEq (RE k x)] [hRE'' : ∀ k, Fintype (Σ x, RE k x)]

noncomputable def rsInst : ∀ m, LabInst (RS (L := L) RE m)
  | 0 => ⟨hRE, hRE', hRE''⟩
  | m + 1 =>
    letI := (rsInst m).ft
    letI := (rsInst m).de
    letI := (rsInst m).sg
    ⟨fun k x => (inferInstance : Fintype (CsfLab L RE (RS RE m) k x)),
      fun k x => (inferInstance : DecidableEq (CsfLab L RE (RS RE m) k x)),
      fun k => (inferInstance : Fintype (Σ x, CsfLab L RE (RS RE m) k x))⟩

noncomputable instance (m k : ℕ) (x : C) : Fintype (RS (L := L) RE m k x) := (rsInst RE m).ft k x
noncomputable instance (m k : ℕ) (x : C) : DecidableEq (RS (L := L) RE m k x) := (rsInst RE m).de k x
noncomputable instance (m k : ℕ) : Fintype (Σ x, RS (L := L) RE m k x) := (rsInst RE m).sg k

variable {ρ RE} (DE : ∀ k, Decomp (extCor hg ρ k) τ (RE k))

/-- **The CSFs of `m + 1` orbitals**: one orbital over the CSFs below. -/
noncomputable def DS : ∀ m l, Decomp (extCor hg (corS ρ m) l) τ (RS (L := L) RE m l)
  | 0 => DE
  | m + 1 => S.csf DE (DS m)

variable {a : ℕ → C} {A : ∀ j, Blk (X (a j)) E}
variable (hA : ∀ j k k', Comm ((τ (a j)).tprod (extCor hg ρ k)) (extCor hg ρ k') (A j k k'))
variable {θ : ℕ → C} {B₀ : Blk (X (θ 0)) E}
variable (hB₀ : ∀ k k', Comm ((τ (θ 0)).tprod (extCor hg ρ k)) (extCor hg ρ k') (B₀ k k'))
variable (s : ∀ m, L (a (m + 1)) (θ m) (θ (m + 1))) (pB : ℕ → ℕ)

/-- **The operator on `m + 1` orbitals**: `B₀` on the last orbital, then `A (m+1)` coupled by `s m` on each new one. -/
noncomputable def towerOp : ∀ m, {B : Blk (X (θ m)) (Sp E m) //
    ∀ l l', Comm ((τ (θ m)).tprod (extCor hg (corS ρ m) l)) (extCor hg (corS ρ m) l') (B l l')}
  | 0 => ⟨B₀, hB₀⟩
  | m + 1 => ⟨S.orbBlk (hA (m + 1)) (towerOp m).2 (θ (m + 1)) (s m) (pB m),
      S.comm_orbBlk (hA (m + 1)) (towerOp m).2 (θ (m + 1)) (s m) (pB m)⟩

variable (vA : ∀ j k k' (y : C), RE k' y → ∀ x, RE k x → L (a j) x y → ℝ)
variable (vB₀ : ∀ k k' (y : C), RE k' y → ∀ x, RE k x → L (θ 0) x y → ℝ)

/-- **The product of the factors of the steps**, from the reduced elements on one orbital. -/
noncomputable def towerVal : ∀ m, (∀ l l' (y : C), RS (L := L) RE m l' y → ∀ x, RS (L := L) RE m l x → L (θ m) x y → ℝ)
  | 0 => vB₀
  | m + 1 => S.stepVal (s m) (pB m) (vA (m + 1)) (towerVal m)

/-- **Sasaki's recursion over the orbitals**: between the CSFs of `m + 1` orbitals the reduced elements of the operator
built orbital by orbital are the products `towerVal m` of the factors of the steps. -/
theorem tower_red {vA} {vB₀} (hvA : ∀ j, S.RedIs DE (hA j) (vA j)) (hvB₀ : S.RedIs DE hB₀ vB₀) :
    ∀ m, S.RedIs (S.DS DE m) (S.towerOp hA hB₀ s pB m).2 (S.towerVal s pB vA vB₀ m)
  | 0 => hvB₀
  | m + 1 => S.red_step (hA (m + 1)) (S.towerOp hA hB₀ s pB m).2 (s m) (pB m) (hvA (m + 1))
      (tower_red hvA hvB₀ m)

end Sys