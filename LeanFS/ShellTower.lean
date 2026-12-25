import LeanFS.OrbTower

/-!
# CSFs over shells of different kinds and the product over the shells (hexpr R19 (c), first step)

`OrbTower` builds CSFs from `m + 1` copies of one orbital space. A CSF of a molecule is built from **shells of
different irreps** (an `a₁`, an `e`, a `t₂`, …, docs/SHELL_ENGINE.md, sections 3 and 4): here every shell `j` has its
own space `E j`, corepresentation `ρ j`, labels `RE j` and conventions `DE j`, and the shells are added one at a time
on the left, as in the tables (convention L).
* `SpH`, `corH` : the space `E m × (E (m-1) × … E 0)` of the shells and its corepresentation;
* `RH`, `DH` : the CSF labels and the conventions (`Sys.csf` of shell `m` over the CSFs of the shells below);
* `hTowerOp` : the operator built shell by shell: `B₀` on shell `0`, then `A j` on shell `j` coupled by `s`;
* `hTowerVal` : the product of the factors of the steps (`stepVal`, SE section 4) from the reduced elements of the
  operators of each shell (the numbers of the tables `shellops_*`);
* **`shell_tower_red`** : the reduced elements of the operator between the CSFs of the shells `0 … m` are
  `hTowerVal m`, for every `m`: the formula `⟨Ψ‖Θ‖Φ⟩ = ∏ L_j` of SE section 4 for any sequence of shells, by
  induction over the shells (`red_step`, which is stated for two arbitrary spaces).
  With one space for all shells it is `tower_red` of `OrbTower`.
-/

open TensorProduct exteriorPower Corep

namespace Sys

universe uG uX uE

variable {G : Type uG} [Group G] {anti : G → Bool} {C : Type} [DecidableEq C] {X : C → Type uX}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {L : C → C → C → Type} [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)]
variable [∀ x y, Fintype (Σ z, L x y z)] (S : Sys τ L)
variable {E : ℕ → Type uE} [∀ j, AddCommGroup (E j)] [∀ j, Module ℂ (E j)] [∀ j, FiniteDimensional ℂ (E j)]

/-- The shells `m, m - 1, …, 0`, the newest on the left. -/
def SpH (E : ℕ → Type uE) : ℕ → Type uE
  | 0 => E 0
  | m + 1 => E (m + 1) × SpH E m

@[instance_reducible] noncomputable def spHACG : ∀ m, AddCommGroup (SpH E m)
  | 0 => (inferInstance : AddCommGroup (E 0))
  | m + 1 => letI := spHACG m; (inferInstance : AddCommGroup (E (m + 1) × SpH E m))

noncomputable instance (m : ℕ) : AddCommGroup (SpH E m) := spHACG m

@[instance_reducible] noncomputable def spHMod : ∀ m, Module ℂ (SpH E m)
  | 0 => (inferInstance : Module ℂ (E 0))
  | m + 1 => letI := spHMod m; (inferInstance : Module ℂ (E (m + 1) × SpH E m))

noncomputable instance (m : ℕ) : Module ℂ (SpH E m) := spHMod m

lemma spHFD : ∀ m, FiniteDimensional ℂ (SpH E m)
  | 0 => (inferInstance : FiniteDimensional ℂ (E 0))
  | m + 1 => haveI := spHFD m; (inferInstance : FiniteDimensional ℂ (E (m + 1) × SpH E m))

instance (m : ℕ) : FiniteDimensional ℂ (SpH E m) := spHFD m

variable {hg : IsGrading anti} (ρ : ∀ j, Cor anti (E j))

/-- The corepresentation on the shells `0 … m`. -/
noncomputable def corH : ∀ m, Cor anti (SpH E m)
  | 0 => ρ 0
  | m + 1 => sumCor (ρ (m + 1)) (corH m)

variable (RE : ℕ → ℕ → C → Type)

/-- The CSF labels of the shells `0 … m` (`RE j k x`: the states of `k` electrons in shell `j` of irrep `x`). -/
def RH : ℕ → ℕ → C → Type
  | 0 => RE 0
  | m + 1 => CsfLab L (RE (m + 1)) (RH m)

variable [hRE : ∀ j k x, Fintype (RE j k x)] [hRE' : ∀ j k x, DecidableEq (RE j k x)]
variable [hRE'' : ∀ j k, Fintype (Σ x, RE j k x)]

noncomputable def rhInst : ∀ m, LabInst (RH (L := L) RE m)
  | 0 => ⟨hRE 0, hRE' 0, hRE'' 0⟩
  | m + 1 =>
    letI := (rhInst m).ft
    letI := (rhInst m).de
    letI := (rhInst m).sg
    ⟨fun k x => (inferInstance : Fintype (CsfLab L (RE (m + 1)) (RH RE m) k x)),
      fun k x => (inferInstance : DecidableEq (CsfLab L (RE (m + 1)) (RH RE m) k x)),
      fun k => (inferInstance : Fintype (Σ x, CsfLab L (RE (m + 1)) (RH RE m) k x))⟩

noncomputable instance (m k : ℕ) (x : C) : Fintype (RH (L := L) RE m k x) := (rhInst RE m).ft k x
noncomputable instance (m k : ℕ) (x : C) : DecidableEq (RH (L := L) RE m k x) := (rhInst RE m).de k x
noncomputable instance (m k : ℕ) : Fintype (Σ x, RH (L := L) RE m k x) := (rhInst RE m).sg k

variable {ρ RE} (DE : ∀ j k, Decomp (extCor hg (ρ j) k) τ (RE j k))

/-- **The CSFs of the shells `0 … m`**: shell `m` over the CSFs of the shells below. -/
noncomputable def DH : ∀ m l, Decomp (extCor hg (corH ρ m) l) τ (RH (L := L) RE m l)
  | 0 => DE 0
  | m + 1 => S.csf (DE (m + 1)) (DH m)

variable {a : ℕ → C} {A : ∀ j, Blk (X (a j)) (E j)}
variable (hA : ∀ j k k', Comm ((τ (a j)).tprod (extCor hg (ρ j) k)) (extCor hg (ρ j) k') (A j k k'))
variable {θ : ℕ → C} {B₀ : Blk (X (θ 0)) (E 0)}
variable (hB₀ : ∀ k k', Comm ((τ (θ 0)).tprod (extCor hg (ρ 0) k)) (extCor hg (ρ 0) k') (B₀ k k'))
variable (s : ∀ m, L (a (m + 1)) (θ m) (θ (m + 1))) (pB : ℕ → ℕ)

/-- **The operator on the shells `0 … m`**: `B₀` on shell `0`, then `A j` on shell `j`, coupled by `s (j - 1)`;
`pB j` is the parity of the part below shell `j + 1`. -/
noncomputable def hTowerOp : ∀ m, {B : Blk (X (θ m)) (SpH E m) //
    ∀ l l', Comm ((τ (θ m)).tprod (extCor hg (corH ρ m) l)) (extCor hg (corH ρ m) l') (B l l')}
  | 0 => ⟨B₀, hB₀⟩
  | m + 1 => ⟨S.orbBlk (hA (m + 1)) (hTowerOp m).2 (θ (m + 1)) (s m) (pB m),
      S.comm_orbBlk (hA (m + 1)) (hTowerOp m).2 (θ (m + 1)) (s m) (pB m)⟩

variable (vA : ∀ j k k' (y : C), RE j k' y → ∀ x, RE j k x → L (a j) x y → ℝ)
variable (vB₀ : ∀ k k' (y : C), RE 0 k' y → ∀ x, RE 0 k x → L (θ 0) x y → ℝ)

/-- **The product of the factors of the steps**, from the reduced elements of the operators of each shell. -/
noncomputable def hTowerVal :
    ∀ m, (∀ l l' (y : C), RH (L := L) RE m l' y → ∀ x, RH (L := L) RE m l x → L (θ m) x y → ℝ)
  | 0 => vB₀
  | m + 1 => S.stepVal (s m) (pB m) (vA (m + 1)) (hTowerVal m)

/-- **The product over the shells** (SE section 4, for any sequence of shells): between the CSFs of the shells
`0 … m` the reduced elements of the operator built shell by shell are the products `hTowerVal m` of the factors of
the steps, if those of the operators of each shell are `vA j` and `vB₀`. -/
theorem shell_tower_red {vA} {vB₀} (hvA : ∀ j, S.RedIs (DE j) (hA j) (vA j)) (hvB₀ : S.RedIs (DE 0) hB₀ vB₀) :
    ∀ m, S.RedIs (S.DH DE m) (S.hTowerOp hA hB₀ s pB m).2 (S.hTowerVal s pB vA vB₀ m)
  | 0 => hvB₀
  | m + 1 => S.red_step (hA (m + 1)) (S.hTowerOp hA hB₀ s pB m).2 (s m) (pB m) (hvA (m + 1))
      (shell_tower_red hvA hvB₀ m)

end Sys
