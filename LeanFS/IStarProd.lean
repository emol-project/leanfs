import LeanFS.IStarBranch
import LeanFS.OStarU

/-!
# The couplings `spin n/2 ⊗ spin m/2` of `I*` (`n + m ≤ 10`), among them `G′ ⊗ x` and `I′ ⊗ x`

* `coupI`, `coupI_cross` : the SU(2) coupling `n/2 ⊗ m/2` seen by `I*`.
* `DIs n m` : **`spin n/2 ⊗ spin m/2` for `n + m ≤ 10`**: the SU(2) coupling refined by the branching `brI` of each
  spin; the labels of a channel are the SU(2) spins `N/2` it comes from. For `n = 3, 5` (`G′`, `I′`) and `m ≤ 5` these
  are the twelve couplings `G′ ⊗ x`, `I′ ⊗ x` with `x` one of `A, E₁′, T₁, G′, H, I′`.
* `mult_GH`, `mult_GI`, `mult_IT`, `mult_IH`, `mult_II` : **the multiplicities**, e.g. `I′` twice in `G′ ⊗ H` and
  three times in `I′ ⊗ H`, `H` three times in `I′ ⊗ I′` (as from the characters, `tools/i4_probe.py`).
-/

open MvPolynomial ComplexConjugate TensorProduct

namespace IStar

open Corep Su2Corep SpinRestrict

/-- **The coupling `n₁/2 ⊗ n₂/2` seen by `I*`.** -/
noncomputable def coupI (n₁ n₂ : ℕ) :
    Decomp ((spinH Istar n₁).tprod (spinH Istar n₂)) (fun N => spinH Istar N) (Lab n₁ n₂) :=
  LS.pullD (inclH Istar) (fun _ => rfl) (coup n₁ n₂)

lemma coupI_cross (n₁ n₂ : ℕ) {N N' : ℕ} (h : N ≠ N') (r : Lab n₁ n₂ N) (s : Lab n₁ n₂ N') (v : V N') :
    (coupI n₁ n₂).a N r ((coupI n₁ n₂).b N' s v) = 0 :=
  (coup n₁ n₂).cross Su2Corep.distinct h r s v

lemma chan_le {n m : ℕ} (h : n + m ≤ 10) (i : Σ N, Lab n m N) : i.1 ≤ 10 := by
  obtain ⟨N, p, hp⟩ := i
  change N ≤ 10
  simp only [chan] at hp
  omega

/-- The labels of `spin n/2 ⊗ spin m/2`: an SU(2) spin and a channel of it. -/
abbrev LabI (n m : ℕ) (x : Ch) := Σ i : (Σ N, Lab n m N), {j : Fin (kI i.1) // cI i.1 j = x}

/-- **`spin n/2 ⊗ spin m/2` as channels of `I*`**, `n + m ≤ 10`. -/
noncomputable def DIs (n m : ℕ) (h : n + m ≤ 10) :
    Decomp ((spinH Istar n).tprod (spinH Istar m)) τI (LabI n m) :=
  (coupI n m).refine (fun _ _ h r s v => coupI_cross n m h r s v) (fun i => brI i.1 (chan_le h i))

/-! ### Multiplicities -/

/-- `G′ ⊗ H = E₁′ + G′ + 2I′ + E₂′`. -/
theorem mult_GH : Fintype.card (LabI 3 4 .i') = 2 ∧ Fintype.card (LabI 3 4 .e1) = 1 ∧
    Fintype.card (LabI 3 4 .g') = 1 ∧ Fintype.card (LabI 3 4 .e2) = 1 := by decide

/-- `G′ ⊗ I′ = T₁ + 2H + 2G + T₂`. -/
theorem mult_GI : Fintype.card (LabI 3 5 .h) = 2 ∧ Fintype.card (LabI 3 5 .g) = 2 ∧
    Fintype.card (LabI 3 5 .t1) = 1 ∧ Fintype.card (LabI 3 5 .t2) = 1 := by decide

/-- `I′ ⊗ T₁ = G′ + 2I′ + E₂′`. -/
theorem mult_IT : Fintype.card (LabI 5 2 .i') = 2 ∧ Fintype.card (LabI 5 2 .g') = 1 ∧
    Fintype.card (LabI 5 2 .e2) = 1 := by decide

/-- `I′ ⊗ H = E₁′ + 2G′ + 3I′ + E₂′`. -/
theorem mult_IH : Fintype.card (LabI 5 4 .i') = 3 ∧ Fintype.card (LabI 5 4 .g') = 2 ∧
    Fintype.card (LabI 5 4 .e1) = 1 ∧ Fintype.card (LabI 5 4 .e2) = 1 := by decide

/-- `I′ ⊗ I′ = A + 2T₁ + 3H + 2G + 2T₂`. -/
theorem mult_II : Fintype.card (LabI 5 5 .h) = 3 ∧ Fintype.card (LabI 5 5 .t1) = 2 ∧
    Fintype.card (LabI 5 5 .g) = 2 ∧ Fintype.card (LabI 5 5 .t2) = 2 ∧ Fintype.card (LabI 5 5 .a) = 1 ∧
    Fintype.card (LabI 5 5 .g') = 0 := by decide

end IStar
