import LeanFS.Parity
import LeanFS.Orthonormal

/-!
# Atoms: O(3) × SU(2) is a `Sys` (hexpr's request R36, item 2)

The `LS` terms (`LS.sysLS`, labels `(2L, 2S)`) with a parity (`Sys.par`): the channels are `((2L, 2S), π)`, an orbital
of angular momentum `l` with spin 1/2 is `((2l, 1), l mod 2)`. Atoms use only even `2L`: the labels of `sysLS` also
contain half-integer `L`, which no orbital reaches. So every statement of the shell engine for a general `Sys` holds.

* `sysO3`, `orbO3` : the system and the orbitals.
* **`orthonormal_O3`** : orthonormal conventions of `lᵏ` with parity, every `k`.
* **`closed_O3`** : the closed shell `l^(4l+2)` is `¹S` with even parity.
* **`csf_O3`** : orthonormal CSFs of two shells `l₁`, `l₂`, with parity, for any number of electrons.
-/

namespace LS

open Corep Sys

/-- **The couplings of `O(3) × SU(2)`**: `LS` terms with parity. -/
noncomputable abbrev sysO3 := sysLS.par

/-- The orbital `l` with spin 1/2 and the parity of `l`. -/
def orbO3 (l : ℕ) : (ℕ × ℕ) × ZMod 2 := ((2 * l, 1), (l : ZMod 2))

/-- Time reversal and inversion. -/
lemma gradO3 : IsGrading (antiP anti) := gradingP grading

/-- **Orthonormal conventions of `lᵏ` with parity.** -/
theorem orthonormal_O3 (x : (ℕ × ℕ) × ZMod 2) (k : ℕ) : ∃ (r : ℕ) (cls : Fin r → (ℕ × ℕ) × ZMod 2)
    (D : Decomp (extCor gradO3 (Sys.parτ terms x) k) (Sys.parτ terms) fun y => {i : Fin r // cls i = y}),
      sysO3.IsGram co₂ (extForm (sysLS.bil co₂ x.1) k) D fun _ => 1 :=
  Sys.exists_orthonormal₀ sysO3 (sysLS.par_unit₀ unit_LS) (sysLS.par_unit₁ unit₁)
    (sysLS.par_nuPos unit_LS (nuPos x.1) x.2) gradO3 k

/-- **The closed shell `l^(4l+2)`** has even parity and the term `¹S`. -/
theorem closed_O3 (l : ℕ) : sysO3.Closed gradO3 (orbO3 l) (4 * l + 2) :=
  sysLS.par_closed (closed l) _ (Or.inr ⟨2 * l + 1, by ring⟩)

/-- **Orthonormal CSFs of two shells `l₁`, `l₂`**, with parity, for any number of electrons. -/
theorem csf_O3 (l₁ l₂ : ℕ) (n : ℕ) : ∃ (R : (ℕ × ℕ) × ZMod 2 → Type) (_ : ∀ x, Fintype (R x))
    (_ : ∀ x, DecidableEq (R x)) (_ : Fintype (Σ x, R x))
    (D : Decomp (extCor gradO3 (sumCor (Sys.parτ terms (orbO3 l₁)) (Sys.parτ terms (orbO3 l₂))) n)
      (Sys.parτ terms) R),
      sysO3.IsGram co₂ (extForm (prodForm (sysLS.bil co₂ (orbO3 l₁).1) (sysLS.bil co₂ (orbO3 l₂).1)) n) D
        fun _ => 1 := by
  choose r₁ c₁ D₁ h₁ using orthonormal_O3 (orbO3 l₁)
  choose r₂ c₂ D₂ h₂ using orthonormal_O3 (orbO3 l₂)
  obtain ⟨ν, -, D, hD, -⟩ := Sys.exists_csf sysO3 (sysLS.par_unit₀ unit_LS)
    (fun x => sysLS.par_nuPos unit_LS (nuPos x.1) x.2) h₁ h₂ n
  exact ⟨_, _, _, _, D, hD⟩

end LS
