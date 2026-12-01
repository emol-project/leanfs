import LeanFS.HexprNorm

/-!
# hexpr's CSFs of `m + 1` orbitals are the CSFs of the unitary couplings

`DN` : hexpr's CSFs of `m + 1` orbitals, normalized for the Lean form: `stepN` repeated from `DOrbN`.
* `tower_phys` : **for every `m`, the CSFs `DS` of `sysU` built from the physical states of one orbital are hexpr's
  physical CSFs** `√((2S+1)/2ⁿ) b_t` (`phys_csfU` at each step).
* `hS`, `βS`, `gramN`, `βt_S` : the physical forms and the Lean forms of `m + 1` orbitals; the Lean CSFs `DN` are
  orthonormal and `βt hS = 2 βS` at every `m`.
* `tower_orthonormal` : **the CSFs of `sysU` are orthonormal for the physical form**, for every `m ≥ 1`.
So the reduced elements of `tower_hexpr` are those between hexpr's orthonormal CSFs.
* `stepU_hat` : with `R̂ = √([Ψ]/[Φ]) R` a step is hexpr's `L_j = (-1)^(…) √([θ_j][Φ_{j-1}][Ψ_j]) {9j} ⟨g̃ h f⟩`; for
  rank 0 at the top `R̂ = R`, so the reduced element is `∏ L_j` (the regrouping of the square roots, `sqrt_regroup'`).
-/

open TensorProduct exteriorPower Corep Su2Corep RacahGeneral

namespace Hexpr

/-- **hexpr's CSFs of `m + 1` orbitals** for the Lean form: `stepN` repeated. -/
noncomputable def DN : ∀ m l, Decomp (extCor grading (Sys.corS (spin 1) m) l) spin (Sys.RS (L := Lab) ROrb m l)
  | 0 => DOrbN
  | m + 1 => stepN (DN m)

/-- The physical states of a convention. -/
lemma physD_b {R : ℕ → ℕ → Type} [∀ k x, Fintype (R k x)] [∀ k x, DecidableEq (R k x)] [∀ k, Fintype (Σ x, R k x)]
    {F : Type*} [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F] {ω : ∀ k, Cor anti (⋀[ℂ]^k F)}
    (D : ∀ k, Decomp (ω k) spin (R k)) (k x : ℕ) (r : R k x) (u : V x) :
    (physD D k).b x r u = ((√(((x : ℝ) + 1) / 2 ^ k) : ℝ) : ℂ) • (D k).b x r u := by
  rw [physD, Decomp.scale_b, LinearMap.smul_apply, inv_inv]

/-- **For every `m` the CSFs of the unitary couplings are hexpr's physical CSFs.** -/
theorem tower_phys : ∀ m l z (t : Sys.RS (L := Lab) ROrb m l z),
    (sysU.DS (physD DOrbN) m l).b z t = (physD (DN m) l).b z t
  | 0, _, _, _ => rfl
  | m + 1, l, z, ⟨i, x, r, y, s, p⟩ => LinearMap.ext fun u => by
      have ih : (sysU.DS (physD DOrbN) m i.1.2).b y s = (physD (DN m) i.1.2).b y s := tower_phys m _ _ _
      change (sysU.csf (physD DOrbN) (sysU.DS (physD DOrbN) m) l).b z ⟨i, x, r, y, s, p⟩ u = _
      rw [sysU.gcsf_b, ih, ← sysU.gcsf_b (DF := physD (DN m)), ← phys_csfU, phys]
      exact (physD_b (DN (m + 1)) l z _ u).symm

/-- The physical form of `m + 1` orbitals. -/
noncomputable def hS : ∀ m, Sys.Sp (V 1) m →ₗ⋆[ℂ] Sys.Sp (V 1) m →ₗ[ℂ] ℂ
  | 0 => hStd 1
  | m + 1 => hSum (hS m)

/-- The Lean form of `m + 1` orbitals. -/
noncomputable def βS : ∀ m, Bil (Sys.Sp (V 1) m)
  | 0 => bl 1
  | m + 1 => prodForm (bl 1) (βS m)

/-- The Lean CSFs `DN` are orthonormal. -/
theorem gramN : ∀ m l, sysSU2.IsGram (co 0) (extForm (βS m) l) (DN m l) fun _ => 1
  | 0 => gramOrbN
  | m + 1 => stepN_gram (DN m) (gramN m)

/-- `βt hS = 2 βS` at every `m`. -/
theorem βt_S : ∀ m, βt (Sys.corS (spin 1) m) (hS m) tr anti_tr = (2 : ℂ) • βS m
  | 0 => βt_hStd1
  | m + 1 => βt_hSum (hS m) (βt_S m)

/-- **The CSFs of the unitary couplings are orthonormal for the physical form**: `h(Φ_t u, Φ_s w) = δ_ts h_S(u, w)`,
for `m + 2` orbitals. -/
theorem tower_orthonormal (m l : ℕ) {z : ℕ} (t s : Sys.RS (L := Lab) ROrb (m + 1) l z) (u w : V z) :
    hermN (hg := grading) (ρ := sumCor (spin 1) (Sys.corS (spin 1) m)) (hSum (hS m)) tr anti_tr l
      ((sysU.DS (physD DOrbN) (m + 1) l).b z t u) ((sysU.DS (physD DOrbN) (m + 1) l).b z s w) =
      if t = s then hStd z u w else 0 := by
  have e : ∀ t' : Sys.RS (L := Lab) ROrb (m + 1) l z, ∀ u',
      (sysU.DS (physD DOrbN) (m + 1) l).b z t' u' = phys (DN m) l t' u' := fun t' u' => by
    rw [tower_phys, physD_b]
    rfl
  rw [e, e]
  exact phys_orthonormal (DN m) (gramN m) (βt_S m) l t s u w

end Hexpr

namespace RacahGeneral

open Su2Corep Su2Coupling

lemma sqrt_regroup' (θ Φk g Ψ' Ψk Φ : ℕ) :
    √(((Ψk + 1 : ℕ) : ℝ) / ((Φk + 1 : ℕ) : ℝ)) * √(((θ + 1) * (Φk + 1) * (g + 1) * (Ψ' + 1) : ℕ) : ℝ) =
      √(((θ + 1) * (Φ + 1) * (Ψk + 1) : ℕ) : ℝ) * √((g + 1 : ℕ) : ℝ) *
        √(((Ψ' + 1 : ℕ) : ℝ) / ((Φ + 1 : ℕ) : ℝ)) := by
  rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ ((Ψk + 1 : ℕ) : ℝ) / ((Φk + 1 : ℕ) : ℝ)),
    ← Real.sqrt_mul (Nat.cast_nonneg (α := ℝ) ((θ + 1) * (Φ + 1) * (Ψk + 1))),
    ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (((θ + 1) * (Φ + 1) * (Ψk + 1) : ℕ) : ℝ) * ((g + 1 : ℕ) : ℝ))]
  congr 1
  push_cast
  field_simp

/-- **hexpr's L_j**: with R̂ = √([Ψ]/[Φ]) R the factor of a step for the unitary couplings is
L = (-1)^(n(Θ_{j-1}) n(f_j)) √([θ_j][Φ_{j-1}][Ψ_j]) {9j} ⟨g̃ h f⟩ (⟨g̃ h f⟩ = √[g] r) times R̂ below. For rank 0 at
the top (θ = 0, Ψ = Φ) R̂ = R, so the reduced element is ∏ L_j (with R̂ = √([g]/[f]) r on the last orbital). -/
theorem stepU_hat {a b θ : ℕ} (s : Lab a b θ) (pB : ℕ) {RE RF : ℕ → ℕ → Type*} [∀ k x, Fintype (RE k x)]
    [∀ k x, DecidableEq (RE k x)] [∀ k, Fintype (Σ x, RE k x)] [∀ k x, Fintype (RF k x)]
    [∀ k x, DecidableEq (RF k x)] [∀ k, Fintype (Σ x, RF k x)]
    (vA : ∀ k k' (y : ℕ), RE k' y → ∀ x, RE k x → Lab a x y → ℝ)
    (vB : ∀ l l' (y : ℕ), RF l' y → ∀ x, RF l x → Lab b x y → ℝ) {n n' Ψk Φk : ℕ} (j : Occ n') (g : ℕ)
    (r' : RE j.1.1 g) (Ψ' : ℕ) (s' : RF j.1.2 Ψ') (t' : Lab g Ψ' Ψk) (i : Occ n) (f : ℕ) (s₀ : RE i.1.1 f) (Φ : ℕ)
    (s₂ : RF i.1.2 Φ) (tk : Lab f Φ Φk) (top : Lab θ Φk Ψk) :
    √(((Ψk + 1 : ℕ) : ℝ) / ((Φk + 1 : ℕ) : ℝ)) *
        sysU.stepVal s pB vA vB n n' Ψk ⟨j, g, r', Ψ', s', t'⟩ Φk ⟨i, f, s₀, Φ, s₂, tk⟩ top =
      (-1) ^ (pB * i.1.1) * ∑ ta : Lab a f g, ∑ tb : Lab b Φ Ψ',
        √(((θ + 1) * (Φ + 1) * (Ψk + 1) : ℕ) : ℝ) * nineSum a b f Φ Ψk g Ψ' θ Φk *
          (√((g + 1 : ℕ) : ℝ) * vA _ _ g r' f s₀ ta) *
            (√(((Ψ' + 1 : ℕ) : ℝ) / ((Φ + 1 : ℕ) : ℝ)) * vB _ _ Ψ' s' Φ s₂ tb) := by
  rw [stepU, mul_left_comm, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun ta _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun tb _ => ?_
  have e := sqrt_regroup' θ Φk g Ψ' Ψk Φ
  linear_combination (vA _ _ g r' f s₀ ta * vB _ _ Ψ' s' Φ s₂ tb * nineSum a b f Φ Ψk g Ψ' θ Φk) * e

end RacahGeneral
