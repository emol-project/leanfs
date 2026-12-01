import LeanFS.Su2Corep

/-!
# The double group of a linear molecule, with time reversal

* `Corep.antiT`, `Corep.Cor.ofLinT` : **a corepresentation of `G₀ × Z₄`** from a linear representation of `G₀` and an
  antilinear `T` that commutes with it, `T⁴ = 1`; `T` is the generator of `Z₄` (as for SU(2) in `Su2Corep`).
* `LinMol.axial` : **the double group of a linear molecule** inside SU(2): the rotations about the axis,
  `diag(a, ā)`, and the elements `(0, -b̄; b, 0)`, rotations by `π` about the perpendicular axes (with the inversion,
  the reflections `σ_v`). It is the normalizer of the torus; the group of the molecule with time reversal is
  `axial × Z₄`.
* `LinMol.cE k` : **the channel `E_m`**, `m = k + 1`, on `ℂ²`: the group acts by the entries to the power `m`
  (`pw`, `pw_mul`), time reversal by `tE`, `T² = (-1)ᵐ` (`tE_sq`). Odd `m`: the spinors `ω = m/2`.
* `LinMol.cM` : the channel `0⁻`. `LinMol.τ` : **all channels** `0⁺`, `0⁻`, `E_m` (`Ch`, `X`).
-/

open ComplexConjugate

namespace Corep

variable {G₀ : Type*} [Group G₀] {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- Odd powers of `T` are antilinear. -/
def antiT (g : G₀ × Multiplicative (ZMod 4)) : Bool := decide ((Multiplicative.toAdd g.2).val % 2 = 1)

theorem gradingT : IsGrading (antiT (G₀ := G₀)) := by
  intro g h
  have : ∀ a b : ZMod 4, decide ((a + b).val % 2 = 1)
      = xor (decide (a.val % 2 = 1)) (decide (b.val % 2 = 1)) := by decide
  exact this _ _

section ofLinT

variable (ρ₀ : G₀ →* Module.End ℝ E) (T : Module.End ℝ E)

/-- Powers of an antilinear map. -/
lemma pow_antilinear (hT : ∀ (c : ℂ) v, T (c • v) = conj c • T v) (k : ℕ) (c : ℂ) (v : E) :
    (T ^ k) (c • v) = (if k % 2 = 1 then conj c else c) • (T ^ k) v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    change T ((T ^ k) (c • v)) = _ • T ((T ^ k) v)
    rw [ih, hT]
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · have : (k + 1) % 2 = 1 := by omega
      simp [h, this]
    · have : (k + 1) % 2 = 0 := by omega
      simp [h, this]

/-- The action of `G₀ × Z₄`: `(g, Tᵏ) ↦ ρ₀ g ∘ Tᵏ`. -/
noncomputable def actT (hc : ∀ g, Commute T (ρ₀ g)) (h4 : T ^ 4 = 1) :
    G₀ × Multiplicative (ZMod 4) →* Module.End ℝ E where
  toFun g := ρ₀ g.1 * T ^ (Multiplicative.toAdd g.2).val
  map_one' := by
    change ρ₀ 1 * T ^ (0 : ZMod 4).val = 1
    rw [map_one, ZMod.val_zero, pow_zero, mul_one]
  map_mul' g h := by
    have hT : T ^ (Multiplicative.toAdd (g.2 * h.2)).val
        = T ^ (Multiplicative.toAdd g.2).val * T ^ (Multiplicative.toAdd h.2).val := by
      rw [← pow_add, toAdd_mul, ZMod.val_add]
      conv_rhs => rw [← Nat.div_add_mod ((Multiplicative.toAdd g.2).val
        + (Multiplicative.toAdd h.2).val) 4, pow_add, pow_mul, h4, one_pow, one_mul]
    have hc' := ((hc h.1).pow_left (Multiplicative.toAdd g.2).val).eq
    change ρ₀ (g.1 * h.1) * T ^ (Multiplicative.toAdd (g.2 * h.2)).val = _
    rw [map_mul, hT, mul_assoc, ← mul_assoc (ρ₀ h.1), ← hc']
    simp only [mul_assoc]

/-- **A corepresentation of `G₀ × Z₄`** from a linear representation `ρ₀` of `G₀` and an antilinear `T` that commutes
with it, `T⁴ = 1`. -/
noncomputable def Cor.ofLinT (hl : ∀ g (c : ℂ) v, ρ₀ g (c • v) = c • ρ₀ g v)
    (hT : ∀ (c : ℂ) v, T (c • v) = conj c • T v) (hc : ∀ g, Commute T (ρ₀ g)) (h4 : T ^ 4 = 1) :
    Cor (antiT (G₀ := G₀)) E where
  op := actT ρ₀ T hc h4
  semilinear g c v := by
    change ρ₀ g.1 ((T ^ (Multiplicative.toAdd g.2).val) (c • v)) =
      _ • ρ₀ g.1 ((T ^ (Multiplicative.toAdd g.2).val) v)
    rw [pow_antilinear T hT, hl]
    simp [antiT]

end ofLinT

end Corep

namespace LinMol

open Corep Su2Corep

/-- **The double group of a linear molecule** inside SU(2): `diag(a, ā)` and `(0, -b̄; b, 0)`. -/
def axial : Subgroup SU2 where
  carrier := {g | g.1 0 1 = 0 ∨ g.1 0 0 = 0}
  one_mem' := Or.inl (by simp)
  mul_mem' := by
    rintro g h hg hh
    obtain ⟨h1, h2⟩ := su2_form h
    have e01 : (g * h).1 0 1 = g.1 0 0 * h.1 0 1 + g.1 0 1 * h.1 1 1 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    have e00 : (g * h).1 0 0 = g.1 0 0 * h.1 0 0 + g.1 0 1 * h.1 1 0 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    rcases hg with hg | hg <;> rcases hh with hh | hh
    · exact Or.inl (by rw [e01, hg, hh]; simp)
    · exact Or.inr (by rw [e00, hg, hh]; simp)
    · have h10 : h.1 1 0 = 0 := by
        have := h1
        rw [hh] at this
        simpa using this
      exact Or.inr (by rw [e00, hg, h10]; simp)
    · have h11 : h.1 1 1 = 0 := by rw [h2, hh]; simp
      exact Or.inl (by rw [e01, hg, h11]; simp)
  inv_mem' := by
    intro g hg
    obtain ⟨g1, g2⟩ := su2_form g
    have e : g⁻¹.1 * g.1 = 1 := congrArg Subtype.val (inv_mul_cancel g)
    have e00 : g⁻¹.1 0 0 * g.1 0 0 + g⁻¹.1 0 1 * g.1 1 0 = 1 := by
      have := congrFun (congrFun e 0) 0
      rw [Matrix.mul_apply, Fin.sum_univ_two] at this
      exact this.trans (by simp)
    have e01 : g⁻¹.1 0 0 * g.1 0 1 + g⁻¹.1 0 1 * g.1 1 1 = 0 := by
      have := congrFun (congrFun e 0) 1
      rw [Matrix.mul_apply, Fin.sum_univ_two] at this
      exact this.trans (by simp)
    rcases hg with hg | hg
    · refine Or.inl ?_
      have g10 : g.1 1 0 = 0 := by
        have := g1
        rw [hg] at this
        simpa using this
      rw [g10, mul_zero, add_zero] at e00
      have g00 : g.1 0 0 ≠ 0 := right_ne_zero_of_mul_eq_one e00
      rw [hg, mul_zero, zero_add, g2] at e01
      exact (mul_eq_zero.mp e01).resolve_right (by simpa using g00)
    · refine Or.inr ?_
      rw [hg, mul_zero, zero_add] at e00
      have g10 : g.1 1 0 ≠ 0 := right_ne_zero_of_mul_eq_one e00
      have g11 : g.1 1 1 = 0 := by rw [g2, hg]; simp
      rw [g11, mul_zero, add_zero, g1] at e01
      exact (mul_eq_zero.mp e01).resolve_right (by simpa using g10)

/-- The elements of `axial`: diagonal or antidiagonal. -/
lemma axial_cases (g : axial) : (g.1.1 0 1 = 0 ∧ g.1.1 1 0 = 0) ∨ (g.1.1 0 0 = 0 ∧ g.1.1 1 1 = 0) := by
  obtain ⟨g1, g2⟩ := su2_form g.1
  rcases g.2 with hg | hg
  · refine Or.inl ⟨hg, ?_⟩
    have := g1
    rw [hg] at this
    simpa using this
  · exact Or.inr ⟨hg, by rw [g2, hg]; simp⟩

/-! ### The channels `E_m` -/

/-- The entries to the power `m`. On `axial` (one nonzero entry in each row) this respects products (`pw_mul`); on
`(xᵐ, yᵐ)` in spin `m/2` it is the action of the group. -/
def pw (m : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ := M.map (· ^ m)

lemma pw_one (k : ℕ) : pw (k + 1) 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pw]

lemma pw_mul (k : ℕ) (g h : axial) : pw (k + 1) (g.1.1 * h.1.1) = pw (k + 1) g.1.1 * pw (k + 1) h.1.1 := by
  ext i j
  rcases axial_cases g with ⟨g1, g2⟩ | ⟨g1, g2⟩ <;> rcases axial_cases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    fin_cases i <;> fin_cases j <;>
    simp [pw, Matrix.mul_apply, Fin.sum_univ_two, g1, g2, h1, h2, mul_pow]

/-- A complex matrix as a real linear map of `ℂ²`. -/
noncomputable def lin (M : Matrix (Fin 2) (Fin 2) ℂ) : Module.End ℝ (Fin 2 → ℂ) :=
  (Matrix.toLin' M).restrictScalars ℝ

lemma lin_mul (M N : Matrix (Fin 2) (Fin 2) ℂ) : lin (M * N) = lin M * lin N := by
  refine LinearMap.ext fun v => ?_
  change Matrix.toLin' (M * N) v = Matrix.toLin' M (Matrix.toLin' N v)
  rw [Matrix.toLin'_mul]; rfl

lemma lin_one : lin 1 = 1 := by
  refine LinearMap.ext fun v => ?_
  change Matrix.toLin' (1 : Matrix (Fin 2) (Fin 2) ℂ) v = v
  rw [Matrix.toLin'_one]; rfl

lemma lin_smul (M : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ) (v : Fin 2 → ℂ) : lin M (c • v) = c • lin M v :=
  map_smul (Matrix.toLin' M) c v

/-- The rotations and reflections on `E_m`, `m = k + 1`. -/
noncomputable def rho (k : ℕ) : axial →* Module.End ℝ (Fin 2 → ℂ) where
  toFun g := lin (pw (k + 1) g.1.1)
  map_one' := by
    change lin (pw (k + 1) 1) = 1
    rw [pw_one, lin_one]
  map_mul' g h := by
    change lin (pw (k + 1) (g.1.1 * h.1.1)) = _
    rw [pw_mul, lin_mul]

/-- Time reversal on `E_m`: `T(u, v) = ((-1)ᵐ v̄, ū)`, as on `(xᵐ, yᵐ)` in spin `m/2`. -/
noncomputable def tE (m : ℕ) : Module.End ℝ (Fin 2 → ℂ) where
  toFun v := ![(-1) ^ m * conj (v 1), conj (v 0)]
  map_add' v w := by
    funext i
    fin_cases i <;> simp [mul_add]
  map_smul' r v := by
    funext i
    fin_cases i
    · simp; ring
    · simp

lemma tE_apply (m : ℕ) (v : Fin 2 → ℂ) : tE m v = ![(-1) ^ m * conj (v 1), conj (v 0)] := rfl

lemma tE_anti (m : ℕ) (c : ℂ) (v : Fin 2 → ℂ) : tE m (c • v) = conj c • tE m v := by
  rw [tE_apply, tE_apply]
  funext i
  fin_cases i
  · simp; ring
  · simp

/-- `T² = (-1)ᵐ` on `E_m`. -/
lemma tE_sq (m : ℕ) (v : Fin 2 → ℂ) : tE m (tE m v) = (-1 : ℂ) ^ m • v := by
  rw [tE_apply, tE_apply]
  funext i
  fin_cases i <;> simp

lemma tE_four (m : ℕ) : tE m ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, pow_two]
  refine LinearMap.ext fun v => ?_
  change tE m (tE m (tE m (tE m v))) = v
  rw [tE_sq, tE_sq, smul_smul, ← pow_add, ← two_mul, pow_mul]
  simp

/-- Time reversal commutes with the entrywise powers of an SU(2) matrix. -/
lemma tE_comm (m : ℕ) (g : SU2) (v : Fin 2 → ℂ) : tE m (lin (pw m g.1) v) = lin (pw m g.1) (tE m v) := by
  obtain ⟨h1, h2⟩ := su2_form g
  have e : (-(conj (g.1 1 0))) ^ m = (-1) ^ m * conj (g.1 1 0) ^ m := neg_pow _ _
  rw [tE_apply, tE_apply]
  funext i
  fin_cases i <;>
    simp [lin, pw, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h1, h2, e] <;> ring

/-- **The channel `E_m`**, `m = k + 1`: the pair `(xᵐ, yᵐ)` of projections `±m/2` on the axis. For odd `m` these are
the spinors `ω = m/2` (a Kramers pair), for even `m` the integer `|Ω| = m/2`. -/
noncomputable def cE (k : ℕ) : Cor (antiT (G₀ := axial)) (Fin 2 → ℂ) :=
  Cor.ofLinT (rho k) (tE (k + 1)) (fun _ c v => lin_smul _ c v) (tE_anti (k + 1))
    (fun g => LinearMap.ext fun v => tE_comm (k + 1) g.1 v) (tE_four (k + 1))

/-! ### The channels `0⁺` and `0⁻` -/

/-- `1` on the rotations about the axis, `-1` on the other elements of `axial`. -/
def eps (M : Matrix (Fin 2) (Fin 2) ℂ) : ℂ := M 0 0 * M 1 1 + M 0 1 * M 1 0

lemma eps_mul (g h : axial) : eps (g.1.1 * h.1.1) = eps g.1.1 * eps h.1.1 := by
  rcases axial_cases g with ⟨g1, g2⟩ | ⟨g1, g2⟩ <;> rcases axial_cases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    simp [eps, Matrix.mul_apply, Fin.sum_univ_two, g1, g2, h1, h2] <;> ring

lemma eps_real (g : SU2) : conj (eps g.1) = eps g.1 := by
  obtain ⟨h1, h2⟩ := su2_form g
  simp [eps, h1, h2]
  ring

/-- The rotations and reflections on `0⁻`. -/
noncomputable def rhoM : axial →* Module.End ℝ ℂ where
  toFun g := LinearMap.mulLeft ℝ (eps g.1.1)
  map_one' := LinearMap.ext fun z => by
    change eps 1 * z = z
    simp [eps]
  map_mul' g h := LinearMap.ext fun z => by
    change eps (g.1.1 * h.1.1) * z = eps g.1.1 * (eps h.1.1 * z)
    rw [eps_mul, mul_assoc]

/-- **The channel `0⁻`**: one-dimensional, odd under the elements of `axial` that reverse the axis. -/
noncomputable def cM : Cor (antiT (G₀ := axial)) ℂ :=
  Cor.ofLinT rhoM Complex.conjAe.toLinearMap
    (fun g c z => by
      change eps g.1.1 * (c * z) = c * (eps g.1.1 * z)
      ring)
    (fun c z => by simp)
    (fun g => LinearMap.ext fun z => by
      change conj (eps g.1.1 * z) = eps g.1.1 * conj z
      rw [map_mul, eps_real])
    (by
      rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, pow_two]
      refine LinearMap.ext fun z => ?_
      change conj (conj (conj (conj z))) = z
      simp)

/-! ### All channels -/

/-- The channels of a linear molecule: `0⁺`, `0⁻` and `E_m`, `m = k + 1`. -/
inductive Ch
  | zp
  | zm
  | e (k : ℕ)
  deriving DecidableEq

/-- The spaces of the channels. -/
abbrev X : Ch → Type
  | .zp => ℂ
  | .zm => ℂ
  | .e _ => Fin 2 → ℂ

instance instACG : ∀ x, AddCommGroup (X x)
  | .zp => inferInstanceAs (AddCommGroup ℂ)
  | .zm => inferInstanceAs (AddCommGroup ℂ)
  | .e _ => inferInstanceAs (AddCommGroup (Fin 2 → ℂ))

instance instMod : ∀ x, Module ℂ (X x)
  | .zp => inferInstanceAs (Module ℂ ℂ)
  | .zm => inferInstanceAs (Module ℂ ℂ)
  | .e _ => inferInstanceAs (Module ℂ (Fin 2 → ℂ))

instance instFin : ∀ x, FiniteDimensional ℂ (X x)
  | .zp => inferInstanceAs (FiniteDimensional ℂ ℂ)
  | .zm => inferInstanceAs (FiniteDimensional ℂ ℂ)
  | .e _ => inferInstanceAs (FiniteDimensional ℂ (Fin 2 → ℂ))

/-- **The channels of a linear molecule with time reversal.** -/
noncomputable def τ : ∀ x, Cor (antiT (G₀ := axial)) (X x)
  | .zp => triv gradingT
  | .zm => cM
  | .e k => cE k

end LinMol
