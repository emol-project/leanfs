import LeanFS.OrbTower
import LeanFS.HexprCsf

/-!
# Sasaki's recursion in the normalization of hexpr (stage D, the rest)

In Lean the SU(2) couplings are `coup.b = μ CG`, `μ` the ratio of the norms (`mu`); hexpr uses the unitary
couplings `CG`. Here the couplings of a `Sys` are rescaled by numbers, and for SU(2) by `μ`:
* `Decomp.scale`, `Sys.scale` : the couplings `a ↦ c a`, `b ↦ c⁻¹ b`; `nine_scale` : an entry of the 9-Γ changes by
  the ratio of the six numbers.
* `sysU` : **SU(2) with the unitary couplings**; `nineU` : its 9-Γ is `√([θ][Φ_k][g][Ψ'])` times the double sum of
  four 6j symbols (`nineSum`, the 9j, `check_ninej.py`), with no `μ`.
* `stepU` : the factor of a step of `tower_red` for `sysU`; `stepU_tilde` : with `⟨Ψ̃‖Θ‖Φ⟩ = √[Ψ] R` it is hexpr's
  `⟨Ψ̃_k Θ_k Φ_k⟩ = (-1)^(n(Θ_{k-1}) n(f_k)) √([θ_k][Φ_k][Ψ_k]) {9j} ⟨g̃ h f⟩ ⟨Ψ̃_{k-1} Θ_{k-1} Φ_{k-1}⟩`.
* `tower_hexpr` : `tower_red` for `sysU`, the product of these factors over the orbitals.
* `phys_csfU` : **hexpr's CSFs** `Φ_t = √((2S+1)/2ⁿ) b_t` (`phys`, orthonormal by `phys_orthonormal`) are the CSFs of
  `sysU` built from the physical states `√((2x+1)/2ᵏ) b` of the new orbital and of the orbitals below.
-/

open TensorProduct exteriorPower Corep

namespace Corep

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} {X : C → Type*}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {W : Type*} [AddCommGroup W] [Module ℂ W] {ω : Cor anti W}
variable {R : C → Type*} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]

/-- **A convention rescaled by nonzero numbers**: `a ↦ c a`, `b ↦ c⁻¹ b`. -/
noncomputable def Decomp.scale (D : Decomp ω τ R) (c : ∀ x, R x → ℝ) (hc : ∀ x r, c x r ≠ 0) : Decomp ω τ R :=
  D.gauge (fun x => Matrix.diagonal fun r => (c x r)⁻¹) (fun x => Matrix.diagonal fun r => c x r) fun x => by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg _ (funext fun r => inv_mul_cancel₀ (hc x r))

lemma Decomp.scale_b (D : Decomp ω τ R) (c : ∀ x, R x → ℝ) (hc : ∀ x r, c x r ≠ 0) (x : C) (r : R x) :
    (D.scale c hc).b x r = (((c x r)⁻¹ : ℝ) : ℂ) • D.b x r := by
  simp only [Decomp.scale, Decomp.gauge]
  rw [Finset.sum_eq_single r (fun s _ hs => by rw [Matrix.diagonal_apply_ne _ hs]; simp) (by simp),
    Matrix.diagonal_apply_eq]

lemma Decomp.scale_a (D : Decomp ω τ R) (c : ∀ x, R x → ℝ) (hc : ∀ x r, c x r ≠ 0) (x : C) (r : R x) :
    (D.scale c hc).a x r = ((c x r : ℝ) : ℂ) • D.a x r := by
  simp only [Decomp.scale, Decomp.gauge]
  rw [Finset.sum_eq_single r (fun s _ hs => by rw [Matrix.diagonal_apply_ne _ hs.symm]; simp) (by simp),
    Matrix.diagonal_apply_eq]

end Corep

namespace Sys

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} [DecidableEq C] {X : C → Type*}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {L : C → C → C → Type*} [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)]
variable [∀ x y, Fintype (Σ z, L x y z)] (S : Sys τ L)
variable (c : ∀ x y z, L x y z → ℝ) (hc : ∀ x y z p, c x y z p ≠ 0)

/-- **The couplings rescaled** by nonzero numbers: `a ↦ c a`, `b ↦ c⁻¹ b`. -/
noncomputable def scale : Sys τ L :=
  { S with coup := fun x y => (S.coup x y).scale (c x y) (hc x y) }

lemma scale_b (x y z : C) (p : L x y z) :
    ((S.scale c hc).coup x y).b z p = (((c x y z p)⁻¹ : ℝ) : ℂ) • (S.coup x y).b z p :=
  Decomp.scale_b (S.coup x y) (c x y) (hc x y) z p

lemma scale_a (x y z : C) (p : L x y z) :
    ((S.scale c hc).coup x y).a z p = ((c x y z p : ℝ) : ℂ) • (S.coup x y).a z p :=
  Decomp.scale_a (S.coup x y) (c x y) (hc x y) z p

/-- **An entry of the 9-Γ of the rescaled couplings**: the ratio of the numbers of the three couplings of the bra
and the three of the ket. -/
lemma nine_scale (a b f Φ u g : C) (ta : L a f g) (Ψ' : C) (tb : L b Φ Ψ') (t' : L g Ψ' u) (θ : C) (s : L a b θ)
    (Φk : C) (tk : L f Φ Φk) (top : L θ Φk u) (v : X u) :
    (nine (S.scale c hc).distinct ((S.scale c hc).data9 a b f Φ) u ⟨g, ta, Ψ', tb, t'⟩ ⟨θ, s, Φk, tk, top⟩).1 v
      = ((c a f g ta * c b Φ Ψ' tb * c g Ψ' u t' / (c a b θ s * c f Φ Φk tk * c θ Φk u top) : ℝ) : ℂ) •
        (nine S.distinct (S.data9 a b f Φ) u ⟨g, ta, Ψ', tb, t'⟩ ⟨θ, s, Φk, tk, top⟩).1 v := by
  rw [nine_apply, nine_apply]
  simp only [Sys.data9, Sys.scale, Decomp.scale_a, Decomp.scale_b, LinearMap.smul_apply, TensorProduct.map_smul_left,
    TensorProduct.map_smul_right, map_smul, smul_smul]
  congr 1
  have := hc a b θ s; have := hc f Φ Φk tk; have := hc θ Φk u top
  push_cast
  field_simp

end Sys

namespace RacahGeneral

open Su2Corep Su2Coupling

/-- **SU(2) with the unitary couplings** `CG = coup.b / μ`, the couplings of hexpr. -/
noncomputable abbrev sysU : Sys spin Lab :=
  sysSU2.scale (fun x y _ p => mu x y p.1) fun x y _ p => (mu_pos x y p.1).ne'

/-- The double sum of four 6j symbols of `orb_step_su2` (the 9j `{a b θ; f Φ Φk; g Ψ' u}`, `check_ninej.py`). -/
noncomputable def nineSum (a b f Φ u g Ψ' θ Φk : ℕ) : ℝ :=
  ∑ yy : Σ y, Lab g b y, ∑ _p : Lab yy.1 Φ u, ∑ _q : Lab θ f yy.1, ∑ ww : Σ w, Lab b f w,
    ∑ _m : Lab a ww.1 yy.1, ∑ _l : Lab f b ww.1,
      (-1) ^ ((θ + f + Φ + u) / 2 + (g + b + Φ + u) / 2 + (ww.2.1 : ℕ)) * ((yy.1 + 1 : ℕ) : ℝ) *
        ((ww.1 + 1 : ℕ) : ℝ) * sixj θ f yy.1 Φ u Φk * sixj a b θ f yy.1 ww.1 *
          sixj a f g b yy.1 ww.1 * sixj g b yy.1 Φ u Ψ'

/-- **The 9-Γ of the unitary couplings** is `√([θ][Φ_k][g][Ψ'])` times the 9j: the norms `μ` cancel. -/
theorem nineU (a b f Φ u g : ℕ) (ta : Lab a f g) (Ψ' : ℕ) (tb : Lab b Φ Ψ') (t' : Lab g Ψ' u) (θ : ℕ)
    (s : Lab a b θ) (Φk : ℕ) (tk : Lab f Φ Φk) (top : Lab θ Φk u) :
    sysU.nineR a b f Φ u g ta Ψ' tb t' θ s Φk tk top =
      √(((θ + 1) * (Φk + 1) * (g + 1) * (Ψ' + 1) : ℕ) : ℝ) * nineSum a b f Φ u g Ψ' θ Φk := by
  have h := sysU.nineR_spec a b f Φ u g ta Ψ' tb t' θ s Φk tk top (mono u 0)
  rw [sysSU2.nine_scale, nine_sixj, smul_smul] at h
  have h' := smul_left_injective ℂ ((Hexpr.mono_li₁ u).ne_zero 0) h
  rw [← Complex.ofReal_mul, Complex.ofReal_inj] at h'
  rw [← h', nineSum]
  have := mu_pos a f ta.1; have := mu_pos b Φ tb.1; have := mu_pos g Ψ' t'.1
  have := mu_pos a b s.1; have := mu_pos f Φ tk.1; have := mu_pos θ Φk top.1
  field_simp

/-- **The factor of a step for the unitary couplings**: `(-1)^(p_B k) ∑ r_A r_B √([θ][Φ_k][g][Ψ']) {9j}`. -/
theorem stepU {a b θ : ℕ} (s : Lab a b θ) (pB : ℕ) {RE RF : ℕ → ℕ → Type*} [∀ k x, Fintype (RE k x)]
    [∀ k x, DecidableEq (RE k x)] [∀ k, Fintype (Σ x, RE k x)] [∀ k x, Fintype (RF k x)]
    [∀ k x, DecidableEq (RF k x)] [∀ k, Fintype (Σ x, RF k x)]
    (vA : ∀ k k' (y : ℕ), RE k' y → ∀ x, RE k x → Lab a x y → ℝ)
    (vB : ∀ l l' (y : ℕ), RF l' y → ∀ x, RF l x → Lab b x y → ℝ) {n n' Ψk Φk : ℕ} (j : Occ n') (g : ℕ)
    (r' : RE j.1.1 g) (Ψ' : ℕ) (s' : RF j.1.2 Ψ') (t' : Lab g Ψ' Ψk) (i : Occ n) (f : ℕ) (s₀ : RE i.1.1 f) (Φ : ℕ)
    (s₂ : RF i.1.2 Φ) (tk : Lab f Φ Φk) (top : Lab θ Φk Ψk) :
    sysU.stepVal s pB vA vB n n' Ψk ⟨j, g, r', Ψ', s', t'⟩ Φk ⟨i, f, s₀, Φ, s₂, tk⟩ top =
      (-1) ^ (pB * i.1.1) * ∑ ta : Lab a f g, ∑ tb : Lab b Φ Ψ', vA _ _ g r' f s₀ ta * vB _ _ Ψ' s' Φ s₂ tb *
        (√(((θ + 1) * (Φk + 1) * (g + 1) * (Ψ' + 1) : ℕ) : ℝ) * nineSum a b f Φ Ψk g Ψ' θ Φk) := by
  simp only [Sys.stepVal, nineU]

lemma sqrt_regroup (θ Φk g Ψ' Ψk : ℕ) :
    √((Ψk + 1 : ℕ) : ℝ) * √(((θ + 1) * (Φk + 1) * (g + 1) * (Ψ' + 1) : ℕ) : ℝ) =
      √((g + 1 : ℕ) : ℝ) * √((Ψ' + 1 : ℕ) : ℝ) * √(((θ + 1) * (Φk + 1) * (Ψk + 1) : ℕ) : ℝ) := by
  rw [← Real.sqrt_mul (Nat.cast_nonneg (α := ℝ) (Ψk + 1)), ← Real.sqrt_mul (Nat.cast_nonneg (α := ℝ) (g + 1)),
    ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ ((g + 1 : ℕ) : ℝ) * ((Ψ' + 1 : ℕ) : ℝ))]
  congr 1
  push_cast
  ring

/-- **hexpr's recursion**
`⟨Ψ̃_k Θ_k Φ_k⟩ = (-1)^(n(Θ_{k-1}) n(f_k)) √([θ_k][Φ_k][Ψ_k]) {9j} ⟨g̃ h f⟩ ⟨Ψ̃_{k-1} Θ_{k-1} Φ_{k-1}⟩`:
the factor of a step for the unitary couplings, with the reduced elements `⟨Ψ̃‖Θ‖Φ⟩ = √[Ψ] R` (`[Ψ] = Ψ + 1`). -/
theorem stepU_tilde {a b θ : ℕ} (s : Lab a b θ) (pB : ℕ) {RE RF : ℕ → ℕ → Type*} [∀ k x, Fintype (RE k x)]
    [∀ k x, DecidableEq (RE k x)] [∀ k, Fintype (Σ x, RE k x)] [∀ k x, Fintype (RF k x)]
    [∀ k x, DecidableEq (RF k x)] [∀ k, Fintype (Σ x, RF k x)]
    (vA : ∀ k k' (y : ℕ), RE k' y → ∀ x, RE k x → Lab a x y → ℝ)
    (vB : ∀ l l' (y : ℕ), RF l' y → ∀ x, RF l x → Lab b x y → ℝ) {n n' Ψk Φk : ℕ} (j : Occ n') (g : ℕ)
    (r' : RE j.1.1 g) (Ψ' : ℕ) (s' : RF j.1.2 Ψ') (t' : Lab g Ψ' Ψk) (i : Occ n) (f : ℕ) (s₀ : RE i.1.1 f) (Φ : ℕ)
    (s₂ : RF i.1.2 Φ) (tk : Lab f Φ Φk) (top : Lab θ Φk Ψk) :
    √((Ψk + 1 : ℕ) : ℝ) * sysU.stepVal s pB vA vB n n' Ψk ⟨j, g, r', Ψ', s', t'⟩ Φk ⟨i, f, s₀, Φ, s₂, tk⟩ top =
      (-1) ^ (pB * i.1.1) * ∑ ta : Lab a f g, ∑ tb : Lab b Φ Ψ',
        √(((θ + 1) * (Φk + 1) * (Ψk + 1) : ℕ) : ℝ) * nineSum a b f Φ Ψk g Ψ' θ Φk *
          (√((g + 1 : ℕ) : ℝ) * vA _ _ g r' f s₀ ta) * (√((Ψ' + 1 : ℕ) : ℝ) * vB _ _ Ψ' s' Φ s₂ tb) := by
  rw [stepU, mul_left_comm, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun ta _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun tb _ => ?_
  have e := sqrt_regroup θ Φk g Ψ' Ψk
  linear_combination (vA _ _ g r' f s₀ ta * vB _ _ Ψ' s' Φ s₂ tb * nineSum a b f Φ Ψk g Ψ' θ Φk) * e

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] {hg : IsGrading anti}
variable {ρ : Cor anti E} {RE : ℕ → ℕ → Type} [hRE : ∀ k x, Fintype (RE k x)] [hRE' : ∀ k x, DecidableEq (RE k x)]
variable [hRE'' : ∀ k, Fintype (Σ x, RE k x)] (DE : ∀ k, Decomp (extCor hg ρ k) spin (RE k))
variable {a : ℕ → ℕ} {A : ∀ j, Blk (V (a j)) E}
variable (hA : ∀ j k k', Comm ((spin (a j)).tprod (extCor hg ρ k)) (extCor hg ρ k') (A j k k'))
variable {θ : ℕ → ℕ} {B₀ : Blk (V (θ 0)) E}
variable (hB₀ : ∀ k k', Comm ((spin (θ 0)).tprod (extCor hg ρ k)) (extCor hg ρ k') (B₀ k k'))
variable (s : ∀ m, Lab (a (m + 1)) (θ m) (θ (m + 1))) (pB : ℕ → ℕ)

/-- **Sasaki's recursion in the normalization of hexpr**: with the unitary couplings, between the CSFs of `m + 1`
orbitals the reduced elements are the products of the factors `stepU` (`stepU_tilde` in hexpr's form). -/
theorem tower_hexpr {vA : ∀ j k k' (y : ℕ), RE k' y → ∀ x, RE k x → Lab (a j) x y → ℝ}
    {vB₀ : ∀ k k' (y : ℕ), RE k' y → ∀ x, RE k x → Lab (θ 0) x y → ℝ}
    (hvA : ∀ j, sysU.RedIs DE (hA j) (vA j)) (hvB₀ : sysU.RedIs DE hB₀ vB₀) (m : ℕ) :
    sysU.RedIs (sysU.DS DE m) (sysU.towerOp hA hB₀ s pB m).2 (sysU.towerVal s pB vA vB₀ m) :=
  sysU.tower_red DE hA hB₀ s pB hvA hvB₀ m

end RacahGeneral

namespace Hexpr

open Su2Corep Su2Coupling RacahGeneral

variable {F : Type*} [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F] {σ : Cor anti F}
  {RF : ℕ → ℕ → Type} [∀ l x, Fintype (RF l x)] [∀ l x, DecidableEq (RF l x)] [∀ l, Fintype (Σ x, RF l x)]
  (DF : ∀ l, Decomp (extCor grading σ l) spin (RF l))

lemma physC_ne (k x : ℕ) : (√(((x : ℝ) + 1) / 2 ^ k))⁻¹ ≠ 0 :=
  inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'

/-- The physical states `√((2x+1)/2ᵏ) b` of a convention. -/
noncomputable def physD {R : ℕ → ℕ → Type} [∀ k x, Fintype (R k x)] [∀ k x, DecidableEq (R k x)]
    [∀ k, Fintype (Σ x, R k x)] {ω : ∀ k, Cor anti (⋀[ℂ]^k F)} (D : ∀ k, Decomp (ω k) spin (R k)) (k : ℕ) :
    Decomp (ω k) spin (R k) :=
  (D k).scale (fun x _ => (√(((x : ℝ) + 1) / 2 ^ k))⁻¹) fun x _ => physC_ne k x

lemma sqrt_nuJ {x y z : ℕ} (p : Lab x y z) :
    √(nuJ p) = mu x y p.1 * √(((z : ℝ) + 1) / (((x : ℝ) + 1) * ((y : ℝ) + 1))) := by
  have hk : (0 : ℝ) < (kf x y p.1 : ℝ) := by exact_mod_cast kf_pos x y p.1
  have hN : (0 : ℝ) ≤ (normK x y p.1 : ℝ) := by exact_mod_cast (normK_pos x y p.1).le
  rw [nuJ_eq, mu, ← Real.sqrt_sq hk.le, ← Real.sqrt_mul (sq_nonneg (kf x y p.1 : ℝ)),
    ← Real.sqrt_mul (mul_nonneg (sq_nonneg (kf x y p.1 : ℝ)) hN)]
  congr 1
  push_cast
  ring

/-- **hexpr's CSFs are the CSFs of the unitary couplings**: `Φ_t = √((2S+1)/2ⁿ) b_t` (`phys`) is the coupling by
`CG = coup.b / μ` of the physical states of the new orbital and of the orbitals below. -/
theorem phys_csfU (n z : ℕ) (i : Occ n) {x y : ℕ} (r : ROrb i.1.1 x) (s : RF i.1.2 y) (p : Lab x y z) (u : V z) :
    phys DF n ⟨i, x, r, y, s, p⟩ u = (sysU.csf (physD DOrbN) (physD DF) n).b z ⟨i, x, r, y, s, p⟩ u := by
  have hO : (DOrbN i.1.1).b x r = (((√(νOrb i.1.1))⁻¹ : ℝ) : ℂ) • (DOrb i.1.1).b x r :=
    LinearMap.ext fun u => by rw [DOrbN_b, LinearMap.smul_apply]
  rw [phys, stepN_b, sysU.gcsf_b, physD, physD, Decomp.scale_b, Decomp.scale_b, sysSU2.scale_b, hO]
  simp only [LinearMap.smul_apply, TensorProduct.map_smul_left, TensorProduct.map_smul_right, map_smul, smul_smul]
  congr 1
  norm_cast
  push_cast
  have hn : (2 : ℝ) ^ n = 2 ^ i.1.1 * 2 ^ i.1.2 := by rw [← pow_add, i.h]
  have hμ := mu_pos x y p.1
  have hO := Real.sqrt_pos.mpr (νOrb_pos i.1.1)
  have hk : (0 : ℝ) < ((x : ℝ) + 1) / 2 ^ i.1.1 := by positivity
  have hl : (0 : ℝ) < ((y : ℝ) + 1) / 2 ^ i.1.2 := by positivity
  have hq : (0 : ℝ) < ((z : ℝ) + 1) / (((x : ℝ) + 1) * ((y : ℝ) + 1)) := by positivity
  have e : √(((z : ℝ) + 1) / 2 ^ n) = √(((z : ℝ) + 1) / (((x : ℝ) + 1) * ((y : ℝ) + 1))) *
      √(((x : ℝ) + 1) / 2 ^ i.1.1) * √(((y : ℝ) + 1) / 2 ^ i.1.2) := by
    rw [← Real.sqrt_mul hq.le, ← Real.sqrt_mul (by positivity)]
    congr 1
    rw [hn]
    field_simp
  rw [sqrt_nuJ, e, inv_inv, inv_inv]
  have := (Real.sqrt_pos.mpr hq).ne'
  field_simp

end Hexpr
