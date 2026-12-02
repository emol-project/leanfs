import LeanFS.ProdOStar
import LeanFS.LinSys
import LeanFS.LinEmbed

/-!
# Example: a linear molecule, spatial group × spin `SU(2)` → its double group (stage 163, F6)

The spatial group is the group `axial ⊂ SU(2)` of the molecule; on the integer channels `Σ⁺ = 0⁺`, `Σ⁻ = 0⁻`,
`Λ = E_{2Λ}` the element `-1` acts trivially. The double group sits on the diagonal (`δL`).

* `irrLin` : every channel is irreducible already on the linear elements (`irr_e_lin`).
* `distinctPL` : **the product channels `x ⊠ 1/2`** (`x` an integer channel) are distinct.
* `brL` : **the branching of `x ⊠ 1/2`** through `spin 1/2 = E₁` (`embE`) and the coupling `coup x E₁` of the
  double group; `chans_half` : `Σ^± ⊗ 1/2 = E₁` and **`Λ ⊗ 1/2 = E_{2Λ+1} + E_{2Λ-1}`** (for `π`: `Ω = 3/2, 1/2`).
* `two_ways_L`, `two_ways_rmat_L` : `two_ways` for the spin-orbitals of a linear molecule.
-/

open TensorProduct ComplexConjugate

namespace LinMol

open Corep Su2Corep

/-! ### The channels -/

/-- **Every channel of a linear molecule is irreducible on the linear elements.** -/
theorem irrLin : ∀ x, IrrLin (τ x)
  | .zp => ⟨inferInstanceAs (Nontrivial ℂ), fun p _ => Ideal.eq_bot_or_top (show Ideal ℂ from p)⟩
  | .zm => ⟨inferInstanceAs (Nontrivial ℂ), fun p _ => Ideal.eq_bot_or_top (show Ideal ℂ from p)⟩
  | .e k => ⟨inferInstanceAs (Nontrivial (Fin 2 → ℂ)), irr_e_lin k⟩

/-- The integer channels: `Σ⁺`, `Σ⁻` and `Λ = j + 1 ≥ 1`. -/
inductive ChL | sp | sm | lam (j : ℕ)
  deriving DecidableEq

/-- `Σ⁺ = 0⁺`, `Σ⁻ = 0⁻`, `Λ = E_{2Λ}`. -/
def toL : ChL → Ch
  | .sp => .zp
  | .sm => .zm
  | .lam j => .e (2 * j + 1)

lemma toL_inj : Function.Injective toL := fun a b h => by
  rcases a with _ | _ | j <;> rcases b with _ | _ | j' <;> simp only [toL, reduceCtorEq, Ch.e.injEq] at h
  · rfl
  · rfl
  · rw [show j = j' by omega]

lemma Tsq_zp (z : ℂ) : (τ .zp).op tr ((τ .zp).op tr z) = (1 : ℂ) • z := by
  rw [op_zp, op_zp]
  simp [cj, anti_tr]

lemma Tsq_zm (z : ℂ) : (τ .zm).op tr ((τ .zm).op tr z) = (1 : ℂ) • z := by
  rw [op_zm_T, op_zm_T, Complex.conj_conj, one_smul]

lemma Tsq_e (j : ℕ) (v : Fin 2 → ℂ) :
    (τ (.e (2 * j + 1))).op tr ((τ (.e (2 * j + 1))).op tr v) = (1 : ℂ) • v := by
  have h : ((-1 : ℂ)) ^ (2 * j + 1 + 1) = 1 := by
    rw [show 2 * j + 1 + 1 = 2 * (j + 1) by ring, pow_mul]
    norm_num
  rw [op_T, op_T]
  funext i
  fin_cases i <;> simp [h]

/-- **`T² = 1` on the integer channels.** -/
lemma Tsq_L : ∀ (x : ChL) (v : X (toL x)), (τ (toL x)).op trT ((τ (toL x)).op trT v) = (1 : ℂ) • v
  | .sp, z => Tsq_zp z
  | .sm, z => Tsq_zm z
  | .lam j, v => Tsq_e j v

/-- **The product channels** `x ⊠ 1/2` of a linear molecule (spin-orbitals). -/
noncomputable def τPL (x : ChL) : Cor (antiPr (G₀ := axial) (H₀ := SU2)) (X (toL x) ⊗[ℂ] V 1) :=
  (τ (toL x)).outer (spinS 1)

/-- **The product channels are distinct.** -/
theorem distinctPL : Distinct τPL := by
  have h := distinct_outer (fun x : ChL => τ (toL x)) (fun _ : Unit => spinS 1) (distinct.comp toL_inj)
    distinct_half (fun x => irrLin (toL x)) (fun _ => irrLin_spinS 1) 1 one_ne_zero Tsq_L (fun _ => -1)
    (fun _ => by norm_num) (fun _ w => (Tsq_spinS 1 w).trans (by rw [pow_one]))
  exact h.comp (f := fun x => (x, ())) (fun a b e => congrArg Prod.fst e)

/-! ### Restriction to the double group -/

/-- The double group on the diagonal of `axial × SU(2)`. -/
noncomputable abbrev δL : axial × Multiplicative (ZMod 4) →* Pr axial SU2 :=
  diag (MonoidHom.id axial) axial.subtype

/-- `x ⊠ 1/2` seen by the double group. -/
noncomputable abbrev resPL (x : ChL) := LS.pull δL (diag_anti _ _) (τPL x)

lemma comm_resPL (x : ChL) :
    Comm (resPL x) ((τ (toL x)).tprod (spinL 1)) (LinearEquiv.refl ℂ _).toLinearMap := fun g t => by
  rw [LinearEquiv.refl_toLinearMap, LinearMap.id_apply, LinearMap.id_apply]
  induction t using TensorProduct.inductionOn with
  | tmul v w =>
    rw [tprod_tmul]
    exact res_outer_tmul (MonoidHom.id axial) axial.subtype (τ (toL x)) (spinS 1) g v w
  | add y z hy hz => rw [map_add, map_add, hy, hz]

/-- **`spin 1/2 = E₁`**: the embedding `embE 0` as an isomorphism. -/
noncomputable def embEq : (Fin 2 → ℂ) ≃ₗ[ℂ] V 1 :=
  LinearEquiv.ofBijective (embE 0) ⟨embE_injective 0, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Module.finrank_fin_fun, finrank_V])).mp (embE_injective 0)⟩

/-- `x ⊗ 1/2 ≅ x ⊗ E₁`. -/
noncomputable def eL (x : Ch) : X x ⊗[ℂ] V 1 ≃ₗ[ℂ] X x ⊗[ℂ] (Fin 2 → ℂ) :=
  TensorProduct.congr (LinearEquiv.refl ℂ _) embEq.symm

lemma comm_eL (x : Ch) : Comm ((τ x).tprod (spinL 1)) ((τ x).tprod (τ (.e 0))) (eL x).toLinearMap := by
  have hs : Comm (spinL 1) (τ (.e 0)) embEq.symm.toLinearMap := Comm.symm (f := embEq) (embed_e 0)
  refine comm_of_tmul fun g v w => ?_
  simp only [eL, LinearEquiv.coe_coe, TensorProduct.congr_tmul, LinearEquiv.refl_apply, tprod_tmul]
  exact congrArg (_ ⊗ₜ ·) (hs g w)

/-- **The branching of the product channel `x ⊠ 1/2`** to the channels of the double group. -/
noncomputable def brL (x : ChL) : Decomp (resPL x) τ (L (toL x) (.e 0)) :=
  ((coup (toL x) (.e 0)).pull (eL (toL x)) (comm_eL (toL x))).pull (LinearEquiv.refl ℂ _) (comm_resPL x)

/-- **`Σ^± ⊗ 1/2 = E₁`, `Λ ⊗ 1/2 = E_{2Λ+1} + E_{2Λ-1}`.** -/
theorem chans_half : chans (toL .sp) (.e 0) = {.e 0} ∧ chans (toL .sm) (.e 0) = {.e 0} ∧
    ∀ j, chans (toL (.lam j)) (.e 0) = {.e (2 * j + 2), .e (2 * j)} := by
  refine ⟨rfl, rfl, fun j => ?_⟩
  have h1 : 2 * j + 1 + 0 + 1 = 2 * j + 2 := by omega
  have h2 : 2 * j + 1 - 0 + (0 - (2 * j + 1)) - 1 = 2 * j := by omega
  simp only [chans, toL]
  split_ifs <;> first | contradiction | rw [h1, h2]

/-! ### The two ways for spin-orbitals -/

section TwoWays

variable {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  {ω : Cor (antiPr (G₀ := axial) (H₀ := SU2)) W} {ω' : Cor (antiPr (G₀ := axial) (H₀ := SU2)) W'}
  {R R' : ChL → Type*} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]
  [∀ x, Fintype (R' x)] [∀ x, DecidableEq (R' x)] [Fintype (Σ x, R' x)]
  {T T' : Ch → Type*} [∀ y, Fintype (T y)] [∀ y, DecidableEq (T y)] [Fintype (Σ y, T y)]
  [∀ y, Fintype (T' y)] [∀ y, DecidableEq (T' y)] [Fintype (Σ y, T' y)]

/-- Spin-adapted couplings (to `x ⊠ 1/2`) followed by the branching `brL`. -/
noncomputable abbrev DbL (D : Decomp ω τPL R) :=
  D.branch δL (diag_anti _ _) distinctPL (fun i => brL i.1)

/-- **The two ways agree for a linear molecule.** -/
theorem two_ways_L (D : Decomp ω τPL R) (Ddg : Decomp (LS.pull δL (diag_anti _ _) ω) τ T) (y : Ch) :
    (∀ t w, Ddg.a y t w = ∑ s, (gaugeMat (DbL D) Ddg y t s : Module.End ℂ (X y)) ((DbL D).a y s w)) ∧
    gaugeMat (DbL D) Ddg y * gaugeMat Ddg (DbL D) y = 1 ∧ gaugeMat Ddg (DbL D) y * gaugeMat (DbL D) Ddg y = 1 :=
  two_ways δL (diag_anti _ _) distinctPL distinct D (fun i => brL i.1) Ddg y

/-- **Matrices of operators commuting with the spatial group × spin** in the two ways. -/
theorem two_ways_rmat_L (D : Decomp ω τPL R) (D' : Decomp ω' τPL R')
    (Ddg : Decomp (LS.pull δL (diag_anti _ _) ω) τ T) (Ddg' : Decomp (LS.pull δL (diag_anti _ _) ω') τ T')
    (f : Hom ω ω') (y : Ch) :
    rmat Ddg Ddg' (Hom.res δL (diag_anti _ _) f) y = gaugeMat (DbL D') Ddg' y *
      rmat (DbL D) (DbL D') (Hom.res δL (diag_anti _ _) f) y * gaugeMat Ddg (DbL D) y :=
  two_ways_rmat δL (diag_anti _ _) distinctPL distinct D D' (fun i => brL i.1) (fun i => brL i.1) Ddg Ddg' f y

end TwoWays

end LinMol
