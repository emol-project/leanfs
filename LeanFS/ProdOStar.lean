import LeanFS.ProdRes
import LeanFS.OStarU

/-!
# Example: octahedral spatial group × spin `SU(2)` → `O*` (stage 163, F6)

The spatial group is `O*` itself: on the integer channels `A₁, A₂, E, T₁, T₂` the element `-1` acts trivially, so
these are the channels of the rotation group `O`. The spin group is `SU(2)` (`spinS`). The double group `O*` sits on
the diagonal (`δO`: the identity into the spatial factor, the inclusion into `SU(2)`).

* `Distinct.comp`, `IrrLin.twist` : subfamilies of distinct channels; a twist keeps the linear irreducibility.
* `irrLin_O`, `irrLin_spinS` : **all eight channels of `O*` and all spins of `SU(2)` are irreducible already on the
  linear elements**, as `distinct_outer` needs.
* `distinctP` : **the product channels `x ⊠ 1/2`** (`x` an integer channel) are distinct.
* `comm_resP` : restricted to `O*`, `x ⊠ 1/2` is `x ⊗ 1/2` of `O*`.
* `brS` : **the branching of `x ⊠ 1/2` to `O*`**: `A₁ ⊗ 1/2 = E₁`, `A₂ ⊗ 1/2 = E₂`, `E ⊗ 1/2 = U`,
  `T₁ ⊗ 1/2 = E₁ + U`, `T₂ ⊗ 1/2 = E₂ + U` (`card_labS`). For `A₁`, `T₁` it is the SU(2) coupling `l ⊗ 1/2 = j`
  seen by `O*`; for `A₂`, `T₂` its twist by `χ`; for `E` the transvectant `(u, w)₁ : spin 2 ⊗ 1/2 → 3/2` on `E ⊂ 2`.
* `two_ways_O`, `two_ways_rmat_O` : **`two_ways` for spin-orbitals of an octahedral molecule**: any convention of the
  double group `O*` is a gauge transform of the spin-adapted couplings followed by `brS`, and so are the matrices of
  operators commuting with `O × SU(2)`. (The spin-orbit coupling commutes only with `O*`; its matrices are covered
  by `rmat_covariant` of `O*` alone.)
-/

open TensorProduct MvPolynomial

namespace Corep

/-- **A subfamily of distinct channels is distinct.** -/
lemma Distinct.comp {G : Type*} [Group G] {anti : G → Bool} {C C' : Type*} {X : C → Type*}
    [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)} (h : Distinct τ) {f : C' → C}
    (hf : Function.Injective f) : Distinct (fun y => τ (f y)) :=
  ⟨fun y => h.1 (f y), fun _ _ hy g hg => h.2 _ _ (fun e => hy (hf e)) g hg⟩

/-- **A twist keeps the linear irreducibility.** -/
lemma IrrLin.twist {G₀ : Type*} [Group G₀] {E : Type*} [AddCommGroup E] [Module ℂ E]
    {ρ : Cor (antiT (G₀ := G₀)) E} (χ : G₀ × Multiplicative (ZMod 4) →* ℝ) (h : IrrLin ρ) : IrrLin (ρ.twist χ) :=
  ⟨h.1, fun p hp => h.2 p fun g v hv => by
    have h' := p.smul_mem ((χ (g, 1) : ℂ)⁻¹) (hp g v hv)
    rwa [twist_op, smul_smul, inv_mul_cancel₀ (chi_ne χ _), one_smul] at h'⟩

end Corep

namespace Su2Corep

open Corep

/-- **Spin `n/2` of `SU(2)`**, as a corepresentation of the spin factor. -/
noncomputable def spinS (n : ℕ) : Cor (antiT (G₀ := SU2)) (V n) := LS.pull (MonoidHom.id Gr) (fun _ => rfl) (spin n)

theorem irrLin_spinS (n : ℕ) : IrrLin (spinS n) := ⟨(irreducible n).1, fun p hp => irreducible_su2 n p hp⟩

lemma Tsq_spinS (n : ℕ) (v : V n) : (spinS n).op trT ((spinS n).op trT v) = (-1 : ℂ) ^ n • v := T_sq n v

/-- Spin `1/2` alone, as a family of distinct channels. -/
theorem distinct_half : Distinct (fun _ : Unit => spinS 1) :=
  ⟨fun _ => ⟨(irreducible 1).1, fun p hp => (irreducible 1).2 p hp⟩, fun a b h => absurd (Subsingleton.elim a b) h⟩

end Su2Corep

namespace OStar

open Corep Su2Corep SpinRestrict Trv

/-! ### Irreducible on the linear elements -/

lemma irrLin_spinH {n : ℕ} (hn : n ≤ 3) : IrrLin (spinH Ostar n) :=
  ⟨(irr_O hn).1, fun p hp => irr_lin d4 r3 d4_01 d4_10 (hev hn) r3_ne p hp⟩

/-- **The eight channels of `O*` are irreducible on the linear elements.** -/
theorem irrLin_O : ∀ x, IrrLin (τO x)
  | .a1 => irrLin_spinH (by norm_num)
  | .a2 => (irrLin_spinH (n := 0) (by norm_num)).twist chiT
  | .e => ⟨irr_E.1, irrE_lin⟩
  | .t1 => irrLin_spinH (by norm_num)
  | .t2 => (irrLin_spinH (n := 2) (by norm_num)).twist chiT
  | .e1 => irrLin_spinH (by norm_num)
  | .e2 => (irrLin_spinH (n := 1) (by norm_num)).twist chiT
  | .u => irrLin_spinH (by norm_num)

/-! ### The integer spatial channels and the product channels -/

/-- The integer channels `A₁, A₂, E, T₁, T₂` (the channels of `O`). -/
inductive ChS | a1 | a2 | e | t1 | t2
  deriving DecidableEq

/-- The integer channels among the channels of `O*`. -/
def toCh : ChS → Ch
  | .a1 => .a1
  | .a2 => .a2
  | .e => .e
  | .t1 => .t1
  | .t2 => .t2

lemma toCh_inj : Function.Injective toCh := fun x y h => by
  cases x <;> cases y <;> first | rfl | exact absurd h (by decide)

/-- The spatial channels. -/
noncomputable abbrev τS (x : ChS) : Cor (antiT (G₀ := Ostar)) (XO (toCh x)) := τO (toCh x)

/-- **`T² = 1` on the integer channels.** -/
lemma Tsq_S : ∀ (x : ChS) (v : XO (toCh x)), (τS x).op trT ((τS x).op trT v) = (1 : ℂ) • v
  | .a1, v => (Tsq_spin 0 v).trans (by rw [pow_zero]; rfl)
  | .a2, v => (Tsq_tw 0 v).trans (by rw [pow_zero]; rfl)
  | .e, v => Tsq_E v
  | .t1, v => (Tsq_spin 2 v).trans (by rw [neg_one_sq]; rfl)
  | .t2, v => (Tsq_tw 2 v).trans (by rw [neg_one_sq]; rfl)

/-- **The product channels** `x ⊠ 1/2` of `O × SU(2)` (spin-orbitals). -/
noncomputable def τP (x : ChS) : Cor (antiPr (G₀ := Ostar) (H₀ := SU2)) (XO (toCh x) ⊗[ℂ] V 1) :=
  (τS x).outer (spinS 1)

/-- **The product channels are distinct.** -/
theorem distinctP : Distinct τP := by
  have h := distinct_outer (fun x : ChS => τS x) (fun _ : Unit => spinS 1) (distinct.comp toCh_inj) distinct_half
    (fun x => irrLin_O (toCh x)) (fun _ => irrLin_spinS 1) 1 one_ne_zero Tsq_S (fun _ => -1) (fun _ => by norm_num)
    (fun _ w => (Tsq_spinS 1 w).trans (by rw [pow_one]))
  exact h.comp (f := fun x => (x, ())) (fun a b e => congrArg Prod.fst e)

/-! ### Restriction to the double group -/

/-- `O*` on the diagonal of `O* × SU(2)`. -/
noncomputable abbrev δO : Ostar × Multiplicative (ZMod 4) →* Pr Ostar SU2 :=
  diag (MonoidHom.id Ostar) Ostar.subtype

/-- `x ⊠ 1/2` seen by `O*`. -/
noncomputable abbrev resP (x : ChS) := LS.pull δO (diag_anti _ _) (τP x)

/-- **Restricted to `O*`, `x ⊠ 1/2` is `x ⊗ 1/2`.** -/
lemma comm_resP (x : ChS) :
    Comm (resP x) ((τS x).tprod (spinH Ostar 1)) (LinearEquiv.refl ℂ _).toLinearMap := fun g t => by
  rw [LinearEquiv.refl_toLinearMap, LinearMap.id_apply, LinearMap.id_apply]
  induction t using TensorProduct.inductionOn with
  | tmul v w =>
    rw [tprod_tmul]
    exact res_outer_tmul (MonoidHom.id Ostar) Ostar.subtype (τS x) (spinS 1) g v w
  | add y z hy hz => rw [map_add, map_add, hy, hz]

/-! ### The branchings `x ⊗ 1/2` -/

lemma lab_le {m : ℕ} (hm : m ≤ 2) (i : Σ N, Lab m 1 N) : i.1 ≤ 6 := by
  obtain ⟨N, p, hp⟩ := i
  change N ≤ 6
  simp only [chan] at hp
  omega

/-- The labels of `spin m/2 ⊗ 1/2`: an SU(2) spin and a channel of it. -/
abbrev LabH (m : ℕ) (y : Ch) := Σ i : (Σ N, Lab m 1 N), {j : Fin (kO i.1) // cO i.1 j = y}

/-- **`spin m/2 ⊗ 1/2`** seen by `O*`, `m ≤ 2`: the SU(2) coupling, then the branching of each spin. -/
noncomputable def DH (m : ℕ) (hm : m ≤ 2) : Decomp ((spinH Ostar m).tprod (spinH Ostar 1)) τO (LabH m) :=
  (coupO m 1).refine (fun _ _ h r s v => coupO_cross m 1 h r s v) (fun i => brO i.1 (lab_le hm i))

/-- `(χ ⊗ ρ) ⊗ σ = χ ⊗ (ρ ⊗ σ)`. -/
lemma comm_tw_tprod {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    (ρ : Cor (antiT (G₀ := Ostar)) E) (σ : Cor (antiT (G₀ := Ostar)) F) :
    Comm ((ρ.twist chiT).tprod σ) ((ρ.tprod σ).twist chiT) (LinearEquiv.refl ℂ (E ⊗[ℂ] F)).toLinearMap :=
  comm_of_tmul fun g v w => by
    simp only [LinearEquiv.refl_toLinearMap, LinearMap.id_apply, tprod_tmul, twist_op, smul_tmul']

/-- The labels of `(χ ⊗ spin m/2) ⊗ 1/2`: those of `χ ⊗ y` in `spin m/2 ⊗ 1/2`. -/
abbrev LabT (m : ℕ) (y : Ch) := LabH m (swO y)

/-- **`(χ ⊗ spin m/2) ⊗ 1/2`** (`A₂ ⊗ 1/2`, `T₂ ⊗ 1/2`). -/
noncomputable def DHt (m : ℕ) (hm : m ≤ 2) :
    Decomp (((spinH Ostar m).twist chiT).tprod (spinH Ostar 1)) τO (LabT m) :=
  (((DH m hm).twist chiT).pull (LinearEquiv.refl ℂ _) (comm_tw_tprod _ _)).relabel swO psiO comm_psiO

noncomputable instance instE1 : AddCommGroup (pE ⊗[ℂ] V 1) := TensorProduct.addCommGroup (M := pE) (N := V 1)

/-- `E ⊗ 1/2 → spin 2 ⊗ 1/2`. -/
noncomputable def inE1 : pE ⊗[ℂ] V 1 →ₗ[ℂ] V 4 ⊗[ℂ] V 1 := TensorProduct.map pE.subtype LinearMap.id

lemma comm_inE1 : Comm (cE.tprod (spinH Ostar 1)) ((spinH Ostar 4).tprod (spinH Ostar 1)) inE1 :=
  comm_of_tmul fun g u w => by
    rw [inE1, TensorProduct.map_tmul, TensorProduct.map_tmul, tprod_tmul]
    rfl

/-- `E ⊗ 1/2 → U`: `u ⊗ w ↦ (u, w)₁`. -/
noncomputable def aEU : pE ⊗[ℂ] V 1 →ₗ[ℂ] V 3 := trvB 1 4 1 3 rfl ∘ₗ inE1

lemma comm_aEU : Comm (cE.tprod (spinH Ostar 1)) cU aEU := Comm.comp (comm_trvB 1 4 1 3 rfl) comm_inE1

lemma aEU_ne : aEU ≠ 0 := fun h => by
  have := congrArg (fun φ : pE ⊗[ℂ] V 1 →ₗ[ℂ] V 3 => eval ![1, 1] (φ (⟨e1, e1_mem⟩ ⊗ₜ mono 1 0)).1) h
  simp only [aEU, LinearMap.comp_apply, inE1, TensorProduct.map_tmul, LinearMap.id_apply, Submodule.subtype_apply,
    trvB_tmul, LinearMap.zero_apply, ZeroMemClass.coe_zero, map_zero] at this
  change eval ![1, 1] (trv 1 (X 0 ^ (1 - 0) * X 1 ^ 0) q1) = 0 at this
  simp only [trv_succ, trv_zero] at this
  norm_num [q1, pderiv_X] at this

/-- The channel of `E ⊗ 1/2`. -/
def cEh : Fin 1 → Ch := ![.u]

/-- **`E ⊗ 1/2 = U`.** -/
noncomputable def DEh : Decomp (cE.tprod (spinH Ostar 1)) τO (fun y => {i : Fin 1 // cEh i = y}) :=
  decompOfA distinct (by decide) (Fin.cases aEU finZeroElim) (Fin.cases comm_aEU finZeroElim)
    (Fin.cases aEU_ne finZeroElim)
    (by
      have : Module.Free ℂ pE := Module.Free.of_divisionRing ℂ pE
      rw [Fin.sum_univ_one, finrank_XO, Module.finrank_tensorProduct, finrank_V, finrank_pE]
      rfl)

/-- **The labels of the branching of `x ⊗ 1/2`.** -/
abbrev labS : ChS → Ch → Type
  | .a1 => LabH 0
  | .a2 => LabT 0
  | .e => fun y => {i : Fin 1 // cEh i = y}
  | .t1 => LabH 2
  | .t2 => LabT 2

instance labS_fin : ∀ x y, Fintype (labS x y)
  | .a1, y => inferInstanceAs (Fintype (LabH 0 y))
  | .a2, y => inferInstanceAs (Fintype (LabT 0 y))
  | .e, y => inferInstanceAs (Fintype {i : Fin 1 // cEh i = y})
  | .t1, y => inferInstanceAs (Fintype (LabH 2 y))
  | .t2, y => inferInstanceAs (Fintype (LabT 2 y))

instance labS_dec : ∀ x y, DecidableEq (labS x y)
  | .a1, y => inferInstanceAs (DecidableEq (LabH 0 y))
  | .a2, y => inferInstanceAs (DecidableEq (LabT 0 y))
  | .e, y => inferInstanceAs (DecidableEq {i : Fin 1 // cEh i = y})
  | .t1, y => inferInstanceAs (DecidableEq (LabH 2 y))
  | .t2, y => inferInstanceAs (DecidableEq (LabT 2 y))

instance labS_sig : ∀ x, Fintype (Σ y, labS x y)
  | .a1 => inferInstanceAs (Fintype (Σ y, LabH 0 y))
  | .a2 => inferInstanceAs (Fintype (Σ y, LabT 0 y))
  | .e => inferInstanceAs (Fintype (Σ y, {i : Fin 1 // cEh i = y}))
  | .t1 => inferInstanceAs (Fintype (Σ y, LabH 2 y))
  | .t2 => inferInstanceAs (Fintype (Σ y, LabT 2 y))

/-- The couplings `x ⊗ 1/2` of `O*`. -/
noncomputable def brT : ∀ x : ChS, Decomp ((τS x).tprod (spinH Ostar 1)) τO (labS x)
  | .a1 => DH 0 (by norm_num)
  | .a2 => DHt 0 (by norm_num)
  | .e => DEh
  | .t1 => DH 2 (by norm_num)
  | .t2 => DHt 2 (by norm_num)

/-- **The branching of the product channel `x ⊠ 1/2` to the channels of `O*`.** -/
noncomputable def brS (x : ChS) : Decomp (resP x) τO (labS x) :=
  (brT x).pull (LinearEquiv.refl ℂ _) (comm_resP x)

/-- The multiplicities of the channels of `O*` in `x ⊗ 1/2`. -/
def multS : ChS → Ch → ℕ
  | .a1, .e1 | .a2, .e2 | .e, .u | .t1, .e1 | .t1, .u | .t2, .e2 | .t2, .u => 1
  | _, _ => 0

/-- **`A₁ ⊗ 1/2 = E₁`, `A₂ ⊗ 1/2 = E₂`, `E ⊗ 1/2 = U`, `T₁ ⊗ 1/2 = E₁ + U`, `T₂ ⊗ 1/2 = E₂ + U`.** -/
theorem card_labS : ∀ x y, Fintype.card (labS x y) = multS x y := by
  intro x y
  cases x <;> cases y <;> decide

/-! ### The two ways for spin-orbitals -/

section TwoWays

variable {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  {ω : Cor (antiPr (G₀ := Ostar) (H₀ := SU2)) W} {ω' : Cor (antiPr (G₀ := Ostar) (H₀ := SU2)) W'}
  {R R' : ChS → Type*} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]
  [∀ x, Fintype (R' x)] [∀ x, DecidableEq (R' x)] [Fintype (Σ x, R' x)]
  {T T' : Ch → Type*} [∀ y, Fintype (T y)] [∀ y, DecidableEq (T y)] [Fintype (Σ y, T y)]
  [∀ y, Fintype (T' y)] [∀ y, DecidableEq (T' y)] [Fintype (Σ y, T' y)]

/-- Spin-adapted couplings (to `x ⊠ 1/2`) followed by the branching `brS`. -/
noncomputable abbrev DbO (D : Decomp ω τP R) :=
  D.branch δO (diag_anti _ _) distinctP (fun i => brS i.1)

/-- **The two ways agree for an octahedral molecule**: any convention of `O*` is the gauge transform of the
spin-adapted couplings followed by `brS`. -/
theorem two_ways_O (D : Decomp ω τP R) (Ddg : Decomp (LS.pull δO (diag_anti _ _) ω) τO T) (y : Ch) :
    (∀ t w, Ddg.a y t w = ∑ s, (gaugeMat (DbO D) Ddg y t s : Module.End ℂ (XO y)) ((DbO D).a y s w)) ∧
    gaugeMat (DbO D) Ddg y * gaugeMat Ddg (DbO D) y = 1 ∧ gaugeMat Ddg (DbO D) y * gaugeMat (DbO D) Ddg y = 1 :=
  two_ways δO (diag_anti _ _) distinctP distinct D (fun i => brS i.1) Ddg y

/-- **Matrices of operators commuting with `O × SU(2)`** in a convention of `O*` and in the spin-adapted one. -/
theorem two_ways_rmat_O (D : Decomp ω τP R) (D' : Decomp ω' τP R')
    (Ddg : Decomp (LS.pull δO (diag_anti _ _) ω) τO T) (Ddg' : Decomp (LS.pull δO (diag_anti _ _) ω') τO T')
    (f : Hom ω ω') (y : Ch) :
    rmat Ddg Ddg' (Hom.res δO (diag_anti _ _) f) y = gaugeMat (DbO D') Ddg' y *
      rmat (DbO D) (DbO D') (Hom.res δO (diag_anti _ _) f) y * gaugeMat Ddg (DbO D) y :=
  two_ways_rmat δO (diag_anti _ _) distinctP distinct D D' (fun i => brS i.1) (fun i => brS i.1) Ddg Ddg' f y

end TwoWays

end OStar
