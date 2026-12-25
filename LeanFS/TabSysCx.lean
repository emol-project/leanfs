import LeanFS.TabSysTime
import LeanFS.TimeConj

/-!
# A complex system of couplings from a table with complex irreps (hexpr R30, step 2)

When an irrep and its complex conjugate are different irreps (a complex pair, `E(1)`, `E(2)` of `C3`, `A3/2(1)`,
`A3/2(2)` of `C3v*`), time reversal does not act on one channel: it joins the pair. LeanFS treats such groups
without time reversal, with `D = ℂ` (`CMSys`, stage 175), and time reversal afterwards as the conjugation of the
numbers (`TimeConj`, stage 179). This file builds both from a table:

* `hind_sigmaC` : for distinct channels with `D = ℂ`, the condition of `decompOfM` is the complex linear independence
  of the maps onto each channel;
* `CIrr.τL` : the channel `x` of the group alone (no antilinear element); `irrL`, `scalL` (`D = ℂ`, Burnside),
  `distinctL` (the characters);
* `CMTable` : complex irreps with couplings (possibly with multiplicity, orthogonal copies with nonzero norms);
  **`CMTable.cmsys`** : the table is a `CMSys`, whose couplings are the matrices of the table (`coup_a`, `rfl`);
* `CTTable` : with time reversal as a pairing `σ` of the irreps and unitary matrices `A_x` with
  `A_x ρ̄_{σ x}(g) = ρ_x(g) A_x`; `θ x : v ↦ A_x v̄` from the channel `σ x` to `x` commutes with the group, and
  **`CTTable.cmsysT`** is the conjugate system of `TimeConj` (`CMSys.conjS`): its recoupling numbers and 9-Γ are the
  complex conjugates of those of `cmsys` (`CMSys.conj_isRecL`, …, `CMSys.conj_nine`).
-/

open ComplexConjugate TensorProduct Matrix Corep

namespace Corep

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} {X : C → Type*} [∀ x, AddCommGroup (X x)]
  [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable [DecidableEq C] [Fintype C] {m : C → ℕ}

omit [DecidableEq C] in
/-- **For distinct channels with `D = ℂ`, the condition of `decompOfM` is the complex linear independence of the
maps onto each channel.** -/
lemma hind_sigmaC {W' : Type*} [AddCommMonoid W'] [Module ℂ W'] (hτ : Distinct τ)
    (hD : ∀ x (f : X x →ₗ[ℂ] X x), Comm (τ x) (τ x) f → ∃ c : ℂ, ∀ v, f v = c • v)
    (a : ∀ x, Fin (m x) → (W' →ₗ[ℂ] X x))
    (hlin : ∀ x (r : Fin (m x) → ℂ), (∀ w, ∑ k, r k • a x k w = 0) → r = 0) :
    ∀ (j : Σ x, Fin (m x)) (ψ : ∀ i : Σ x, Fin (m x), X i.1 →ₗ[ℂ] X j.1),
      (∀ i, Comm (τ i.1) (τ j.1) (ψ i)) → ψ j = 0 → ¬ ∀ w, a j.1 j.2 w = ∑ i, ψ i (a i.1 i.2 w) := by
  rintro ⟨x, l⟩ ψ hψ hj hrel
  have hz : ∀ (y : C) (k : Fin (m y)), y ≠ x → ψ ⟨y, k⟩ = 0 := fun y k hyx =>
    (schur (hτ.1 y) (hτ.1 x) _ (hψ ⟨y, k⟩)).resolve_right (hτ.2 y x hyx _ (hψ ⟨y, k⟩))
  have hr : ∀ k : Fin (m x), ∃ c : ℂ, ∀ v, ψ ⟨x, k⟩ v = c • v := fun k => hD x _ (hψ ⟨x, k⟩)
  choose r hr using hr
  have hsum : ∀ w, ∑ i : Σ y, Fin (m y), ψ i (a i.1 i.2 w) = ∑ k, r k • a x k w := fun w => by
    rw [Fintype.sum_sigma, Finset.sum_eq_single x (fun y _ hyx => Finset.sum_eq_zero fun k _ => by
      rw [hz y k hyx, LinearMap.zero_apply]) (fun h => absurd (Finset.mem_univ x) h)]
    exact Finset.sum_congr rfl fun k _ => hr k _
  have hrel' : ∀ w, a x l w = ∑ k, r k • a x k w := fun w => (hrel w).trans (hsum w)
  have h0 := hlin x (fun k => r k - if k = l then 1 else 0) (fun w => by
    have e : ∑ k, (r k - if k = l then 1 else 0) • a x k w =
        ∑ k, (r k • a x k w - if k = l then a x k w else 0) :=
      Finset.sum_congr rfl fun k _ => by split_ifs <;> simp [sub_smul]
    rw [Finset.sum_sub_distrib] at e
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at e
    rw [e, ← hrel', sub_self])
  have hl : r l = 1 := by
    have := congrFun h0 l
    simp only [↓reduceIte, Pi.zero_apply] at this
    exact sub_eq_zero.1 this
  have := (hτ.1 x).1
  obtain ⟨v, hv⟩ := exists_ne (0 : X x)
  have := hr l v
  rw [hj, LinearMap.zero_apply, hl, one_smul] at this
  exact hv this.symm

end Corep

namespace TabSys

namespace CIrr

variable (T : CIrr)

/-- The linear action of the group on the channel `x`. -/
noncomputable def ρL (x : Fin T.n) : T.G →* Module.End ℝ (Fin (T.d x) → ℂ) where
  toFun g := (Matrix.toLin' (T.r x g)).restrictScalars ℝ
  map_one' := LinearMap.ext fun v => by
    change T.r x 1 *ᵥ v = v
    rw [T.r_one, Matrix.one_mulVec]
  map_mul' g h := LinearMap.ext fun v => by
    change T.r x (g * h) *ᵥ v = T.r x g *ᵥ (T.r x h *ᵥ v)
    rw [T.r_mul, Matrix.mulVec_mulVec]

/-- **The channel `x` of the group alone** (no antilinear element). -/
noncomputable def τL (x : Fin T.n) : Cor (fun _ : T.G => false) (Fin (T.d x) → ℂ) where
  op := T.ρL x
  semilinear g c v := by
    change T.r x g *ᵥ (c • v) = c • (T.r x g *ᵥ v)
    exact Matrix.mulVec_smul _ _ _

lemma τL_op (x : Fin T.n) (g : T.G) (v : Fin (T.d x) → ℂ) : (T.τL x).op g v = T.r x g *ᵥ v := rfl

/-- **Irreducible** (Burnside). -/
theorem irrL (x : Fin T.n) : Irreducible (T.τL x) := by
  have : Nonempty (Fin (T.d x)) := ⟨⟨0, T.d_pos x⟩⟩
  exact ⟨inferInstance, fun p hp => T.stable_bot_top x p fun g w hw => hp g w hw⟩

/-- **`D = ℂ`**: a self-intertwiner is a complex scalar (Burnside). -/
theorem scalL {x : Fin T.n} {f : (Fin (T.d x) → ℂ) →ₗ[ℂ] (Fin (T.d x) → ℂ)} (hf : Comm (T.τL x) (T.τL x) f) :
    ∃ c : ℂ, ∀ v, f v = c • v :=
  T.scalar_of_comm fun g v => hf g v

/-- **Distinct** (the characters). -/
theorem distinctL : Distinct T.τL :=
  ⟨T.irrL, fun _ _ hxy f hf hb => hxy (T.eq_of_bij f hb fun g u => hf g u)⟩

end CIrr

/-- The data of a table with **complex irreps** over `ℂ`, possibly with multiplicity: `m x y z` copies of `z` in
`x ⊗ y`, the copy `k` given by `C x y z k`, orthogonal with the norms `nrm x y z k ≠ 0`. -/
structure CMTable extends CIrr where
  m : Fin n → Fin n → Fin n → ℕ
  C : ∀ x y z, Fin (m x y z) → Matrix (Fin (d x) × Fin (d y)) (Fin (d z)) ℂ
  nrm : ∀ x y z, Fin (m x y z) → ℂ
  cg : ∀ x y z k g, ρ z g * (C x y z k)ᴴ = (C x y z k)ᴴ * kronecker (ρ x g) (ρ y g)
  cg_iso : ∀ x y z k l, (C x y z k)ᴴ * C x y z l = if k = l then nrm x y z k • 1 else 0
  nrm_ne : ∀ x y z k, nrm x y z k ≠ 0
  dim : ∀ x y, ∑ z, m x y z * d z = d x * d y

namespace CMTable

open CIrr

variable (T : CMTable)

lemma r_cg (x y z : Fin T.n) (k : Fin (T.m x y z)) (g : T.G) :
    T.r z g * (T.C x y z k)ᴴ = (T.C x y z k)ᴴ * kronecker (T.r x g) (T.r y g) := T.cg x y z k g

/-- The labels of the couplings `x ⊗ y → z`: the copies. -/
abbrev L (x y z : Fin T.n) : Type := Fin (T.m x y z)

/-- **The copy `k` of the coupling `x ⊗ y → z`**: `v ⊗ w ↦ C_kᴴ (v ⊗ w)`. -/
noncomputable def aC (x y z : Fin T.n) (k : Fin (T.m x y z)) :
    (Fin (T.d x) → ℂ) ⊗[ℂ] (Fin (T.d y) → ℂ) →ₗ[ℂ] (Fin (T.d z) → ℂ) :=
  TensorProduct.lift (LinearMap.mk₂ ℂ (fun v w => (T.C x y z k)ᴴ *ᵥ kv v w)
    (fun v v' w => by rw [← Matrix.mulVec_add]; congr 1; funext p; simp [kv, add_mul])
    (fun c v w => by rw [← Matrix.mulVec_smul]; congr 1; funext p; simp [kv, mul_assoc])
    (fun v w w' => by rw [← Matrix.mulVec_add]; congr 1; funext p; simp [kv, mul_add])
    (fun c v w => by rw [← Matrix.mulVec_smul]; congr 1; funext p; simp [kv]; ring))

lemma aC_tmul (x y z : Fin T.n) (k : Fin (T.m x y z)) (v : Fin (T.d x) → ℂ) (w : Fin (T.d y) → ℂ) :
    T.aC x y z k (v ⊗ₜ w) = (T.C x y z k)ᴴ *ᵥ kv v w := rfl

lemma comm_aC (x y z : Fin T.n) (k : Fin (T.m x y z)) :
    Comm ((T.τL x).tprod (T.τL y)) (T.τL z) (T.aC x y z k) :=
  comm_of_tmul fun g v w => by
    rw [τL_op, τL_op, τL_op, aC_tmul, aC_tmul, kv_mulVec, Matrix.mulVec_mulVec, ← T.r_cg x y z k,
      Matrix.mulVec_mulVec]

/-- The copies are complex linearly independent (they are orthogonal with nonzero norms). -/
lemma linC (x y z : Fin T.n) (r : Fin (T.m x y z) → ℂ)
    (h : ∀ w, ∑ k, r k • T.aC x y z k w = 0) : r = 0 := by
  have hM : ∑ k, r k • (T.C x y z k)ᴴ = 0 := by
    ext a p
    have := congrFun (h (Pi.single p.1 1 ⊗ₜ Pi.single p.2 1)) a
    simp only [aC_tmul, kv_single, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at this
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
  funext l
  have e : (∑ k, r k • (T.C x y z k)ᴴ) * T.C x y z l = 0 := by rw [hM, Matrix.zero_mul]
  rw [Matrix.sum_mul] at e
  simp only [Matrix.smul_mul, T.cg_iso] at e
  rw [Finset.sum_eq_single l (fun k _ hk => by simp [hk]) (by simp)] at e
  simp only [↓reduceIte] at e
  have i0 : Fin (T.d z) := ⟨0, T.d_pos z⟩
  have := congrFun (congrFun e i0) i0
  rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, smul_eq_mul, mul_one,
    Matrix.zero_apply] at this
  exact (mul_eq_zero.1 this).resolve_right (T.nrm_ne x y z l)

lemma dim_M (x y : Fin T.n) :
    ∑ i : Σ z, Fin (T.m x y z), Module.finrank ℂ (Fin (T.d i.1) → ℂ) =
      Module.finrank ℂ ((Fin (T.d x) → ℂ) ⊗[ℂ] (Fin (T.d y) → ℂ)) := by
  rw [Module.finrank_tensorProduct, Module.finrank_fin_fun, Module.finrank_fin_fun, ← T.dim x y,
    Fintype.sum_sigma]
  simp

/-- **The couplings of `x ⊗ y`**, with multiplicity, are a complete set. -/
noncomputable def coup (x y : Fin T.n) : Decomp ((T.τL x).tprod (T.τL y)) T.τL (T.L x y) :=
  decompOfM (m := T.m x y) (fun z => T.irrL z) (fun z k => T.aC x y z k) (fun z k => T.comm_aC x y z k)
    (hind_sigmaC T.distinctL (fun _ _ hf => T.scalL hf) (fun z k => T.aC x y z k)
      (fun z r h => T.linC x y z r h))
    (T.dim_M x y)

/-- **The couplings are the matrices of the table**. -/
theorem coup_a (x y z : Fin T.n) (k : Fin (T.m x y z)) (v : Fin (T.d x) → ℂ) (w : Fin (T.d y) → ℂ) :
    (T.coup x y).a z k (v ⊗ₜ w) = (T.C x y z k)ᴴ *ᵥ kv v w := rfl

/-- **A table with complex irreps is a complex system of couplings** (`CMSys`, `D = ℂ`, no time reversal): the
complex recoupling numbers and the 9-Γ of `CNine` apply to it. -/
noncomputable def cmsys : CMSys T.τL T.L :=
  CMSys.ofLin (fun _ => rfl) T.distinctL T.coup

end CMTable

/-- A table with complex irreps and **time reversal**: a pairing `σ` of the irreps (`σ x` is the conjugate of `x`)
and unitary matrices `A x` with `A_x ρ̄_{σ x}(g) = ρ_x(g) A_x`. -/
structure CTTable extends CMTable where
  σ : Fin n → Fin n
  σσ : ∀ x, σ (σ x) = x
  A : ∀ x, Matrix (Fin (d x)) (Fin (d (σ x))) ℂ
  unit_l : ∀ x, A x * (A x)ᴴ = 1
  unit_r : ∀ x, (A x)ᴴ * A x = 1
  tc : ∀ x g, A x * (ρ (σ x) g).map conj = ρ x g * A x

namespace CTTable

open CIrr

variable (T : CTTable)

/-- The pairing as a bijection. -/
def σE : Fin T.n ≃ Fin T.n := ⟨T.σ, T.σ, T.σσ, T.σσ⟩

/-- **Time reversal from the channel `σ x` to `x`**: `v ↦ A_x v̄`. -/
noncomputable def θ (x : Fin T.n) : (Fin (T.d (T.σ x)) → ℂ) ≃ₛₗ[starRingEnd ℂ] (Fin (T.d x) → ℂ) where
  toFun v := T.A x *ᵥ star v
  invFun w := star ((T.A x)ᴴ *ᵥ w)
  map_add' v w := by rw [star_add, Matrix.mulVec_add]
  map_smul' c v := by
    change T.A x *ᵥ star (c • v) = conj c • (T.A x *ᵥ star v)
    rw [star_smul, Matrix.mulVec_smul]
    rfl
  left_inv v := by
    change star ((T.A x)ᴴ *ᵥ (T.A x *ᵥ star v)) = v
    rw [Matrix.mulVec_mulVec, T.unit_r, Matrix.one_mulVec, star_star]
  right_inv w := by
    change T.A x *ᵥ star (star ((T.A x)ᴴ *ᵥ w)) = w
    rw [star_star, Matrix.mulVec_mulVec, T.unit_l, Matrix.one_mulVec]

lemma θ_apply (x : Fin T.n) (v : Fin (T.d (T.σ x)) → ℂ) : T.θ x v = T.A x *ᵥ star v := rfl

/-- `θ` commutes with the group. -/
lemma θ_comm (x : Fin T.n) (g : T.G) (v : Fin (T.d (T.σ x)) → ℂ) :
    T.θ x ((T.τL (T.σ x)).op g v) = (T.τL x).op g (T.θ x v) := by
  change T.A x *ᵥ star (T.r (T.σ x) g *ᵥ v) = T.r x g *ᵥ (T.A x *ᵥ star v)
  rw [star_mulVec', Matrix.mulVec_mulVec, show T.A x * (T.r (T.σ x) g).map conj = T.r x g * T.A x from T.tc x g,
    ← Matrix.mulVec_mulVec]

/-- **The conjugate system** (`TimeConj`): the couplings of `σ x ⊗ σ y` carried by time reversal. Its recoupling
numbers and 9-Γ at `x, y, …` are the complex conjugates of those of `cmsys` at `σ x, σ y, …`
(`CMSys.conj_isRecL`, `CMSys.conj_isRecW`, `CMSys.conj_isSwap`, `CMSys.conj_nine`). -/
noncomputable def cmsysT : CMSys T.τL (conjL T.σE T.L) :=
  T.cmsys.conjS T.σE T.θ T.θ_comm

end CTTable

end TabSys
