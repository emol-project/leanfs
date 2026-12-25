import LeanFS.TabSys
import LeanFS.LinGroup

/-!
# A system of couplings from a table with time-reversal matrices (hexpr R30, step 2)

`TabSys.Table` and `TabSys.MTable` take real irreps, on which time reversal is the complex conjugation. The spinor
irreps of a double group are complex; time reversal acts on the irrep `x` as `v ↦ A_x v̄` with a matrix `A_x`
(`tables/lf/<G>_double.json`, field `T`: on `|j m⟩`, `T |j m⟩ = (-1)^(j-m) |j -m⟩`, restricted to the irrep). When
every irrep has such a matrix (Wigner's type (a) for all of them), the irreps with time reversal are channels with
`D = ℝ` and the couplings in real form (`(A_x ⊗ A_y) B̄ = B A_z`) make an `MSys`.

* `TIrr` : complex irreps (`CIrr`) with matrices `A x` such that `A ρ̄(g) = ρ(g) A` and `(A Ā)² = 1`.
* `TIrr.Θ` : time reversal on the channel, `v ↦ A v̄`; `TIrr.τ` : **the channel** `x` of `G × Z₄`
  (`Cor.ofLinT`: `(g, Tᵏ) ↦ ρ(g) Θᵏ`); `irr` (Burnside), `real_of_comm` (**`D = ℝ`**: a self-intertwiner is a
  scalar by Burnside and commutes with `Θ`, so the scalar is real), `distinct` (the characters).
* `TMTable` : with couplings, possibly with multiplicity: orthogonal copies with nonzero norms that intertwine and
  satisfy `Cᴴ (A_x ⊗ A_y) = A_z Cᵀ` (the real form, as the coupling maps `v ⊗ w ↦ Cᴴ (v ⊗ w)` need it).
* **`TMTable.msys`** : the table is an `MSys`; its couplings are the matrices of the table (`coup_a`, `rfl`).
-/

open ComplexConjugate TensorProduct Matrix Corep

namespace TabSys

/-- The conjugate of `M v`. -/
lemma star_mulVec' {ι κ : Type*} [Fintype κ] (M : Matrix ι κ ℂ) (v : κ → ℂ) :
    star (M *ᵥ v) = M.map conj *ᵥ star v := by
  funext i
  simp only [Pi.star_apply, Matrix.mulVec, dotProduct, star_sum, star_mul', Matrix.map_apply]
  rfl

/-- The conjugate of `Mᴴ` is `Mᵀ`. -/
lemma conjTranspose_map {ι κ : Type*} (M : Matrix ι κ ℂ) : (Mᴴ).map conj = Mᵀ := by
  ext i j
  simp [Matrix.conjTranspose_apply]

lemma kv_star {k l : ℕ} (v : Fin k → ℂ) (w : Fin l → ℂ) : kv (star v) (star w) = star (kv v w) := by
  funext p
  simp [kv]

/-- Complex irreps with **time-reversal matrices**: `A_x ρ̄_x(g) = ρ_x(g) A_x` and `(A_x Ā_x)² = 1`. -/
structure TIrr extends CIrr where
  A : ∀ x, Matrix (Fin (d x)) (Fin (d x)) ℂ
  tcomm : ∀ x g, A x * (ρ x g).map conj = ρ x g * A x
  tsq : ∀ x, (A x * (A x).map conj) * (A x * (A x).map conj) = 1

namespace TIrr

open CIrr

variable (T : TIrr)

lemma r_tcomm (x : Fin T.n) (g : T.G) : T.A x * (T.r x g).map conj = T.r x g * T.A x := T.tcomm x g

/-- **Time reversal** on the channel `x`: `v ↦ A_x v̄`. -/
noncomputable def Θ (x : Fin T.n) : Module.End ℝ (Fin (T.d x) → ℂ) where
  toFun v := T.A x *ᵥ star v
  map_add' v w := by rw [star_add, Matrix.mulVec_add]
  map_smul' r v := by
    change T.A x *ᵥ star ((r : ℂ) • v) = (r : ℂ) • (T.A x *ᵥ star v)
    rw [star_smul, Matrix.mulVec_smul]
    simp

lemma Θ_apply (x : Fin T.n) (v : Fin (T.d x) → ℂ) : T.Θ x v = T.A x *ᵥ star v := rfl

lemma Θ_smul (x : Fin T.n) (c : ℂ) (v : Fin (T.d x) → ℂ) : T.Θ x (c • v) = conj c • T.Θ x v := by
  rw [Θ_apply, Θ_apply, star_smul, Matrix.mulVec_smul]
  rfl

lemma Θ_Θ (x : Fin T.n) (v : Fin (T.d x) → ℂ) : T.Θ x (T.Θ x v) = (T.A x * (T.A x).map conj) *ᵥ v := by
  rw [Θ_apply, Θ_apply, star_mulVec', star_star, Matrix.mulVec_mulVec]

lemma Θ_four (x : Fin T.n) : T.Θ x ^ 4 = 1 := LinearMap.ext fun v => by
  simp only [pow_succ, pow_zero, mul_apply_eq_comp, one_apply_eq_self]
  rw [T.Θ_Θ, T.Θ_Θ, Matrix.mulVec_mulVec, T.tsq, Matrix.one_mulVec]

/-- The linear part: `v ↦ ρ_x(g) v`. -/
noncomputable def ρ₀ (x : Fin T.n) : T.G →* Module.End ℝ (Fin (T.d x) → ℂ) where
  toFun g := (Matrix.toLin' (T.r x g)).restrictScalars ℝ
  map_one' := LinearMap.ext fun v => by
    change T.r x 1 *ᵥ v = v
    rw [T.r_one, Matrix.one_mulVec]
  map_mul' g h := LinearMap.ext fun v => by
    change T.r x (g * h) *ᵥ v = T.r x g *ᵥ (T.r x h *ᵥ v)
    rw [T.r_mul, Matrix.mulVec_mulVec]

lemma ρ₀_apply (x : Fin T.n) (g : T.G) (v : Fin (T.d x) → ℂ) : T.ρ₀ x g v = T.r x g *ᵥ v := rfl

lemma ρ₀_smul (x : Fin T.n) (g : T.G) (c : ℂ) (v : Fin (T.d x) → ℂ) : T.ρ₀ x g (c • v) = c • T.ρ₀ x g v := by
  rw [ρ₀_apply, ρ₀_apply, Matrix.mulVec_smul]

lemma Θ_comm (x : Fin T.n) (g : T.G) : Commute (T.Θ x) (T.ρ₀ x g) := LinearMap.ext fun v => by
  change T.A x *ᵥ star (T.r x g *ᵥ v) = T.r x g *ᵥ (T.A x *ᵥ star v)
  rw [star_mulVec', Matrix.mulVec_mulVec, T.r_tcomm, ← Matrix.mulVec_mulVec]

/-- **The channel `x`** with time reversal: `(g, Tᵏ) ↦ ρ_x(g) Θᵏ`. -/
noncomputable def τ (x : Fin T.n) : Cor (antiT (G₀ := T.G)) (Fin (T.d x) → ℂ) :=
  Cor.ofLinT (T.ρ₀ x) (T.Θ x) (T.ρ₀_smul x) (T.Θ_smul x) (T.Θ_comm x) (T.Θ_four x)

lemma τ_op (x : Fin T.n) (p : T.G × Multiplicative (ZMod 4)) (v : Fin (T.d x) → ℂ) :
    (T.τ x).op p v = T.r x p.1 *ᵥ ((T.Θ x ^ (Multiplicative.toAdd p.2).val) v) := rfl

/-- The element `(g, 1)` is linear. -/
lemma τ_lin (x : Fin T.n) (g : T.G) (v : Fin (T.d x) → ℂ) : (T.τ x).op (g, 1) v = T.r x g *ᵥ v := by
  rw [τ_op]
  simp

/-- Time reversal `(e, T)` is `Θ`. -/
lemma τ_T (x : Fin T.n) (v : Fin (T.d x) → ℂ) :
    (T.τ x).op (1, Multiplicative.ofAdd 1) v = T.A x *ᵥ star v := by
  have h1 : (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 4))).val = 1 := rfl
  rw [τ_op, h1, pow_one, T.r_one, Matrix.one_mulVec]
  rfl

/-- **Irreducible** (Burnside). -/
theorem irr (x : Fin T.n) : Irreducible (T.τ x) := by
  have : Nonempty (Fin (T.d x)) := ⟨⟨0, T.d_pos x⟩⟩
  exact ⟨inferInstance, fun p hp => T.stable_bot_top x p fun g w hw => by rw [← T.τ_lin x g w]; exact hp _ w hw⟩

/-- **`D = ℝ`**: a self-intertwiner is a scalar (Burnside) that commutes with `Θ`, so a real one. -/
theorem real_of_comm {x : Fin T.n} {f : (Fin (T.d x) → ℂ) →ₗ[ℂ] (Fin (T.d x) → ℂ)}
    (hf : Comm (T.τ x) (T.τ x) f) : ∃ r : ℝ, ∀ v, f v = (r : ℂ) • v := by
  obtain ⟨c, hc⟩ := T.scalar_of_comm (f := f) fun g v => by
    rw [← T.τ_lin, ← T.τ_lin]; exact hf (g, 1) v
  have i0 : Fin (T.d x) := ⟨0, T.d_pos x⟩
  set u : Fin (T.d x) → ℂ := ((T.A x).map conj * (T.A x * (T.A x).map conj)) *ᵥ Pi.single i0 1 with hu_def
  have hu : T.A x *ᵥ u = Pi.single i0 1 := by
    rw [hu_def, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, T.tsq, Matrix.one_mulVec]
  have h := hf (1, Multiplicative.ofAdd 1) (star u)
  rw [T.τ_T, T.τ_T, star_star, hu, hc, hc, star_smul, star_star, Matrix.mulVec_smul, hu] at h
  have hcc : conj c = c := by
    have := congrFun h i0
    simpa [Pi.single_apply] using this.symm
  refine ⟨c.re, fun v => ?_⟩
  rw [hc, Complex.conj_eq_iff_re.1 hcc]

/-- **Distinct** (the characters). -/
theorem distinct : Distinct T.τ :=
  ⟨T.irr, fun x y hxy f hf hb => hxy (T.eq_of_bij f hb fun g u => by
    rw [← T.τ_lin, ← T.τ_lin]; exact hf (g, 1) u)⟩

end TIrr

/-- The data of a table **with time-reversal matrices** over `ℂ`, possibly with multiplicity: `m x y z` copies of `z`
in `x ⊗ y`, the copy `k` given by `C x y z k`, orthogonal with the norms `nrm x y z k ≠ 0`, in real form. -/
structure TMTable extends TIrr where
  m : Fin n → Fin n → Fin n → ℕ
  C : ∀ x y z, Fin (m x y z) → Matrix (Fin (d x) × Fin (d y)) (Fin (d z)) ℂ
  nrm : ∀ x y z, Fin (m x y z) → ℂ
  cg : ∀ x y z k g, ρ z g * (C x y z k)ᴴ = (C x y z k)ᴴ * kronecker (ρ x g) (ρ y g)
  cg_T : ∀ x y z k, (C x y z k)ᴴ * kronecker (A x) (A y) = A z * (C x y z k)ᵀ
  cg_iso : ∀ x y z k l, (C x y z k)ᴴ * C x y z l = if k = l then nrm x y z k • 1 else 0
  nrm_ne : ∀ x y z k, nrm x y z k ≠ 0
  dim : ∀ x y, ∑ z, m x y z * d z = d x * d y

namespace TMTable

open CIrr TIrr

variable (T : TMTable)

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

/-- The copies commute with time reversal (the real form). -/
lemma aC_Θ (x y z : Fin T.n) (k : Fin (T.m x y z)) (v : Fin (T.d x) → ℂ) (w : Fin (T.d y) → ℂ) :
    T.aC x y z k (T.Θ x v ⊗ₜ T.Θ y w) = T.Θ z (T.aC x y z k (v ⊗ₜ w)) := by
  rw [aC_tmul, aC_tmul, Θ_apply, Θ_apply, Θ_apply, kv_mulVec, Matrix.mulVec_mulVec, T.cg_T, star_mulVec',
    conjTranspose_map, kv_star, Matrix.mulVec_mulVec]

lemma aC_pow (x y z : Fin T.n) (k : Fin (T.m x y z)) (j : ℕ) (v : Fin (T.d x) → ℂ) (w : Fin (T.d y) → ℂ) :
    T.aC x y z k ((T.Θ x ^ j) v ⊗ₜ (T.Θ y ^ j) w) = (T.Θ z ^ j) (T.aC x y z k (v ⊗ₜ w)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    simp only [pow_succ', mul_apply_eq_comp]
    rw [aC_Θ, ih]

lemma comm_aC (x y z : Fin T.n) (k : Fin (T.m x y z)) :
    Comm ((T.τ x).tprod (T.τ y)) (T.τ z) (T.aC x y z k) :=
  comm_of_tmul fun p v w => by
    rw [τ_op, τ_op, τ_op, ← aC_pow, aC_tmul, aC_tmul, kv_mulVec, Matrix.mulVec_mulVec, ← T.r_cg x y z k,
      Matrix.mulVec_mulVec]

/-- The copies are real linearly independent (they are orthogonal with nonzero norms). -/
lemma lin (x y z : Fin T.n) (r : Fin (T.m x y z) → ℝ)
    (h : ∀ w, ∑ k, (r k : ℂ) • T.aC x y z k w = 0) : r = 0 := by
  have hM : ∑ k, (r k : ℂ) • (T.C x y z k)ᴴ = 0 := by
    ext a p
    have := congrFun (h (Pi.single p.1 1 ⊗ₜ Pi.single p.2 1)) a
    simp only [aC_tmul, kv_single, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at this
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
  funext l
  have e : (∑ k, (r k : ℂ) • (T.C x y z k)ᴴ) * T.C x y z l = 0 := by rw [hM, Matrix.zero_mul]
  rw [Matrix.sum_mul] at e
  simp only [Matrix.smul_mul, T.cg_iso] at e
  rw [Finset.sum_eq_single l (fun k _ hk => by simp [hk]) (by simp)] at e
  simp only [↓reduceIte] at e
  have i0 : Fin (T.d z) := ⟨0, T.d_pos z⟩
  have := congrFun (congrFun e i0) i0
  rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, smul_eq_mul, mul_one,
    Matrix.zero_apply] at this
  have hr : (r l : ℂ) = 0 := (mul_eq_zero.1 this).resolve_right (T.nrm_ne x y z l)
  simpa using hr

lemma dim_M (x y : Fin T.n) :
    ∑ i : Σ z, Fin (T.m x y z), Module.finrank ℂ (Fin (T.d i.1) → ℂ) =
      Module.finrank ℂ ((Fin (T.d x) → ℂ) ⊗[ℂ] (Fin (T.d y) → ℂ)) := by
  rw [Module.finrank_tensorProduct, Module.finrank_fin_fun, Module.finrank_fin_fun, ← T.dim x y,
    Fintype.sum_sigma]
  simp

/-- **The couplings of `x ⊗ y`**, with multiplicity, are a complete set. -/
noncomputable def coup (x y : Fin T.n) : Decomp ((T.τ x).tprod (T.τ y)) T.τ (T.L x y) :=
  decompOfM (m := T.m x y) (fun z => T.irr z) (fun z k => T.aC x y z k) (fun z k => T.comm_aC x y z k)
    (hind_sigma T.distinct (fun _ _ hf => T.real_of_comm hf) (fun z k => T.aC x y z k)
      (fun z r h => T.lin x y z r h))
    (T.dim_M x y)

/-- **The couplings are the matrices of the table**: the copy `k` of `x ⊗ y → z` maps `v ⊗ w` to
`C_kᴴ (v ⊗ w)`. -/
theorem coup_a (x y z : Fin T.n) (k : Fin (T.m x y z)) (v : Fin (T.d x) → ℂ) (w : Fin (T.d y) → ℂ) :
    (T.coup x y).a z k (v ⊗ₜ w) = (T.C x y z k)ᴴ *ᵥ kv v w := rfl

/-- **A table with time-reversal matrices is a system of couplings with multiplicity** (`MSys`, `D = ℝ`): the
recoupling numbers and the 9-Γ of `NineMult` apply to it. -/
noncomputable def msys : MSys T.τ T.L where
  distinct := T.distinct
  real := T.real_of_comm
  coup := T.coup

end TMTable

end TabSys
