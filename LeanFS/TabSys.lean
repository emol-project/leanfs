import LeanFS.OStarU
import LeanFS.LinGroup
import LeanFS.Shell
import LeanFS.NineMult
import LeanFS.IStarMult
import Mathlib.Algebra.Group.MinimalAxioms

/-!
# A system of couplings from a group table (hexpr R19 (c), the bridge)

The theorems on shells, CSFs and chains are stated for a `Sys`: channels that are irreducible and distinct, with
`D = ℝ`, and a complete set of couplings without multiplicity. The tables `tables/lf/<group>.json` give, for a point
group, the multiplication table, the irreps as unitary matrices and the couplings as matrices. This file says when
such data is a `Sys`, so that the theorems apply to the numbers of the tables.

* `Table` : the data over `ℂ` and the facts the kernel checks for a table (`TabSysQ` derives them from the
  certificates over `ℤ[√2, √3, √5, i]`): the table is associative with a unit and inverses, the matrices are a real
  homomorphism of it; **Burnside**: every matrix unit is a combination of the matrices of an irrep; the characters are
  orthonormal; the couplings intertwine, are real isometries, and their dimensions add up.
* `Table.G` : the group of the table (`Group.ofLeftAxioms`); with time reversal the group is
  `G × Z₄` (`LinGroup.antiT`): odd powers of `T` act as the complex conjugation of the real matrices.
* `Table.τ` : the channels `Fin (d x) → ℂ`; `irr` : irreducible (Burnside); `real` : a self-intertwiner is a real
  multiple of the identity; `distinct` : no intertwiner between two channels is bijective (the characters).
* `Table.coup` : the couplings `x ⊗ y → z` as maps `a(v ⊗ w) = Cᴴ (v ⊗ w)` give a complete set (`decompOfA`).
* **`Table.sys`** : the table is a `Sys`.
* `CIrr` : the part that does not need real matrices (the group, Burnside, `stable_bot_top`, the characters
  `eq_of_bij`); `Irr` adds the real matrices; `TabSysTime` adds time-reversal matrices instead.
-/

open ComplexConjugate TensorProduct Matrix Corep

namespace TabSys

/-- The irreps of a table over `ℂ` (complex matrices) and the facts that make them distinct irreducible
representations of the group: the table is a group, the matrices a homomorphism, Burnside, the characters. -/
structure CIrr where
  N : ℕ
  mul : Fin N → Fin N → Fin N
  e : Fin N
  n : ℕ
  d : Fin n → ℕ
  ρ : ∀ x, Fin N → Matrix (Fin (d x)) (Fin (d x)) ℂ
  hom : ∀ x g h, ρ x (mul g h) = ρ x g * ρ x h
  one : ∀ x, ρ x e = 1
  assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul e a = a
  inv : ∀ g, ∃ h, mul h g = e
  burn : ∀ x i j, ∃ c : Fin N → ℂ, ∑ g, c g • ρ x g = Matrix.single i j 1
  chi : ∀ x y, ∑ g, trace (ρ x g) * conj (trace (ρ y g)) = if x = y then (N : ℂ) else 0
  d_pos : ∀ x, 0 < d x

/-- The irreps of a table over `ℂ` with **real matrices**: time reversal is the complex conjugation, the channels are
distinct and irreducible with `D = ℝ`. -/
structure Irr extends CIrr where
  real : ∀ x g i j, conj (ρ x g i j) = ρ x g i j

/-- The data of a table over `ℂ` and the facts that make it a system of couplings (without multiplicity). -/
structure Table extends Irr where
  m : Fin n → Fin n → Fin n → Bool
  C : ∀ x y z, Matrix (Fin (d x) × Fin (d y)) (Fin (d z)) ℂ
  o : Fin n
  cg : ∀ x y z, m x y z = true → ∀ g, ρ z g * (C x y z)ᴴ = (C x y z)ᴴ * kronecker (ρ x g) (ρ y g)
  cg_real : ∀ x y z i k, conj (C x y z i k) = C x y z i k
  cg_iso : ∀ x y z, m x y z = true → (C x y z)ᴴ * C x y z = 1
  dim : ∀ x y, ∑ z ∈ Finset.univ.filter (fun z => m x y z = true), d z = d x * d y
  lab0 : ∀ x, m x x o = true
  eq_of_lab : ∀ x y, m x y o = true → x = y

/-- The data of a table over `ℂ` **with multiplicity**: `m x y z` copies of `z` in `x ⊗ y`, the copy `k` given by
`C x y z k`; the copies are orthogonal, with the norms `nrm x y z k ≠ 0` (the normalized coupling is
`C / √nrm`; the certificates do not normalize, because `√nrm` need not lie in their ring). -/
structure MTable extends Irr where
  m : Fin n → Fin n → Fin n → ℕ
  C : ∀ x y z, Fin (m x y z) → Matrix (Fin (d x) × Fin (d y)) (Fin (d z)) ℂ
  nrm : ∀ x y z, Fin (m x y z) → ℂ
  cg : ∀ x y z k g, ρ z g * (C x y z k)ᴴ = (C x y z k)ᴴ * kronecker (ρ x g) (ρ y g)
  cg_real : ∀ x y z k i j, conj (C x y z k i j) = C x y z k i j
  cg_iso : ∀ x y z k l, (C x y z k)ᴴ * C x y z l = if k = l then nrm x y z k • 1 else 0
  nrm_ne : ∀ x y z k, nrm x y z k ≠ 0
  dim : ∀ x y, ∑ z, m x y z * d z = d x * d y

/-- The complex conjugation if `b`. -/
def cjb {ι : Type*} (b : Bool) (v : ι → ℂ) : ι → ℂ := if b then star v else v

lemma cjb_xor {ι : Type*} (a b : Bool) (v : ι → ℂ) : cjb (xor a b) v = cjb a (cjb b v) := by
  cases a <;> cases b <;> simp [cjb]

lemma cjb_add {ι : Type*} (b : Bool) (v w : ι → ℂ) : cjb b (v + w) = cjb b v + cjb b w := by
  cases b <;> simp [cjb]

lemma cjb_smul {ι : Type*} (b : Bool) (c : ℂ) (v : ι → ℂ) :
    cjb b (c • v) = (if b then conj c else c) • cjb b v := by
  cases b <;> simp [cjb, star_smul]

lemma cjb_real {ι : Type*} (b : Bool) (r : ℝ) (v : ι → ℂ) : cjb b ((r : ℂ) • v) = (r : ℂ) • cjb b v := by
  rw [cjb_smul]; cases b <;> simp

namespace CIrr

variable (T : CIrr)

/-- The group of the table. -/
def G : Type := Fin T.N

instance : Mul T.G := ⟨T.mul⟩
instance : One T.G := ⟨T.e⟩
noncomputable instance : Inv T.G := ⟨fun g => Classical.choose (T.inv g)⟩

/-- The matrices of an irrep on the group. -/
def r (x : Fin T.n) (g : T.G) : Matrix (Fin (T.d x)) (Fin (T.d x)) ℂ := T.ρ x g

lemma r_mul (x : Fin T.n) (g h : T.G) : T.r x (g * h) = T.r x g * T.r x h := T.hom x g h
lemma r_one (x : Fin T.n) : T.r x 1 = 1 := T.one x

noncomputable instance : Group T.G :=
  Group.ofLeftAxioms T.assoc T.one_mul (fun a => Classical.choose_spec (T.inv a))

lemma mul_def (g h : T.G) : g * h = T.mul g h := rfl

/-! ### Burnside: the commutant -/

/-- A linear map that commutes with the linear elements commutes with every matrix unit. -/
lemma comm_single {x : Fin T.n} {f : (Fin (T.d x) → ℂ) →ₗ[ℂ] (Fin (T.d x) → ℂ)}
    (hf : ∀ g v, f (T.r x g *ᵥ v) = T.r x g *ᵥ f v) (i j : Fin (T.d x)) :
    Commute (Matrix.single i j 1) (LinearMap.toMatrix' f) := by
  obtain ⟨c, hc⟩ := T.burn x i j
  have hM : ∀ g, LinearMap.toMatrix' f * T.r x g = T.r x g * LinearMap.toMatrix' f := fun g => by
    apply Matrix.toLin'.injective
    refine LinearMap.ext fun v => ?_
    simp only [Matrix.toLin'_mul, LinearMap.coe_comp, Function.comp_apply, Matrix.toLin'_toMatrix',
      Matrix.toLin'_apply]
    exact hf g v
  rw [← hc]
  unfold Commute SemiconjBy
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun g _ => by
    rw [Matrix.smul_mul, Matrix.mul_smul]; exact congrArg (c g • ·) (hM g).symm

/-- **A linear map that commutes with the linear elements is a scalar.** -/
lemma scalar_of_comm {x : Fin T.n} {f : (Fin (T.d x) → ℂ) →ₗ[ℂ] (Fin (T.d x) → ℂ)}
    (hf : ∀ g v, f (T.r x g *ᵥ v) = T.r x g *ᵥ f v) : ∃ c : ℂ, ∀ v, f v = c • v := by
  obtain ⟨c, hc⟩ := Matrix.mem_range_scalar_of_commute_single (M := LinearMap.toMatrix' f)
    (fun i j _ => T.comm_single hf i j)
  refine ⟨c, fun v => ?_⟩
  have := congrArg (fun M => Matrix.toLin' M v) hc
  simp only [Matrix.toLin'_toMatrix'] at this
  rw [← this]
  simp [Matrix.scalar_apply]

/-- **Burnside**: an invariant subspace that contains `v ≠ 0` contains every `e_i` (`E_ij v = v_j e_i`),
so a subspace stable under the matrices of an irrep is `⊥` or `⊤`. -/
theorem stable_bot_top (x : Fin T.n) (p : Submodule ℂ (Fin (T.d x) → ℂ))
    (hlin : ∀ g, ∀ w ∈ p, T.r x g *ᵥ w ∈ p) : p = ⊥ ∨ p = ⊤ := by
  have : Nonempty (Fin (T.d x)) := ⟨⟨0, T.d_pos x⟩⟩
  by_cases h0 : p = ⊥
  · exact Or.inl h0
  right
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  have hspan : ∀ M : Matrix (Fin (T.d x)) (Fin (T.d x)) ℂ, (∃ c : Fin T.N → ℂ, ∑ g, c g • T.r x g = M) →
      M *ᵥ v ∈ p := by
    rintro M ⟨c, rfl⟩
    rw [Matrix.sum_mulVec]
    exact p.sum_mem fun g _ => by rw [Matrix.smul_mulVec]; exact p.smul_mem _ (hlin g v hv)
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra h
    push Not at h
    exact hv0 (funext h)
  rw [eq_top_iff]
  intro w _
  have hw : w = ∑ i, (w i / v j) • (Matrix.single i j 1 *ᵥ v) := by
    funext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.single_apply]
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single j]
      · simp; field_simp
      · intro b _ hb; simp [Ne.symm hb]
      · simp
    · intro b _ hb
      rw [Finset.sum_eq_zero]; · simp
      intro c _; simp [hb]
    · simp
  rw [hw]
  exact p.sum_mem fun i _ => p.smul_mem _ (hspan _ (T.burn x i j))

/-- **The characters separate the irreps**: a bijective linear map that intertwines the matrices of `x` and `y`
makes the characters equal, so `x = y`. -/
theorem eq_of_bij {x y : Fin T.n} (f : (Fin (T.d x) → ℂ) →ₗ[ℂ] (Fin (T.d y) → ℂ)) (hb : Function.Bijective f)
    (hf : ∀ g u, f (T.r x g *ᵥ u) = T.r y g *ᵥ f u) : x = y := by
  by_contra hxy
  let e := LinearEquiv.ofBijective f hb
  have htr : ∀ g, trace (T.r x g) = trace (T.r y g) := fun g => by
    have h1 : (Matrix.toLin' (T.r y g)) = e.conj (Matrix.toLin' (T.r x g)) := by
      refine LinearMap.ext fun w => ?_
      simp only [LinearEquiv.conj_apply, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        Matrix.toLin'_apply]
      obtain ⟨u, hu⟩ := e.surjective w
      rw [← hu, LinearEquiv.symm_apply_apply]
      exact (hf g u).symm
    rw [← Matrix.trace_toLin'_eq, ← Matrix.trace_toLin'_eq, h1, LinearMap.trace_conj']
  have hx := T.chi x x
  have hxy' := T.chi x y
  rw [ite_eq_left_iff.2 (fun h => absurd rfl h)] at hx
  rw [ite_eq_right_iff.2 (fun h => absurd h hxy)] at hxy'
  have : (T.N : ℂ) = 0 := by
    rw [← hx, ← hxy']
    exact Finset.sum_congr rfl fun g _ => congrArg (fun t => trace (T.r x g) * conj t) (htr g)
  have hN : 0 < T.N := Fin.pos T.e
  exact absurd this (Nat.cast_ne_zero.2 hN.ne')

end CIrr

namespace Irr

open CIrr

variable (T : Irr)

lemma r_real (x : Fin T.n) (g : T.G) (i j : Fin (T.d x)) : conj (T.r x g i j) = T.r x g i j := T.real x g i j

/-- The group with time reversal. -/
abbrev GT : Type := T.G × Multiplicative (ZMod 4)

lemma cjb_mulVec (x : Fin T.n) (g : T.G) (b : Bool) (v : Fin (T.d x) → ℂ) :
    cjb b (T.r x g *ᵥ v) = T.r x g *ᵥ cjb b v := by
  cases b
  · rfl
  · funext i
    simp only [cjb, ite_true, Pi.star_apply, Matrix.mulVec, dotProduct, star_sum, star_mul']
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show star (T.r x g i j) = conj (T.r x g i j) from rfl, T.r_real, mul_comm]

/-- The action of an element on the channel `x`: `v ↦ ρ(g) v`, after the conjugation for odd powers of `T`. -/
noncomputable def act (x : Fin T.n) (p : T.GT) : Module.End ℝ (Fin (T.d x) → ℂ) where
  toFun v := T.r x p.1 *ᵥ cjb (antiT p) v
  map_add' v w := by rw [cjb_add, Matrix.mulVec_add]
  map_smul' r v := by
    change T.r x p.1 *ᵥ cjb (antiT p) ((r : ℂ) • v) = (r : ℂ) • (T.r x p.1 *ᵥ cjb (antiT p) v)
    rw [cjb_real, Matrix.mulVec_smul]

/-- **The channel `x`** with time reversal. -/
noncomputable def τ (x : Fin T.n) : Cor (antiT (G₀ := T.G)) (Fin (T.d x) → ℂ) where
  op :=
    { toFun := T.act x
      map_one' := LinearMap.ext fun v => by
        change T.r x 1 *ᵥ cjb (antiT (1 : T.GT)) v = v
        rw [T.r_one]
        simp [antiT, cjb]
      map_mul' := fun p q => LinearMap.ext fun v => by
        change T.r x (p.1 * q.1) *ᵥ cjb (antiT (p * q)) v =
          T.r x p.1 *ᵥ cjb (antiT p) (T.r x q.1 *ᵥ cjb (antiT q) v)
        rw [gradingT, cjb_xor, T.cjb_mulVec, T.r_mul, Matrix.mulVec_mulVec] }
  semilinear p c v := by
    change T.r x p.1 *ᵥ cjb (antiT p) (c • v) = (if antiT p then conj c else c) • (T.r x p.1 *ᵥ cjb (antiT p) v)
    rw [cjb_smul, Matrix.mulVec_smul]

lemma τ_op (x : Fin T.n) (p : T.GT) (v : Fin (T.d x) → ℂ) :
    (T.τ x).op p v = T.r x p.1 *ᵥ cjb (antiT p) v := rfl

/-- The element `(g, 1)` is linear. -/
lemma τ_lin (x : Fin T.n) (g : T.G) (v : Fin (T.d x) → ℂ) : (T.τ x).op (g, 1) v = T.r x g *ᵥ v := by
  rw [τ_op]; simp [antiT, cjb]

/-- Time reversal `(e, T)` is the conjugation. -/
lemma τ_T (x : Fin T.n) (v : Fin (T.d x) → ℂ) :
    (T.τ x).op (1, Multiplicative.ofAdd 1) v = star v := by
  have hT : antiT (G₀ := T.G) (1, Multiplicative.ofAdd 1) = true := rfl
  rw [τ_op, hT]
  simp [cjb, T.r_one]

/-- **Irreducible**. -/
theorem irr (x : Fin T.n) : Irreducible (T.τ x) := by
  have : Nonempty (Fin (T.d x)) := ⟨⟨0, T.d_pos x⟩⟩
  exact ⟨inferInstance, fun p hp => T.stable_bot_top x p fun g w hw => by rw [← T.τ_lin x g w]; exact hp _ w hw⟩

/-- **`D = ℝ`**: a self-intertwiner is a real multiple of the identity. -/
theorem real_of_comm {x : Fin T.n} {f : (Fin (T.d x) → ℂ) →ₗ[ℂ] (Fin (T.d x) → ℂ)}
    (hf : Comm (T.τ x) (T.τ x) f) : ∃ r : ℝ, ∀ v, f v = (r : ℂ) • v := by
  obtain ⟨c, hc⟩ := T.scalar_of_comm (f := f) fun g v => by
    rw [← T.τ_lin, ← T.τ_lin]; exact hf (g, 1) v
  have hT := hf (1, Multiplicative.ofAdd 1)
  have i0 : Fin (T.d x) := ⟨0, T.d_pos x⟩
  have hcc : conj c = c := by
    have h := congrFun (hT (Pi.single i0 1)) i0
    rw [T.τ_T, T.τ_T, hc, hc] at h
    simpa [Pi.star_apply, Pi.single_apply] using h.symm
  refine ⟨c.re, fun v => ?_⟩
  rw [hc, Complex.conj_eq_iff_re.1 hcc]

/-- **Distinct**: a bijective intertwiner would make the characters equal. -/
theorem distinct : Distinct T.τ :=
  ⟨T.irr, fun x y hxy f hf hb => hxy (T.eq_of_bij f hb fun g u => by
    rw [← T.τ_lin, ← T.τ_lin]; exact hf (g, 1) u)⟩

end Irr

/-! ### The couplings -/

/-- The conjugation passes through a real matrix. -/
lemma cjb_mulVec_real {ι κ : Type*} [Fintype κ] (M : Matrix ι κ ℂ) (hM : ∀ i j, conj (M i j) = M i j) (b : Bool)
    (v : κ → ℂ) : cjb b (M *ᵥ v) = M *ᵥ cjb b v := by
  cases b
  · rfl
  · funext i
    simp only [cjb, ite_true, Pi.star_apply, Matrix.mulVec, dotProduct, star_sum, star_mul']
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show star (M i j) = conj (M i j) from rfl, hM, mul_comm]

/-- The product vector `v ⊗ w` in coordinates. -/
def kv {k l : ℕ} (v : Fin k → ℂ) (w : Fin l → ℂ) : Fin k × Fin l → ℂ := fun p => v p.1 * w p.2

lemma kv_mulVec {k l : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) (B : Matrix (Fin l) (Fin l) ℂ) (v : Fin k → ℂ)
    (w : Fin l → ℂ) : kv (A *ᵥ v) (B *ᵥ w) = kronecker A B *ᵥ kv v w := by
  funext p
  simp only [kv, Matrix.mulVec, dotProduct, Matrix.kronecker, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

lemma kv_cjb {k l : ℕ} (b : Bool) (v : Fin k → ℂ) (w : Fin l → ℂ) : kv (cjb b v) (cjb b w) = cjb b (kv v w) := by
  cases b
  · rfl
  · funext p; simp [kv, cjb]

namespace Table

open Irr

variable (T : Table)

lemma r_cg (x y z : Fin T.n) (h : T.m x y z = true) (g : T.G) :
    T.r z g * (T.C x y z)ᴴ = (T.C x y z)ᴴ * kronecker (T.r x g) (T.r y g) := T.cg x y z h g

/-- The channels of `x ⊗ y`. -/
abbrev I (x y : Fin T.n) : Type := {z : Fin T.n // T.m x y z = true}

/-- **The coupling `x ⊗ y → z`**: `v ⊗ w ↦ Cᴴ (v ⊗ w)`. -/
noncomputable def aC (x y : Fin T.n) (i : T.I x y) :
    (Fin (T.d x) → ℂ) ⊗[ℂ] (Fin (T.d y) → ℂ) →ₗ[ℂ] (Fin (T.d i.1) → ℂ) :=
  TensorProduct.lift (LinearMap.mk₂ ℂ (fun v w => (T.C x y i.1)ᴴ *ᵥ kv v w)
    (fun v v' w => by rw [← Matrix.mulVec_add]; congr 1; funext p; simp [kv, add_mul])
    (fun c v w => by rw [← Matrix.mulVec_smul]; congr 1; funext p; simp [kv, mul_assoc])
    (fun v w w' => by rw [← Matrix.mulVec_add]; congr 1; funext p; simp [kv, mul_add])
    (fun c v w => by rw [← Matrix.mulVec_smul]; congr 1; funext p; simp [kv]; ring))

lemma aC_tmul (x y : Fin T.n) (i : T.I x y) (v : Fin (T.d x) → ℂ) (w : Fin (T.d y) → ℂ) :
    T.aC x y i (v ⊗ₜ w) = (T.C x y i.1)ᴴ *ᵥ kv v w := rfl

lemma comm_aC (x y : Fin T.n) (i : T.I x y) : Comm ((T.τ x).tprod (T.τ y)) (T.τ i.1) (T.aC x y i) :=
  comm_of_tmul fun p v w => by
    rw [aC_tmul, τ_op, τ_op, τ_op, aC_tmul, kv_mulVec, kv_cjb, Matrix.mulVec_mulVec, ← T.r_cg x y i.1 i.2,
      ← Matrix.mulVec_mulVec, cjb_mulVec_real]
    intro a b
    simp only [Matrix.conjTranspose_apply]
    exact (congrArg star (T.cg_real x y i.1 b a)).trans rfl

lemma aC_ne (x y : Fin T.n) (i : T.I x y) : T.aC x y i ≠ 0 := by
  intro h
  have hz : (T.C x y i.1)ᴴ = 0 := by
    ext k p
    have := congrArg (fun f => f (Pi.single p.1 1 ⊗ₜ Pi.single p.2 1) k) h
    simp only [aC_tmul, LinearMap.zero_apply, Pi.zero_apply] at this
    rw [Matrix.zero_apply, ← this]
    simp only [Matrix.mulVec, dotProduct, kv]
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hq
      rcases q with ⟨q1, q2⟩
      rcases p with ⟨p1, p2⟩
      by_cases h1 : q1 = p1
      · subst h1
        have h2 : q2 ≠ p2 := fun h2 => hq (by rw [h2])
        simp [h2]
      · simp [Pi.single_apply, h1]
    · simp
  have h1 := T.cg_iso x y i.1 i.2
  rw [hz, Matrix.zero_mul] at h1
  have k0 : Fin (T.d i.1) := ⟨0, T.d_pos i.1⟩
  have := congrFun (congrFun h1 k0) k0
  simp at this

lemma dim_I (x y : Fin T.n) :
    ∑ i : T.I x y, Module.finrank ℂ (Fin (T.d i.1) → ℂ) =
      Module.finrank ℂ ((Fin (T.d x) → ℂ) ⊗[ℂ] (Fin (T.d y) → ℂ)) := by
  rw [Module.finrank_tensorProduct, Module.finrank_fin_fun, Module.finrank_fin_fun, ← T.dim x y]
  simp only [Module.finrank_fin_fun]
  exact (Finset.sum_subtype (Finset.univ.filter fun z => T.m x y z = true) (by simp) T.d).symm

/-- The labels of the couplings `x ⊗ y → z`: one or none. -/
abbrev L (x y z : Fin T.n) : Type := {i : T.I x y // i.1 = z}

/-- **The couplings of `x ⊗ y`** are a complete set. -/
noncomputable def coup (x y : Fin T.n) : Decomp ((T.τ x).tprod (T.τ y)) T.τ (T.L x y) :=
  decompOfA T.distinct Subtype.val_injective (T.aC x y) (T.comm_aC x y) (T.aC_ne x y) (T.dim_I x y)

/-- **The couplings are the matrices of the table**: `x ⊗ y → z` maps `v ⊗ w` to `Cᴴ (v ⊗ w)`. -/
theorem coup_a (x y : Fin T.n) (i : T.I x y) (v : Fin (T.d x) → ℂ) (w : Fin (T.d y) → ℂ) :
    (T.coup x y).a i.1 ⟨i, rfl⟩ (v ⊗ₜ w) = (T.C x y i.1)ᴴ *ᵥ kv v w :=
  decompOfA_a T.distinct Subtype.val_injective (T.aC x y) (T.comm_aC x y) (T.aC_ne x y) (T.dim_I x y) i _

/-- **The table is a system of couplings** (`Sys`): the theorems on shells, CSFs and chains apply to it. -/
noncomputable def sys : Sys T.τ T.L where
  distinct := T.distinct
  real := T.real_of_comm
  coup := T.coup
  uniq p q := Subtype.ext (Subtype.ext (p.2.trans q.2.symm))
  o := T.o
  lab0 x := ⟨⟨T.o, T.lab0 x⟩, rfl⟩
  eq_of_lab l := T.eq_of_lab _ _ (l.2 ▸ l.1.2)
  fin _ := inferInstance

end Table

/-! ### Tables with multiplicity -/

lemma kv_single {k l : ℕ} (i : Fin k) (j : Fin l) :
    kv (Pi.single i (1 : ℂ)) (Pi.single j 1) = Pi.single (i, j) 1 := by
  funext p
  rcases p with ⟨a, b⟩
  by_cases ha : a = i <;> by_cases hb : b = j <;> simp [kv, ha, hb]

namespace MTable

open Irr

variable (T : MTable)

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
    Comm ((T.τ x).tprod (T.τ y)) (T.τ z) (T.aC x y z k) :=
  comm_of_tmul fun p v w => by
    rw [aC_tmul, τ_op, τ_op, τ_op, aC_tmul, kv_mulVec, kv_cjb, Matrix.mulVec_mulVec, ← T.r_cg x y z k,
      ← Matrix.mulVec_mulVec, cjb_mulVec_real]
    intro a b
    simp only [Matrix.conjTranspose_apply]
    exact (congrArg star (T.cg_real x y z k b a)).trans rfl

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

/-- **A table with multiplicity is a system of couplings with multiplicity** (`MSys`): the recoupling numbers
and the 9-Γ of `NineMult` apply to it. -/
noncomputable def msys : MSys T.τ T.L where
  distinct := T.distinct
  real := T.real_of_comm
  coup := T.coup

end MTable

end TabSys
