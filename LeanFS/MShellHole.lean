import LeanFS.Shell
import LeanFS.MSysTriv

/-!
# Fractional parentage of holes with multiplicity (relativistic stage, step 3, second half)

`Shell` proves the hole–particle relations for `Sys` (no multiplicity). Here the same for a system with multiplicity
and `D = ℝ` that has a one-dimensional channel `o` for the closed shell (`MSysO`): every irrep `x` couples to `o`
with itself (`lab0`) and with nothing else (`eq_of_lab`). That `o` occurs **at most once** in a product is not an
assumption but the theorem `MSys.uniq_of_finrank_one`; all other products may have multiplicity.

* `MSysO.uniq0` : one copy of `o`; `MSysO.coup_sum` : **an intertwiner to a channel is a real combination of the
  copies of the coupling** (Wigner–Eckart with multiplicity);
* `form`, `form_zero`, `form_unique`, `form_ne`, **`form_nondeg`** : the invariant form of a channel, unique up to a
  real number, nondegenerate;
* **`recouple`** : the two ways to couple `v, u, w` to zero are related by a real matrix `κ(p, q)` over the copies
  `p` of `e ⊗ J₀ → J` and `q` of `e ⊗ J → J₀` (for `Sys` one number);
* `pairMat`, `pairMat_invertible`, `terms_equal` : the wedge product of `k` and `N - k` electrons is a real invertible
  matrix in every channel; `J` occurs equally often for `k` electrons and for `k` holes;
* `IsCfp`, `exists_cfp` : the coefficients of fractional parentage carry the copy `p` of `e ⊗ J₀ → J`;
* **`cfp_hole`** : `Σ_p κ(p, q) · cₚᵀ P = (-1)^k P₀ c'_q` for every copy `q`, all conventions arbitrary; for one copy
  it is `Sys.cfp_hole`;
* `form_symm` : the form of a channel is symmetric or antisymmetric.
-/

open TensorProduct exteriorPower Corep
open Su2Corep (pair comm_pair create_hole leftMap comm_left pair_left pair_right left_inverse)

/-- **A system with multiplicity and `D = ℝ` with the channel `o` of a closed shell**: one-dimensional, `x ⊗ y`
contains it iff `y = x`. -/
structure MSysO {G : Type*} [Group G] {anti : G → Bool} {C : Type*} [DecidableEq C] {X : C → Type*}
    [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] (τ : ∀ x, Cor anti (X x)) (L : C → C → C → Type*)
    [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)] [∀ x y, Fintype (Σ z, L x y z)]
    extends MSys τ L where
  o : C
  dim_o : Module.finrank ℂ (X o) = 1
  lab0 : ∀ x, L x x o
  eq_of_lab : ∀ {x y}, L x y o → x = y
  fin : ∀ x, FiniteDimensional ℂ (X x)

namespace MSysO

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} [DecidableEq C] {X : C → Type*}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {L : C → C → C → Type*} [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)]
variable [∀ x y, Fintype (Σ z, L x y z)] (S : MSysO τ L)

/-- **One copy of `o`** in every product (`MSys.uniq_of_finrank_one`). -/
theorem uniq0 {x y : C} (p q : L x y S.o) : p = q :=
  haveI := S.fin x
  haveI := S.fin y
  S.toMSys.uniq_of_finrank_one S.dim_o p q

/-- **Wigner–Eckart with multiplicity**: an intertwiner `X x ⊗ X y → X z` is a real combination of the copies. -/
theorem coup_sum {x y z : C} (f : X x ⊗[ℂ] X y →ₗ[ℂ] X z) (hf : Comm ((τ x).tprod (τ y)) (τ z) f) :
    ∃ c : L x y z → ℝ, ∀ w, f w = ∑ p, (c p : ℂ) • (S.coup x y).a z p w := by
  choose c hc using fun p => S.real (Comm.comp hf ((S.coup x y).hb z p))
  exact ⟨c, fun w => by
    rw [(S.coup x y).expand S.distinct z f hf w]
    exact Finset.sum_congr rfl fun p _ => hc p _⟩

/-- At `o` one number. -/
theorem coup_unique {x y : C} (p : L x y S.o) (f : X x ⊗[ℂ] X y →ₗ[ℂ] X S.o)
    (hf : Comm ((τ x).tprod (τ y)) (τ S.o) f) : ∃ c : ℝ, ∀ w, f w = (c : ℂ) • (S.coup x y).a S.o p w := by
  obtain ⟨c, hc⟩ := S.coup_sum f hf
  exact ⟨c p, fun w => by rw [hc, Finset.sum_eq_single p (fun q _ h => absurd (S.uniq0 q p) h) (by simp)]⟩

include S in
/-- A nonzero vector. -/
lemma exists_v (J : C) : ∃ v : X J, v ≠ 0 :=
  haveI := (S.distinct.1 J).1
  exists_ne 0

/-- The invariant form of `J`. -/
noncomputable def form (J : C) : X J ⊗[ℂ] X J →ₗ[ℂ] X S.o := (S.coup J J).a S.o (S.lab0 J)

lemma form_zero {J J' : C} (h : J ≠ J') (f : X J ⊗[ℂ] X J' →ₗ[ℂ] X S.o)
    (hf : Comm ((τ J).tprod (τ J')) (τ S.o) f) : f = 0 := by
  have : IsEmpty (L J J' S.o) := ⟨fun p => h (S.eq_of_lab p)⟩
  exact LinearMap.ext fun w => by
    rw [(S.coup J J').expand S.distinct S.o f hf w, Finset.univ_eq_empty, Finset.sum_empty]; rfl

lemma form_unique {J : C} (f : X J ⊗[ℂ] X J →ₗ[ℂ] X S.o)
    (hf : Comm ((τ J).tprod (τ J)) (τ S.o) f) : ∃ c : ℝ, ∀ w, f w = (c : ℂ) • S.form J w :=
  S.coup_unique (S.lab0 J) f hf

lemma form_ne (J : C) : ¬ ∀ z w : X J, S.form J (z ⊗ₜ w) = 0 := fun h => by
  have h0 : S.form J = 0 := TensorProduct.ext' fun z w => h z w
  obtain ⟨v, hv⟩ := S.exists_v S.o
  obtain ⟨t, ht⟩ := Sys.a_surj (S.coup J J) S.o (S.lab0 J) v
  exact hv (ht.symm.trans (LinearMap.congr_fun h0 t))

lemma comm_form (J : C) : Comm ((τ J).tprod (τ J)) (τ S.o) (S.form J) := (S.coup J J).ha S.o (S.lab0 J)

/-- **The form is nondegenerate**: its kernel is an invariant subspace, and not everything. -/
theorem form_nondeg {J : C} {y : X J} (h : ∀ u, S.form J (u ⊗ₜ y) = 0) : y = 0 := by
  let K : Submodule ℂ (X J) := LinearMap.ker (((TensorProduct.mk ℂ (X J) (X J)).compr₂ (S.form J)).flip)
  have hK : ∀ g, ∀ v ∈ K, (τ J).op g v ∈ K := fun g v hv => by
    rw [LinearMap.mem_ker] at hv ⊢
    refine LinearMap.ext fun u => ?_
    have e : u = (τ J).op g ((τ J).op g⁻¹ u) := by
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
    change S.form J (u ⊗ₜ (τ J).op g v) = 0
    rw [e, ← tprod_tmul, S.comm_form J]
    have := LinearMap.congr_fun hv ((τ J).op g⁻¹ u)
    change S.form J (_ ⊗ₜ v) = 0 at this
    rw [this, map_zero]
  rcases (S.distinct.1 J).2 K hK with hb | ht
  · have hy : y ∈ K := by
      rw [LinearMap.mem_ker]
      exact LinearMap.ext fun u => h u
    rw [hb] at hy
    exact (Submodule.mem_bot ℂ).mp hy
  · exfalso
    refine S.form_ne J fun z w => ?_
    have hw : w ∈ K := ht ▸ Submodule.mem_top
    exact LinearMap.congr_fun (LinearMap.mem_ker.mp hw) z

/-- **`κ` with multiplicity**: the two ways to couple `v, u, w` to zero, through `J` (copy `p` of `e ⊗ J₀ → J`) and
through `J₀` (the copies `q` of `e ⊗ J → J₀`), are related by real numbers `κ(p, q)`. -/
theorem recouple {e J₀ J : C} (p : L e J₀ J) : ∃ κ : L e J J₀ → ℝ, ∀ v u w,
    S.form J ((S.coup e J₀).a J p (v ⊗ₜ u) ⊗ₜ w)
      = ∑ q, (κ q : ℂ) • S.form J₀ (u ⊗ₜ (S.coup e J).a J₀ q (v ⊗ₜ w)) := by
  let T := leftMap ((S.coup e J₀).a J p) (S.form J)
  have hT : Comm ((τ J₀).tprod ((τ e).tprod (τ J))) (τ S.o) T :=
    comm_left ((S.coup e J₀).ha J p) ((S.coup J J).ha S.o _)
  let B := (S.coup e J).rtree S.distinct fun x => S.coup J₀ x
  let i : L e J J₀ → Σ x, L e J x × L J₀ x S.o := fun q => ⟨J₀, q, S.lab0 J₀⟩
  have hi : Function.Bijective i := by
    refine ⟨fun q q' h => ?_, ?_⟩
    · have h2 := (Sigma.mk.inj h).2
      exact (Prod.mk.inj (eq_of_heq h2)).1
    · rintro ⟨x, q', r'⟩
      obtain rfl := S.eq_of_lab r'
      exact ⟨q', by rw [S.uniq0 r' (S.lab0 _)]⟩
  choose κ hκ using fun j => S.real (Comm.comp hT (B.hb S.o (i j)))
  refine ⟨κ, fun v u w => ?_⟩
  have h := B.expand S.distinct S.o T hT (u ⊗ₜ (v ⊗ₜ w))
  rw [← Fintype.sum_bijective i hi (fun q => (T ∘ₗ B.b S.o (i q)) (B.a S.o (i q) (u ⊗ₜ (v ⊗ₜ w))))
    _ (fun _ => rfl)] at h
  refine h.trans (Finset.sum_congr rfl fun q _ => ?_)
  rw [hκ q]
  rfl

/-! ### The shell of the channel `e`, with `N` orbitals -/

section Shell

variable {hg : IsGrading anti} {e : C} {N : ℕ}

variable {k l : ℕ} {R R' : C → Type*}
variable [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]
variable [∀ x, Fintype (R' x)] [∀ x, DecidableEq (R' x)] [Fintype (Σ x, R' x)]
variable {θ : ⋀[ℂ]^N (X e) →ₗ[ℂ] X S.o} (hθ : Comm (extCor hg (τ e) N) (τ S.o) θ)

/-- The wedge product of two channels. -/
noncomputable def ch₂ (θ : ⋀[ℂ]^N (X e) →ₗ[ℂ] X S.o) (h : k + l = N)
    (D : Decomp (extCor hg (τ e) k) τ R) (D' : Decomp (extCor hg (τ e) l) τ R') (J J' : C) (r : R J) (s : R' J') :
    X J ⊗[ℂ] X J' →ₗ[ℂ] X S.o :=
  TensorProduct.lift (((pair h).compl₁₂ (D.b J r) (D'.b J' s)).compr₂ θ)

include hθ in
lemma comm_ch₂ (h : k + l = N) (D : Decomp (extCor hg (τ e) k) τ R) (D' : Decomp (extCor hg (τ e) l) τ R')
    (J J' : C) (r : R J) (s : R' J') :
    Comm ((τ J).tprod (τ J')) (τ S.o) (S.ch₂ θ h D D' J J' r s) :=
  comm_of_tmul fun g u w => by
    change θ (pair h (D.b J r _) (D'.b J' s _)) = (τ S.o).op g (θ (pair h (D.b J r u) (D'.b J' s w)))
    rw [D.hb, D'.hb, comm_pair, hθ]

/-- `P` is the matrix of the wedge product in the conventions `D`, `D'`. -/
def IsPair (θ : ⋀[ℂ]^N (X e) →ₗ[ℂ] X S.o) (h : k + l = N) (D : Decomp (extCor hg (τ e) k) τ R)
    (D' : Decomp (extCor hg (τ e) l) τ R') (P : ∀ J, Matrix (R J) (R' J) ℝ) : Prop :=
  (∀ J r s u w, θ (pair h (D.b J r u) (D'.b J s w)) = (P J r s : ℂ) • S.form J (u ⊗ₜ w)) ∧
    ∀ J J', J ≠ J' → ∀ r s u w, θ (pair h (D.b J r u) (D'.b J' s w)) = 0

include hθ in
/-- **The wedge product in any conventions is a real matrix for each `J`.** -/
theorem pairMat (h : k + l = N) (D : Decomp (extCor hg (τ e) k) τ R) (D' : Decomp (extCor hg (τ e) l) τ R') :
    ∃ P, S.IsPair θ h D D' P := by
  choose P hP using fun J r s => S.form_unique _ (S.comm_ch₂ hθ h D D' J J r s)
  exact ⟨P, fun J r s u w => hP J r s (u ⊗ₜ w), fun J J' hJ r s u w =>
    LinearMap.congr_fun (S.form_zero hJ _ (S.comm_ch₂ hθ h D D' J J' r s)) (u ⊗ₜ w)⟩

lemma pair_left_expand (h : k + l = N) (D : Decomp (extCor hg (τ e) k) τ R)
    (D' : Decomp (extCor hg (τ e) l) τ R') {P : ∀ J, Matrix (R J) (R' J) ℝ} (hP : S.IsPair θ h D D' P) (J : C)
    (s : R' J) (x : ⋀[ℂ]^k (X e)) (w : X J) : θ (pair h x (D'.b J s w))
      = ∑ t, (P J t s : ℂ) • S.form J (D.a J t x ⊗ₜ w) := by
  conv_lhs => rw [← D.complete x, map_sum, LinearMap.sum_apply, map_sum]
  rw [sum_channel J _ fun i hi => hP.2 i.1 J hi i.2 s _ w]
  exact Finset.sum_congr rfl fun t _ => hP.1 J t s _ w

lemma pair_right_expand (h : k + l = N) (D : Decomp (extCor hg (τ e) k) τ R)
    (D' : Decomp (extCor hg (τ e) l) τ R') {P : ∀ J, Matrix (R J) (R' J) ℝ} (hP : S.IsPair θ h D D' P) (J : C)
    (r : R J) (u : X J) (y : ⋀[ℂ]^l (X e)) : θ (pair h (D.b J r u) y)
      = ∑ t, (P J r t : ℂ) • S.form J (u ⊗ₜ D'.a J t y) := by
  conv_lhs => rw [← D'.complete y, map_sum, map_sum]
  rw [sum_channel J _ fun i hi => hP.2 J i.1 (Ne.symm hi) r i.2 u _]
  exact Finset.sum_congr rfl fun t _ => hP.1 J r t u _

/-- `c p` are the coefficients of fractional parentage (of `create`) in the conventions `D₀`, `D`, for the copy `p`
of `e ⊗ J₀ → J`. -/
def IsCfp (D₀ : Decomp (extCor hg (τ e) k) τ R) (D : Decomp (extCor hg (τ e) (k + 1)) τ R') (J₀ J : C)
    (c : L e J₀ J → Matrix (R' J) (R J₀) ℝ) : Prop := ∀ t r v u,
  D.a J t (create (X e) k (v ⊗ₜ D₀.b J₀ r u)) = ∑ p, (c p t r : ℂ) • (S.coup e J₀).a J p (v ⊗ₜ u)

/-- They exist: real numbers, one for each `(J t; J₀ r)` and copy `p`. -/
theorem exists_cfp (D₀ : Decomp (extCor hg (τ e) k) τ R) (D : Decomp (extCor hg (τ e) (k + 1)) τ R') (J₀ J : C) :
    ∃ c, S.IsCfp D₀ D J₀ J c := by
  choose c hc using fun t r => S.coup_sum (D.a J t ∘ₗ create (X e) k ∘ₗ (D₀.b J₀ r).lTensor (X e))
    (Comm.comp (D.ha J t) (Comm.comp (comm_create k) (comm_lTensor (τ e) (D₀.hb J₀ r))))
  exact ⟨fun p t r => c t r p, fun t r v u => hc t r (v ⊗ₜ u)⟩

/-- The couplings to `J₀` are independent against the form. -/
lemma indep {e J₀ J : C} (A : L e J J₀ → ℂ)
    (h : ∀ u v w, ∑ q, A q • S.form J₀ (u ⊗ₜ (S.coup e J).a J₀ q (v ⊗ₜ w)) = 0) : A = 0 := by
  have hm : ∀ v w, (∑ q, A q • (S.coup e J).a J₀ q) (v ⊗ₜ w) = 0 := fun v w => S.form_nondeg fun u => by
    rw [LinearMap.sum_apply, TensorProduct.tmul_sum, map_sum]
    simp only [LinearMap.smul_apply, TensorProduct.tmul_smul, map_smul]
    exact h u v w
  have h0 : ∑ q, A q • (S.coup e J).a J₀ q = 0 := TensorProduct.ext' hm
  funext q'
  obtain ⟨z, hz⟩ := S.exists_v J₀
  have e1 := LinearMap.congr_fun h0 ((S.coup e J).b J₀ q' z)
  rw [LinearMap.sum_apply, LinearMap.zero_apply, Finset.sum_eq_single q'] at e1
  · rw [LinearMap.smul_apply, (S.coup e J).orth, ite_eq_left rfl] at e1
    exact (smul_eq_zero.mp e1).resolve_right hz
  · intro q _ hq
    rw [LinearMap.smul_apply, (S.coup e J).orth, ite_eq_right hq, smul_zero]
  · simp

/-- **Fractional parentage of holes with multiplicity**, in any convention for all four spaces:
`Σ_p κ(p, q) · cₚᵀ P = (-1)^k P₀ c'_q` for every copy `q` of `e ⊗ J → J₀`. -/
theorem cfp_hole {U U' : C → Type*} [∀ x, Fintype (U x)] [∀ x, DecidableEq (U x)]
    [Fintype (Σ x, U x)] [∀ x, Fintype (U' x)] [∀ x, DecidableEq (U' x)] [Fintype (Σ x, U' x)]
    (h : k + 1 + l = N) (h' : k + (l + 1) = N) (D₀ : Decomp (extCor hg (τ e) k) τ R)
    (D : Decomp (extCor hg (τ e) (k + 1)) τ R') (D' : Decomp (extCor hg (τ e) l) τ U)
    (D₀' : Decomp (extCor hg (τ e) (l + 1)) τ U') {P : ∀ J, Matrix (R' J) (U J) ℝ}
    {P₀ : ∀ J, Matrix (R J) (U' J) ℝ} (hP : S.IsPair θ h D D' P) (hP₀ : S.IsPair θ h' D₀ D₀' P₀)
    {J₀ J : C} {c : L e J₀ J → Matrix (R' J) (R J₀) ℝ}
    {c' : L e J J₀ → Matrix (U' J₀) (U J) ℝ} (hc : S.IsCfp D₀ D J₀ J c) (hc' : S.IsCfp D' D₀' J J₀ c')
    {κ : L e J₀ J → L e J J₀ → ℝ}
    (hκ : ∀ p v u w, S.form J ((S.coup e J₀).a J p (v ⊗ₜ u) ⊗ₜ w)
      = ∑ q, (κ p q : ℂ) • S.form J₀ (u ⊗ₜ (S.coup e J).a J₀ q (v ⊗ₜ w))) (q : L e J J₀) :
    ∑ p, κ p q • ((c p).transpose * P J) = (-1 : ℝ) ^ k • (P₀ J₀ * c' q) := by
  ext r s
  -- the coefficient of the copy `q` on both sides, as a function of `q`
  let A : L e J J₀ → ℂ := fun q => ((∑ p, κ p q • ((c p).transpose * P J) - (-1 : ℝ) ^ k • (P₀ J₀ * c' q)) r s : ℝ)
  have hA : A = 0 := S.indep A fun u v w => by
    have e0 := congrArg θ (create_hole h h' v (D₀.b J₀ r u) (D'.b J s w))
    rw [map_smul, S.pair_left_expand h D D' hP, S.pair_right_expand h' D₀ D₀' hP₀] at e0
    set Φ := fun q => S.form J₀ (u ⊗ₜ (S.coup e J).a J₀ q (v ⊗ₜ w)) with hΦ
    have eL : ∀ t, (P J t s : ℂ) • S.form J (D.a J t (create (X e) k (v ⊗ₜ D₀.b J₀ r u)) ⊗ₜ w)
        = ∑ q, ∑ p, ((P J t s * c p t r * κ p q : ℝ) : ℂ) • Φ q := fun t => by
      rw [hc, TensorProduct.sum_tmul, map_sum, Finset.smul_sum]
      have hp : ∀ p, (P J t s : ℂ) • S.form J (((c p t r : ℂ) • (S.coup e J₀).a J p (v ⊗ₜ u)) ⊗ₜ w)
          = ∑ q, ((P J t s * c p t r * κ p q : ℝ) : ℂ) • Φ q := fun p => by
        rw [← TensorProduct.smul_tmul', map_smul, hκ p, Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        simp only [smul_smul]
        congr 1
        push_cast
        ring
      rw [Finset.sum_congr rfl fun p _ => hp p, Finset.sum_comm]
    have eR : ∀ t, (P₀ J₀ r t : ℂ) • S.form J₀ (u ⊗ₜ D₀'.a J₀ t (create (X e) l (v ⊗ₜ D'.b J s w)))
        = ∑ q, ((P₀ J₀ r t * c' q t s : ℝ) : ℂ) • Φ q := fun t => by
      rw [hc', TensorProduct.tmul_sum, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [TensorProduct.tmul_smul, map_smul, smul_smul]
      push_cast
      rfl
    rw [Finset.sum_congr rfl fun t _ => eL t, Finset.sum_congr rfl fun t _ => eR t, Finset.sum_comm] at e0
    conv_rhs at e0 => rw [Finset.sum_comm]
    simp only [← Finset.sum_smul] at e0
    have hcoef : ∀ q, A q = (∑ t, ∑ p, ((P J t s * c p t r * κ p q : ℝ) : ℂ))
        - (-1) ^ k * ∑ t, ((P₀ J₀ r t * c' q t s : ℝ) : ℂ) := fun q => by
      simp only [A, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
        smul_eq_mul]
      push_cast
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm (f := fun p t => (κ p q : ℂ) * ((c p t r : ℂ) * (P J t s : ℂ)))]
      congr 1
      exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun p _ => by ring
    simp only [hcoef, sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum]
    rw [e0, sub_self]
  have := congrFun hA q
  simp only [A, Pi.zero_apply, Complex.ofReal_eq_zero, Matrix.sub_apply, sub_eq_zero] at this
  exact this

include S in
/-- Complete couplings of `n + 1` electrons exist. -/
theorem exists_shell (hg : IsGrading anti) (e : C) (n : ℕ) : ∃ (m : ℕ) (cls : Fin m → C),
    Nonempty (Decomp (extCor hg (τ e) (n + 1)) τ (fun x => {i : Fin m // cls i = x})) := by
  have hf := S.fin
  have self : Decomp (τ e) τ (fun x => {_i : Unit // e = x}) :=
    decompOf (c := fun _ : Unit => e) (fun _ _ _ => rfl) (fun _ => LinearMap.id) (fun _ => Comm.id) (by
      constructor
      · intro f g h
        rw [total_apply, total_apply] at h
        exact funext fun i => by simpa using h
      · exact fun v => ⟨fun _ => v, by rw [total_apply]; simp⟩)
  exact exists_ext hg S.distinct self (S.coup e) n

/-- The closed shell contains the trivial channel only. -/
def Closed (hg : IsGrading anti) (e : C) (N : ℕ) : Prop := ∀ x (b : X x →ₗ[ℂ] ⋀[ℂ]^N (X e)),
  Comm (τ x) (extCor hg (τ e) N) b → Function.Injective b → x = S.o

/-- So it is if no other channel has dimension one. -/
theorem closed_of (h : ∀ x, Module.finrank ℂ (X x) = 1 → x = S.o) (hg : IsGrading anti)
    (hN : Module.finrank ℂ (X e) = N) : S.Closed hg e N := fun x b _ hb => by
  have := S.fin e
  have := (S.distinct.1 x).1
  have := S.fin x
  have hd := LinearMap.finrank_le_finrank_of_injective hb
  rw [exteriorPower.finrank_eq, hN, Nat.choose_self] at hd
  exact h x (le_antisymm hd Module.finrank_pos)

/-- **The closed shell** is the trivial channel. -/
theorem exists_top (hg : IsGrading anti) (hN : Module.finrank ℂ (X e) = N) (hc : S.Closed hg e N) :
    ∃ θ : ⋀[ℂ]^N (X e) →ₗ[ℂ] X S.o, Comm (extCor hg (τ e) N) (τ S.o) θ ∧ Function.Injective θ := by
  have hf := S.fin
  have hpos : ∀ x, 0 < Module.finrank ℂ (X x) := fun x => by
    have := (S.distinct.1 x).1
    exact Module.finrank_pos
  obtain ⟨n', rfl⟩ : ∃ n', N = n' + 1 := ⟨N - 1, by have := hpos e; omega⟩
  obtain ⟨n, cls, ⟨D⟩⟩ := S.exists_shell hg e n'
  have h1 : Module.finrank ℂ (⋀[ℂ]^(n' + 1) (X e)) = 1 := by
    rw [exteriorPower.finrank_eq, hN, Nat.choose_self]
  have hne : Nonempty (Σ x, {i : Fin n // cls i = x}) := by
    by_contra hcon
    rw [not_nonempty_iff] at hcon
    have : Subsingleton (⋀[ℂ]^(n' + 1) (X e)) := ⟨fun x y => by
      rw [← D.complete x, ← D.complete y, Finset.univ_eq_empty, Finset.sum_empty, Finset.sum_empty]⟩
    rw [Module.finrank_zero_of_subsingleton] at h1
    exact zero_ne_one h1
  obtain ⟨x, r⟩ := hne
  have hb : Function.Injective (D.b x r) := fun u v h => by
    have := congrArg (D.a x r) h
    rwa [D.orth, D.orth, ite_eq_left rfl, ite_eq_left rfl] at this
  have hd := LinearMap.finrank_le_finrank_of_injective hb
  rw [h1] at hd
  have hx := le_antisymm hd (hpos x)
  obtain rfl := hc x (D.b x r) (D.hb x r) hb
  exact ⟨D.a S.o r, D.ha S.o r, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [h1, hx])).mpr (Sys.a_surj D S.o r)⟩

omit [DecidableEq C] [∀ x, Fintype (R' x)] [∀ x, DecidableEq (R' x)] [Fintype (Σ x, R' x)] in
/-- The embeddings are independent. -/
lemma coeff_zero (D : Decomp (extCor hg (τ e) k) τ R) {J : C} {v : X J} (hv : v ≠ 0) (c : R J → ℝ)
    (h : ∑ s, (c s : ℂ) • D.b J s v = 0) : c = 0 := by
  funext r
  have e := congrArg (D.a J r) h
  rw [map_zero, map_sum, Finset.sum_eq_single r] at e
  · rw [map_smul, D.orth, ite_eq_left rfl] at e
    exact_mod_cast (smul_eq_zero.mp e).resolve_right hv
  · intro s _ hs
    rw [map_smul, D.orth, ite_eq_right (Ne.symm hs), smul_zero]
  · simp

/-- **The gauge matrix of holes is invertible**, in every `J`. -/
theorem pairMat_invertible (hN : Module.finrank ℂ (X e) = N) (hi : Function.Injective θ) (h : k + l = N)
    (D : Decomp (extCor hg (τ e) k) τ R) (D' : Decomp (extCor hg (τ e) l) τ R')
    {P : ∀ J, Matrix (R J) (R' J) ℝ} (hP : S.IsPair θ h D D' P) (J : C) :
    ∃ Q : Matrix (R' J) (R J) ℝ, P J * Q = 1 ∧ Q * P J = 1 := by
  have := S.fin e
  let b : Module.Basis (Fin N) ℂ (X e) := Module.finBasisOfFinrankEq ℂ (X e) hN
  obtain ⟨v, hv⟩ := S.exists_v J
  obtain ⟨Q, hQ⟩ := left_inverse (P J) fun c hc => by
    have hy : ∑ s, (c s : ℂ) • D'.b J s v = 0 := pair_right h b _ fun x => hi (by
      rw [map_zero, map_sum, map_sum]
      simp only [map_smul, S.pair_left_expand h D D' hP, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun t _ => ?_
      have ht := congrArg (fun r : ℝ => (r : ℂ)) (congrFun hc t)
      simp only [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, Pi.zero_apply,
        Complex.ofReal_zero] at ht
      simp only [smul_smul, ← Finset.sum_smul, mul_comm (c _ : ℂ), ht, zero_smul])
    exact coeff_zero D' hv c hy
  obtain ⟨Q', hQ'⟩ := left_inverse (P J).transpose fun c hc => by
    have hx : ∑ s, (c s : ℂ) • D.b J s v = 0 := pair_left h b _ fun y => hi (by
      rw [map_zero, map_sum, LinearMap.sum_apply, map_sum]
      simp only [map_smul, LinearMap.smul_apply, S.pair_right_expand h D D' hP, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun t _ => ?_
      have ht := congrArg (fun r : ℝ => (r : ℂ)) (congrFun hc t)
      simp only [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, Pi.zero_apply,
        Complex.ofReal_zero, Matrix.transpose_apply] at ht
      simp only [smul_smul, ← Finset.sum_smul, mul_comm (c _ : ℂ), ht, zero_smul])
    exact coeff_zero D hv c hx
  have h2 : P J * Q'.transpose = 1 := by
    have := congrArg Matrix.transpose hQ'
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at this
  refine ⟨Q, ?_, hQ⟩
  rwa [show Q = Q'.transpose by
    rw [← Matrix.mul_one Q, ← h2, ← Matrix.mul_assoc, hQ, Matrix.one_mul]]

include S in
/-- `eᵏ` and `eᴺ⁻ᵏ` contain every `J` equally often. -/
theorem terms_equal (hN : Module.finrank ℂ (X e) = N) (hc : S.Closed hg e N) (h : k + l = N)
    (D : Decomp (extCor hg (τ e) k) τ R)
    (D' : Decomp (extCor hg (τ e) l) τ R') (J : C) : Fintype.card (R J) = Fintype.card (R' J) := by
  obtain ⟨θ, hθ, hi⟩ := S.exists_top hg hN hc
  obtain ⟨P, hP⟩ := S.pairMat hθ h D D'
  obtain ⟨Q, h1, h2⟩ := S.pairMat_invertible hN hi h D D' hP J
  exact Matrix.square_of_invertible (P J) Q h1 h2

/-- **The form of a channel is symmetric or antisymmetric.** -/
theorem form_symm (J : C) : ∃ ε : ℝ, ε * ε = 1 ∧ ∀ u w, S.form J (w ⊗ₜ u) = (ε : ℂ) • S.form J (u ⊗ₜ w) := by
  obtain ⟨ε, hε⟩ := S.form_unique (S.form J ∘ₗ (TensorProduct.comm ℂ (X J) (X J)).toLinearMap)
    (comm_of_tmul fun g u w => by
      have := (S.coup J J).ha S.o (S.lab0 J) g (w ⊗ₜ u)
      rwa [tprod_tmul] at this)
  have h1 : ∀ u w, S.form J (w ⊗ₜ u) = (ε : ℂ) • S.form J (u ⊗ₜ w) := fun u w => hε (u ⊗ₜ w)
  refine ⟨ε, ?_, h1⟩
  by_contra hne
  refine S.form_ne J fun z w => ?_
  have h2 := h1 w z
  rw [h1 z w, smul_smul] at h2
  have h3 : ((ε : ℂ) * ε - 1) • S.form J (z ⊗ₜ w) = 0 := by rw [sub_smul, ← h2, one_smul, sub_self]
  exact (smul_eq_zero.mp h3).resolve_left fun h => hne (by exact_mod_cast sub_eq_zero.mp h)

end Shell

end MSysO
