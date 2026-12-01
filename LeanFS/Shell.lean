import LeanFS.HoleCfp
import LeanFS.ElectronsExist

/-!
# Fractional parentage of holes, in any convention

For multiplicity free couplings with `D = ℝ` (`Sys`) and the shell of a channel `e` with `N` orbitals.
`θ : ⋀ᴺ → X o` is any intertwiner to the trivial channel (`exists_top` : an injective one exists).
* `pairMat` : for any conventions of `⋀ᵏ` and `⋀ˡ` (`k + l = N`) the wedge product is a **real** matrix for
  each channel `J`. This matrix is what a phase convention for holes amounts to.
* `pairMat_invertible`, `terms_equal` : it is invertible; `J` occurs equally often.
* `cfp_hole` : `κ ∑ c(J t; J₀ r) P(t,s) = (-1)^k ∑ P₀(r,t) c'(J₀ t; J s)`, for the coefficients `c` of
  `k → k+1` electrons and `c'` of `l → l+1`, all conventions arbitrary. The number `κ ≠ 0` depends on the
  pair couplings only (`recouple`).
-/

open TensorProduct exteriorPower Corep
open Su2Corep (pair comm_pair create_hole leftMap comm_left pair_left pair_right left_inverse)

/-- Multiplicity free couplings with `D = ℝ` and a trivial channel `o`. -/
structure Sys {G : Type*} [Group G] {anti : G → Bool} {C : Type*} [DecidableEq C] {X : C → Type*}
    [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] (τ : ∀ x, Cor anti (X x)) (L : C → C → C → Type*)
    [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)] [∀ x y, Fintype (Σ z, L x y z)] where
  distinct : Distinct τ
  real : ∀ {x} {f : X x →ₗ[ℂ] X x}, Comm (τ x) (τ x) f → ∃ r : ℝ, ∀ v, f v = (r : ℂ) • v
  coup : ∀ x y, Decomp ((τ x).tprod (τ y)) τ (L x y)
  uniq : ∀ {x y z} (p q : L x y z), p = q
  o : C
  lab0 : ∀ x, L x x o
  eq_of_lab : ∀ {x y}, L x y o → x = y
  fin : ∀ x, FiniteDimensional ℂ (X x)

namespace Sys

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} [DecidableEq C] {X : C → Type*}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {L : C → C → C → Type*} [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)]
variable [∀ x y, Fintype (Σ z, L x y z)] (S : Sys τ L)

theorem coup_unique {x y z : C} (p : L x y z) (f : X x ⊗[ℂ] X y →ₗ[ℂ] X z)
    (hf : Comm ((τ x).tprod (τ y)) (τ z) f) : ∃ c : ℝ, ∀ w, f w = (c : ℂ) • (S.coup x y).a z p w := by
  obtain ⟨c, hc⟩ := S.real (Comm.comp hf ((S.coup x y).hb z p))
  refine ⟨c, fun w => ?_⟩
  rw [(S.coup x y).expand S.distinct z f hf w,
    Finset.sum_eq_single p (fun q _ h => absurd (S.uniq q p) h) (by simp), hc]

include S in
/-- A nonzero vector. -/
lemma exists_v (J : C) : ∃ v : X J, v ≠ 0 :=
  haveI := (S.distinct.1 J).1
  exists_ne 0

omit [DecidableEq C] in
lemma a_surj {W : Type*} [AddCommGroup W] [Module ℂ W] {ω : Cor anti W} {R : C → Type*}
    [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)] (D : Decomp ω τ R) (x : C)
    (r : R x) : Function.Surjective (D.a x r) := fun v => ⟨D.b x r v, by rw [D.orth, ite_eq_left rfl]⟩

/-- The invariant S.form of τ `J/2`. -/
noncomputable def form (J : C) : X J ⊗[ℂ] X J →ₗ[ℂ] X S.o := (S.coup J J).a S.o (S.lab0 J)

/-- An invariant bilinear map of two spins is zero, or a real multiple of `S.form`. -/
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
  obtain ⟨t, ht⟩ := a_surj (S.coup J J) S.o (S.lab0 J) v
  exact hv (ht.symm.trans (LinearMap.congr_fun h0 t))

/-- **`κ`**: the two ways to couple `v, u, w` to zero, through `J` and through `J₀`. -/
theorem recouple {e J₀ J : C} (p : L e J₀ J) (q : L e J J₀) : ∃ κ : ℝ, κ ≠ 0 ∧ ∀ v u w,
    S.form J ((S.coup e J₀).a J p (v ⊗ₜ u) ⊗ₜ w)
      = (κ : ℂ) • S.form J₀ (u ⊗ₜ (S.coup e J).a J₀ q (v ⊗ₜ w)) := by
  let T := leftMap ((S.coup e J₀).a J p) (S.form J)
  have hT : Comm ((τ J₀).tprod ((τ e).tprod (τ J))) (τ S.o) T :=
    comm_left ((S.coup e J₀).ha J p) ((S.coup J J).ha S.o _)
  let B := (S.coup e J).rtree S.distinct fun x => S.coup J₀ x
  let i₀ : Σ x, L e J x × L J₀ x S.o := ⟨J₀, q, S.lab0 J₀⟩
  have huniq : ∀ i : Σ x, L e J x × L J₀ x S.o, i = i₀ := by
    rintro ⟨x, q', r'⟩
    obtain rfl := S.eq_of_lab r'
    rw [S.uniq q' q, S.uniq r' (S.lab0 _)]
  obtain ⟨κ, hκ⟩ := S.real (Comm.comp hT (B.hb S.o i₀))
  have hmain : ∀ v u w, S.form J ((S.coup e J₀).a J p (v ⊗ₜ u) ⊗ₜ w)
      = (κ : ℂ) • S.form J₀ (u ⊗ₜ (S.coup e J).a J₀ q (v ⊗ₜ w)) := fun v u w => by
    have h := B.expand S.distinct S.o T hT (u ⊗ₜ (v ⊗ₜ w))
    rw [Finset.sum_eq_single i₀ (fun i _ hi => absurd (huniq i) hi) (by simp), hκ] at h
    exact h
  refine ⟨κ, fun h0 => ?_, hmain⟩
  refine S.form_ne J fun z w => ?_
  obtain ⟨t, rfl⟩ := a_surj (S.coup e J₀) J p z
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, TensorProduct.add_tmul, map_add, hx, hy, add_zero]
  | tmul v u => rw [hmain, h0, Complex.ofReal_zero, zero_smul]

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

/-- `θ (x ∧ b w)`, with the couplings of `x`. -/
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

/-- `c` are the coefficients of fractional parentage (of `create`) in the conventions `D₀`, `D`. -/
def IsCfp (D₀ : Decomp (extCor hg (τ e) k) τ R) (D : Decomp (extCor hg (τ e) (k + 1)) τ R') (J₀ J : C)
    (p : L e J₀ J) (c : Matrix (R' J) (R J₀) ℝ) : Prop := ∀ t r v u,
  D.a J t (create (X e) k (v ⊗ₜ D₀.b J₀ r u)) = (c t r : ℂ) • (S.coup e J₀).a J p (v ⊗ₜ u)

/-- They exist: real numbers, one for each `(J t; J₀ r)`. -/
theorem exists_cfp (D₀ : Decomp (extCor hg (τ e) k) τ R) (D : Decomp (extCor hg (τ e) (k + 1)) τ R') (J₀ J : C)
    (p : L e J₀ J) : ∃ c, S.IsCfp D₀ D J₀ J p c := by
  choose c hc using fun t r => S.coup_unique p (D.a J t ∘ₗ create (X e) k ∘ₗ (D₀.b J₀ r).lTensor (X e))
    (Comm.comp (D.ha J t) (Comm.comp (comm_create k) (comm_lTensor (τ e) (D₀.hb J₀ r))))
  exact ⟨c, fun t r v u => hc t r (v ⊗ₜ u)⟩

/-- **Fractional parentage of holes**, in any convention for all four spaces. -/
theorem cfp_hole {U U' : C → Type*} [∀ x, Fintype (U x)] [∀ x, DecidableEq (U x)]
    [Fintype (Σ x, U x)] [∀ x, Fintype (U' x)] [∀ x, DecidableEq (U' x)] [Fintype (Σ x, U' x)]
    (h : k + 1 + l = N) (h' : k + (l + 1) = N) (D₀ : Decomp (extCor hg (τ e) k) τ R)
    (D : Decomp (extCor hg (τ e) (k + 1)) τ R') (D' : Decomp (extCor hg (τ e) l) τ U)
    (D₀' : Decomp (extCor hg (τ e) (l + 1)) τ U') {P : ∀ J, Matrix (R' J) (U J) ℝ}
    {P₀ : ∀ J, Matrix (R J) (U' J) ℝ} (hP : S.IsPair θ h D D' P) (hP₀ : S.IsPair θ h' D₀ D₀' P₀)
    {J₀ J : C} (p : L e J₀ J) (q : L e J J₀) {c : Matrix (R' J) (R J₀) ℝ}
    {c' : Matrix (U' J₀) (U J) ℝ} (hc : S.IsCfp D₀ D J₀ J p c) (hc' : S.IsCfp D' D₀' J J₀ q c') {κ : ℝ}
    (hκ : ∀ v u w, S.form J ((S.coup e J₀).a J p (v ⊗ₜ u) ⊗ₜ w)
      = (κ : ℂ) • S.form J₀ (u ⊗ₜ (S.coup e J).a J₀ q (v ⊗ₜ w))) :
    κ • (c.transpose * P J) = (-1 : ℝ) ^ k • (P₀ J₀ * c') := by
  ext r s
  obtain ⟨u, v, w, hne⟩ : ∃ u v w, S.form J₀ (u ⊗ₜ (S.coup e J).a J₀ q (v ⊗ₜ w)) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine S.form_ne J₀ fun z y => ?_
    obtain ⟨t, rfl⟩ := a_surj (S.coup e J) J₀ q y
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, TensorProduct.tmul_add, map_add, hx, hy, add_zero]
    | tmul v w => exact hcon z v w
  have e0 := congrArg θ (create_hole h h' v (D₀.b J₀ r u) (D'.b J s w))
  rw [map_smul, S.pair_left_expand h D D' hP, S.pair_right_expand h' D₀ D₀' hP₀] at e0
  set Φ := S.form J₀ (u ⊗ₜ (S.coup e J).a J₀ q (v ⊗ₜ w))
  have eL : ∀ t, (P J t s : ℂ) • S.form J (D.a J t (create (X e) k (v ⊗ₜ D₀.b J₀ r u)) ⊗ₜ w)
      = ((κ * (c t r * P J t s) : ℝ) : ℂ) • Φ := fun t => by
    rw [hc, ← TensorProduct.smul_tmul', map_smul, hκ, smul_smul, smul_smul]
    congr 1; push_cast; ring
  have eR : ∀ t, (P₀ J₀ r t : ℂ) • S.form J₀ (u ⊗ₜ D₀'.a J₀ t (create (X e) l (v ⊗ₜ D'.b J s w)))
      = ((P₀ J₀ r t * c' t s : ℝ) : ℂ) • Φ := fun t => by
    rw [hc', TensorProduct.tmul_smul, map_smul, smul_smul, Complex.ofReal_mul]
  rw [Finset.sum_congr rfl fun t _ => eL t, Finset.sum_congr rfl fun t _ => eR t, ← Finset.sum_smul,
    ← Finset.sum_smul, smul_smul] at e0
  have e2 := smul_left_injective ℂ hne e0
  rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_apply, smul_eq_mul,
    smul_eq_mul, Finset.mul_sum]
  have e3 := congrArg Complex.re e2
  simp only [← Complex.ofReal_sum, ← Complex.ofReal_one, ← Complex.ofReal_neg, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re] at e3
  exact e3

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
    (by rw [h1, hx])).mpr (a_surj D S.o r)⟩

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

end Shell

end Sys
