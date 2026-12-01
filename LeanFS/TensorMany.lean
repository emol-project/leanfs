import LeanFS.TensorOp
import LeanFS.Electrons
import LeanFS.HoleCfp

/-!
# Tensor operators on many electrons (stage C3)

A one-electron tensor operator `t : X k ⊗ E → E` acts on `n + 1` electrons as
`oneBodyT n t = create ∘ (t ⊗ 1) ∘ assoc⁻¹ ∘ (1 ⊗ split)`, and a two-electron one `g : X k ⊗ (E ⊗ E) → E ⊗ E` as
`twoBodyT n g = create₂ ∘ (g ⊗ 1) ∘ assoc⁻¹ ∘ (1 ⊗ split₂)`; both are tensor operators of the channel `k` (`oneBodyTH`,
`twoBodyTH`).
* `oneBodyT_det` : **the reference**, `t` replaces one orbital after the other.
* `pairT`, `twoBodyT_pair` : for one-electron tensor operators `h`, `k` coupled to `e`, **`∑_{i ≠ j} h(i) k(j)` is the
  coupled product `(∑ h ∑ k)^e` minus `∑ (h k)^e`** (the tensor form of `twoBody_det`).
* `rmat_lTensor`, `rmat_lTensor_zero` : `1 ⊗ f` in right trees.
* `oneBodyT_any`, `twoBodyT_any` : **in any conventions** `D` (ket), `D₂` (bra), `B` (operator ⊗ ket) and `K` (parents),
  the reduced matrix is `(cfp of create) · (matrix of t ⊗ 1 between the parent trees) · (cfp of split, carried
  through B)`; `oneBodyT_split` : the last factor is the cfp in the channel of the ket.
-/

open TensorProduct exteriorPower

namespace Corep

variable {G : Type*} [Group G] {anti : G → Bool}
variable {C : Type*}
variable {X : C → Type*} [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)]
variable {τ : ∀ x, Cor anti (X x)}
variable {E W W' U V : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup W] [Module ℂ W]
variable [AddCommGroup W'] [Module ℂ W'] [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
variable {ρ : Cor anti E} {ω : Cor anti W} {ω' : Cor anti W'} {ν : Cor anti V} {hg : IsGrading anti} {k : C}

/-- A tensor operator acting on the first factor of `W ⊗ U`. -/
noncomputable def liftT (f : TOp τ k ω ω') (U : Type*) [AddCommGroup U] [Module ℂ U] :
    X k ⊗[ℂ] (W ⊗[ℂ] U) →ₗ[ℂ] W' ⊗[ℂ] U :=
  f.1.rTensor U ∘ₗ (TensorProduct.assoc ℂ (X k) W U).symm.toLinearMap

lemma liftT_tmul (f : TOp τ k ω ω') (v : X k) (w : W) (u : U) :
    liftT f U (v ⊗ₜ (w ⊗ₜ u)) = f.1 (v ⊗ₜ w) ⊗ₜ u := rfl

/-- `liftT` as a tensor operator. -/
noncomputable def liftTH (f : TOp τ k ω ω') (υ : Cor anti U) : TOp τ k (ω.tprod υ) (ω'.tprod υ) :=
  ⟨liftT f U, Comm.comp (comm_rTensor υ f.2) (Comm.symm (comm_assoc (τ k) ω υ))⟩

/-! ### One electron -/

/-- `∑ t(i)` on `n + 1` electrons, for a one-electron tensor operator `t`. -/
noncomputable def oneBodyT (n : ℕ) (t : TOp τ k ρ ρ) : X k ⊗[ℂ] ⋀[ℂ]^(n + 1) E →ₗ[ℂ] ⋀[ℂ]^(n + 1) E :=
  create E n ∘ₗ liftT t _ ∘ₗ (split E n).lTensor (X k)

/-- **The reference**: `t` replaces one orbital after the other. -/
theorem oneBodyT_det (n : ℕ) (t : TOp τ k ρ ρ) (v : X k) (f : Fin (n + 1) → E) :
    oneBodyT n t (v ⊗ₜ ιMulti ℂ (n + 1) f) = ∑ i, ιMulti ℂ (n + 1) (Function.update f i (t.1 (v ⊗ₜ f i))) := by
  rw [oneBodyT, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.lTensor_tmul, split_det,
    TensorProduct.tmul_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show v ⊗ₜ[ℂ] ((-1 : ℤ) ^ (i : ℕ) • (f i ⊗ₜ[ℂ] ιMulti ℂ n (i.removeNth f)))
      = (-1 : ℤ) ^ (i : ℕ) • (v ⊗ₜ (f i ⊗ₜ ιMulti ℂ n (i.removeNth f))) from
      map_zsmul (TensorProduct.mk ℂ (X k) _ v) _ _,
    map_zsmul, map_zsmul, liftT_tmul, create_insert, Fin.insertNth_removeNth]

/-- `oneBodyT` as a tensor operator of the channel `k`. -/
noncomputable def oneBodyTH (hg : IsGrading anti) (n : ℕ) (t : TOp τ k ρ ρ) :
    TOp τ k (extCor hg ρ (n + 1)) (extCor hg ρ (n + 1)) :=
  Hom.comp ⟨create E n, comm_create n⟩ (Hom.comp (liftTH t (extCor hg ρ n))
    ⟨(split E n).lTensor (X k), comm_lTensor (τ k) (comm_split n)⟩)

lemma oneBodyTH_apply (n : ℕ) (t : TOp τ k ρ ρ) (w : X k ⊗[ℂ] ⋀[ℂ]^(n + 1) E) :
    (oneBodyTH hg n t).1 w = oneBodyT n t w := rfl

/-! ### Two electrons -/

/-- `∑_{i ≠ j} g(i, j)` on `n + 2` electrons (ordered pairs, as `twoBody`), for a two-electron tensor operator `g`. -/
noncomputable def twoBodyT (n : ℕ) (g : TOp τ k (ρ.tprod ρ) (ρ.tprod ρ)) :
    X k ⊗[ℂ] ⋀[ℂ]^(n + 2) E →ₗ[ℂ] ⋀[ℂ]^(n + 2) E :=
  create₂ E n ∘ₗ liftT g _ ∘ₗ (split₂ E n).lTensor (X k)

/-- `twoBodyT` as a tensor operator of the channel `k`. -/
noncomputable def twoBodyTH (hg : IsGrading anti) (n : ℕ) (g : TOp τ k (ρ.tprod ρ) (ρ.tprod ρ)) :
    TOp τ k (extCor hg ρ (n + 2)) (extCor hg ρ (n + 2)) :=
  Hom.comp ⟨create₂ E n, comm_create₂ n⟩ (Hom.comp (liftTH g (extCor hg ρ n))
    ⟨(split₂ E n).lTensor (X k), comm_lTensor (τ k) (comm_split₂ n)⟩)

lemma twoBodyTH_apply (n : ℕ) (g : TOp τ k (ρ.tprod ρ) (ρ.tprod ρ)) (w : X k ⊗[ℂ] ⋀[ℂ]^(n + 2) E) :
    (twoBodyTH hg n g).1 w = twoBodyT n g w := rfl

/-! ### Two coupled one-electron operators

For one-electron tensor operators `h`, `k` coupled to `e`, the two-electron operator `h(i) k(j)` (`pairT`) on all
ordered pairs `i ≠ j` is the coupled product of `∑ h` and `∑ k` minus `∑ (h k)^e`: the tensor form of
`twoBody_det`, and the origin of the `δ_jk` term of the two-electron Hamiltonian in hexpr. -/

section Pair

variable {Y : Type*} [AddCommGroup Y] [Module ℂ Y]

/-- A one-electron operator with an extra index `y ∈ Y`, on `n + 1` electrons. -/
noncomputable def oneBodyU (n : ℕ) (u : Y ⊗[ℂ] E →ₗ[ℂ] E) : Y ⊗[ℂ] ⋀[ℂ]^(n + 1) E →ₗ[ℂ] ⋀[ℂ]^(n + 1) E :=
  create E n ∘ₗ u.rTensor _ ∘ₗ (TensorProduct.assoc ℂ Y E _).symm.toLinearMap ∘ₗ (split E n).lTensor Y

/-- A two-electron operator with an extra index `y ∈ Y`, on `n + 2` electrons. -/
noncomputable def twoBodyU (n : ℕ) (u : Y ⊗[ℂ] (E ⊗[ℂ] E) →ₗ[ℂ] E ⊗[ℂ] E) :
    Y ⊗[ℂ] ⋀[ℂ]^(n + 2) E →ₗ[ℂ] ⋀[ℂ]^(n + 2) E :=
  create₂ E n ∘ₗ u.rTensor _ ∘ₗ (TensorProduct.assoc ℂ Y (E ⊗[ℂ] E) _).symm.toLinearMap ∘ₗ (split₂ E n).lTensor Y

lemma oneBodyU_tmul (n : ℕ) (u : Y ⊗[ℂ] E →ₗ[ℂ] E) (y : Y) (w : ⋀[ℂ]^(n + 1) E) :
    oneBodyU n u (y ⊗ₜ w) = oneBody n (u ∘ₗ TensorProduct.mk ℂ Y E y) w := by
  simp only [oneBodyU, oneBody, LinearMap.comp_apply, LinearMap.lTensor_tmul]
  generalize split E n w = T
  induction T using TensorProduct.inductionOn with
  | add T T' h h' => simp only [TensorProduct.tmul_add, map_add, h, h']
  | tmul e x => rfl

lemma twoBodyU_tmul (n : ℕ) (u : Y ⊗[ℂ] (E ⊗[ℂ] E) →ₗ[ℂ] E ⊗[ℂ] E) (y : Y) (w : ⋀[ℂ]^(n + 2) E) :
    twoBodyU n u (y ⊗ₜ w) = twoBody n (u ∘ₗ TensorProduct.mk ℂ Y (E ⊗[ℂ] E) y) w := by
  simp only [twoBodyU, twoBody, LinearMap.comp_apply, LinearMap.lTensor_tmul]
  generalize split₂ E n w = T
  induction T using TensorProduct.inductionOn with
  | add T T' h h' => simp only [TensorProduct.tmul_add, map_add, h, h']
  | tmul e x => rfl

lemma oneBodyT_eq (n : ℕ) (t : TOp τ k ρ ρ) : oneBodyT n t = oneBodyU n t.1 := rfl

lemma twoBodyT_eq (n : ℕ) (g : TOp τ k (ρ.tprod ρ) (ρ.tprod ρ)) : twoBodyT n g = twoBodyU n g.1 := rfl

/-- A tensor operator acting on the second factor of `U ⊗ W`. -/
noncomputable def liftTR (f : TOp τ k ω ω') (υ : Cor anti U) : TOp τ k (υ.tprod ω) (υ.tprod ω') :=
  ⟨f.1.lTensor U ∘ₗ (TensorProduct.leftComm ℂ (X k) U W).toLinearMap,
    Comm.comp (comm_lTensor υ f.2) (Su2Corep.comm_leftComm (τ k) υ ω)⟩

variable {a b e : C} {Sab : C → Type*} [∀ x, Fintype (Sab x)] [∀ x, DecidableEq (Sab x)] [Fintype (Σ x, Sab x)]

/-- **The two-electron operator `h(i) k(j)`**, with the indices of `h` and `k` coupled to `e`. -/
noncomputable def pairT (K : Decomp ((τ a).tprod (τ b)) τ Sab) (e : C) (s : Sab e) (h : TOp τ a ρ ρ)
    (k : TOp τ b ρ ρ) : TOp τ e (ρ.tprod ρ) (ρ.tprod ρ) :=
  cprod K e s (liftTH h ρ) (liftTR k ρ)

lemma uprod_pair (h : TOp τ a ρ ρ) (k : TOp τ b ρ ρ) (v₁ : X a) (v₂ : X b) :
    uprod (liftTH h ρ) (liftTR k ρ) ∘ₗ TensorProduct.mk ℂ (X a ⊗[ℂ] X b) (E ⊗[ℂ] E) (v₁ ⊗ₜ v₂)
      = TensorProduct.map (h.1 ∘ₗ TensorProduct.mk ℂ (X a) E v₁) (k.1 ∘ₗ TensorProduct.mk ℂ (X b) E v₂) :=
  TensorProduct.ext' fun x₁ x₂ => by
    simp [uprod, liftTH, liftTR, liftT]

/-- **`∑_{i ≠ j} h(i) k(j) = (∑ h ∑ k)^e - ∑ (h k)^e`**, for tensor operators coupled by `K`. -/
theorem twoBodyT_pair (n : ℕ) (K : Decomp ((τ a).tprod (τ b)) τ Sab) (s : Sab e) (h : TOp τ a ρ ρ)
    (k : TOp τ b ρ ρ) (v : X e) (w : ⋀[ℂ]^(n + 2) E) :
    twoBodyT n (pairT K e s h k) (v ⊗ₜ w)
      = (cprod K e s (oneBodyTH hg (n + 1) h) (oneBodyTH hg (n + 1) k)).1 (v ⊗ₜ w)
        - oneBodyT (n + 1) (cprod K e s h k) (v ⊗ₜ w) := by
  have key : twoBodyU n (uprod (liftTH h ρ) (liftTR k ρ))
      = uprod (oneBodyTH hg (n + 1) h) (oneBodyTH hg (n + 1) k) - oneBodyU (n + 1) (uprod h k) :=
    TensorProduct.ext_threefold fun v₁ v₂ w => by
      rw [LinearMap.sub_apply, twoBodyU_tmul, oneBodyU_tmul, uprod_pair, twoBody_det]
      congr 1
      change _ = oneBodyT (n + 1) h (v₁ ⊗ₜ oneBodyT (n + 1) k (v₂ ⊗ₜ w))
      rw [oneBodyT_eq, oneBodyT_eq, oneBodyU_tmul, oneBodyU_tmul]
  have e1 : twoBodyT n (pairT K e s h k) (v ⊗ₜ w) = twoBodyU n (uprod (liftTH h ρ) (liftTR k ρ)) (K.b e s v ⊗ₜ w) := by
    rw [twoBodyT_eq, twoBodyU_tmul, twoBodyU_tmul]
    rfl
  have e2 : oneBodyT (n + 1) (cprod K e s h k) (v ⊗ₜ w) = oneBodyU (n + 1) (uprod h k) (K.b e s v ⊗ₜ w) := by
    rw [oneBodyT_eq, oneBodyU_tmul, oneBodyU_tmul]
    rfl
  rw [e1, e2, key, LinearMap.sub_apply]
  rfl

end Pair

/-! ### Any convention -/

section Any

variable [DecidableEq C] (hτ : Distinct τ)
variable {R R₂ R' P : C → Type*}
variable [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]
variable [∀ x, Fintype (R₂ x)] [∀ x, DecidableEq (R₂ x)] [Fintype (Σ x, R₂ x)]
variable [∀ x, Fintype (R' x)] [∀ x, DecidableEq (R' x)] [Fintype (Σ x, R' x)]
variable [∀ x, Fintype (P x)] [∀ x, DecidableEq (P x)] [Fintype (Σ x, P x)]
variable {S : C → C → Type*} [∀ x y, Fintype (S x y)] [∀ x y, DecidableEq (S x y)] [∀ x, Fintype (Σ y, S x y)]

/-- `1 ⊗ f` in the right trees: only `x = x'`, and `rmat f` carried through the outer coupling. -/
theorem rmat_lTensor (D : Decomp ω τ R) (D' : Decomp ω' τ R') (B : ∀ x, Decomp (ν.tprod (τ x)) τ (S x))
    (f : Hom ω ω') (y x : C) (r : R' x) (s : R x) (t t' : S x y) (v : X y) :
    (rmat (D.rtree hτ B) (D'.rtree hτ B) ⟨f.1.lTensor V, comm_lTensor ν f.2⟩ y ⟨x, r, t'⟩ ⟨x, s, t⟩).1 v
      = (B x).a y t' ((rmat D D' f x r s).1.lTensor V ((B x).b y t v)) := by
  change (B x).a y t' ((D'.a x r).lTensor V (f.1.lTensor V ((D.b x s).lTensor V ((B x).b y t v)))) = _
  rw [← LinearMap.lTensor_comp_apply, ← LinearMap.lTensor_comp_apply]
  rfl

theorem rmat_lTensor_zero (D : Decomp ω τ R) (D' : Decomp ω' τ R') (B : ∀ x, Decomp (ν.tprod (τ x)) τ (S x))
    (f : Hom ω ω') (y : C) {x x' : C} (h : x ≠ x') (r : R' x') (s : R x) (t : S x y) (t' : S x' y) :
    rmat (D.rtree hτ B) (D'.rtree hτ B) ⟨f.1.lTensor V, comm_lTensor ν f.2⟩ y ⟨x', r, t'⟩ ⟨x, s, t⟩ = 0 := by
  refine Subtype.ext (LinearMap.ext fun v => ?_)
  change (B x').a y t' ((D'.a x' r).lTensor V (f.1.lTensor V ((D.b x s).lTensor V ((B x).b y t v)))) = 0
  rw [← LinearMap.lTensor_comp_apply, ← LinearMap.lTensor_comp_apply, LinearMap.comp_assoc,
    cross_zero hτ D D' f h r s]
  simp

/-- **One-electron tensor operators in any convention**: cfp of `create`, the matrix of `t ⊗ 1` between the parent
trees, and the cfp of `split` carried through the coupling of the operator. -/
theorem oneBodyT_any (t : TOp τ k ρ ρ) {n : ℕ} (D : Decomp (extCor hg ρ (n + 1)) τ R)
    (D₂ : Decomp (extCor hg ρ (n + 1)) τ R₂) (B : ∀ x, Decomp ((τ k).tprod (τ x)) τ (S x))
    (K : Decomp (ρ.tprod (extCor hg ρ n)) τ P) (y : C) :
    rmat (D.rtree hτ B) D₂ (oneBodyTH hg n t) y = rmat K D₂ ⟨create E n, comm_create n⟩ y *
      (rmat (K.rtree hτ B) K (liftTH t (extCor hg ρ n)) y *
        rmat (D.rtree hτ B) (K.rtree hτ B) ⟨(split E n).lTensor (X k), comm_lTensor (τ k) (comm_split n)⟩ y) := by
  rw [oneBodyTH, rmat_comp hτ (D.rtree hτ B) K D₂, rmat_comp hτ (D.rtree hτ B) (K.rtree hτ B) K]

/-- The last factor of `oneBodyT_any`: the cfp `rmat D K split` in the channel `x` of the ket. -/
theorem oneBodyT_split {n : ℕ} (D : Decomp (extCor hg ρ (n + 1)) τ R)
    (B : ∀ x, Decomp ((τ k).tprod (τ x)) τ (S x)) (K : Decomp (ρ.tprod (extCor hg ρ n)) τ P)
    (y x : C) (p : P x) (s : R x) (t t' : S x y) (v : X y) :
    (rmat (D.rtree hτ B) (K.rtree hτ B) ⟨(split E n).lTensor (X k), comm_lTensor (τ k) (comm_split n)⟩ y
      ⟨x, p, t'⟩ ⟨x, s, t⟩).1 v
      = (B x).a y t' ((rmat D K ⟨split E n, comm_split n⟩ x p s).1.lTensor (X k) ((B x).b y t v)) :=
  rmat_lTensor hτ D K B ⟨split E n, comm_split n⟩ y x p s t t' v

/-- **Two-electron tensor operators in any convention.** -/
theorem twoBodyT_any (g : TOp τ k (ρ.tprod ρ) (ρ.tprod ρ)) {n : ℕ} (D : Decomp (extCor hg ρ (n + 2)) τ R)
    (D₂ : Decomp (extCor hg ρ (n + 2)) τ R₂) (B : ∀ x, Decomp ((τ k).tprod (τ x)) τ (S x))
    (K : Decomp ((ρ.tprod ρ).tprod (extCor hg ρ n)) τ P) (y : C) :
    rmat (D.rtree hτ B) D₂ (twoBodyTH hg n g) y = rmat K D₂ ⟨create₂ E n, comm_create₂ n⟩ y *
      (rmat (K.rtree hτ B) K (liftTH g (extCor hg ρ n)) y *
        rmat (D.rtree hτ B) (K.rtree hτ B) ⟨(split₂ E n).lTensor (X k), comm_lTensor (τ k) (comm_split₂ n)⟩ y) := by
  rw [twoBodyTH, rmat_comp hτ (D.rtree hτ B) K D₂, rmat_comp hτ (D.rtree hτ B) (K.rtree hτ B) K]

end Any

end Corep
