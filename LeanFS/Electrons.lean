import LeanFS.Covariance
import LeanFS.ThreeJm
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin

/-!
# `n` electrons with time reversal

* `extCor` : the corepresentation on `⋀ⁿ E` (Slater determinants), linear and antilinear elements.
* `create : E ⊗ ⋀ⁿ → ⋀ⁿ⁺¹` and `split : ⋀ⁿ⁺¹ → E ⊗ ⋀ⁿ` are intertwiners, `create ∘ split = n + 1`.
* `oneBody h`, `twoBody g` : defined from them; on determinants they are the usual operators
  (`oneBody_det`, `twoBody_det`).
* `oneBody_any`, `twoBody_any` : **their matrix by fractional parentage, in any convention for every
  space that occurs, is the gauge transform of the reference matrix.**
* `exists_ext` : complete sets of `n`-electron couplings exist for every `n`, if they exist for pairs.
-/

open TensorProduct ComplexConjugate exteriorPower

namespace Corep

variable {G : Type*} [Group G] {anti : G → Bool}
variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-! ### The corepresentation -/

/-- A space with conjugated scalars (if `b`). -/
def Tw (_b : Bool) (M : Type*) : Type _ := M
instance (b : Bool) (M : Type*) [AddCommGroup M] : AddCommGroup (Tw b M) := inferInstanceAs (AddCommGroup M)
instance (b : Bool) (M : Type*) [AddCommGroup M] [Module ℂ M] : Module ℂ (Tw b M) :=
  Module.compHom M (cj b)

/-- A corepresentation from its action. -/
def Cor.ofAct (φ : G → E →+ E) (h1 : ∀ v, φ 1 v = v) (hm : ∀ g h v, φ (g * h) v = φ g (φ h v))
    (hs : ∀ g (c : ℂ) v, φ g (c • v) = cj (anti g) c • φ g v) : Cor anti E where
  op :=
    { toFun := fun g =>
        { toFun := φ g
          map_add' := map_add _
          map_smul' := fun r v => by
            have := hs g (r : ℂ) v
            rw [cj_real] at this
            exact this }
      map_one' := LinearMap.ext h1
      map_mul' := fun g h => LinearMap.ext (hm g h) }
  semilinear g c v := by
    rw [← cj_eq]
    exact hs g c v

lemma op_cj (ρ : Cor anti E) (g : G) (c : ℂ) (v : E) : ρ.op g (c • v) = cj (anti g) c • ρ.op g v := by
  rw [ρ.semilinear, cj_eq]

/-- A determinant of transformed orbitals, as a function of the orbitals. -/
noncomputable def detMap (ρ : Cor anti E) (n : ℕ) (g : G) : E [⋀^Fin n]→ₗ[ℂ] Tw (anti g) (⋀[ℂ]^n E) where
  toFun v := ιMulti ℂ n fun i => ρ.op g (v i)
  map_update_add' v i x y := by
    have e : ∀ z, (fun j => ρ.op g (Function.update v i z j))
        = Function.update (fun j => ρ.op g (v j)) i (ρ.op g z) := fun z =>
      Function.comp_update (ρ.op g) v i z
    rw [e, e, e, map_add]
    exact (ιMulti ℂ n).map_update_add _ i _ _
  map_update_smul' v i c x := by
    have e : ∀ z, (fun j => ρ.op g (Function.update v i z j))
        = Function.update (fun j => ρ.op g (v j)) i (ρ.op g z) := fun z =>
      Function.comp_update (ρ.op g) v i z
    rw [e, e, op_cj]
    exact (ιMulti ℂ n).map_update_smul _ i _ _
  map_eq_zero_of_eq' v i j h hij :=
    (ιMulti ℂ n).map_eq_zero_of_eq _ (congrArg (ρ.op g) h) hij

noncomputable def extAct (ρ : Cor anti E) (n : ℕ) (g : G) : ⋀[ℂ]^n E →+ ⋀[ℂ]^n E :=
  (alternatingMapLinearEquiv (detMap ρ n g)).toAddMonoidHom

lemma extAct_det (ρ : Cor anti E) (n : ℕ) (g : G) (v : Fin n → E) :
    extAct ρ n g (ιMulti ℂ n v) = ιMulti ℂ n fun i => ρ.op g (v i) :=
  alternatingMapLinearEquiv_apply_ιMulti (detMap ρ n g) v

lemma extAct_smul (ρ : Cor anti E) (n : ℕ) (g : G) (c : ℂ) (w : ⋀[ℂ]^n E) :
    extAct ρ n g (c • w) = cj (anti g) c • extAct ρ n g w :=
  map_smul (alternatingMapLinearEquiv (detMap ρ n g)) c w

/-- Determinants suffice. -/
lemma det_induction {n : ℕ} {P : ⋀[ℂ]^n E → Prop} (hd : ∀ v, P (ιMulti ℂ n v))
    (ha : ∀ x y, P x → P y → P (x + y)) (hs : ∀ (c : ℂ) x, P x → P (c • x)) (w : ⋀[ℂ]^n E) : P w := by
  have hw : w ∈ Submodule.span ℂ (Set.range (ιMulti ℂ n)) := by
    rw [ιMulti_span]; exact Submodule.mem_top
  induction hw using Submodule.span_induction with
  | mem x hx => obtain ⟨v, rfl⟩ := hx; exact hd v
  | zero => have := hs 0 (ιMulti ℂ n 0) (hd 0); rwa [zero_smul] at this
  | add x y _ _ hx hy => exact ha x y hx hy
  | smul c x _ hx => exact hs c x hx

/-- **`n` electrons.** -/
noncomputable def extCor (hg : IsGrading anti) (ρ : Cor anti E) (n : ℕ) : Cor anti (⋀[ℂ]^n E) :=
  Cor.ofAct (extAct ρ n)
    (det_induction (P := fun w => extAct ρ n 1 w = w)
      (fun v => by rw [extAct_det, map_one]; rfl)
      (fun x y hx hy => by rw [map_add, hx, hy])
      (fun c x hx => by rw [extAct_smul, hx, hg.one]; rfl))
    (fun g h => det_induction (P := fun w => extAct ρ n (g * h) w = extAct ρ n g (extAct ρ n h w))
      (fun v => by rw [extAct_det, extAct_det, extAct_det, map_mul]; rfl)
      (fun x y hx hy => by rw [map_add, hx, hy, map_add, map_add])
      (fun c x hx => by rw [extAct_smul, hx, extAct_smul, extAct_smul, cj_cj, hg]))
    (extAct_smul ρ n)

variable {hg : IsGrading anti} {ρ : Cor anti E}

lemma ext_det (n : ℕ) (g : G) (v : Fin n → E) :
    (extCor hg ρ n).op g (ιMulti ℂ n v) = ιMulti ℂ n fun i => ρ.op g (v i) := extAct_det ρ n g v

/-- Intertwining may be checked on determinants. -/
lemma comm_of_det {n : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W] {ω : Cor anti W}
    {f : ⋀[ℂ]^n E →ₗ[ℂ] W}
    (h : ∀ g v, f ((extCor hg ρ n).op g (ιMulti ℂ n v)) = ω.op g (f (ιMulti ℂ n v))) :
    Comm (extCor hg ρ n) ω f := fun g =>
  det_induction (P := fun w => f ((extCor hg ρ n).op g w) = ω.op g (f w)) (h g)
    (fun x y hx hy => by rw [map_add, map_add, hx, hy, map_add, map_add])
    (fun c x hx => by rw [op_cj, map_smul, hx, map_smul, op_cj])

/-! ### Creation and fractional parentage -/

/-- `v ⊗ w ↦ v ∧ w`. -/
noncomputable def create (E : Type*) [AddCommGroup E] [Module ℂ E] (n : ℕ) :
    E ⊗[ℂ] ⋀[ℂ]^n E →ₗ[ℂ] ⋀[ℂ]^(n + 1) E :=
  TensorProduct.lift (alternatingMapLinearEquiv.toLinearMap ∘ₗ (ιMulti ℂ (n + 1)).curryLeft)

lemma create_det (n : ℕ) (x : E) (v : Fin n → E) :
    create E n (x ⊗ₜ ιMulti ℂ n v) = ιMulti ℂ (n + 1) (Matrix.vecCons x v) :=
  alternatingMapLinearEquiv_apply_ιMulti _ v

/-- `v₀ ∧ … ∧ vₙ ↦ ∑ (-1)^i vᵢ ⊗ (the others)`. -/
noncomputable def split (E : Type*) [AddCommGroup E] [Module ℂ E] (n : ℕ) :
    ⋀[ℂ]^(n + 1) E →ₗ[ℂ] E ⊗[ℂ] ⋀[ℂ]^n E :=
  alternatingMapLinearEquiv (AlternatingMap.alternatizeUncurryFin
    { toFun := fun x => (TensorProduct.mk ℂ E (⋀[ℂ]^n E) x).compAlternatingMap (ιMulti ℂ n)
      map_add' := fun _ _ => AlternatingMap.ext fun _ => TensorProduct.add_tmul _ _ _
      map_smul' := fun _ _ => AlternatingMap.ext fun _ => rfl })

lemma split_det (n : ℕ) (v : Fin (n + 1) → E) : split E n (ιMulti ℂ (n + 1) v)
    = ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • (v i ⊗ₜ[ℂ] ιMulti ℂ n (i.removeNth v)) := by
  rw [split, alternatingMapLinearEquiv_apply_ιMulti, AlternatingMap.alternatizeUncurryFin_apply]
  rfl

lemma create_insert (n : ℕ) (i : Fin (n + 1)) (x : E) (v : Fin n → E) :
    (-1 : ℤ) ^ (i : ℕ) • create E n (x ⊗ₜ ιMulti ℂ n v)
      = ιMulti ℂ (n + 1) (i.insertNth x v) := by
  rw [create_det]
  exact ((ιMulti ℂ (n + 1)).map_insertNth i x v).symm

lemma comm_create (n : ℕ) : Comm (ρ.tprod (extCor hg ρ n)) (extCor hg ρ (n + 1)) (create E n) :=
  comm_of_tmul fun g x w => det_induction
    (P := fun w => create E n (ρ.op g x ⊗ₜ (extCor hg ρ n).op g w)
      = (extCor hg ρ (n + 1)).op g (create E n (x ⊗ₜ w)))
    (fun v => by
      rw [ext_det, create_det, create_det, ext_det]
      congr 1
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl)
    (fun a b ha hb => by
      rw [map_add, TensorProduct.tmul_add, map_add, ha, hb, TensorProduct.tmul_add, map_add, map_add])
    (fun c a ha => by
      rw [op_cj, TensorProduct.tmul_smul, map_smul, ha, TensorProduct.tmul_smul, map_smul, op_cj]) w

lemma comm_split (n : ℕ) : Comm (extCor hg ρ (n + 1)) (ρ.tprod (extCor hg ρ n)) (split E n) :=
  comm_of_det fun g v => by
    rw [ext_det, split_det, split_det, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, tprod_tmul, ext_det]
    rfl

/-- `create ∘ split = n + 1`. -/
theorem create_split (n : ℕ) (w : ⋀[ℂ]^(n + 1) E) : create E n (split E n w) = ((n : ℂ) + 1) • w :=
  det_induction (P := fun w => create E n (split E n w) = ((n : ℂ) + 1) • w)
    (fun v => by
      rw [split_det, map_sum]
      simp only [map_zsmul, create_insert, Fin.insertNth_self_removeNth]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
      push_cast; rfl)
    (fun x y hx hy => by rw [map_add, map_add, hx, hy, smul_add])
    (fun c x hx => by rw [map_smul, map_smul, hx, smul_comm]) w

/-! ### One- and two-body operators -/

/-- `∑ h(i)` on `n + 1` electrons. -/
noncomputable def oneBody (n : ℕ) (h : E →ₗ[ℂ] E) : ⋀[ℂ]^(n + 1) E →ₗ[ℂ] ⋀[ℂ]^(n + 1) E :=
  create E n ∘ₗ h.rTensor _ ∘ₗ split E n

/-- **The reference**: one orbital after the other is replaced. -/
theorem oneBody_det (n : ℕ) (h : E →ₗ[ℂ] E) (v : Fin (n + 1) → E) :
    oneBody n h (ιMulti ℂ (n + 1) v)
      = ∑ i, ιMulti ℂ (n + 1) (Function.update v i (h (v i))) := by
  rw [oneBody, LinearMap.comp_apply, LinearMap.comp_apply, split_det, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, map_zsmul, LinearMap.rTensor_tmul, create_insert, Fin.insertNth_removeNth]

/-- Two electrons are split off, in order. -/
noncomputable def split₂ (E : Type*) [AddCommGroup E] [Module ℂ E] (n : ℕ) :
    ⋀[ℂ]^(n + 2) E →ₗ[ℂ] (E ⊗[ℂ] E) ⊗[ℂ] ⋀[ℂ]^n E :=
  (TensorProduct.assoc ℂ E E (⋀[ℂ]^n E)).symm.toLinearMap ∘ₗ (split E n).lTensor E ∘ₗ split E (n + 1)

noncomputable def create₂ (E : Type*) [AddCommGroup E] [Module ℂ E] (n : ℕ) :
    (E ⊗[ℂ] E) ⊗[ℂ] ⋀[ℂ]^n E →ₗ[ℂ] ⋀[ℂ]^(n + 2) E :=
  create E (n + 1) ∘ₗ (create E n).lTensor E ∘ₗ (TensorProduct.assoc ℂ E E (⋀[ℂ]^n E)).toLinearMap

/-- `∑_{i ≠ j} g(i,j)` on `n + 2` electrons: the sum is over **ordered** pairs, so each pair of electrons occurs
twice, as `g(i,j)` and as `g(j,i)` (`twoBody_det`). For a physical interaction `V = ∑_{i<j} v(i,j)` with `v`
symmetric in the two electrons, `V = twoBody n g` with `g = v / 2`; `twoBody n v` is `2 V`. This holds for every
theorem on two-body operators below (`two_body_element`, `coulomb_shell`, `coulomb_jj`, `coulomb_two_shell`, …). -/
noncomputable def twoBody (n : ℕ) (g : E ⊗[ℂ] E →ₗ[ℂ] E ⊗[ℂ] E) :
    ⋀[ℂ]^(n + 2) E →ₗ[ℂ] ⋀[ℂ]^(n + 2) E :=
  create₂ E n ∘ₗ g.rTensor _ ∘ₗ split₂ E n

lemma comm_split₂ (n : ℕ) :
    Comm (extCor hg ρ (n + 2)) ((ρ.tprod ρ).tprod (extCor hg ρ n)) (split₂ E n) :=
  Comm.comp (Comm.symm (comm_assoc ρ ρ (extCor hg ρ n)))
    (Comm.comp (comm_lTensor ρ (comm_split n)) (comm_split (n + 1)))

lemma comm_create₂ (n : ℕ) :
    Comm ((ρ.tprod ρ).tprod (extCor hg ρ n)) (extCor hg ρ (n + 2)) (create₂ E n) :=
  Comm.comp (comm_create (n + 1))
    (Comm.comp (comm_lTensor ρ (comm_create n)) (comm_assoc ρ ρ (extCor hg ρ n)))

/-- For `g = h ⊗ k`. -/
lemma twoBody_prod (n : ℕ) (h k : E →ₗ[ℂ] E) (w : ⋀[ℂ]^(n + 2) E) :
    twoBody n (TensorProduct.map h k) w
      = create E (n + 1) (TensorProduct.map h (oneBody n k) (split E (n + 1) w)) := by
  have e : ∀ t : E ⊗[ℂ] ⋀[ℂ]^(n + 1) E, (create E n).lTensor E (TensorProduct.assoc ℂ E E (⋀[ℂ]^n E)
      ((TensorProduct.map h k).rTensor _ ((TensorProduct.assoc ℂ E E (⋀[ℂ]^n E)).symm
        ((split E n).lTensor E t)))) = TensorProduct.map h (oneBody n k) t := fun t => by
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x w =>
      rw [LinearMap.lTensor_tmul, TensorProduct.map_tmul, oneBody, LinearMap.comp_apply,
        LinearMap.comp_apply]
      generalize split E n w = u
      induction u using TensorProduct.inductionOn with
      | add a b ha hb => simp only [map_add, TensorProduct.tmul_add, ha, hb]
      | tmul a b => rfl
  exact congrArg _ (e _)

/-- **The reference** for `g = h ⊗ k`: `∑_{i ≠ j} h(i) k(j) = (∑ h)(∑ k) - ∑ h k`. Products span all `g`. -/
theorem twoBody_det (n : ℕ) (h k : E →ₗ[ℂ] E) (w : ⋀[ℂ]^(n + 2) E) :
    twoBody n (TensorProduct.map h k) w
      = oneBody (n + 1) h (oneBody (n + 1) k w) - oneBody (n + 1) (h ∘ₗ k) w := by
  rw [eq_sub_iff_add_eq, twoBody_prod]
  refine det_induction (P := fun w => create E (n + 1) (TensorProduct.map h (oneBody n k)
    (split E (n + 1) w)) + oneBody (n + 1) (h ∘ₗ k) w = oneBody (n + 1) h (oneBody (n + 1) k w))
    (fun v => ?_) (fun x y hx hy => ?_) (fun c x hx => ?_) w
  · rw [split_det, map_sum, map_sum, oneBody_det, oneBody_det, map_sum]
    simp only [oneBody_det]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_succAbove _ i, Function.update_self, Function.update_idem]
    refine (add_comm _ _).trans (congrArg₂ _ rfl ?_)
    rw [map_zsmul, map_zsmul, TensorProduct.map_tmul, oneBody_det, TensorProduct.tmul_sum, map_sum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [create_insert, Function.update_of_ne (Fin.ne_succAbove i j)]
    congr 1
    funext m
    refine Fin.succAboveCases i ?_ (fun m => ?_) m
    · simp
    · rw [Fin.insertNth_apply_succAbove, Function.update_of_ne (Fin.succAbove_ne i m)]
      by_cases hm : m = j
      · subst hm; simp [Fin.removeNth]
      · rw [Function.update_of_ne hm,
          Function.update_of_ne fun q => hm (Fin.succAbove_right_injective q)]
        rfl
  · simp only [map_add, ← hx, ← hy]; abel
  · simp only [map_smul, ← hx, smul_add]

/-! ### Any convention -/

section Any

variable {C : Type*}
variable {X : C → Type*} [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)]
variable {τ : ∀ x, Cor anti (X x)}
variable {R R₂ P : C → Type*}
variable [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]
variable [∀ x, Fintype (R₂ x)] [∀ x, DecidableEq (R₂ x)] [Fintype (Σ x, R₂ x)]
variable [∀ x, Fintype (P x)] [∀ x, DecidableEq (P x)] [Fintype (Σ x, P x)]

/-- The operators as intertwiners. -/
noncomputable def oneBodyH (hg : IsGrading anti) (ρ : Cor anti E) (n : ℕ) (h : Hom ρ ρ) :
    Hom (extCor hg ρ (n + 1)) (extCor hg ρ (n + 1)) :=
  Hom.comp ⟨create E n, comm_create n⟩ (Hom.comp ⟨_, comm_rTensor (extCor hg ρ n) h.2⟩
    ⟨split E n, comm_split n⟩)

noncomputable def twoBodyH (hg : IsGrading anti) (ρ : Cor anti E) (n : ℕ)
    (g : Hom (ρ.tprod ρ) (ρ.tprod ρ)) : Hom (extCor hg ρ (n + 2)) (extCor hg ρ (n + 2)) :=
  Hom.comp ⟨create₂ E n, comm_create₂ n⟩ (Hom.comp ⟨_, comm_rTensor (extCor hg ρ n) g.2⟩
    ⟨split₂ E n, comm_split₂ n⟩)

/-- **One-body operators in any convention** `D₂` (states) and `K` (parents): the matrix built with
fractional parentage is the gauge transform of the matrix of the reference in `D`. -/
theorem oneBody_any (hτ : Distinct τ) {n : ℕ} (h : Hom ρ ρ) (D : Decomp (extCor hg ρ (n + 1)) τ R)
    (D₂ : Decomp (extCor hg ρ (n + 1)) τ R₂) (K : Decomp (ρ.tprod (extCor hg ρ n)) τ P) (x : C) :
    rmat K D₂ ⟨create E n, comm_create n⟩ x * (rmat K K ⟨_, comm_rTensor (extCor hg ρ n) h.2⟩ x *
        rmat D₂ K ⟨split E n, comm_split n⟩ x)
      = gaugeMat D D₂ x * rmat D D (oneBodyH hg ρ n h) x * gaugeMat D₂ D x := by
  rw [← rmat_covariant hτ, oneBodyH, rmat_comp hτ D₂ K D₂, rmat_comp hτ D₂ K K]

/-- **Two-body operators in any convention.** -/
theorem twoBody_any (hτ : Distinct τ) {n : ℕ} (g : Hom (ρ.tprod ρ) (ρ.tprod ρ))
    (D : Decomp (extCor hg ρ (n + 2)) τ R) (D₂ : Decomp (extCor hg ρ (n + 2)) τ R₂)
    (K : Decomp ((ρ.tprod ρ).tprod (extCor hg ρ n)) τ P) (x : C) :
    rmat K D₂ ⟨create₂ E n, comm_create₂ n⟩ x * (rmat K K ⟨_, comm_rTensor (extCor hg ρ n) g.2⟩ x *
        rmat D₂ K ⟨split₂ E n, comm_split₂ n⟩ x)
      = gaugeMat D D₂ x * rmat D D (twoBodyH hg ρ n g) x * gaugeMat D₂ D x := by
  rw [← rmat_covariant hτ, twoBodyH, rmat_comp hτ D₂ K D₂, rmat_comp hτ D₂ K K]

/-- The coefficients of fractional parentage are complete: `(cfp)† (cfp) = n + 1` in any convention. -/
theorem cfp_norm (hτ : Distinct τ) {n : ℕ} (D : Decomp (extCor hg ρ (n + 1)) τ R)
    (K : Decomp (ρ.tprod (extCor hg ρ n)) τ P) (x : C) :
    rmat K D ⟨create E n, comm_create n⟩ x * rmat D K ⟨split E n, comm_split n⟩ x
      = ((n : ℝ) + 1) • 1 := by
  rw [← rmat_comp hτ, ← rmat_one D x, ← rmat_smul]
  congr 1
  refine Subtype.ext (LinearMap.ext fun w => (create_split n w).trans ?_)
  change _ = (((n : ℝ) + 1 : ℝ) : ℂ) • w
  push_cast; rfl

end Any

end Corep
