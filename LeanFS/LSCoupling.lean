import LeanFS.LS
import LeanFS.Pentagon

/-!
# The coupling of two `LS` terms

* `Decomp.prod` : couplings of two factors give couplings of the product.
* `coupLS` : the complete coupling of `(l,s)` and `(l',s')`, commuting with the rotations and `T`.
* `lab_unique` : every term occurs at most once; `coupLS_unique` : any other coupling is a real multiple.
-/

open TensorProduct

namespace Corep

variable {G : Type*} [Group G] {anti : G → Bool}
variable {C C' : Type*} {X : C → Type*} [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)]
variable {Y : C' → Type*} [∀ x, AddCommGroup (Y x)] [∀ x, Module ℂ (Y x)]
variable {τ : ∀ x, Cor anti (X x)} {υ : ∀ y, Cor anti (Y y)}
variable {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
variable {ω : Cor anti W} {ω' : Cor anti W'}
variable {R : C → Type*} {R' : C' → Type*}
variable [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]
variable [∀ x, Fintype (R' x)] [∀ x, DecidableEq (R' x)] [Fintype (Σ x, R' x)]

/-- Labels of a product. -/
def prodEquiv (R : C → Type*) (R' : C' → Type*) :
    (Σ x, R x) × (Σ y, R' y) ≃ Σ z : C × C', R z.1 × R' z.2 where
  toFun i := ⟨(i.1.1, i.2.1), i.1.2, i.2.2⟩
  invFun j := (⟨j.1.1, j.2.1⟩, ⟨j.1.2, j.2.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

instance prodFintype : Fintype (Σ z : C × C', R z.1 × R' z.2) := Fintype.ofEquiv _ (prodEquiv R R')

lemma comm_map {E F E' F' : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup E'] [Module ℂ E'] [AddCommGroup F'] [Module ℂ F'] {ρ : Cor anti E}
    {σ : Cor anti F} {ρ' : Cor anti E'} {σ' : Cor anti F'} {f : E →ₗ[ℂ] E'} {g : F →ₗ[ℂ] F'}
    (hf : Comm ρ ρ' f) (hg : Comm σ σ' g) :
    Comm (ρ.tprod σ) (ρ'.tprod σ') (TensorProduct.map f g) :=
  comm_of_tmul fun k v w => by rw [map_tmul, map_tmul, tprod_tmul, hf, hg]

/-- **The product of two complete sets of couplings.** -/
noncomputable def Decomp.prod (A : Decomp ω τ R) (B : Decomp ω' υ R') :
    Decomp (X := fun z : C × C' => X z.1 ⊗[ℂ] Y z.2) (ω.tprod ω')
      (fun z => (τ z.1).tprod (υ z.2)) (fun z => R z.1 × R' z.2) where
  a z i := TensorProduct.map (A.a z.1 i.1) (B.a z.2 i.2)
  b z i := TensorProduct.map (A.b z.1 i.1) (B.b z.2 i.2)
  ha z i := comm_map (A.ha _ _) (B.ha _ _)
  hb z i := comm_map (A.hb _ _) (B.hb _ _)
  complete t := by
    rw [← (prodEquiv R R').sum_comp, Fintype.sum_prod_type]
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, Finset.sum_add_distrib, hx, hy]
    | tmul v w =>
      conv_rhs => rw [← A.complete v, ← B.complete w, TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [TensorProduct.tmul_sum]; rfl
  orth z i j t := by
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]; split_ifs <;> simp
    | tmul v w =>
      rw [map_tmul, map_tmul, A.orth, B.orth]
      by_cases h1 : i.1 = j.1 <;> by_cases h2 : i.2 = j.2 <;> simp [h1, h2, Prod.ext_iff]

/-- The exchange of the two inner factors. -/
lemma comm_four {E F E' F' : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup E'] [Module ℂ E'] [AddCommGroup F'] [Module ℂ F'] (ρ : Cor anti E)
    (σ : Cor anti F) (ρ' : Cor anti E') (σ' : Cor anti F') :
    Comm ((ρ.tprod σ).tprod (ρ'.tprod σ')) ((ρ.tprod ρ').tprod (σ.tprod σ'))
      (TensorProduct.tensorTensorTensorComm ℂ E F E' F').toLinearMap := by
  refine comm_of_tmul fun g x y => ?_
  induction x using TensorProduct.inductionOn with
  | add x z hx hz => simp only [map_add, TensorProduct.add_tmul] at hx hz ⊢; rw [hx, hz]
  | tmul u v =>
    induction y using TensorProduct.inductionOn with
    | add x z hx hz => simp only [map_add, TensorProduct.tmul_add] at hx hz ⊢; rw [hx, hz]
    | tmul u' v' =>
      rw [tprod_tmul, tprod_tmul]
      change (ρ.op g u ⊗ₜ ρ'.op g u') ⊗ₜ (σ.op g v ⊗ₜ σ'.op g v')
        = ((ρ.tprod ρ').tprod (σ.tprod σ')).op g ((u ⊗ₜ u') ⊗ₜ (v ⊗ₜ v'))
      rw [tprod_tmul, tprod_tmul, tprod_tmul]

/-- Couplings of `E ⊗ E'` and `F ⊗ F'` give couplings of `(E ⊗ F) ⊗ (E' ⊗ F')`. -/
noncomputable def Decomp.four {E F E' F' : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F]
    [Module ℂ F] [AddCommGroup E'] [Module ℂ E'] [AddCommGroup F'] [Module ℂ F'] {ρ : Cor anti E}
    {σ : Cor anti F} {ρ' : Cor anti E'} {σ' : Cor anti F'} (A : Decomp (ρ.tprod ρ') τ R)
    (B : Decomp (σ.tprod σ') υ R') : Decomp (X := fun z : C × C' => X z.1 ⊗[ℂ] Y z.2)
      ((ρ.tprod σ).tprod (ρ'.tprod σ')) (fun z => (τ z.1).tprod (υ z.2)) (fun z => R z.1 × R' z.2) :=
  (A.prod B).pull (TensorProduct.tensorTensorTensorComm ℂ E F E' F') (comm_four ρ σ ρ' σ')

end Corep

namespace LS

open Corep
open Su2Corep (spin V coup Lab chan_inj)

/-- Couplings seen through a homomorphism of groups. -/
def pullD {G G' : Type*} [Group G] [Group G'] {a : G → Bool} {a' : G' → Bool} (f : G' →* G)
    (h : ∀ g, a (f g) = a' g) {C : Type*} {X : C → Type*} [∀ x, AddCommGroup (X x)]
    [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor a (X x)} {E F : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] {ρ : Cor a E} {σ : Cor a F} {R : C → Type*} [∀ x, Fintype (R x)]
    [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)] (D : Decomp (ρ.tprod σ) τ R) :
    Decomp ((pull f h ρ).tprod (pull f h σ)) (fun x => pull f h (τ x)) R :=
  have e : ∀ g, ((pull f h ρ).tprod (pull f h σ)).op g = (ρ.tprod σ).op (f g) := fun g =>
    tOp_ext fun v w => (tprod_tmul (pull f h ρ) (pull f h σ) g v w).trans
      (tprod_tmul ρ σ (f g) v w).symm
  { a := D.a
    b := D.b
    ha := fun x r g w => by rw [e]; exact D.ha x r (f g) w
    hb := fun x r g w => by rw [e]; exact D.hb x r (f g) w
    complete := D.complete
    orth := D.orth }

/-- Labels: at most one for each term. -/
abbrev LabLS (x y z : ℕ × ℕ) := Lab x.1 y.1 z.1 × Lab x.2 y.2 z.2

/-- **The coupling of two terms.** -/
noncomputable def coupLS (x y : ℕ × ℕ) : Decomp ((terms x).tprod (terms y)) terms (LabLS x y) :=
  Decomp.four (pullD πL (fun _ => rfl) (coup x.1 y.1)) (pullD πS (fun _ => rfl) (coup x.2 y.2))

/-- A product vector of a term. -/
noncomputable def tv (x : ℕ × ℕ) (u : V x.1) (v : V x.2) : T x := u ⊗ₜ[ℂ] v

/-- On products: `L` and `S` are coupled separately. -/
lemma coupLS_tmul (x y z : ℕ × ℕ) (p : LabLS x y z) (u : V x.1) (v : V x.2) (u' : V y.1) (v' : V y.2) :
    (coupLS x y).a z p (tv x u v ⊗ₜ tv y u' v')
      = tv z ((coup x.1 y.1).a z.1 p.1 (u ⊗ₜ u')) ((coup x.2 y.2).a z.2 p.2 (v ⊗ₜ v')) := rfl

lemma lab_unique {x y z : ℕ × ℕ} (p q : LabLS x y z) : p = q :=
  Prod.ext (Subtype.ext (chan_inj _ _ (p.1.2.trans q.1.2.symm)))
    (Subtype.ext (chan_inj _ _ (p.2.2.trans q.2.2.symm)))

/-- Any other coupling to the same term is a **real multiple**. -/
theorem coupLS_unique {x y z : ℕ × ℕ} (p : LabLS x y z)
    (f : T x ⊗[ℂ] T y →ₗ[ℂ] T z)
    (hf : Comm ((terms x).tprod (terms y)) (terms z) f) :
    ∃ c : ℝ, ∀ w, f w = (c : ℂ) • (coupLS x y).a z p w := by
  obtain ⟨c, hc⟩ := endo_real (l := z.1) (s := z.2) (Comm.comp hf ((coupLS x y).hb z p))
  refine ⟨c, fun w => ?_⟩
  rw [(coupLS x y).expand distinct z f hf w,
    Finset.sum_eq_single p (fun q _ h => absurd (lab_unique q p) h) (by simp)]
  exact hc _

end LS
