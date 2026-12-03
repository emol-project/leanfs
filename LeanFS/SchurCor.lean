import LeanFS.HoweSchur

/-!
# From `SchurGauge` back to `Cor` (stage 210)

`HoweSchur` (stage 206) turned a convention of linear `Cor`s into a `SchurGauge.Decomp` (`Decomp.toSchur`). This file
gives the way back, so that the linear side (`SchurGauge`, `SixJExist`, `Unitary`) and the side with time reversal
(`Cor`) are one theory for groups without antilinear elements:

* **`Decomp.ofSchur`** : a `SchurGauge.Decomp` of the `Representation`s `ω.toRep`, `τ.toRep` as a `Decomp` of the
  `Cor`s; **`Decomp.schurEquiv`** : `Decomp.toSchur` and `Decomp.ofSchur` are inverse, `Decomp ω τ R ≃
  SchurGauge.Decomp (ω.toRep) (τ.toRep) R`.
* `Representation.toCor` : a `Representation` as a `Cor` with no antilinear element; `toCor_toRep`,
  `Cor.toRep_toCor` : the two ways are inverse; `IntertwiningMap.toComm`.
* `SchurGauge.Decomp.toCor` : a `SchurGauge.Decomp` of `Representation`s as a `Decomp` of their `Cor`s.
* **`exists_decomp_of_finite`** : for a finite group acting linearly (Maschke), **conventions of `Cor`s exist** as
  soon as every simple submodule is isomorphic to a channel (`SchurGauge.exists_decomp`).
-/

open Representation

namespace Corep

section Back

variable {G : Type*} [Group G] {anti : G → Bool}
variable {W : Type*} [AddCommGroup W] [Module ℂ W] {C : Type*} [Fintype C] {X : C → Type*}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {ω : Cor anti W} {τ : ∀ x, Cor anti (X x)}
variable {R : C → Type*} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]

/-- An intertwiner of the `Representation`s of linear `Cor`s commutes with the `Cor`s. -/
lemma comm_of_int {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F] {ρ : Cor anti E}
    {σ : Cor anti F} (hlin : ∀ g, anti g = false) (f : IntertwiningMap (ρ.toRep hlin) (σ.toRep hlin)) :
    Comm ρ σ f.toLinearMap := fun g v => LinearMap.congr_fun (f.isIntertwining' g) v

/-- **A `SchurGauge.Decomp` of linear `Cor`s as a convention `Decomp`**. -/
noncomputable def Decomp.ofSchur (hlin : ∀ g, anti g = false)
    (D : SchurGauge.Decomp (ω.toRep hlin) (fun x => (τ x).toRep hlin) R) : Decomp ω τ R where
  a x r := (D.a x r).toLinearMap
  b x r := (D.b x r).toLinearMap
  ha x r := comm_of_int hlin (D.a x r)
  hb x r := comm_of_int hlin (D.b x r)
  complete w := by
    convert (Fintype.sum_sigma (fun i : Σ x, R x => D.b i.1 i.2 (D.a i.1 i.2 w))).trans (D.complete w)
  orth := D.orth

lemma Decomp.ofSchur_a (hlin : ∀ g, anti g = false)
    (D : SchurGauge.Decomp (ω.toRep hlin) (fun x => (τ x).toRep hlin) R) (x : C) (r : R x) (w : W) :
    (Decomp.ofSchur hlin D).a x r w = D.a x r w := rfl

lemma Decomp.ofSchur_b (hlin : ∀ g, anti g = false)
    (D : SchurGauge.Decomp (ω.toRep hlin) (fun x => (τ x).toRep hlin) R) (x : C) (r : R x) (u : X x) :
    (Decomp.ofSchur hlin D).b x r u = D.b x r u := rfl

lemma Decomp.toSchur_ofSchur (hlin : ∀ g, anti g = false)
    (D : SchurGauge.Decomp (ω.toRep hlin) (fun x => (τ x).toRep hlin) R) :
    (Decomp.ofSchur hlin D).toSchur hlin = D := rfl

lemma Decomp.ofSchur_toSchur (hlin : ∀ g, anti g = false) (D : Decomp ω τ R) :
    Decomp.ofSchur hlin (D.toSchur hlin) = D := rfl

/-- **The conventions of linear `Cor`s are the `SchurGauge.Decomp`s of their `Representation`s.** -/
noncomputable def Decomp.schurEquiv (hlin : ∀ g, anti g = false) :
    Decomp ω τ R ≃ SchurGauge.Decomp (ω.toRep hlin) (fun x => (τ x).toRep hlin) R where
  toFun D := D.toSchur hlin
  invFun D := Decomp.ofSchur hlin D
  left_inv D := Decomp.ofSchur_toSchur hlin D
  right_inv D := Decomp.toSchur_ofSchur hlin D

end Back

section Rep

variable {G : Type*} [Group G] {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

/-- **A `Representation` as a `Cor` with no antilinear element.** -/
noncomputable def _root_.Representation.toCor (σ : Representation ℂ G E) : Cor (fun _ : G => false) E where
  op :=
    { toFun := fun g => (σ g).restrictScalars ℝ
      map_one' := by ext v; simp
      map_mul' := fun g h => by ext v; simp }
  semilinear g c v := by simp

lemma toCor_op (σ : Representation ℂ G E) (g : G) (v : E) : σ.toCor.op g v = σ g v := rfl

lemma toCor_toRep (σ : Representation ℂ G E) : σ.toCor.toRep (fun _ => rfl) = σ := rfl

lemma Cor.toRep_toCor (ρ : Cor (fun _ : G => false) E) : (ρ.toRep fun _ => rfl).toCor = ρ := rfl

/-- An intertwiner commutes with the `Cor`s. -/
lemma _root_.Representation.IntertwiningMap.toComm {σ : Representation ℂ G E} {σ' : Representation ℂ G F}
    (f : IntertwiningMap σ σ') : Comm σ.toCor σ'.toCor f.toLinearMap := fun g v => LinearMap.congr_fun (f.isIntertwining' g) v

variable {W : Type*} [AddCommGroup W] [Module ℂ W] {C : Type*} [Fintype C] {X : C → Type*}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)]
variable {R : C → Type*} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]

/-- **A `SchurGauge.Decomp` of `Representation`s as a `Decomp` of their `Cor`s.** -/
noncomputable def _root_.SchurGauge.Decomp.toCor {ρ : Representation ℂ G W} {τ : ∀ x, Representation ℂ G (X x)}
    (D : SchurGauge.Decomp ρ τ R) : Decomp ρ.toCor (fun x => (τ x).toCor) R :=
  Decomp.ofSchur (ω := ρ.toCor) (τ := fun x => (τ x).toCor) (fun _ => rfl) D

/-- **Conventions of `Cor`s exist for a finite group acting linearly** (Maschke) when every simple submodule is
isomorphic to a channel. -/
theorem exists_decomp_of_finite [Finite G] [DecidableEq C] [FiniteDimensional ℂ W] {anti : G → Bool}
    (hlin : ∀ g, anti g = false) {ω : Cor anti W} {τ : ∀ x, Cor anti (X x)}
    (hall : ∀ m : Submodule (MonoidAlgebra ℂ G) (ω.toRep hlin).asModule, IsSimpleModule (MonoidAlgebra ℂ G) m →
      ∃ x, Nonempty (m ≃ₗ[(MonoidAlgebra ℂ G)] ((τ x).toRep hlin).asModule)) :
    ∃ (n : ℕ) (cls : Fin n → C), Nonempty (Decomp ω τ fun x => {i : Fin n // cls i = x}) := by
  have : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  obtain ⟨n, cls, ⟨D⟩⟩ := SchurGauge.exists_decomp hall
  exact ⟨n, cls, ⟨Decomp.ofSchur hlin D⟩⟩

end Rep

end Corep
