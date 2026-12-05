import LeanFS.OStarHole
import LeanFS.IStarHole
import LeanFS.IStarMult
import LeanFS.NineMult
import LeanFS.Pentagon

/-!
# `O*` and `I*` as systems of couplings (stage 252)

`MSys` needs a complete set of couplings for **every** pair of channels. Before this stage only some were built:
`U ⊗ x` for `O*` (`exK`, from `DUs`, `DUt`, `DUE`) and `G′ ⊗ x` for `I*` (`exKG`). The others follow by embedding:

* `Decomp.b_injective` : the maps `b` of a coupling are injective.
* **`exists_coup_of_emb`** : if `x` embeds in `u ⊗ w`, the couplings `u ⊗ z` exist for every `z` and the couplings
  `w ⊗ y` exist, then the couplings `x ⊗ y` exist (`x ⊗ y ⊂ u ⊗ (w ⊗ y)`, `Decomp.rtree`, `exists_sub`).
* `msysOf` : a system of couplings from existence for every pair (the labels chosen).
* `O*`: `A₁`, `A₂`, `E`, `T₁`, `T₂` lie in `U ⊗ U` (`DUs 3`), `E₁`, `E₂` in `U ⊗ T₁` (`DUs 2`): **`OStar.ex_coup`**,
  **`OStar.msysO`**.
* `I*`: `A`, `T₁`, `H`, `T₂`, `G` lie in `G′ ⊗ G′` (`DIs 3 3`), `E₁′`, `I′` in `G′ ⊗ T₁` (`DIs 3 2`), `E₂′` in
  `G′ ⊗ T₂` (`DGT`): **`IStar.ex_coup`**, **`IStar.msysI`**.

So every theorem on `MSys` (the recoupling numbers `κ_L`, `κ_W`, exchanges and 9-Γ as entries of gauge matrices,
`NineMult`) applies to `O*` and `I*`, with multiplicity. The numbers themselves are not computed here (numerically in
`tables/*_mult.json`).
-/

open TensorProduct

namespace Corep

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} [DecidableEq C] {X : C → Type*}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}

omit [DecidableEq C] in
lemma Decomp.b_injective {W : Type*} [AddCommGroup W] [Module ℂ W] {ω : Cor anti W} {R : C → Type*}
    [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)] (D : Decomp ω τ R) (x : C) (r : R x) :
    Function.Injective (D.b x r) := fun v w h => by
  simpa [D.orth] using congrArg (D.a x r) h

/-- **Couplings by embedding**: `x ⊂ u ⊗ w`, all `u ⊗ z` and all `w ⊗ y` give all `x ⊗ y`. -/
theorem exists_coup_of_emb [∀ x, FiniteDimensional ℂ (X x)] (hτ : Distinct τ) {u w x : C}
    {S : C → C → Type*} [∀ z y, Fintype (S z y)] [∀ z y, DecidableEq (S z y)] [∀ z, Fintype (Σ y, S z y)]
    (B : ∀ z, Decomp ((τ u).tprod (τ z)) τ (S z))
    (hw : ∀ y, ∃ (k : ℕ) (cls : Fin k → C), Nonempty (Decomp ((τ w).tprod (τ y)) τ (fun z => {i : Fin k // cls i = z})))
    (f : X x →ₗ[ℂ] X u ⊗[ℂ] X w) (hf : Comm (τ x) ((τ u).tprod (τ w)) f) (hi : Function.Injective f) (y : C) :
    ∃ (k : ℕ) (cls : Fin k → C), Nonempty (Decomp ((τ x).tprod (τ y)) τ (fun z => {i : Fin k // cls i = z})) := by
  obtain ⟨k, cls, ⟨A⟩⟩ := hw y
  exact exists_sub (A.rtree hτ B) hτ
    ((TensorProduct.assoc ℂ (X u) (X w) (X y)).toLinearMap ∘ₗ TensorProduct.map f LinearMap.id)
    (Comm.comp (comm_assoc (τ u) (τ w) (τ y)) (comm_map hf Comm.id))
    ((TensorProduct.assoc ℂ (X u) (X w) (X y)).injective.comp
      (TensorProduct.map_injective_of_flat_flat _ _ hi Function.injective_id))

variable [Fintype C]

/-- **A system of couplings** from existence for every pair of channels (the labels chosen). -/
noncomputable def msysOf (hτ : Distinct τ)
    (hreal : ∀ {x} {f : X x →ₗ[ℂ] X x}, Comm (τ x) (τ x) f → ∃ r : ℝ, ∀ v, f v = (r : ℂ) • v)
    (h : ∀ x y, ∃ (k : ℕ) (cls : Fin k → C),
      Nonempty (Decomp ((τ x).tprod (τ y)) τ (fun z => {i : Fin k // cls i = z}))) :
    MSys τ (fun x y z => {i : Fin (h x y).choose // (h x y).choose_spec.choose i = z}) where
  distinct := hτ
  real := hreal
  coup x y := (h x y).choose_spec.choose_spec.some

end Corep

namespace OStar

open Corep Su2Corep SpinRestrict

/-- The couplings `U ⊗ x` (chosen). -/
noncomputable def BU (x : Ch) : Decomp ((τO .u).tprod (τO x)) τO
    (fun y => {i : Fin (exK x).choose // (exK x).choose_spec.choose i = y}) :=
  (exK x).choose_spec.choose_spec.some

lemma lab_UU (x : Ch) (h : 0 < Fintype.card (LabUs 3 x)) : Nonempty (LabUs 3 x) := Fintype.card_pos_iff.mp h
lemma lab_UT1 (x : Ch) (h : 0 < Fintype.card (LabUs 2 x)) : Nonempty (LabUs 2 x) := Fintype.card_pos_iff.mp h

/-- `x ⊂ U ⊗ U` gives all `x ⊗ y`. -/
lemma ex_UU (x : Ch) (h : 0 < Fintype.card (LabUs 3 x)) (y : Ch) :
    ∃ (k : ℕ) (cls : Fin k → Ch), Nonempty (Decomp ((τO x).tprod (τO y)) τO (fun z => {i : Fin k // cls i = z})) :=
  exists_coup_of_emb distinct BU exK ((DUs 3 le_rfl).b x (lab_UU x h).some) ((DUs 3 le_rfl).hb x _)
    ((DUs 3 le_rfl).b_injective x _) y

/-- **The couplings of `O*` exist** for every pair of channels. -/
theorem ex_coup : ∀ x y : Ch, ∃ (k : ℕ) (cls : Fin k → Ch),
    Nonempty (Decomp ((τO x).tprod (τO y)) τO (fun z => {i : Fin k // cls i = z}))
  | .u, y => exK y
  | .a1, y => ex_UU .a1 (by decide) y
  | .a2, y => ex_UU .a2 (by decide) y
  | .e, y => ex_UU .e (by decide) y
  | .t1, y => ex_UU .t1 (by decide) y
  | .t2, y => ex_UU .t2 (by decide) y
  | .e1, y => exists_coup_of_emb distinct BU (ex_UU .t1 (by decide))
      ((DUs 2 (by norm_num)).b .e1 (lab_UT1 .e1 (by decide)).some) ((DUs 2 (by norm_num)).hb .e1 _)
      ((DUs 2 (by norm_num)).b_injective .e1 _) y
  | .e2, y => exists_coup_of_emb distinct BU (ex_UU .t1 (by decide))
      ((DUs 2 (by norm_num)).b .e2 (lab_UT1 .e2 (by decide)).some) ((DUs 2 (by norm_num)).hb .e2 _)
      ((DUs 2 (by norm_num)).b_injective .e2 _) y

/-- **`O*` as a system of couplings** with `D = ℝ`, with multiplicity. -/
noncomputable def msysO := msysOf distinct (fun {x} {_} hf => endo_real x hf) ex_coup

end OStar

namespace IStar

open Corep Su2Corep SpinRestrict

/-- The couplings `G′ ⊗ x` (chosen). -/
noncomputable def BG (x : Ch) : Decomp ((τI .g').tprod (τI x)) τI
    (fun y => {i : Fin (exKG x).choose // (exKG x).choose_spec.choose i = y}) :=
  (exKG x).choose_spec.choose_spec.some

/-- `x ⊂ G′ ⊗ G′` gives all `x ⊗ y`. -/
lemma ex_GG (x : Ch) (h : 0 < Fintype.card (LabI 3 3 x)) (y : Ch) :
    ∃ (k : ℕ) (cls : Fin k → Ch), Nonempty (Decomp ((τI x).tprod (τI y)) τI (fun z => {i : Fin k // cls i = z})) :=
  exists_coup_of_emb distinct BG exKG ((DIs 3 3 (by norm_num)).b x (Fintype.card_pos_iff.mp h).some)
    ((DIs 3 3 (by norm_num)).hb x _) ((DIs 3 3 (by norm_num)).b_injective x _) y

/-- `x ⊂ G′ ⊗ T₁` gives all `x ⊗ y`. -/
lemma ex_GT1 (x : Ch) (h : 0 < Fintype.card (LabI 3 2 x)) (y : Ch) :
    ∃ (k : ℕ) (cls : Fin k → Ch), Nonempty (Decomp ((τI x).tprod (τI y)) τI (fun z => {i : Fin k // cls i = z})) :=
  exists_coup_of_emb distinct BG (ex_GG .t1 (by decide)) ((DIs 3 2 (by norm_num)).b x (Fintype.card_pos_iff.mp h).some)
    ((DIs 3 2 (by norm_num)).hb x _) ((DIs 3 2 (by norm_num)).b_injective x _) y

/-- **The couplings of `I*` exist** for every pair of channels. -/
theorem ex_coup : ∀ x y : Ch, ∃ (k : ℕ) (cls : Fin k → Ch),
    Nonempty (Decomp ((τI x).tprod (τI y)) τI (fun z => {i : Fin k // cls i = z}))
  | .g', y => exKG y
  | .a, y => ex_GG .a (by decide) y
  | .t1, y => ex_GG .t1 (by decide) y
  | .h, y => ex_GG .h (by decide) y
  | .t2, y => ex_GG .t2 (by decide) y
  | .g, y => ex_GG .g (by decide) y
  | .e1, y => ex_GT1 .e1 (by decide) y
  | .i', y => ex_GT1 .i' (by decide) y
  | .e2, y => exists_coup_of_emb distinct BG (ex_GG .t2 (by decide)) (DGT.b .e2 ⟨0, by decide⟩) (DGT.hb .e2 _)
      (DGT.b_injective .e2 _) y

/-- **`I*` as a system of couplings** with `D = ℝ`, with multiplicity. -/
noncomputable def msysI := msysOf distinct (fun {x} {_} hf => endo_real x hf) ex_coup

end IStar
