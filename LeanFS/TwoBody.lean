import LeanFS.SixJValue

/-!
# Two-body operators between conventions, in one formula

Orbitals `Ω`, `n + 2` electrons, a convention `K` of pairs `Ω ⊗ Ω`.
* `IsCreate₂`, `IsSplit₂'` : coefficients of `create₂` and `split₂` for a pair `π` in the convention `K`.
* `pairMat` : an intertwiner `g` of pairs is a real matrix `G` in `K` (`exists_pairMat`); `g = ∑ K.b G K.a`.
* `orbDecomp` : the convention of the orbitals of two shells; `pairDecomp` : of their pairs.
* `two_body_element` : **the matrix element of `∑_{i ≠ j} g(i, j)` is `∑ G C A`**, over the pairs and all
  states of `n` electrons in between.
-/

open TensorProduct exteriorPower Corep

namespace Sys

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} [DecidableEq C] {X : C → Type*}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {L : C → C → C → Type*} [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)]
variable [∀ x y, Fintype (Σ z, L x y z)] (S : Sys τ L)
variable {Ω : Type*} [AddCommGroup Ω] [Module ℂ Ω] {ρ : Cor anti Ω} {hg : IsGrading anti} {n : ℕ}
variable {R R' P : C → Type*} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]
variable [∀ x, Fintype (R' x)] [∀ x, DecidableEq (R' x)] [Fintype (Σ x, R' x)]
variable [∀ x, Fintype (P x)] [∀ x, DecidableEq (P x)] [Fintype (Σ x, P x)]
variable {D₀ : Decomp (extCor hg ρ n) τ R} {D : Decomp (extCor hg ρ (n + 2)) τ R'} {K : Decomp (ρ.tprod ρ) τ P}

/-- `c` are the coefficients of `create₂` for the pair `K.b π a`. -/
def IsCreate₂ (K : Decomp (ρ.tprod ρ) τ P) (D₀ : Decomp (extCor hg ρ n) τ R) (D : Decomp (extCor hg ρ (n + 2)) τ R')
    {π : C} (a : P π) (z₀ z : C) (p : L π z₀ z) (c : Matrix (R' z) (R z₀) ℝ) : Prop := ∀ t r v u,
  D.a z t (create₂ Ω n (K.b π a v ⊗ₜ D₀.b z₀ r u)) = (c t r : ℂ) • (S.coup π z₀).a z p (v ⊗ₜ u)

/-- `d` are the coefficients of `split₂` for the pair `K.a π a`. -/
def IsSplit₂' (K : Decomp (ρ.tprod ρ) τ P) (D₀ : Decomp (extCor hg ρ n) τ R) (D : Decomp (extCor hg ρ (n + 2)) τ R')
    {π : C} (a : P π) (z₀ z : C) (p : L π z₀ z) (d : Matrix (R z₀) (R' z) ℝ) : Prop := ∀ r s w,
  (S.coup π z₀).a z p (TensorProduct.map (K.a π a) (D₀.a z₀ r) (split₂ Ω n (D.b z s w))) = (d r s : ℂ) • w

theorem exists_create₂ (K : Decomp (ρ.tprod ρ) τ P) (D₀ : Decomp (extCor hg ρ n) τ R)
    (D : Decomp (extCor hg ρ (n + 2)) τ R') {π : C} (a : P π) (z₀ z : C) (p : L π z₀ z) :
    ∃ c, S.IsCreate₂ K D₀ D a z₀ z p c := by
  choose c hc using fun t r => S.coup_unique p (D.a z t ∘ₗ create₂ Ω n ∘ₗ TensorProduct.map (K.b π a) (D₀.b z₀ r))
    (Comm.comp (D.ha z t) (Comm.comp (comm_create₂ n) (comm_map (K.hb π a) (D₀.hb z₀ r))))
  exact ⟨c, fun t r v u => hc t r (v ⊗ₜ u)⟩

theorem exists_split₂' (K : Decomp (ρ.tprod ρ) τ P) (D₀ : Decomp (extCor hg ρ n) τ R)
    (D : Decomp (extCor hg ρ (n + 2)) τ R') {π : C} (a : P π) (z₀ z : C) (p : L π z₀ z) :
    ∃ d, S.IsSplit₂' K D₀ D a z₀ z p d := by
  choose d hd using fun r s => S.real (Comm.comp ((S.coup π z₀).ha z p) (Comm.comp
    (comm_map (K.ha π a) (D₀.ha z₀ r)) (Comm.comp (comm_split₂ n) (D.hb z s))))
  exact ⟨d, hd⟩

/-- `G` is the matrix of the pair operator `g` in the convention `K`. -/
def IsPairMat (K : Decomp (ρ.tprod ρ) τ P) (g : Ω ⊗[ℂ] Ω →ₗ[ℂ] Ω ⊗[ℂ] Ω) (Gm : ∀ π, Matrix (P π) (P π) ℝ) : Prop :=
  ∀ π a b v, K.a π a (g (K.b π b v)) = (Gm π a b : ℂ) • v

include S in
theorem exists_pairMat (K : Decomp (ρ.tprod ρ) τ P) {g : Ω ⊗[ℂ] Ω →ₗ[ℂ] Ω ⊗[ℂ] Ω}
    (hg' : Comm (ρ.tprod ρ) (ρ.tprod ρ) g) :
    ∃ Gm, IsPairMat K g Gm := by
  choose Gm hG using fun π a b => S.real (Comm.comp (K.ha π a) (Comm.comp hg' (K.hb π b)))
  exact ⟨Gm, hG⟩

include S in
/-- **The pair operator from its matrix.** -/
lemma pair_expand {g : Ω ⊗[ℂ] Ω →ₗ[ℂ] Ω ⊗[ℂ] Ω} (hg' : Comm (ρ.tprod ρ) (ρ.tprod ρ) g) {Gm : ∀ π, Matrix (P π) (P π) ℝ}
    (hG : IsPairMat K g Gm) (t : Ω ⊗[ℂ] Ω) :
    g t = ∑ i : Σ π, P π, ∑ b, (Gm i.1 i.2 b : ℂ) • K.b i.1 i.2 (K.a i.1 b t) := by
  conv_lhs => rw [← K.complete (g t)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show K.a i.1 i.2 (g t) = _ from K.expand S.distinct i.1 (K.a i.1 i.2 ∘ₗ g)
      (Comm.comp (K.ha i.1 i.2) hg') t, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hG, map_smul]

variable {S}

lemma IsCreate₂.apply {π : C} {a : P π} {z₀ z : C} {p : L π z₀ z} {c : Matrix (R' z) (R z₀) ℝ}
    (hc : S.IsCreate₂ K D₀ D a z₀ z p c) (t : R' z) (r : R z₀) (x : X π ⊗[ℂ] X z₀) :
    D.a z t (create₂ Ω n (TensorProduct.map (K.b π a) (D₀.b z₀ r) x)) = (c t r : ℂ) • (S.coup π z₀).a z p x :=
  LinearMap.congr_fun (TensorProduct.ext' (g := D.a z t ∘ₗ create₂ Ω n ∘ₗ TensorProduct.map (K.b π a) (D₀.b z₀ r))
    (h := (c t r : ℂ) • (S.coup π z₀).a z p) fun v u => hc t r v u) x

variable (S)

/-- **The matrix element of a two-body operator**, in any conventions of `n`, `n + 2` electrons and of pairs. -/
theorem two_body_element {g : Ω ⊗[ℂ] Ω →ₗ[ℂ] Ω ⊗[ℂ] Ω} (hg' : Comm (ρ.tprod ρ) (ρ.tprod ρ) g)
    {Gm : ∀ π, Matrix (P π) (P π) ℝ} (hG : IsPairMat K g Gm) {z : C}
    {c : ∀ π, P π → ∀ z₀, L π z₀ z → Matrix (R' z) (R z₀) ℝ} {d : ∀ π, P π → ∀ z₀, L π z₀ z → Matrix (R z₀) (R' z) ℝ}
    (hc : ∀ π a z₀ p, S.IsCreate₂ K D₀ D a z₀ z p (c π a z₀ p))
    (hd : ∀ π a z₀ p, S.IsSplit₂' K D₀ D a z₀ z p (d π a z₀ p)) (t s : R' z) (w : X z) :
    D.a z t (twoBody n g (D.b z s w)) = ((∑ i : Σ π, P π, ∑ b, Gm i.1 i.2 b *
      ∑ m : Σ x, R x, ∑ p : L i.1 m.1 z, c i.1 i.2 m.1 p t m.2 * d i.1 b m.1 p m.2 s : ℝ) : ℂ) • w := by
  have h0 : ∀ y : (Ω ⊗[ℂ] Ω) ⊗[ℂ] ⋀[ℂ]^n Ω, g.rTensor _ y = ∑ i : Σ π, P π, ∑ b, (Gm i.1 i.2 b : ℂ) •
      ∑ m : Σ x, R x, TensorProduct.map (K.b i.1 i.2) (D₀.b m.1 m.2)
        (TensorProduct.map (K.a i.1 b) (D₀.a m.1 m.2) y) := fun y => by
    induction y using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy, Finset.sum_add_distrib, smul_add]
    | tmul v u =>
      rw [LinearMap.rTensor_tmul, S.pair_expand hg' hG]
      simp only [map_tmul, ← TensorProduct.tmul_sum, D₀.complete, TensorProduct.sum_tmul, TensorProduct.smul_tmul']
  have h1 : ∀ (i : Σ π, P π) (b : P i.1) (m : Σ x, R x), D.a z t (create₂ Ω n (TensorProduct.map (K.b i.1 i.2)
      (D₀.b m.1 m.2) (TensorProduct.map (K.a i.1 b) (D₀.a m.1 m.2) (split₂ Ω n (D.b z s w)))))
        = ((∑ p : L i.1 m.1 z, c i.1 i.2 m.1 p t m.2 * d i.1 b m.1 p m.2 s : ℝ) : ℂ) • w := fun i b m => by
    refine ((S.coup i.1 m.1).expand S.distinct z (D.a z t ∘ₗ create₂ Ω n ∘ₗ TensorProduct.map (K.b i.1 i.2)
        (D₀.b m.1 m.2))
      (Comm.comp (D.ha z t) (Comm.comp (comm_create₂ n) (comm_map (K.hb i.1 i.2) (D₀.hb m.1 m.2)))) _).trans ?_
    rw [Complex.ofReal_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun p _ => ((hc i.1 i.2 m.1 p).apply t m.2 _).trans ?_
    rw [(S.coup i.1 m.1).orth, ite_eq_left rfl, hd i.1 b m.1 p, smul_smul, Complex.ofReal_mul]
  rw [twoBody, LinearMap.comp_apply, LinearMap.comp_apply, h0]
  simp only [map_sum, map_smul, h1, smul_smul, ← Finset.sum_smul]
  push_cast
  simp only [Finset.mul_sum]

/-! ### Two shells -/

/-- Labels of a product: instance search does not find this one by itself. -/
instance mulLabDec {R R' : C → Type*} [∀ x, DecidableEq (R x)] [∀ x, DecidableEq (R' x)] (z : C) :
    DecidableEq (Σ x, R x × Σ y, R' y × L x y z) := fun a b => by
  haveI : ∀ x, DecidableEq (Σ y, R' y × L x y z) := fun x => inferInstance
  exact inferInstance

variable {e₁ e₂ : C}

/-- The shell of an orbital. -/
def shellOf (e₁ e₂ : C) : Bool → C := fun b => cond b e₂ e₁

/-- The embeddings of the two shells. -/
def orbIn (e₁ e₂ : C) : ∀ b, X (shellOf e₁ e₂ b) →ₗ[ℂ] X e₁ × X e₂
  | false => LinearMap.inl ℂ (X e₁) (X e₂)
  | true => LinearMap.inr ℂ (X e₁) (X e₂)

/-- The projections to the two shells. -/
def orbPr (e₁ e₂ : C) : ∀ b, X e₁ × X e₂ →ₗ[ℂ] X (shellOf e₁ e₂ b)
  | false => LinearMap.fst ℂ (X e₁) (X e₂)
  | true => LinearMap.snd ℂ (X e₁) (X e₂)

/-- **The orbitals of two shells**, as a convention. -/
noncomputable def orbDecomp (e₁ e₂ : C) : Decomp (sumCor (τ e₁) (τ e₂)) τ
    (fun x => Σ b : Bool, {_j : Fin 1 // shellOf e₁ e₂ b = x}) :=
  Decomp.sumOf (Y := fun b => X (shellOf e₁ e₂ b)) (υ := fun b => τ (shellOf e₁ e₂ b))
    (fun b => Decomp.self τ _) (orbIn e₁ e₂) (orbPr e₁ e₂)
    (fun b => match b with | false => comm_inl _ _ | true => comm_inr _ _)
    (fun b => match b with | false => comm_fst _ _ | true => comm_snd _ _)
    (fun v => by simp [orbIn, orbPr]; exact Prod.ext (zero_add _) (add_zero _)) (fun b t => by cases b <;> rfl)
    (fun b b' h t => by cases b <;> cases b' <;> first | exact absurd rfl h | rfl)

/-- The pairs of electrons in two shells, as a convention. -/
noncomputable def pairDecomp (e₁ e₂ : C) := S.mul (orbDecomp (τ := τ) e₁ e₂) (orbDecomp e₁ e₂)

end Sys
