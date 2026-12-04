import LeanFS.PairCreate
import LeanFS.GramCfp

/-!
# Two-body operators in one shell, with multiplicity (stage 219, C1)

No `Sys`: a shell `ρ` on `E`, conventions `D₀` of `⋀ⁿ E` and `D` of `⋀ⁿ⁺² E`, a convention `K` of the pairs `E ⊗ E`
and any couplings `Q π z₀` of `π ⊗ z₀` with multiplicity (the labels `Lq π z₀ z` of `z` may be many). This is the
setting of the shells `Uⁿ` of `O*` and `G′ⁿ`, `I′ⁿ` of `I*`, where `Sys.two_body_element` (multiplicity free) does not
apply.

* `IsCreate₂M`, `IsSplit₂M` : the coefficients of adding and removing a pair `K.b π a`, now with the label `q` of the
  coupling `π ⊗ z₀ → z`; `exists_create₂M`, `exists_split₂M` : real, if `D = ℝ`.
* `pair_expandM` : the pair operator `g` from its matrix in `K` (`Sys.IsPairMat`).
* **`two_body_elementM`** : **the matrix element of `∑_{i ≠ j} g(i, j)` is `∑ G c d`**, over the pairs, the states of
  `n` electrons and the labels `q`, in any conventions.
* `split_eq_create` : when all the conventions are orthonormal for bilinear forms (Gram matrices `1`), `d = cᵀ`
  (`Sys.create₂_adjoint`); **`two_body_ON`** : **the element is `∑_π ∑_(a, b) G_π(a, b) ∑_(z₀, r, q) c_(πa, q)(t, r)
  c_(πb, q)(s, r)`**.
-/

open TensorProduct exteriorPower

namespace Corep

variable {G : Type*} [Group G] {anti : G → Bool} {hg : IsGrading anti}
variable {C : Type*} {X : C → Type*} [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)]
  {τ : ∀ x, Cor anti (X x)}
variable {E : Type*} [AddCommGroup E] [Module ℂ E] {ρ : Cor anti E} {n : ℕ}
variable {R R' P : C → Type*} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]
variable [∀ x, Fintype (R' x)] [∀ x, DecidableEq (R' x)] [Fintype (Σ x, R' x)]
variable [∀ x, Fintype (P x)] [∀ x, DecidableEq (P x)] [Fintype (Σ x, P x)]
variable {Lq : C → C → C → Type*} [∀ x y z, Fintype (Lq x y z)] [∀ x y z, DecidableEq (Lq x y z)]
  [∀ x y, Fintype (Σ z, Lq x y z)]
variable (Q : ∀ x y, Decomp ((τ x).tprod (τ y)) τ (Lq x y)) (K : Decomp (ρ.tprod ρ) τ P)
  (D₀ : Decomp (extCor hg ρ n) τ R) (D : Decomp (extCor hg ρ (n + 2)) τ R')

/-- `c` are the coefficients of adding the pair `K.b π a` to `n` electrons, with the label `q` of `π ⊗ z₀ → z`. -/
def IsCreate₂M {π : C} (a : P π) (z₀ z : C) (c : Lq π z₀ z → Matrix (R' z) (R z₀) ℝ) : Prop :=
  ∀ t r x, D.a z t (create₂ E n (TensorProduct.map (K.b π a) (D₀.b z₀ r) x)) = ∑ q, (c q t r : ℂ) • (Q π z₀).a z q x

/-- `d` are the coefficients of removing the pair `K.a π a`. -/
def IsSplit₂M {π : C} (a : P π) (z₀ z : C) (d : Lq π z₀ z → Matrix (R z₀) (R' z) ℝ) : Prop :=
  ∀ q r s w, (Q π z₀).a z q (TensorProduct.map (K.a π a) (D₀.a z₀ r) (split₂ E n (D.b z s w))) = (d q r s : ℂ) • w

variable (hD : ∀ J {f : X J →ₗ[ℂ] X J}, Comm (τ J) (τ J) f → ∃ r : ℝ, ∀ v, f v = (r : ℂ) • v)

include hD in
theorem exists_create₂M (hτ : Distinct τ) {π : C} (a : P π) (z₀ z : C) : ∃ c, IsCreate₂M Q K D₀ D a z₀ z c := by
  have hf : ∀ t r, Comm ((τ π).tprod (τ z₀)) (τ z)
      (D.a z t ∘ₗ create₂ E n ∘ₗ TensorProduct.map (K.b π a) (D₀.b z₀ r)) := fun t r =>
    Comm.comp (D.ha z t) (Comm.comp (comm_create₂ n) (comm_map (K.hb π a) (D₀.hb z₀ r)))
  choose c hc using fun t r q => hD z (Comm.comp (hf t r) ((Q π z₀).hb z q))
  exact ⟨fun q => Matrix.of fun t r => c t r q, fun t r x =>
    ((Q π z₀).expand hτ z _ (hf t r) x).trans (Finset.sum_congr rfl fun q _ => hc t r q _)⟩

include hD in
theorem exists_split₂M {π : C} (a : P π) (z₀ z : C) : ∃ d, IsSplit₂M Q K D₀ D a z₀ z d := by
  choose d hd using fun q r s => hD z (Comm.comp ((Q π z₀).ha z q) (Comm.comp
    (comm_map (K.ha π a) (D₀.ha z₀ r)) (Comm.comp (comm_split₂ n) (D.hb z s))))
  exact ⟨fun q => Matrix.of fun r s => d q r s, fun q r s w => hd q r s w⟩

variable {Q K D₀ D}

/-- **The pair operator from its matrix.** -/
lemma pair_expandM (hτ : Distinct τ) {g : E ⊗[ℂ] E →ₗ[ℂ] E ⊗[ℂ] E} (hg' : Comm (ρ.tprod ρ) (ρ.tprod ρ) g)
    {Gm : ∀ π, Matrix (P π) (P π) ℝ} (hG : Sys.IsPairMat K g Gm) (t : E ⊗[ℂ] E) :
    g t = ∑ i : Σ π, P π, ∑ b, (Gm i.1 i.2 b : ℂ) • K.b i.1 i.2 (K.a i.1 b t) := by
  conv_lhs => rw [← K.complete (g t)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show K.a i.1 i.2 (g t) = _ from K.expand hτ i.1 (K.a i.1 i.2 ∘ₗ g) (Comm.comp (K.ha i.1 i.2) hg') t, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hG, map_smul]

/-- **The matrix element of a two-body operator in one shell, with multiplicity**, in any conventions of `n`,
`n + 2` electrons, of the pairs and of the couplings `π ⊗ z₀`: `∑ G c d`. -/
theorem two_body_elementM (hτ : Distinct τ) {g : E ⊗[ℂ] E →ₗ[ℂ] E ⊗[ℂ] E} (hg' : Comm (ρ.tprod ρ) (ρ.tprod ρ) g)
    {Gm : ∀ π, Matrix (P π) (P π) ℝ} (hG : Sys.IsPairMat K g Gm) {z : C}
    {c : ∀ π, P π → ∀ z₀, Lq π z₀ z → Matrix (R' z) (R z₀) ℝ}
    {d : ∀ π, P π → ∀ z₀, Lq π z₀ z → Matrix (R z₀) (R' z) ℝ}
    (hc : ∀ π a z₀, IsCreate₂M Q K D₀ D a z₀ z (c π a z₀)) (hd : ∀ π a z₀, IsSplit₂M Q K D₀ D a z₀ z (d π a z₀))
    (t s : R' z) (w : X z) :
    D.a z t (twoBody n g (D.b z s w)) = ((∑ i : Σ π, P π, ∑ b, Gm i.1 i.2 b *
      ∑ m : Σ x, R x, ∑ q : Lq i.1 m.1 z, c i.1 i.2 m.1 q t m.2 * d i.1 b m.1 q m.2 s : ℝ) : ℂ) • w := by
  have h0 : ∀ y : (E ⊗[ℂ] E) ⊗[ℂ] ⋀[ℂ]^n E, g.rTensor _ y = ∑ i : Σ π, P π, ∑ b, (Gm i.1 i.2 b : ℂ) •
      ∑ m : Σ x, R x, TensorProduct.map (K.b i.1 i.2) (D₀.b m.1 m.2)
        (TensorProduct.map (K.a i.1 b) (D₀.a m.1 m.2) y) := fun y => by
    induction y using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy, Finset.sum_add_distrib, smul_add]
    | tmul v u =>
      rw [LinearMap.rTensor_tmul, pair_expandM hτ hg' hG]
      simp only [map_tmul, ← TensorProduct.tmul_sum, D₀.complete, TensorProduct.sum_tmul, TensorProduct.smul_tmul']
  have h1 : ∀ (i : Σ π, P π) (b : P i.1) (m : Σ x, R x), D.a z t (create₂ E n (TensorProduct.map (K.b i.1 i.2)
      (D₀.b m.1 m.2) (TensorProduct.map (K.a i.1 b) (D₀.a m.1 m.2) (split₂ E n (D.b z s w)))))
        = ((∑ q : Lq i.1 m.1 z, c i.1 i.2 m.1 q t m.2 * d i.1 b m.1 q m.2 s : ℝ) : ℂ) • w := fun i b m => by
    rw [hc i.1 i.2 m.1 t m.2, Complex.ofReal_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hd i.1 b m.1 q m.2 s w, smul_smul, Complex.ofReal_mul]
  rw [twoBody, LinearMap.comp_apply, LinearMap.comp_apply, h0]
  simp only [map_sum, map_smul, h1, smul_smul, ← Finset.sum_smul]
  push_cast
  simp only [Finset.mul_sum]

/-! ### Orthonormal conventions -/

lemma sum_one_left {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι) (f : ι → ℂ) :
    ∑ t, (((1 : Matrix ι ι ℝ) a t : ℝ) : ℂ) * f t = f a := by
  simp only [Matrix.one_apply, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

lemma sum_one_right {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι) (f : ι → ℂ) :
    ∑ t, (((1 : Matrix ι ι ℝ) t a : ℝ) : ℂ) * f t = f a := by
  simp only [Matrix.one_apply, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

variable {β : Bil E} {βc : ∀ J, Bil (X J)}

omit [∀ x y z, DecidableEq (Lq x y z)] [∀ x y, Fintype (Σ z, Lq x y z)] in
/-- The pair and the `n` electrons, in orthonormal conventions. -/
lemma tForm_map_ON (hK : IsGramM βc (tForm β β) K fun _ => 1) (h₀ : IsGramM βc (extForm β n) D₀ fun _ => 1)
    {π z₀ : C} (a : P π) (r : R z₀) (x : X π ⊗[ℂ] X z₀) (y : (E ⊗[ℂ] E) ⊗[ℂ] ⋀[ℂ]^n E) :
    tForm (tForm β β) (extForm β n) (TensorProduct.map (K.b π a) (D₀.b z₀ r) x) y
      = tForm (βc π) (βc z₀) x (TensorProduct.map (K.a π a) (D₀.a z₀ r) y) := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul v u =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul p' z' =>
      simp only [map_tmul, tForm_tmul, gramM_right hK, gramM_right h₀, sum_one_left]

/-- **In orthonormal conventions, removing a pair is the transpose of adding it**: `d = cᵀ`. -/
theorem split_eq_create (hK : IsGramM βc (tForm β β) K fun _ => 1) (h₀ : IsGramM βc (extForm β n) D₀ fun _ => 1)
    (h : IsGramM βc (extForm β (n + 2)) D fun _ => 1) (hQ : ∀ x y, IsGramM βc (tForm (βc x) (βc y)) (Q x y) fun _ => 1)
    {π z₀ z : C} (hne : ∃ u w, βc z u w ≠ 0) {a : P π} {c : Lq π z₀ z → Matrix (R' z) (R z₀) ℝ}
    {d : Lq π z₀ z → Matrix (R z₀) (R' z) ℝ} (hc : IsCreate₂M Q K D₀ D a z₀ z c) (hd : IsSplit₂M Q K D₀ D a z₀ z d)
    (q : Lq π z₀ z) (r : R z₀) (s : R' z) : d q r s = c q s r := by
  obtain ⟨u, w, hne⟩ := hne
  have key := Sys.create₂_adjoint β n (TensorProduct.map (K.b π a) (D₀.b z₀ r) ((Q π z₀).b z q u)) (D.b z s w)
  rw [gramM_left h, sum_one_right, hc, tForm_map_ON hK h₀, gramM_right (hQ π z₀), sum_one_left, hd] at key
  simp only [(Q π z₀).orth, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, map_smul,
    LinearMap.smul_apply, smul_eq_mul] at key
  exact_mod_cast (mul_right_cancel₀ hne key).symm

include hD in
/-- **The two-body element in orthonormal conventions, with multiplicity**: `∑_π ∑_(a, b) G_π(a, b)
∑_(z₀, r, q) c_(πa, q)(t, r) c_(πb, q)(s, r)`, with `c` the coefficients of adding a pair. -/
theorem two_body_ON (hτ : Distinct τ) (hK : IsGramM βc (tForm β β) K fun _ => 1)
    (h₀ : IsGramM βc (extForm β n) D₀ fun _ => 1) (h : IsGramM βc (extForm β (n + 2)) D fun _ => 1)
    (hQ : ∀ x y, IsGramM βc (tForm (βc x) (βc y)) (Q x y) fun _ => 1) {z : C} (hne : ∃ u w, βc z u w ≠ 0)
    {g : E ⊗[ℂ] E →ₗ[ℂ] E ⊗[ℂ] E} (hg' : Comm (ρ.tprod ρ) (ρ.tprod ρ) g) {Gm : ∀ π, Matrix (P π) (P π) ℝ}
    (hG : Sys.IsPairMat K g Gm) {c : ∀ π, P π → ∀ z₀, Lq π z₀ z → Matrix (R' z) (R z₀) ℝ}
    (hc : ∀ π a z₀, IsCreate₂M Q K D₀ D a z₀ z (c π a z₀)) (t s : R' z) (w : X z) :
    D.a z t (twoBody n g (D.b z s w)) = ((∑ i : Σ π, P π, ∑ b, Gm i.1 i.2 b *
      ∑ m : Σ x, R x, ∑ q : Lq i.1 m.1 z, c i.1 i.2 m.1 q t m.2 * c i.1 b m.1 q s m.2 : ℝ) : ℂ) • w := by
  choose d hd using fun π (a : P π) z₀ => exists_split₂M Q K D₀ D hD a z₀ z
  rw [two_body_elementM hτ hg' hG hc hd t s w]
  refine congrArg (fun r : ℝ => (r : ℂ) • w) (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ =>
    congrArg _ (Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun q _ => ?_))
  rw [split_eq_create hK h₀ h hQ hne (hc i.1 b m.1) (hd i.1 b m.1)]

end Corep
