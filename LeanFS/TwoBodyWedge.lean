import LeanFS.TwoBodyM

/-!
# Two-body operators see only the antisymmetric pairs (stage 225)

`create₂` puts the two electrons of a pair in front of the others, so it is antisymmetric in them: the symmetric pairs
(`Sym² E`) drop out and a two-body operator is fixed by its part on the antisymmetric pairs (`⋀² E`). This is the
reduction left open in stage 220 (`coulomb_U`, `coulomb_shellI` are written with conventions of `E ⊗ E`).

* `create₂_det` : `create₂ ((u ⊗ v) ⊗ w₁ ∧ … ∧ wₙ) = u ∧ v ∧ w₁ ∧ … ∧ wₙ`.
* **`create₂_comm`** : `create₂ (swap x ⊗ w) = -create₂ (x ⊗ w)`; `create₂_sym` : symmetric pairs give `0`.
* `antisym E = (1 - swap)/2`; **`twoBody_antisym`** : **`twoBody n g = twoBody n (antisym ∘ g)`**, for every `g`.
* `create₂M_sym` : if the pair `K.b π a` is symmetric, its coefficients of adding a pair are `0`.
* **`two_body_ON_wedge`** : in orthonormal conventions whose pair labels are either symmetric (`sym`) or not, **the
  element of `two_body_ON` is the same sum over the non-symmetric pairs only**: `∑_π ∑_(a, b ∉ sym) G_π(a, b) ∑ c c`.

So in `Uⁿ`, `G′ⁿ`, `I′ⁿ` only the block of `G` on the pair labels of `⋀² e` enters (`⋀² U = A₁ + E + T₂`,
`⋀² G′ = A + H`, `⋀² I′ = A + G + 2H` in `check_coulomb_mult.py`).
-/

open TensorProduct exteriorPower

namespace Corep

section Swap

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

omit [AddCommGroup E] [Module ℂ E] in
lemma vecCons_swap01 {n : ℕ} (u v : E) (w : Fin n → E) :
    Matrix.vecCons v (Matrix.vecCons u w) = Matrix.vecCons u (Matrix.vecCons v w) ∘ Equiv.swap 0 1 := by
  funext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
  · simp
  · simp
  · have h0 : (k.succ.succ : Fin (n + 2)) ≠ 0 := Fin.succ_ne_zero _
    have h1 : (k.succ.succ : Fin (n + 2)) ≠ 1 := fun h => Fin.succ_ne_zero k (Fin.succ_injective _ h)
    simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h0 h1, Matrix.cons_val_succ]

lemma create₂_det (n : ℕ) (u v : E) (w : Fin n → E) :
    create₂ E n ((u ⊗ₜ v) ⊗ₜ ιMulti ℂ n w) = ιMulti ℂ (n + 2) (Matrix.vecCons u (Matrix.vecCons v w)) := by
  simp only [create₂, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul,
    create_det]

/-- **`create₂` is antisymmetric in the two electrons of the pair.** -/
theorem create₂_comm (n : ℕ) (x : E ⊗[ℂ] E) (w : ⋀[ℂ]^n E) :
    create₂ E n (TensorProduct.comm ℂ E E x ⊗ₜ w) = -create₂ E n (x ⊗ₜ w) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, TensorProduct.add_tmul, map_add, hx, hy, TensorProduct.add_tmul, map_add, neg_add]
  | tmul u v =>
    rw [TensorProduct.comm_tmul]
    exact det_induction (P := fun w => create₂ E n ((v ⊗ₜ u) ⊗ₜ w) = -create₂ E n ((u ⊗ₜ v) ⊗ₜ w))
      (fun w => by
        rw [create₂_det, create₂_det, vecCons_swap01, AlternatingMap.map_swap _ _ zero_ne_one])
      (fun x y hx hy => by rw [TensorProduct.tmul_add, map_add, hx, hy, TensorProduct.tmul_add, map_add, neg_add])
      (fun c x hx => by rw [TensorProduct.tmul_smul, map_smul, hx, TensorProduct.tmul_smul, map_smul, smul_neg]) w

/-- **Symmetric pairs are annihilated.** -/
theorem create₂_sym (n : ℕ) {x : E ⊗[ℂ] E} (hx : TensorProduct.comm ℂ E E x = x) (w : ⋀[ℂ]^n E) :
    create₂ E n (x ⊗ₜ w) = 0 := by
  have h := create₂_comm n x w
  rw [hx] at h
  have h2 : (2 : ℂ) • create₂ E n (x ⊗ₜ w) = 0 := by
    rw [two_smul]; nth_rw 1 [h]; exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

lemma create₂_map_sym (n : ℕ) {F W : Type*} [AddCommGroup F] [Module ℂ F] [AddCommGroup W] [Module ℂ W]
    (f : F →ₗ[ℂ] E ⊗[ℂ] E) (hf : ∀ u, TensorProduct.comm ℂ E E (f u) = f u) (k : W →ₗ[ℂ] ⋀[ℂ]^n E)
    (y : F ⊗[ℂ] W) : create₂ E n (TensorProduct.map f k y) = 0 := by
  induction y using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | tmul u w => rw [map_tmul, create₂_sym n (hf u)]

variable (E) in
/-- The antisymmetrizer `(1 - swap)/2` on the pairs. -/
noncomputable def antisym : E ⊗[ℂ] E →ₗ[ℂ] E ⊗[ℂ] E :=
  (1 / 2 : ℂ) • (LinearMap.id - (TensorProduct.comm ℂ E E).toLinearMap)

lemma create₂_antisym (n : ℕ) (x : E ⊗[ℂ] E) (w : ⋀[ℂ]^n E) :
    create₂ E n (antisym E x ⊗ₜ w) = create₂ E n (x ⊗ₜ w) := by
  rw [antisym, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply, LinearEquiv.coe_coe,
    ← TensorProduct.smul_tmul', TensorProduct.sub_tmul, map_smul, map_sub, create₂_comm, sub_neg_eq_add,
    ← two_smul ℂ, smul_smul]
  norm_num

/-- **A two-body operator is fixed by its part on the antisymmetric pairs**: `twoBody n g = twoBody n (antisym ∘ g)`
for every `g` (no invariance needed). -/
theorem twoBody_antisym (n : ℕ) (g : E ⊗[ℂ] E →ₗ[ℂ] E ⊗[ℂ] E) :
    twoBody n (antisym E ∘ₗ g) = twoBody n g := by
  refine LinearMap.ext fun w => ?_
  simp only [twoBody, LinearMap.comp_apply, LinearMap.rTensor_comp]
  generalize split₂ E n w = y
  induction y using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul x u => simp only [LinearMap.rTensor_tmul, create₂_antisym]

end Swap

variable {G : Type*} [Group G] {anti : G → Bool} {hg : IsGrading anti}
variable {C : Type*} {X : C → Type*} [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)]
  {τ : ∀ x, Cor anti (X x)}
variable {E : Type*} [AddCommGroup E] [Module ℂ E] {ρ : Cor anti E} {n : ℕ}
variable {R R' P : C → Type*} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]
variable [∀ x, Fintype (R' x)] [∀ x, DecidableEq (R' x)] [Fintype (Σ x, R' x)]
variable [∀ x, Fintype (P x)] [∀ x, DecidableEq (P x)] [Fintype (Σ x, P x)]
variable {Lq : C → C → C → Type*} [∀ x y z, Fintype (Lq x y z)] [∀ x y z, DecidableEq (Lq x y z)]
  [∀ x y, Fintype (Σ z, Lq x y z)]
variable {Q : ∀ x y, Decomp ((τ x).tprod (τ y)) τ (Lq x y)} {K : Decomp (ρ.tprod ρ) τ P}
  {D₀ : Decomp (extCor hg ρ n) τ R} {D : Decomp (extCor hg ρ (n + 2)) τ R'}

/-- **A symmetric pair is never added**: its coefficients `c` vanish. -/
theorem create₂M_sym {π : C} {a : P π} (ha : ∀ u, TensorProduct.comm ℂ E E (K.b π a u) = K.b π a u) {z₀ z : C}
    {c : Lq π z₀ z → Matrix (R' z) (R z₀) ℝ} (hc : IsCreate₂M Q K D₀ D a z₀ z c) {w : X z} (hw : w ≠ 0)
    (q : Lq π z₀ z) (t : R' z) (r : R z₀) : c q t r = 0 := by
  have h := hc t r ((Q π z₀).b z q w)
  rw [create₂_map_sym n _ ha, map_zero] at h
  simp only [(Q π z₀).orth, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at h
  exact_mod_cast (smul_eq_zero.mp h.symm).resolve_right hw

variable (hD : ∀ J {f : X J →ₗ[ℂ] X J}, Comm (τ J) (τ J) f → ∃ r : ℝ, ∀ v, f v = (r : ℂ) • v)
variable {β : Bil E} {βc : ∀ J, Bil (X J)}

include hD in
/-- **The two-body element on the antisymmetric pairs only**: in orthonormal conventions whose pair labels are either
symmetric (`sym π a`: `K.b π a` lands in `Sym² E`) or not, the sum of `two_body_ON` runs over the non-symmetric
pairs only. -/
theorem two_body_ON_wedge (hτ : Distinct τ) (hK : IsGramM βc (tForm β β) K fun _ => 1)
    (h₀ : IsGramM βc (extForm β n) D₀ fun _ => 1) (h : IsGramM βc (extForm β (n + 2)) D fun _ => 1)
    (hQ : ∀ x y, IsGramM βc (tForm (βc x) (βc y)) (Q x y) fun _ => 1) {z : C} (hne : ∃ u w, βc z u w ≠ 0)
    {g : E ⊗[ℂ] E →ₗ[ℂ] E ⊗[ℂ] E} (hg' : Comm (ρ.tprod ρ) (ρ.tprod ρ) g) {Gm : ∀ π, Matrix (P π) (P π) ℝ}
    (hG : Sys.IsPairMat K g Gm) {c : ∀ π, P π → ∀ z₀, Lq π z₀ z → Matrix (R' z) (R z₀) ℝ}
    (hc : ∀ π a z₀, IsCreate₂M Q K D₀ D a z₀ z (c π a z₀)) (sym : ∀ π, P π → Prop) [∀ π, DecidablePred (sym π)]
    (hsym : ∀ π a, sym π a → ∀ u, TensorProduct.comm ℂ E E (K.b π a u) = K.b π a u) (t s : R' z) (w : X z) :
    D.a z t (twoBody n g (D.b z s w)) = ((∑ i ∈ Finset.univ.filter (fun i : Σ π, P π => ¬ sym i.1 i.2),
      ∑ b ∈ Finset.univ.filter (fun b => ¬ sym i.1 b), Gm i.1 i.2 b *
        ∑ m : Σ x, R x, ∑ q : Lq i.1 m.1 z, c i.1 i.2 m.1 q t m.2 * c i.1 b m.1 q s m.2 : ℝ) : ℂ) • w := by
  obtain ⟨u, u', hu⟩ := hne
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  rw [two_body_ON hD hτ hK h₀ h hQ ⟨u, u', hu⟩ hg' hG hc t s w]
  refine congrArg (fun r : ℝ => (r : ℂ) • w) ?_
  have hz : ∀ π (a : P π), sym π a → ∀ z₀ q t r, c π a z₀ q t r = 0 := fun π a ha z₀ q t r =>
    create₂M_sym (hsym π a ha) (hc π a z₀) hu0 q t r
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : sym i.1 i.2
  · simp [hi, hz _ _ hi]
  · rw [Finset.sum_filter]
    simp only [hi, not_false_eq_true, ↓reduceIte]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : sym i.1 b
    · simp [hb, hz _ _ hb]
    · simp [hb]

end Corep
