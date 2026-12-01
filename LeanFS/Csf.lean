import LeanFS.TwoShell

/-!
# Configuration state functions of two shells

* `Sys.mul` : conventions of two spaces and the couplings give a convention of the product. `mul_gram` : its Gram
  matrix is diagonal with the numbers `ν` if both conventions are orthonormal.
* `Decomp.sumOf` : conventions of the parts of a direct sum give a convention of the sum.
* `Sys.csf` : **the CSFs of `n` electrons in two shells**, from conventions of every `⋀ᵏ E` and `⋀ˡ F`.
* `csf_gram`, `exists_csf` : they are orthogonal; orthonormal ones exist.
-/

open TensorProduct exteriorPower Corep

namespace Corep

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} {X : C → Type*}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {I : Type*} [Fintype I] [DecidableEq I] {Y : I → Type*} [∀ i, AddCommGroup (Y i)] [∀ i, Module ℂ (Y i)]
variable {υ : ∀ i, Cor anti (Y i)} {W : Type*} [AddCommGroup W] [Module ℂ W] {ω : Cor anti W}
variable {R : I → C → Type*} [∀ i x, Fintype (R i x)] [∀ i x, DecidableEq (R i x)] [∀ i, Fintype (Σ x, R i x)]

/-- Labels of a sum. -/
def sumLab (R : I → C → Type*) : (Σ i, Σ x, R i x) ≃ Σ x, Σ i, R i x where
  toFun j := ⟨j.2.1, j.1, j.2.2⟩
  invFun j := ⟨j.2.1, j.1, j.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance sumLabFintype : Fintype (Σ x, Σ i, R i x) := Fintype.ofEquiv _ (sumLab R)

/-- **A convention of a direct sum.** -/
noncomputable def Decomp.sumOf (D : ∀ i, Decomp (υ i) τ (R i)) (w : ∀ i, Y i →ₗ[ℂ] W) (p : ∀ i, W →ₗ[ℂ] Y i)
    (hw : ∀ i, Comm (υ i) ω (w i)) (hp : ∀ i, Comm ω (υ i) (p i)) (hc : ∀ v, ∑ i, w i (p i v) = v)
    (hs : ∀ i t, p i (w i t) = t) (hn : ∀ i j, i ≠ j → ∀ t, p i (w j t) = 0) :
    Decomp ω τ (fun x => Σ i, R i x) where
  a x i := (D i.1).a x i.2 ∘ₗ p i.1
  b x i := w i.1 ∘ₗ (D i.1).b x i.2
  ha x i := Comm.comp ((D i.1).ha x i.2) (hp i.1)
  hb x i := Comm.comp (hw i.1) ((D i.1).hb x i.2)
  complete v := by
    rw [← (sumLab R).sum_comp, Fintype.sum_sigma]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans (hc v)
    exact (map_sum (w i) _ _).symm.trans (congrArg _ ((D i).complete (p i v)))
  orth x r s v := by
    obtain ⟨i, r⟩ := r
    obtain ⟨j, s⟩ := s
    by_cases h : i = j
    · subst h
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hs, (D i).orth]
      by_cases hr : r = s <;> simp [hr]
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, hn i j h, map_zero]
      simp [h]

end Corep

namespace Sys

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} [DecidableEq C] {X : C → Type*}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {L : C → C → C → Type*} [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)]
variable [∀ x y, Fintype (Σ z, L x y z)] (S : Sys τ L) {φ : X S.o →ₗ[ℂ] ℂ}
variable {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W'] {ω : Cor anti W}
    {ω' : Cor anti W'}
variable {R R' : C → Type*} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]
variable [∀ x, Fintype (R' x)] [∀ x, DecidableEq (R' x)] [Fintype (Σ x, R' x)]

/-- **The convention of a product.** -/
noncomputable def mul (A : Decomp ω τ R) (B : Decomp ω' τ R') :
    Decomp (ω.tprod ω') τ (fun z => Σ x, R x × Σ y, R' y × L x y z) :=
  A.tree S.distinct fun x => B.rtree S.distinct fun y => S.coup x y

lemma mul_b (A : Decomp ω τ R) (B : Decomp ω' τ R') (z : C) {x y : C} (r : R x) (s : R' y) (p : L x y z) (u : X z) :
    (S.mul A B).b z ⟨x, r, y, s, p⟩ u = TensorProduct.map (A.b x r) (B.b y s) ((S.coup x y).b z p u) := by
  rw [← LinearMap.rTensor_comp_lTensor]; rfl

lemma mul_a (A : Decomp ω τ R) (B : Decomp ω' τ R') (z : C) {x y : C} (r : R x) (s : R' y) (p : L x y z)
    (t : W ⊗[ℂ] W') :
    (S.mul A B).a z ⟨x, r, y, s, p⟩ t = (S.coup x y).a z p (TensorProduct.map (A.a x r) (B.a y s) t) := by
  rw [← LinearMap.lTensor_comp_rTensor]; rfl

lemma tForm_map {E F E' F' : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F] [AddCommGroup E']
    [Module ℂ E'] [AddCommGroup F'] [Module ℂ F'] {β : Bil E} {γ : Bil F} {β' : E' →ₗ[ℂ] E' →ₗ[ℂ] ℂ} {γ' : Bil F'}
    {c d : ℂ} {f g : E' →ₗ[ℂ] E} {f' g' : F' →ₗ[ℂ] F} (h : ∀ u w, β (f u) (g w) = c * β' u w)
    (h' : ∀ u w, γ (f' u) (g' w) = d * γ' u w) (s t : E' ⊗[ℂ] F') :
    tForm β γ (TensorProduct.map f f' s) (TensorProduct.map g g' t) = c * d * tForm β' γ' s t := by
  induction s using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, mul_add]
  | tmul u v =>
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy, mul_add]
    | tmul u' v' => rw [map_tmul, map_tmul, tForm_tmul, tForm_tmul, h, h']; ring

lemma tForm_map_zero {E F E₁ F₁ E₂ F₂ : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup E₁] [Module ℂ E₁] [AddCommGroup F₁] [Module ℂ F₁] [AddCommGroup E₂] [Module ℂ E₂] [AddCommGroup F₂]
    [Module ℂ F₂] {β : Bil E} {γ : Bil F} {f : E₁ →ₗ[ℂ] E} {g : E₂ →ₗ[ℂ] E} {f' : F₁ →ₗ[ℂ] F} {g' : F₂ →ₗ[ℂ] F}
    (h : ∀ u w u' w', β (f u) (g w) * γ (f' u') (g' w') = 0) (s : E₁ ⊗[ℂ] F₁) (t : E₂ ⊗[ℂ] F₂) :
    tForm β γ (TensorProduct.map f f' s) (TensorProduct.map g g' t) = 0 := by
  induction s using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, add_zero]
  | tmul u v =>
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy, add_zero]
    | tmul u' v' => rw [map_tmul, map_tmul, tForm_tmul, h]

variable {N : ∀ x y J, Matrix (L x y J) (L x y J) ℝ}

/-- **The Gram matrix of a product** is diagonal, for orthonormal conventions. -/
theorem mul_gram {A : Decomp ω τ R} {B : Decomp ω' τ R'} {γ : Bil W} {γ' : Bil W'}
    (hA : S.IsGram φ γ A fun _ => 1) (hB : S.IsGram φ γ' B fun _ => 1)
    (hN : ∀ x y, S.IsGram φ (tForm (S.bil φ x) (S.bil φ y)) (S.coup x y) (N x y)) :
    S.IsGram φ (tForm γ γ') (S.mul A B) fun z => Matrix.diagonal fun i => N i.1 i.2.2.1 z i.2.2.2.2 i.2.2.2.2 := by
  have h0 : ∀ {x y x' y'} (r : R x) (s : R' y) (r' : R x') (s' : R' y'),
      ((⟨x, r⟩ : Σ x, R x) ≠ ⟨x', r'⟩ ∨ (⟨y, s⟩ : Σ y, R' y) ≠ ⟨y', s'⟩) → ∀ t t',
      tForm γ γ' (TensorProduct.map (A.b x r) (B.b y s) t) (TensorProduct.map (A.b x' r') (B.b y' s') t') = 0 := by
    intro x y x' y' r s r' s' h t t'
    refine tForm_map_zero (fun u w u' w' => ?_) t t'
    rcases h with h | h
    · by_cases hx : x = x'
      · subst hx
        rw [hA.1]; beta_reduce; rw [Matrix.one_apply_ne fun q => h (by rw [q])]; simp
      · rw [hA.2 x x' hx, zero_mul]
    · by_cases hy : y = y'
      · subst hy
        rw [hB.1]; beta_reduce; rw [Matrix.one_apply_ne fun q => h (by rw [q])]; simp
      · rw [hB.2 y y' hy, mul_zero]
  have h1 : ∀ {x y} (r : R x) (s : R' y) t t', tForm γ γ' (TensorProduct.map (A.b x r) (B.b y s) t)
      (TensorProduct.map (A.b x r) (B.b y s) t') = tForm (S.bil φ x) (S.bil φ y) t t' := fun {x y} r s t t' => by
    have := tForm_map (β' := S.bil φ x) (γ' := S.bil φ y) (c := 1) (d := 1)
        (fun u w => (hA.1 x r r u w).trans (by simp))
      (fun u w => (hB.1 y s s u w).trans (by simp)) t t'
    rwa [one_mul, one_mul] at this
  refine ⟨fun z i j u w => ?_, fun z z' hz i j u w => ?_⟩
  · obtain ⟨x, r, y, s, p⟩ := i
    obtain ⟨x', r', y', s', p'⟩ := j
    rw [S.mul_b, S.mul_b]
    by_cases h : (⟨x, r⟩ : Σ x, R x) = ⟨x', r'⟩ ∧ (⟨y, s⟩ : Σ y, R' y) = ⟨y', s'⟩
    · obtain ⟨e, e'⟩ := h
      obtain rfl := congrArg Sigma.fst e
      obtain rfl := congrArg Sigma.fst e'
      obtain rfl := eq_of_heq (Sigma.mk.inj e).2
      obtain rfl := eq_of_heq (Sigma.mk.inj e').2
      obtain rfl := S.uniq p p'
      rw [h1, (hN x y).1]; beta_reduce; rw [Matrix.diagonal_apply_eq]
    · rw [h0 r s r' s' (not_and_or.mp h)]
      beta_reduce
      rw [Matrix.diagonal_apply_ne, Complex.ofReal_zero, zero_mul]
      rintro q
      refine h ?_
      cases q
      exact ⟨rfl, rfl⟩
  · obtain ⟨x, r, y, s, p⟩ := i
    obtain ⟨x', r', y', s', p'⟩ := j
    rw [S.mul_b, S.mul_b]
    by_cases h : (⟨x, r⟩ : Σ x, R x) = ⟨x', r'⟩ ∧ (⟨y, s⟩ : Σ y, R' y) = ⟨y', s'⟩
    · obtain ⟨e, e'⟩ := h
      obtain rfl := congrArg Sigma.fst e
      obtain rfl := congrArg Sigma.fst e'
      obtain rfl := eq_of_heq (Sigma.mk.inj e).2
      obtain rfl := eq_of_heq (Sigma.mk.inj e').2
      rw [h1, (hN x y).2 z z' hz]
    · exact h0 r s r' s' (not_and_or.mp h) _ _

/-! ### CSFs -/

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] [AddCommGroup F] [Module ℂ F]
variable [FiniteDimensional ℂ F] {hg : IsGrading anti} {ρ : Cor anti E} {σ : Cor anti F}
variable {RE RF : ℕ → C → Type*} [∀ k x, Fintype (RE k x)] [∀ k x, DecidableEq (RE k x)] [∀ k, Fintype (Σ x, RE k x)]
variable [∀ k x, Fintype (RF k x)] [∀ k x, DecidableEq (RF k x)] [∀ k, Fintype (Σ x, RF k x)]

/-- Labels of CSFs: the occupation, the two states, the coupling. -/
abbrev CsfLab (L : C → C → C → Type*) (RE RF : ℕ → C → Type*) (n : ℕ) (z : C) :=
  Σ i : Occ n, Σ x, RE i.1.1 x × Σ y, RF i.1.2 y × L x y z

/-- **The CSFs of `n` electrons in two shells.** -/
noncomputable def csf (DE : ∀ k, Decomp (extCor hg ρ k) τ (RE k)) (DF : ∀ l, Decomp (extCor hg σ l) τ (RF l)) (n : ℕ) :
    Decomp (extCor hg (sumCor ρ σ) n) τ (CsfLab L RE RF n) :=
  Decomp.sumOf (fun i : Occ n => S.mul (DE i.1.1) (DF i.1.2)) (fun i => wed E F i.h) (wedPr E F n)
    (fun i => comm_wed hg ρ σ i.h) (comm_wedPr hg ρ σ) wed_complete wedPr_same fun _ _ h => wedPr_ne h

theorem csf_gram {DE : ∀ k, Decomp (extCor hg ρ k) τ (RE k)} {DF : ∀ l, Decomp (extCor hg σ l) τ (RF l)}
    {β : Bil E} {γ : Bil F} (hE : ∀ k, S.IsGram φ (extForm β k) (DE k) fun _ => 1)
    (hF : ∀ l, S.IsGram φ (extForm γ l) (DF l) fun _ => 1)
    (hN : ∀ x y, S.IsGram φ (tForm (S.bil φ x) (S.bil φ y)) (S.coup x y) (N x y)) (n : ℕ) :
    S.IsGram φ (extForm (prodForm β γ) n) (S.csf DE DF n) fun z =>
      Matrix.diagonal fun i => N i.2.1 i.2.2.2.1 z i.2.2.2.2.2 i.2.2.2.2.2 := by
  have hw : ∀ (i : Occ n) t t', extForm (prodForm β γ) n (wed E F i.h t) (wed E F i.h t')
      = tForm (extForm β i.1.1) (extForm γ i.1.2) t t' := fun i t t' => by
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | tmul x y =>
      induction t' using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul x' y' => exact form_wed β γ i.h x x' y y'
  have hne : ∀ {i j : Occ n}, i ≠ j → i.1.1 ≠ j.1.1 := fun {i j} h q => h (Subtype.ext (Prod.ext q (by
    have := i.h; have := j.h; omega)))
  have hm := fun i : Occ n => S.mul_gram (hE i.1.1) (hF i.1.2) hN
  refine ⟨fun z ⟨i, r⟩ ⟨j, s⟩ u w => ?_, fun z z' hz ⟨i, r⟩ ⟨j, s⟩ u w => ?_⟩
  · by_cases h : i = j
    · subst h
      refine (hw i _ _).trans (((hm i).1 z r s u w).trans ?_)
      beta_reduce
      by_cases hr : r = s
      · subst hr; rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
      · rw [Matrix.diagonal_apply_ne _ hr, Matrix.diagonal_apply_ne _
          (show (⟨i, r⟩ : CsfLab L RE RF n z) ≠ ⟨i, s⟩ from fun q => hr (eq_of_heq (Sigma.mk.inj q).2))]
    · beta_reduce
      rw [Matrix.diagonal_apply_ne _ fun q => h (Sigma.mk.inj q).1, Complex.ofReal_zero, zero_mul]
      exact form_wed_ne β γ i.h j.h (hne h) _ _
  · by_cases h : i = j
    · subst h
      exact (hw i _ _).trans ((hm i).2 z z' hz r s u w)
    · exact form_wed_ne β γ i.h j.h (hne h) _ _

/-- **Orthonormal CSFs**: each one divided by `√ν`. -/
theorem exists_csf (hφ : S.IsUnit₀ φ) (hp : ∀ x, S.NuPos φ x) {DE : ∀ k, Decomp (extCor hg ρ k) τ (RE k)}
    {DF : ∀ l, Decomp (extCor hg σ l) τ (RF l)} {β : Bil E} {γ : Bil F}
    (hE : ∀ k, S.IsGram φ (extForm β k) (DE k) fun _ => 1) (hF : ∀ l, S.IsGram φ (extForm γ l) (DF l) fun _ => 1)
        (n : ℕ) :
    ∃ ν : ∀ z, CsfLab L RE RF n z → ℝ, (∀ z i, 0 < ν z i) ∧ ∃ D : Decomp (extCor hg (sumCor ρ σ) n) τ
        (CsfLab L RE RF n),
      S.IsGram φ (extForm (prodForm β γ) n) D (fun _ => 1) ∧
        ∀ z i u, D.b z i u = (((√(ν z i))⁻¹ : ℝ) : ℂ) • (S.csf DE DF n).b z i u := by
  choose N hN using fun x y => S.exists_gram hφ (tForm_inv (S.bil_inv hφ x) (S.bil_inv hφ y)) (S.coup x y)
  let ν : ∀ z, CsfLab L RE RF n z → ℝ := fun z i => N i.2.1 i.2.2.2.1 z i.2.2.2.2.2 i.2.2.2.2.2
  have hν : ∀ z i, 0 < ν z i := fun z i => hp i.2.1 i.2.2.2.1 _ (hN _ _) z _
  have hs : ∀ z i, √(ν z i) ≠ 0 := fun z i => (Real.sqrt_pos.mpr (hν z i)).ne'
  refine ⟨ν, hν, (S.csf DE DF n).gauge (fun z => Matrix.diagonal fun i => (√(ν z i))⁻¹)
    (fun z => Matrix.diagonal fun i => √(ν z i)) (fun z => ?_), IsGram.gauge S
        (S.csf_gram hE hF hN n) _ _ _ fun z => ?_,
    fun z i u => ?_⟩
  · rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg _ (funext fun i => inv_mul_cancel₀ (hs z i))
  · rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    refine congrArg _ (funext fun i => ?_)
    have e := Real.mul_self_sqrt (hν z i).le
    have h0 := hs z i
    change (√(ν z i))⁻¹ * ν z i * (√(ν z i))⁻¹ = 1
    field_simp
    linear_combination -e
  · simp only [Decomp.gauge, LinearMap.sum_apply, LinearMap.smul_apply]
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [Matrix.diagonal_apply_ne _ hj]; simp) (by simp),
      Matrix.diagonal_apply_eq]

end Sys
