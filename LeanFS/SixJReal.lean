import LeanFS.ThreeJm

/-!
# The real 6j is the real form of the `D`-valued 6j

The basic 6j is `D`-valued (`gaugeMat` of two trees, `Pentagon`); the real 6j of `CorepSixJ.sixj_exists` uses
real bases of the coupling spaces. Here the two are related, for any two conventions `P`, `Q` of a space (the
left and right trees in particular). Fix a real basis `e_k` of the division algebra `D = endo (τ u)`.
* `realF` : the real couplings `e_k ∘ a_r`; `realF_tree` : for trees they are the trees of `sixj_exists` with
  the real basis `e_k ∘ b_s` of the second coupling space. `realF_independent` : they are independent over `ℝ`.
* `realMat` : the real form `[e_k g]_l` of a matrix over `D`; `realMat_mul`, `realMat_one` : it is a ring map,
  so the real 6j satisfy whatever the `D`-valued ones do (pentagon, `gaugeMat_trans`).
* `real_sixj` : **the real 6j is `realMat` of the `D`-valued 6j**; `real_sixj_unique` : and only it.
-/

open TensorProduct

namespace Corep

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} [DecidableEq C] {X : C → Type*}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {W : Type*} [AddCommGroup W] [Module ℂ W] {ω : Cor anti W}
variable {R R' : C → Type*} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]
variable [∀ x, Fintype (R' x)] [∀ x, DecidableEq (R' x)] [Fintype (Σ x, R' x)]
variable {K : Type*} [Fintype K] [DecidableEq K] (u : C) (e : Module.Basis K ℝ (endo (τ u)))

/-- The real couplings `e_k ∘ a_r`. -/
noncomputable def realF (P : Decomp ω τ R) : R u × K → (W →ₗ[ℂ] X u) := fun i =>
  (e i.2 : X u →ₗ[ℂ] X u) ∘ₗ P.a u i.1

/-- The real form `[e_k g]_l` of a matrix over `D`. -/
noncomputable def realMat {I J : Type*} (g : Matrix I J (endo (τ u))) : Matrix (I × K) (J × K) ℝ :=
  fun i j => e.repr (e i.2 * g i.1 j.1) j.2

omit [Fintype K] [DecidableEq K] in
/-- For trees, `e_k ∘ a_(r,s) = (e_k ∘ b_s) ∘ (a_r ⊗ 1)`: the trees of `sixj_exists` with the real basis
`e_k ∘ b_s` of the second coupling space. -/
lemma realF_tree {V : Type*} [AddCommGroup V] [Module ℂ V] {ν : Cor anti V} {S : C → C → Type*}
    [∀ x y, Fintype (S x y)] [∀ x y, DecidableEq (S x y)] [∀ x, Fintype (Σ y, S x y)] (hτ : Distinct τ)
    (A : Decomp ω τ R) (B : ∀ x, Decomp ((τ x).tprod ν) τ (S x)) (x : C) (r : R x) (s : S x u) (k : K) :
    realF u e (A.tree hτ B) (⟨x, (r, s)⟩, k)
      = ((e k : X u →ₗ[ℂ] X u) ∘ₗ (B x).a u s) ∘ₗ (A.a x r).rTensor V := rfl

omit [DecidableEq C] in
/-- `a_r = ∑ g(r, r') ∘ a'_r'`, with `g` the gauge matrix. -/
lemma a_expand (hτ : Distinct τ) (P : Decomp ω τ R) (Q : Decomp ω τ R') (r : R u) :
    P.a u r = ∑ r', (gaugeMat Q P u r r' : X u →ₗ[ℂ] X u) ∘ₗ Q.a u r' :=
  LinearMap.ext fun w => by
    rw [Q.expand hτ u (P.a u r) (P.ha u r) w, LinearMap.sum_apply]; rfl

omit [DecidableEq C] [DecidableEq K] in
lemma coe_sum_smul (c : K → ℝ) :
    ((∑ l, c l • e l : endo (τ u)) : X u →ₗ[ℂ] X u) = ∑ l, c l • (e l : X u →ₗ[ℂ] X u) := by
  simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]

omit [DecidableEq C] [DecidableEq K] in
/-- **The real 6j is the real form of the `D`-valued 6j.** -/
theorem real_sixj (hτ : Distinct τ) (P : Decomp ω τ R) (Q : Decomp ω τ R') :
    RacahGauge.IsRecoup (realF u e P) (realF u e Q) (realMat u e (gaugeMat Q P u)) := by
  funext i
  obtain ⟨r, k⟩ := i
  refine LinearMap.ext fun w => ?_
  simp only [realF]
  rw [a_expand u hτ P Q r]
  simp only [RacahGauge.gauge, realMat, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    Fintype.sum_prod_type, map_sum]
  refine Finset.sum_congr rfl fun r' _ => ?_
  have h := congrArg (fun d : endo (τ u) => (d : X u →ₗ[ℂ] X u) (Q.a u r' w))
    (e.sum_repr (e k * gaugeMat Q P u r r'))
  simp only [coe_sum_smul, LinearMap.sum_apply, LinearMap.smul_apply] at h
  exact h.symm

omit [DecidableEq C] [DecidableEq K] in
/-- The real couplings are independent over `ℝ`. -/
theorem realF_independent (P : Decomp ω τ R) : LinearIndependent ℝ (realF u e P) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  obtain ⟨s, l⟩ := i
  have h1 : ∑ k, c (s, k) • e k = 0 := by
    apply Subtype.ext
    refine LinearMap.ext fun v => ?_
    have := LinearMap.congr_fun hc (P.b u s v)
    rw [coe_sum_smul]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, realF, LinearMap.comp_apply, P.orth,
      Fintype.sum_prod_type, LinearMap.zero_apply] at this ⊢
    rw [Finset.sum_eq_single s (fun r _ hr => by simp [hr]) (by simp)] at this
    simpa using this
  exact Fintype.linearIndependent_iff.mp e.linearIndependent _ h1 l

omit [DecidableEq C] [DecidableEq K] in
/-- **Uniqueness**: the real 6j between the real couplings is `realMat` of the `D`-valued one. -/
theorem real_sixj_unique (hτ : Distinct τ) (P : Decomp ω τ R) (Q : Decomp ω τ R')
    (F : Matrix (R u × K) (R' u × K) ℝ) (hF : RacahGauge.IsRecoup (realF u e P) (realF u e Q) F) :
    F = realMat u e (gaugeMat Q P u) := by
  have h := real_sixj u e hτ P Q
  ext i j
  have hi := (congrFun hF i).symm.trans (congrFun h i)
  simp only [RacahGauge.gauge] at hi
  have := Fintype.linearIndependent_iff.mp (realF_independent u e Q) (fun j => F i j - realMat u e (gaugeMat Q P u) i j)
    (by simp only [sub_smul, Finset.sum_sub_distrib, hi, sub_self]) j
  exact sub_eq_zero.mp this

omit [DecidableEq C] [DecidableEq K] in
/-- `realMat` is multiplicative. -/
theorem realMat_mul {I J L : Type*} [Fintype J] (g : Matrix I J (endo (τ u)))
    (g' : Matrix J L (endo (τ u))) : realMat u e (g * g') = realMat u e g * realMat u e g' := by
  ext i l
  simp only [realMat, Matrix.mul_apply, Finset.mul_sum, map_sum, Finsupp.finsetSum_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc]
  conv_lhs => rw [← e.sum_repr (e i.2 * g i.1 j), Finset.sum_mul]
  simp only [smul_mul_assoc, map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    smul_eq_mul]

omit [DecidableEq C] [Fintype K] in
/-- `realMat 1 = 1`. -/
theorem realMat_one {I : Type*} [DecidableEq I] : realMat u e (1 : Matrix I I (endo (τ u))) = 1 := by
  ext i j
  simp only [realMat, Matrix.one_apply, Prod.ext_iff]
  by_cases h : i.1 = j.1
  · simp [h, Module.Basis.repr_self, Finsupp.single_apply]
  · simp [h]

end Corep
