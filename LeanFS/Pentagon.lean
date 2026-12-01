import LeanFS.CorepSixJ

/-!
# Trees as decompositions, the 6j over `D`, and the pentagon

A complete set of couplings (`Decomp`) can be composed with others: trees are again `Decomp`s.
So the 6j of corepresentations is the gauge matrix between two trees, with entries in the
division algebra `D` of the target, invertible by `any_convention`. The gauge matrices
compose (`gaugeMat_trans`), which gives the pentagon, and the five edges are expressed through
6j of three spaces (`edge_*`). Groups without time reversal are the case `anti = false`.
-/

open TensorProduct

namespace Corep

variable {G : Type*} [Group G] {anti : G → Bool}
variable {C : Type*} [DecidableEq C]
variable {X : C → Type*} [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)]
variable {τ : ∀ x, Cor anti (X x)}
variable {W W' V : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
variable [AddCommGroup V] [Module ℂ V]
variable {ω : Cor anti W} {ω' : Cor anti W'} {ν : Cor anti V}
variable {R R' R'' : C → Type*} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)]
variable [∀ x, Fintype (R' x)] [∀ x, DecidableEq (R' x)]
variable [∀ x, Fintype (R'' x)] [∀ x, DecidableEq (R'' x)]
variable [Fintype (Σ x, R x)] [Fintype (Σ x, R' x)] [Fintype (Σ x, R'' x)]
variable {S : C → C → Type*} [∀ x y, Fintype (S x y)] [∀ x y, DecidableEq (S x y)]
variable [∀ x, Fintype (Σ y, S x y)]

/-! ### Operations on decompositions -/

/-- Transport along an equivalence that commutes with the group. -/
def Decomp.pull (D : Decomp ω τ R) (e : W' ≃ₗ[ℂ] W) (he : Comm ω' ω e.toLinearMap) :
    Decomp ω' τ R where
  a x r := D.a x r ∘ₗ e.toLinearMap
  b x r := e.symm.toLinearMap ∘ₗ D.b x r
  ha x r := Comm.comp (D.ha x r) he
  hb x r := Comm.comp (Comm.symm he) (D.hb x r)
  complete w := by
    have : ∀ x r, (e.symm.toLinearMap ∘ₗ D.b x r) ((D.a x r ∘ₗ e.toLinearMap) w)
        = e.symm (D.b x r (D.a x r (e w))) := fun x r => rfl
    simp only [this, ← map_sum, D.complete, LinearEquiv.symm_apply_apply]
  orth x r s v := by
    have : (D.a x r ∘ₗ e.toLinearMap) ((e.symm.toLinearMap ∘ₗ D.b x s) v)
        = D.a x r (e (e.symm (D.b x s v))) := rfl
    rw [this, LinearEquiv.apply_symm_apply, D.orth]

/-- The tree `(W → x) ⊗ V → y` as a decomposition. -/
noncomputable def Decomp.tree (hτ : Distinct τ) (A : Decomp ω τ R)
    (B : ∀ x, Decomp ((τ x).tprod ν) τ (S x)) :
    Decomp (ω.tprod ν) τ (fun y => Σ x, R x × S x y) where
  a y i := (B i.1).a y i.2.2 ∘ₗ (A.a i.1 i.2.1).rTensor V
  b y i := (A.b i.1 i.2.1).rTensor V ∘ₗ (B i.1).b y i.2.2
  ha y i := Comm.comp ((B i.1).ha y i.2.2) (comm_rTensor ν (A.ha i.1 i.2.1))
  hb y i := Comm.comp (comm_rTensor ν (A.hb i.1 i.2.1)) ((B i.1).hb y i.2.2)
  complete t := by
    rw [sum_lab₂]
    have h1 : ∀ j : Σ x, R x, ∑ k : Σ y, S j.1 y, (A.b j.1 j.2).rTensor V ((B j.1).b k.1 k.2
        ((B j.1).a k.1 k.2 ((A.a j.1 j.2).rTensor V t)))
        = (A.b j.1 j.2).rTensor V ((A.a j.1 j.2).rTensor V t) := by
      intro j
      rw [← map_sum, (B j.1).complete]
    simp only [LinearMap.comp_apply, h1]
    clear h1
    induction t using TensorProduct.inductionOn with
    | tmul w v =>
      simp only [LinearMap.rTensor_tmul, ← TensorProduct.sum_tmul, A.complete]
    | add p q hp hq => simp only [map_add, Finset.sum_add_distrib, hp, hq]
  orth y i j v := by
    obtain ⟨x, r, s⟩ := i
    obtain ⟨x', r', s'⟩ := j
    simp only [LinearMap.comp_apply]
    rw [← LinearMap.rTensor_comp_apply]
    by_cases hx : x = x'
    · subst hx
      by_cases hr : r = r'
      · subst hr
        have : A.a x r ∘ₗ A.b x r = LinearMap.id :=
          LinearMap.ext fun u => by rw [LinearMap.comp_apply, A.orth, ite_eq_left rfl]; rfl
        rw [this, LinearMap.rTensor_id, LinearMap.id_apply, (B x).orth]
        simp
      · have : A.a x r ∘ₗ A.b x r' = 0 :=
          LinearMap.ext fun u => by rw [LinearMap.comp_apply, A.orth, ite_eq_right hr]; rfl
        rw [this]
        simp [hr]
    · have : A.a x r ∘ₗ A.b x' r' = 0 := LinearMap.ext fun u => A.cross hτ hx r r' u
      rw [this]
      simp [hx]

/-- The tree `V ⊗ (W → x) → y`. -/
noncomputable def Decomp.rtree (hτ : Distinct τ) (A : Decomp ω τ R)
    (B : ∀ x, Decomp (ν.tprod (τ x)) τ (S x)) :
    Decomp (ν.tprod ω) τ (fun y => Σ x, R x × S x y) where
  a y i := (B i.1).a y i.2.2 ∘ₗ (A.a i.1 i.2.1).lTensor V
  b y i := (A.b i.1 i.2.1).lTensor V ∘ₗ (B i.1).b y i.2.2
  ha y i := Comm.comp ((B i.1).ha y i.2.2) (comm_lTensor ν (A.ha i.1 i.2.1))
  hb y i := Comm.comp (comm_lTensor ν (A.hb i.1 i.2.1)) ((B i.1).hb y i.2.2)
  complete t := by
    rw [sum_lab₂]
    have h1 : ∀ j : Σ x, R x, ∑ k : Σ y, S j.1 y, (A.b j.1 j.2).lTensor V ((B j.1).b k.1 k.2
        ((B j.1).a k.1 k.2 ((A.a j.1 j.2).lTensor V t)))
        = (A.b j.1 j.2).lTensor V ((A.a j.1 j.2).lTensor V t) := by
      intro j
      rw [← map_sum, (B j.1).complete]
    simp only [LinearMap.comp_apply, h1]
    clear h1
    induction t using TensorProduct.inductionOn with
    | tmul v w =>
      simp only [LinearMap.lTensor_tmul, ← TensorProduct.tmul_sum, A.complete]
    | add p q hp hq => simp only [map_add, Finset.sum_add_distrib, hp, hq]
  orth y i j v := by
    obtain ⟨x, r, s⟩ := i
    obtain ⟨x', r', s'⟩ := j
    simp only [LinearMap.comp_apply]
    rw [← LinearMap.lTensor_comp_apply]
    by_cases hx : x = x'
    · subst hx
      by_cases hr : r = r'
      · subst hr
        have : A.a x r ∘ₗ A.b x r = LinearMap.id :=
          LinearMap.ext fun u => by rw [LinearMap.comp_apply, A.orth, ite_eq_left rfl]; rfl
        rw [this, LinearMap.lTensor_id, LinearMap.id_apply, (B x).orth]
        simp
      · have : A.a x r ∘ₗ A.b x r' = 0 :=
          LinearMap.ext fun u => by rw [LinearMap.comp_apply, A.orth, ite_eq_right hr]; rfl
        rw [this]
        simp [hr]
    · have : A.a x r ∘ₗ A.b x' r' = 0 := LinearMap.ext fun u => A.cross hτ hx r r' u
      rw [this]
      simp [hx]

/-! ### Gauge matrices compose -/

omit [DecidableEq C] in
/-- **Composition**: the gauge matrix from `D` to `D''` is the product through `D'`. -/
theorem gaugeMat_trans (hτ : Distinct τ) (D : Decomp ω τ R) (D' : Decomp ω τ R')
    (D'' : Decomp ω τ R'') (y : C) :
    gaugeMat D D'' y = gaugeMat D' D'' y * gaugeMat D D' y := by
  ext1 r t
  apply Subtype.ext
  refine LinearMap.ext fun v => ?_
  have h := D'.expand hτ y (D''.a y r) (D''.ha y r) (D.b y t v)
  rw [Matrix.mul_apply]
  simp only [AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply]
  exact h

omit [DecidableEq C] in
lemma gaugeMat_apply (D : Decomp ω τ R) (D' : Decomp ω τ R') (y : C) (r : R' y)
    (t : R y) (v : X y) : (gaugeMat D D' y r t).1 v = D'.a y r (D.b y t v) := rfl

omit [DecidableEq C] in
/-- Transport does not change the gauge matrix. -/
theorem gaugeMat_pull (D : Decomp ω τ R) (D' : Decomp ω τ R') (e : W' ≃ₗ[ℂ] W)
    (he : Comm ω' ω e.toLinearMap) (y : C) :
    gaugeMat (D.pull e he) (D'.pull e he) y = gaugeMat D D' y := by
  ext1 r t
  apply Subtype.ext
  refine LinearMap.ext fun v => ?_
  change D'.a y r (e (e.symm (D.b y t v))) = D'.a y r (D.b y t v)
  rw [LinearEquiv.apply_symm_apply]

/-- **Edge of the first kind**: a change of the inner tree. The entry is the inner gauge matrix
(inner 6j, in `D` of the inner channel), carried through the outer coupling. -/
theorem edge_inner (hτ : Distinct τ) (P : Decomp ω τ R) (Q : Decomp ω τ R')
    (B : ∀ x, Decomp ((τ x).tprod ν) τ (S x)) (u x : C) (r' : R' x) (t' : S x u) (r : R x)
    (t : S x u) (v : X u) :
    (gaugeMat (P.tree hτ B) (Q.tree hτ B) u ⟨x, r', t'⟩ ⟨x, r, t⟩).1 v
      = (B x).a u t' ((gaugeMat P Q x r' r).1.rTensor V ((B x).b u t v)) := by
  change (B x).a u t' ((Q.a x r').rTensor V ((P.b x r).rTensor V ((B x).b u t v))) = _
  rw [← LinearMap.rTensor_comp_apply]
  rfl

theorem edge_inner_zero (hτ : Distinct τ) (P : Decomp ω τ R) (Q : Decomp ω τ R')
    (B : ∀ x, Decomp ((τ x).tprod ν) τ (S x)) (u : C) {x x' : C} (h : x' ≠ x) (r' : R' x')
    (t' : S x' u) (r : R x) (t : S x u) :
    gaugeMat (P.tree hτ B) (Q.tree hτ B) u ⟨x', r', t'⟩ ⟨x, r, t⟩ = 0 := by
  apply Subtype.ext
  refine LinearMap.ext fun v => ?_
  change (B x').a u t' ((Q.a x' r').rTensor V ((P.b x r).rTensor V ((B x).b u t v))) = 0
  have hc : Comm (τ x) (τ x') (Q.a x' r' ∘ₗ P.b x r) := Comm.comp (Q.ha x' r') (P.hb x r)
  have h0 := (schur (hτ.1 x) (hτ.1 x') _ hc).resolve_right (hτ.2 x x' (Ne.symm h) _ hc)
  rw [← LinearMap.rTensor_comp_apply, h0]
  simp

/-- The same for right trees. -/
theorem edge_inner_right (hτ : Distinct τ) (P : Decomp ω τ R) (Q : Decomp ω τ R')
    (B : ∀ x, Decomp (ν.tprod (τ x)) τ (S x)) (u x : C) (r' : R' x) (t' : S x u) (r : R x)
    (t : S x u) (v : X u) :
    (gaugeMat (P.rtree hτ B) (Q.rtree hτ B) u ⟨x, r', t'⟩ ⟨x, r, t⟩).1 v
      = (B x).a u t' ((gaugeMat P Q x r' r).1.lTensor V ((B x).b u t v)) := by
  change (B x).a u t' ((Q.a x r').lTensor V ((P.b x r).lTensor V ((B x).b u t v))) = _
  rw [← LinearMap.lTensor_comp_apply]
  rfl

/-! ### The pentagon -/

section Four

variable {V₁ V₂ V₃ V₄ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
variable [AddCommGroup V₃] [Module ℂ V₃] [AddCommGroup V₄] [Module ℂ V₄]
variable {ρ₁ : Cor anti V₁} {ρ₂ : Cor anti V₂} {ρ₃ : Cor anti V₃} {ρ₄ : Cor anti V₄}
variable {R₁₂ R₂₃ R₃₄ : C → Type*} [∀ x, Fintype (R₁₂ x)] [∀ x, DecidableEq (R₁₂ x)]
variable [∀ x, Fintype (R₂₃ x)] [∀ x, DecidableEq (R₂₃ x)]
variable [∀ x, Fintype (R₃₄ x)] [∀ x, DecidableEq (R₃₄ x)]
variable [Fintype (Σ x, R₁₂ x)] [Fintype (Σ x, R₂₃ x)] [Fintype (Σ x, R₃₄ x)]
variable {S₁ S₂ S₃ S₄ : C → C → Type*} [∀ x y, Fintype (S₁ x y)] [∀ x y, DecidableEq (S₁ x y)]
variable [∀ x y, Fintype (S₂ x y)] [∀ x y, DecidableEq (S₂ x y)]
variable [∀ x y, Fintype (S₃ x y)] [∀ x y, DecidableEq (S₃ x y)]
variable [∀ x y, Fintype (S₄ x y)] [∀ x y, DecidableEq (S₄ x y)]
variable {S₅ : C → C → C → Type*} [∀ x z y, Fintype (S₅ x z y)] [∀ x z y, DecidableEq (S₅ x z y)]
variable [∀ x, Fintype (Σ y, S₁ x y)] [∀ x, Fintype (Σ y, S₂ x y)]
variable [∀ x, Fintype (Σ y, S₃ x y)] [∀ x, Fintype (Σ y, S₄ x y)]
variable [∀ x z, Fintype (Σ y, S₅ x z y)]

lemma comm_assoc₄ (ρ₁ : Cor anti V₁) (ρ₂ : Cor anti V₂) (ρ₃ : Cor anti V₃) (ρ₄ : Cor anti V₄) :
    Comm (((ρ₁.tprod ρ₂).tprod ρ₃).tprod ρ₄) ((ρ₁.tprod (ρ₂.tprod ρ₃)).tprod ρ₄)
      ((TensorProduct.assoc ℂ V₁ V₂ V₃).rTensor V₄).toLinearMap :=
  comm_rTensor ρ₄ (comm_assoc ρ₁ ρ₂ ρ₃)

/-- All elementary couplings used in the pentagon (one convention for each). -/
structure Data (τ : ∀ x, Cor anti (X x)) (ρ₁ : Cor anti V₁) (ρ₂ : Cor anti V₂)
    (ρ₃ : Cor anti V₃) (ρ₄ : Cor anti V₄) (R₁₂ R₂₃ R₃₄ : C → Type*)
    (S₁ S₂ S₃ S₄ : C → C → Type*) (S₅ : C → C → C → Type*)
    [∀ x, Fintype (R₁₂ x)] [∀ x, DecidableEq (R₁₂ x)] [∀ x, Fintype (R₂₃ x)]
    [∀ x, DecidableEq (R₂₃ x)] [∀ x, Fintype (R₃₄ x)] [∀ x, DecidableEq (R₃₄ x)]
    [∀ x y, Fintype (S₁ x y)] [∀ x y, DecidableEq (S₁ x y)] [∀ x y, Fintype (S₂ x y)]
    [∀ x y, DecidableEq (S₂ x y)] [∀ x y, Fintype (S₃ x y)] [∀ x y, DecidableEq (S₃ x y)]
    [∀ x y, Fintype (S₄ x y)] [∀ x y, DecidableEq (S₄ x y)]
    [∀ x z y, Fintype (S₅ x z y)] [∀ x z y, DecidableEq (S₅ x z y)]
    [Fintype (Σ x, R₁₂ x)] [Fintype (Σ x, R₂₃ x)] [Fintype (Σ x, R₃₄ x)]
    [∀ x, Fintype (Σ y, S₁ x y)] [∀ x, Fintype (Σ y, S₂ x y)]
    [∀ x, Fintype (Σ y, S₃ x y)] [∀ x, Fintype (Σ y, S₄ x y)]
    [∀ x z, Fintype (Σ y, S₅ x z y)] where
  A₁₂ : Decomp (ρ₁.tprod ρ₂) τ R₁₂
  A₂₃ : Decomp (ρ₂.tprod ρ₃) τ R₂₃
  A₃₄ : Decomp (ρ₃.tprod ρ₄) τ R₃₄
  B₁ : ∀ x, Decomp (ρ₁.tprod (τ x)) τ (S₁ x)
  B₂ : ∀ x, Decomp (ρ₂.tprod (τ x)) τ (S₂ x)
  B₃ : ∀ x, Decomp ((τ x).tprod ρ₃) τ (S₃ x)
  B₄ : ∀ x, Decomp ((τ x).tprod ρ₄) τ (S₄ x)
  B₅ : ∀ x z, Decomp ((τ x).tprod (τ z)) τ (S₅ x z)

variable (hτ : Distinct τ) (Z : Data τ ρ₁ ρ₂ ρ₃ ρ₄ R₁₂ R₂₃ R₃₄ S₁ S₂ S₃ S₄ S₅)

/-- `((12)3)4`. -/
noncomputable def T₁ := (Z.A₁₂.tree hτ Z.B₃).tree hτ Z.B₄
/-- `(1(23))4`. -/
noncomputable def T₂ := ((Z.A₂₃.rtree hτ Z.B₁).pull _ (comm_assoc ρ₁ ρ₂ ρ₃)).tree hτ Z.B₄
/-- `1((23)4)`. -/
noncomputable def T₃ := Decomp.pull (W' := ((V₁ ⊗[ℂ] V₂) ⊗[ℂ] V₃) ⊗[ℂ] V₄)
  (((Z.A₂₃.tree hτ Z.B₄).rtree hτ Z.B₁).pull _ (comm_assoc ρ₁ (ρ₂.tprod ρ₃) ρ₄))
  ((TensorProduct.assoc ℂ V₁ V₂ V₃).rTensor V₄) (comm_assoc₄ ρ₁ ρ₂ ρ₃ ρ₄)
/-- `1(2(34))`. -/
noncomputable def T₄ := Decomp.pull (W' := ((V₁ ⊗[ℂ] V₂) ⊗[ℂ] V₃) ⊗[ℂ] V₄)
  ((((Z.A₃₄.rtree hτ Z.B₂).pull _ (comm_assoc ρ₂ ρ₃ ρ₄)).rtree hτ Z.B₁).pull _
    (comm_assoc ρ₁ (ρ₂.tprod ρ₃) ρ₄))
  ((TensorProduct.assoc ℂ V₁ V₂ V₃).rTensor V₄) (comm_assoc₄ ρ₁ ρ₂ ρ₃ ρ₄)
/-- `(12)(34)`. -/
noncomputable def T₅ := (Z.A₁₂.tree hτ fun x => Z.A₃₄.rtree hτ (Z.B₅ x)).pull _
  (comm_assoc (ρ₁.tprod ρ₂) ρ₃ ρ₄)

/-- **Pentagon**, for matrices over the division algebra of the target channel `u`. -/
theorem pentagon (u : C) :
    gaugeMat (T₃ hτ Z) (T₄ hτ Z) u * gaugeMat (T₂ hτ Z) (T₃ hτ Z) u
        * gaugeMat (T₁ hτ Z) (T₂ hτ Z) u
      = gaugeMat (T₅ hτ Z) (T₄ hτ Z) u * gaugeMat (T₁ hτ Z) (T₅ hτ Z) u := by
  rw [← gaugeMat_trans hτ, ← gaugeMat_trans hτ, ← gaugeMat_trans hτ]

/-! ### The five edges

`T₁ → T₂` and `T₃ → T₄` change an inner tree. The other three leave one coupling unchanged (label
`x, r`), and are the 6j of three spaces one of which is the irreducible `x`. -/

omit [DecidableEq C] in
/-- `a x' r' ∘ b x r` is the identity for equal labels and zero otherwise. -/
lemma Decomp.ab_same (D : Decomp ω τ R) (x : C) (r : R x) : D.a x r ∘ₗ D.b x r = LinearMap.id :=
  LinearMap.ext fun u => by rw [LinearMap.comp_apply, D.orth, ite_eq_left rfl]; rfl

omit [DecidableEq C] in
lemma Decomp.ab_zero (hτ : Distinct τ) (D : Decomp ω τ R) {i j : Σ x, R x} (h : i ≠ j) :
    D.a i.1 i.2 ∘ₗ D.b j.1 j.2 = 0 := by
  obtain ⟨x, r⟩ := i
  obtain ⟨y, s⟩ := j
  refine LinearMap.ext fun u => ?_
  by_cases hx : x = y
  · subst hx
    have : r ≠ s := fun q => h (by rw [q])
    rw [LinearMap.comp_apply, D.orth, ite_eq_right this]; rfl
  · exact D.cross hτ hx r s u

/-- `T₁ → T₂`: inner 6j of `1, 2, 3` in the channel `y`. -/
theorem edge₁ (u y : C) (i' : Σ x, R₂₃ x × S₁ x y) (i : Σ x, R₁₂ x × S₃ x y) (t' t : S₄ y u)
    (v : X u) : (gaugeMat (T₁ hτ Z) (T₂ hτ Z) u ⟨y, i', t'⟩ ⟨y, i, t⟩).1 v
      = (Z.B₄ y).a u t' ((gaugeMat (Z.A₁₂.tree hτ Z.B₃)
          ((Z.A₂₃.rtree hτ Z.B₁).pull _ (comm_assoc ρ₁ ρ₂ ρ₃)) y i' i).1.rTensor V₄
            ((Z.B₄ y).b u t v)) := by
  rw [T₁, T₂]
  exact edge_inner hτ (Z.A₁₂.tree hτ Z.B₃) ((Z.A₂₃.rtree hτ Z.B₁).pull _ (comm_assoc ρ₁ ρ₂ ρ₃))
    Z.B₄ u y i' t' i t v

/-- `T₃ → T₄`: inner 6j of `2, 3, 4` in the channel `y`. -/
theorem edge₃ (u y : C) (i' : Σ x, R₃₄ x × S₂ x y) (i : Σ x, R₂₃ x × S₄ x y) (t' t : S₁ y u)
    (v : X u) : (gaugeMat (T₃ hτ Z) (T₄ hτ Z) u ⟨y, i', t'⟩ ⟨y, i, t⟩).1 v
      = (Z.B₁ y).a u t' ((gaugeMat (Z.A₂₃.tree hτ Z.B₄)
          ((Z.A₃₄.rtree hτ Z.B₂).pull _ (comm_assoc ρ₂ ρ₃ ρ₄)) y i' i).1.lTensor V₁
            ((Z.B₁ y).b u t v)) := by
  rw [T₃, T₄, gaugeMat_pull, gaugeMat_pull]
  exact edge_inner_right hτ (Z.A₂₃.tree hτ Z.B₄)
    ((Z.A₃₄.rtree hτ Z.B₂).pull _ (comm_assoc ρ₂ ρ₃ ρ₄)) Z.B₁ u y i' t' i t v

section Core

variable {Q P Y : Type*} [AddCommGroup Q] [Module ℂ Q] [AddCommGroup P] [Module ℂ P]
variable [AddCommGroup Y] [Module ℂ Y]

lemma core₂ (a : V₂ ⊗[ℂ] V₃ →ₗ[ℂ] P) (b : Q →ₗ[ℂ] V₂ ⊗[ℂ] V₃) (k : P ⊗[ℂ] V₄ →ₗ[ℂ] Y)
    (w : (V₁ ⊗[ℂ] Q) ⊗[ℂ] V₄) :
    (k ∘ₗ a.rTensor V₄).lTensor V₁ (TensorProduct.assoc ℂ V₁ (V₂ ⊗[ℂ] V₃) V₄
      ((TensorProduct.assoc ℂ V₁ V₂ V₃).rTensor V₄
        (((TensorProduct.assoc ℂ V₁ V₂ V₃).symm.toLinearMap ∘ₗ b.lTensor V₁).rTensor V₄ w)))
      = (k ∘ₗ (a ∘ₗ b).rTensor V₄).lTensor V₁ (TensorProduct.assoc ℂ V₁ Q V₄ w) := by
  have : (k ∘ₗ a.rTensor V₄).lTensor V₁ ∘ₗ (TensorProduct.assoc ℂ V₁ (V₂ ⊗[ℂ] V₃) V₄).toLinearMap ∘ₗ
      ((TensorProduct.assoc ℂ V₁ V₂ V₃).rTensor V₄).toLinearMap ∘ₗ
        ((TensorProduct.assoc ℂ V₁ V₂ V₃).symm.toLinearMap ∘ₗ b.lTensor V₁).rTensor V₄
      = (k ∘ₗ (a ∘ₗ b).rTensor V₄).lTensor V₁ ∘ₗ (TensorProduct.assoc ℂ V₁ Q V₄).toLinearMap := by
    refine TensorProduct.ext_threefold fun x q z => ?_
    simp
  exact LinearMap.congr_fun this w

lemma core₄ (a : V₁ ⊗[ℂ] V₂ →ₗ[ℂ] P) (b : Q →ₗ[ℂ] V₁ ⊗[ℂ] V₂) (w : (Q ⊗[ℂ] V₃) ⊗[ℂ] V₄) :
    a.rTensor (V₃ ⊗[ℂ] V₄) (TensorProduct.assoc ℂ (V₁ ⊗[ℂ] V₂) V₃ V₄
      ((b.rTensor V₃).rTensor V₄ w))
      = (a ∘ₗ b).rTensor (V₃ ⊗[ℂ] V₄) (TensorProduct.assoc ℂ Q V₃ V₄ w) := by
  have : a.rTensor (V₃ ⊗[ℂ] V₄) ∘ₗ (TensorProduct.assoc ℂ (V₁ ⊗[ℂ] V₂) V₃ V₄).toLinearMap ∘ₗ
      (b.rTensor V₃).rTensor V₄
      = (a ∘ₗ b).rTensor (V₃ ⊗[ℂ] V₄) ∘ₗ (TensorProduct.assoc ℂ Q V₃ V₄).toLinearMap := by
    refine TensorProduct.ext_threefold fun x q z => ?_
    simp
  exact LinearMap.congr_fun this w

lemma core₅ (a : V₃ ⊗[ℂ] V₄ →ₗ[ℂ] P) (b : Q →ₗ[ℂ] V₃ ⊗[ℂ] V₄) (k : V₂ ⊗[ℂ] P →ₗ[ℂ] Y)
    (w : (V₁ ⊗[ℂ] V₂) ⊗[ℂ] Q) :
    ((k ∘ₗ a.lTensor V₂) ∘ₗ (TensorProduct.assoc ℂ V₂ V₃ V₄).toLinearMap).lTensor V₁
      (TensorProduct.assoc ℂ V₁ (V₂ ⊗[ℂ] V₃) V₄ ((TensorProduct.assoc ℂ V₁ V₂ V₃).rTensor V₄
        ((TensorProduct.assoc ℂ (V₁ ⊗[ℂ] V₂) V₃ V₄).symm (b.lTensor (V₁ ⊗[ℂ] V₂) w))))
      = (k ∘ₗ (a ∘ₗ b).lTensor V₂).lTensor V₁ (TensorProduct.assoc ℂ V₁ V₂ Q w) := by
  -- the associativity of four factors
  have h : ∀ (p : V₁ ⊗[ℂ] V₂) (c : V₃ ⊗[ℂ] V₄),
      ((k ∘ₗ a.lTensor V₂) ∘ₗ (TensorProduct.assoc ℂ V₂ V₃ V₄).toLinearMap).lTensor V₁
        (TensorProduct.assoc ℂ V₁ (V₂ ⊗[ℂ] V₃) V₄ ((TensorProduct.assoc ℂ V₁ V₂ V₃).rTensor V₄
          ((TensorProduct.assoc ℂ (V₁ ⊗[ℂ] V₂) V₃ V₄).symm (p ⊗ₜ c))))
        = (k ∘ₗ a.lTensor V₂).lTensor V₁ (TensorProduct.assoc ℂ V₁ V₂ (V₃ ⊗[ℂ] V₄) (p ⊗ₜ c)) := by
    intro p c
    induction p using TensorProduct.inductionOn with
    | tmul x y =>
      induction c using TensorProduct.inductionOn with
      | tmul z t => simp
      | add c d hc hd => simp only [TensorProduct.tmul_add, map_add, hc, hd]
    | add p q hp hq => simp only [TensorProduct.add_tmul, map_add, hp, hq]
  induction w using TensorProduct.inductionOn with
  | tmul p q =>
    rw [LinearMap.lTensor_tmul, h]
    induction p using TensorProduct.inductionOn with
    | tmul x y => simp
    | add p p' hp hp' => simp only [TensorProduct.add_tmul, map_add, hp, hp']
  | add w w' hw hw' => simp only [map_add, hw, hw']

end Core

/-- `T₂ → T₃`, general labels: the product `a ∘ b` of the two couplings `(23)` stands inside. -/
lemma edge₂_entry (u y z : C) (i j : Σ x, R₂₃ x) (s : S₁ i.1 y) (t : S₄ y u) (s' : S₄ j.1 z)
    (t' : S₁ z u) (v : X u) :
    (gaugeMat (T₂ hτ Z) (T₃ hτ Z) u ⟨z, ⟨j.1, j.2, s'⟩, t'⟩ ⟨y, ⟨i.1, i.2, s⟩, t⟩).1 v
      = (Z.B₁ z).a u t' (((Z.B₄ j.1).a z s' ∘ₗ
          (Z.A₂₃.a j.1 j.2 ∘ₗ Z.A₂₃.b i.1 i.2).rTensor V₄).lTensor V₁
            (TensorProduct.assoc ℂ V₁ (X i.1) V₄
              (((Z.B₁ i.1).b y s).rTensor V₄ ((Z.B₄ y).b u t v)))) := by
  rw [← core₂, ← LinearMap.rTensor_comp_apply, LinearMap.comp_assoc]
  rfl

/-- `T₂ → T₃`: 6j of `1, x, 4`, with `x` the channel of `(23)`; its label `(x, r)` is unchanged. -/
theorem edge₂ (u x y z : C) (r : R₂₃ x) (s : S₁ x y) (t : S₄ y u) (s' : S₄ x z) (t' : S₁ z u) :
    gaugeMat (T₂ hτ Z) (T₃ hτ Z) u ⟨z, ⟨x, r, s'⟩, t'⟩ ⟨y, ⟨x, r, s⟩, t⟩
      = gaugeMat ((Z.B₁ x).tree hτ Z.B₄)
          (((Z.B₄ x).rtree hτ Z.B₁).pull _ (comm_assoc ρ₁ (τ x) ρ₄)) u ⟨z, s', t'⟩ ⟨y, s, t⟩ := by
  apply Subtype.ext
  refine LinearMap.ext fun v => ?_
  rw [edge₂_entry hτ Z u y z ⟨x, r⟩ ⟨x, r⟩ s t s' t' v, Z.A₂₃.ab_same, LinearMap.rTensor_id,
    LinearMap.comp_id]
  rfl

theorem edge₂_zero (u y z : C) {i j : Σ x, R₂₃ x} (h : j ≠ i) (s : S₁ i.1 y) (t : S₄ y u)
    (s' : S₄ j.1 z) (t' : S₁ z u) :
    gaugeMat (T₂ hτ Z) (T₃ hτ Z) u ⟨z, ⟨j.1, j.2, s'⟩, t'⟩ ⟨y, ⟨i.1, i.2, s⟩, t⟩ = 0 := by
  apply Subtype.ext
  refine LinearMap.ext fun v => ?_
  rw [edge₂_entry, Z.A₂₃.ab_zero hτ h]
  simp

lemma edge₄_entry (u y z : C) (i j : Σ x, R₁₂ x) (s : S₃ i.1 y) (t : S₄ y u) (m : R₃₄ z)
    (n : S₅ j.1 z u) (v : X u) :
    (gaugeMat (T₁ hτ Z) (T₅ hτ Z) u ⟨j.1, j.2, ⟨z, m, n⟩⟩ ⟨y, ⟨i.1, i.2, s⟩, t⟩).1 v
      = (Z.A₃₄.rtree hτ (Z.B₅ j.1)).a u ⟨z, m, n⟩
          ((Z.A₁₂.a j.1 j.2 ∘ₗ Z.A₁₂.b i.1 i.2).rTensor (V₃ ⊗[ℂ] V₄)
            (TensorProduct.assoc ℂ (X i.1) V₃ V₄
              (((Z.B₃ i.1).b y s).rTensor V₄ ((Z.B₄ y).b u t v)))) := by
  rw [← core₄, ← LinearMap.rTensor_comp_apply]
  rfl

/-- `T₁ → T₅`: 6j of `x, 3, 4`, with `x` the channel of `(12)`. -/
theorem edge₄ (u x y z : C) (r : R₁₂ x) (s : S₃ x y) (t : S₄ y u) (m : R₃₄ z) (n : S₅ x z u) :
    gaugeMat (T₁ hτ Z) (T₅ hτ Z) u ⟨x, r, ⟨z, m, n⟩⟩ ⟨y, ⟨x, r, s⟩, t⟩
      = gaugeMat ((Z.B₃ x).tree hτ Z.B₄)
          ((Z.A₃₄.rtree hτ (Z.B₅ x)).pull _ (comm_assoc (τ x) ρ₃ ρ₄)) u ⟨z, m, n⟩ ⟨y, s, t⟩ := by
  apply Subtype.ext
  refine LinearMap.ext fun v => ?_
  rw [edge₄_entry hτ Z u y z ⟨x, r⟩ ⟨x, r⟩ s t m n v, Z.A₁₂.ab_same, LinearMap.rTensor_id]
  rfl

theorem edge₄_zero (u y z : C) {i j : Σ x, R₁₂ x} (h : j ≠ i) (s : S₃ i.1 y) (t : S₄ y u)
    (m : R₃₄ z) (n : S₅ j.1 z u) :
    gaugeMat (T₁ hτ Z) (T₅ hτ Z) u ⟨j.1, j.2, ⟨z, m, n⟩⟩ ⟨y, ⟨i.1, i.2, s⟩, t⟩ = 0 := by
  apply Subtype.ext
  refine LinearMap.ext fun v => ?_
  rw [edge₄_entry, Z.A₁₂.ab_zero hτ h]
  simp

lemma edge₅_entry (u x y : C) (i j : Σ z, R₃₄ z) (r : R₁₂ x) (n : S₅ x i.1 u) (s : S₂ j.1 y)
    (t : S₁ y u) (v : X u) :
    (gaugeMat (T₅ hτ Z) (T₄ hτ Z) u ⟨y, ⟨j.1, j.2, s⟩, t⟩ ⟨x, r, ⟨i.1, i.2, n⟩⟩).1 v
      = (Z.B₁ y).a u t (((Z.B₂ j.1).a y s ∘ₗ
          (Z.A₃₄.a j.1 j.2 ∘ₗ Z.A₃₄.b i.1 i.2).lTensor V₂).lTensor V₁
            (TensorProduct.assoc ℂ V₁ V₂ (X i.1)
              ((Z.A₁₂.b x r).rTensor (X i.1) ((Z.B₅ x i.1).b u n v)))) := by
  rw [← core₅]
  have e : (Z.A₃₄.b i.1 i.2).lTensor (V₁ ⊗[ℂ] V₂) ((Z.A₁₂.b x r).rTensor (X i.1)
      ((Z.B₅ x i.1).b u n v)) = (Z.A₁₂.b x r).rTensor (V₃ ⊗[ℂ] V₄)
        ((Z.A₃₄.b i.1 i.2).lTensor (X x) ((Z.B₅ x i.1).b u n v)) := by
    exact LinearMap.congr_fun ((LinearMap.lTensor_comp_rTensor _ _ _).trans
      (LinearMap.rTensor_comp_lTensor _ _ _).symm) ((Z.B₅ x i.1).b u n v)
  rw [e]
  rfl

/-- `T₅ → T₄`: 6j of `1, 2, z`, with `z` the channel of `(34)`. -/
theorem edge₅ (u x y z : C) (r : R₁₂ x) (m : R₃₄ z) (n : S₅ x z u) (s : S₂ z y) (t : S₁ y u) :
    gaugeMat (T₅ hτ Z) (T₄ hτ Z) u ⟨y, ⟨z, m, s⟩, t⟩ ⟨x, r, ⟨z, m, n⟩⟩
      = gaugeMat (Z.A₁₂.tree hτ fun x => Z.B₅ x z)
          (((Z.B₂ z).rtree hτ Z.B₁).pull _ (comm_assoc ρ₁ ρ₂ (τ z))) u ⟨y, s, t⟩ ⟨x, r, n⟩ := by
  apply Subtype.ext
  refine LinearMap.ext fun v => ?_
  rw [edge₅_entry hτ Z u x y ⟨z, m⟩ ⟨z, m⟩ r n s t v, Z.A₃₄.ab_same, LinearMap.lTensor_id,
    LinearMap.comp_id]
  rfl

theorem edge₅_zero (u x y : C) {i j : Σ z, R₃₄ z} (h : j ≠ i) (r : R₁₂ x) (n : S₅ x i.1 u)
    (s : S₂ j.1 y) (t : S₁ y u) :
    gaugeMat (T₅ hτ Z) (T₄ hτ Z) u ⟨y, ⟨j.1, j.2, s⟩, t⟩ ⟨x, r, ⟨i.1, i.2, n⟩⟩ = 0 := by
  apply Subtype.ext
  refine LinearMap.ext fun v => ?_
  rw [edge₅_entry, Z.A₃₄.ab_zero hτ h]
  simp

end Four

end Corep
