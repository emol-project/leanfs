import LeanFS.Vacuum

/-!
# Electrons in two shells

`⋀ⁿ(E × F)` is the sum of `⋀ᵏ E ⊗ ⋀ˡ F`, `k + l = n`, as corepresentations.
* `sumCor` : the orbitals of both shells. `wed` : `x ⊗ y ↦ x ∧ y`. `comm_wed`.
* `create_inl`, `create_inr` : `e ∧ (x ∧ y) = (e ∧ x) ∧ y`, `f ∧ (x ∧ y) = (-1)ᵏ x ∧ (f ∧ y)`.
* `wedPr` : the projections; `wedPr_same`, `wedPr_ne`, `wed_complete`, `comm_wedPr`.
* `form_wed` : the form of a product is the product of the forms; different `(k, l)` are orthogonal.
-/

open TensorProduct exteriorPower Corep
open Su2Corep (pair pair_coe comm_pair create_coe ι_comm)

namespace Corep

variable {G : Type*} [Group G] {anti : G → Bool}
variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

/-- **The orbitals of two shells.** -/
def sumCor (ρ : Cor anti E) (σ : Cor anti F) : Cor anti (E × F) where
  op :=
    { toFun := fun g => (ρ.op g).prodMap (σ.op g)
      map_one' := by rw [map_one, map_one]; rfl
      map_mul' := fun g h => by rw [map_mul, map_mul]; rfl }
  semilinear g c v := Prod.ext (ρ.semilinear g c v.1) (σ.semilinear g c v.2)

lemma comm_inl (ρ : Cor anti E) (σ : Cor anti F) : Comm ρ (sumCor ρ σ) (LinearMap.inl ℂ E F) := fun g _ =>
  Prod.ext rfl (map_zero (σ.op g)).symm
lemma comm_inr (ρ : Cor anti E) (σ : Cor anti F) : Comm σ (sumCor ρ σ) (LinearMap.inr ℂ E F) := fun g _ =>
  Prod.ext (map_zero (ρ.op g)).symm rfl
lemma comm_fst (ρ : Cor anti E) (σ : Cor anti F) : Comm (sumCor ρ σ) ρ (LinearMap.fst ℂ E F) := fun _ _ => rfl
lemma comm_snd (ρ : Cor anti E) (σ : Cor anti F) : Comm (sumCor ρ σ) σ (LinearMap.snd ℂ E F) := fun _ _ => rfl

lemma comm_extMap (hg : IsGrading anti) {ρ : Cor anti E} {σ : Cor anti F} {f : E →ₗ[ℂ] F} (hf : Comm ρ σ f) (n : ℕ) :
    Comm (extCor hg ρ n) (extCor hg σ n) (exteriorPower.map n f) := comm_of_det fun g v => by
  rw [ext_det, map_apply_ιMulti, map_apply_ιMulti, ext_det]
  congr 1; funext i; exact hf g (v i)

/-- `x ⊗ y ↦ x ∧ y`. -/
noncomputable def wed (E F : Type*) [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F] {k l n : ℕ}
    (h : k + l = n) : ⋀[ℂ]^k E ⊗[ℂ] ⋀[ℂ]^l F →ₗ[ℂ] ⋀[ℂ]^n (E × F) :=
  TensorProduct.lift ((pair h).compl₁₂ (exteriorPower.map k (LinearMap.inl ℂ E F))
    (exteriorPower.map l (LinearMap.inr ℂ E F)))

lemma wed_tmul {k l n : ℕ} (h : k + l = n) (x : ⋀[ℂ]^k E) (y : ⋀[ℂ]^l F) : wed E F h (x ⊗ₜ y)
    = pair h (exteriorPower.map k (LinearMap.inl ℂ E F) x) (exteriorPower.map l (LinearMap.inr ℂ E F) y) := rfl

lemma comm_wed (hg : IsGrading anti) (ρ : Cor anti E) (σ : Cor anti F) {k l n : ℕ} (h : k + l = n) :
    Comm ((extCor hg ρ k).tprod (extCor hg σ l)) (extCor hg (sumCor ρ σ) n) (wed E F h) :=
  comm_of_tmul fun g x y => by
    rw [wed_tmul, wed_tmul, comm_extMap hg (comm_inl ρ σ), comm_extMap hg (comm_inr ρ σ), comm_pair]

lemma map_create (f : E →ₗ[ℂ] F) (n : ℕ) (v : E) (x : ⋀[ℂ]^n E) :
    exteriorPower.map (n + 1) f (create E n (v ⊗ₜ x)) = create F n (f v ⊗ₜ exteriorPower.map n f x) :=
  det_induction (P := fun x => exteriorPower.map (n + 1) f (create E n (v ⊗ₜ x))
      = create F n (f v ⊗ₜ exteriorPower.map n f x))
    (fun a => by
      rw [create_det, map_apply_ιMulti, map_apply_ιMulti, create_det]
      congr 1; funext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl)
    (fun x y hx hy => by simp only [TensorProduct.tmul_add, map_add, hx, hy])
    (fun c x hx => by simp only [TensorProduct.tmul_smul, map_smul, hx]) x

variable {k l n : ℕ}

/-- **An electron in the first shell.** -/
theorem create_inl (h : k + l = n) (h' : k + 1 + l = n + 1) (v : E) (x : ⋀[ℂ]^k E) (y : ⋀[ℂ]^l F) :
    create (E × F) n ((v, 0) ⊗ₜ wed E F h (x ⊗ₜ y)) = wed E F h' (create E k (v ⊗ₜ x) ⊗ₜ y) := by
  apply Subtype.ext
  rw [create_coe, wed_tmul, wed_tmul, pair_coe, pair_coe, map_create, create_coe, mul_assoc]
  rfl

/-- **An electron in the second shell**, with the sign `(-1)ᵏ`. -/
theorem create_inr (h : k + l = n) (h' : k + (l + 1) = n + 1) (v : F) (x : ⋀[ℂ]^k E) (y : ⋀[ℂ]^l F) :
    create (E × F) n ((0, v) ⊗ₜ wed E F h (x ⊗ₜ y)) = (-1 : ℂ) ^ k • wed E F h' (x ⊗ₜ create F l (v ⊗ₜ y)) := by
  apply Subtype.ext
  rw [create_coe, wed_tmul, wed_tmul, Submodule.coe_smul, pair_coe, pair_coe, map_create, create_coe, ← mul_assoc,
    ι_comm, smul_mul_assoc, mul_assoc]
  rfl

/-- The number of electrons in each shell. -/
abbrev Occ (n : ℕ) := {p : ℕ × ℕ // p ∈ Finset.antidiagonal n}

lemma Occ.h (i : Occ n) : i.1.1 + i.1.2 = n := Finset.mem_antidiagonal.mp i.2

/-- The sum of the spaces of all occupations, with its instances fixed. -/
def WT (E F : Type*) [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F] (n : ℕ) : Type _ :=
  ∀ i : Occ n, ⋀[ℂ]^i.1.1 E ⊗[ℂ] ⋀[ℂ]^i.1.2 F

noncomputable instance (n : ℕ) : AddCommGroup (WT E F n) :=
  inferInstanceAs (AddCommGroup (∀ i : Occ n, ⋀[ℂ]^i.1.1 E ⊗[ℂ] ⋀[ℂ]^i.1.2 F))
noncomputable instance (n : ℕ) : Module ℂ (WT E F n) :=
  inferInstanceAs (Module ℂ (∀ i : Occ n, ⋀[ℂ]^i.1.1 E ⊗[ℂ] ⋀[ℂ]^i.1.2 F))
instance [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] (n : ℕ) : FiniteDimensional ℂ (WT E F n) :=
  inferInstanceAs (FiniteDimensional ℂ (∀ i : Occ n, ⋀[ℂ]^i.1.1 E ⊗[ℂ] ⋀[ℂ]^i.1.2 F))

/-- A part of the sum. -/
noncomputable def WT.pr (i : Occ n) : WT E F n →ₗ[ℂ] ⋀[ℂ]^i.1.1 E ⊗[ℂ] ⋀[ℂ]^i.1.2 F where
  toFun t := t i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- An element with one part. -/
noncomputable def WT.single (i : Occ n) (t : ⋀[ℂ]^i.1.1 E ⊗[ℂ] ⋀[ℂ]^i.1.2 F) : WT E F n := fun j =>
  (Pi.single i t : ∀ j : Occ n, ⋀[ℂ]^j.1.1 E ⊗[ℂ] ⋀[ℂ]^j.1.2 F) j

lemma WT.single_same (i : Occ n) (t : ⋀[ℂ]^i.1.1 E ⊗[ℂ] ⋀[ℂ]^i.1.2 F) : WT.pr i (WT.single i t) = t := by
  change (Pi.single i t : ∀ j : Occ n, ⋀[ℂ]^j.1.1 E ⊗[ℂ] ⋀[ℂ]^j.1.2 F) i = t
  rw [Pi.single_eq_same]

lemma WT.single_ne {i j : Occ n} (hj : j ≠ i) (t : ⋀[ℂ]^i.1.1 E ⊗[ℂ] ⋀[ℂ]^i.1.2 F) : WT.pr j (WT.single i t) = 0 := by
  change (Pi.single i t : ∀ j : Occ n, ⋀[ℂ]^j.1.1 E ⊗[ℂ] ⋀[ℂ]^j.1.2 F) j = 0
  rw [Pi.single_eq_of_ne hj]

/-- The sum over all occupations. -/
noncomputable def wedSum (E F : Type*) [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F] (n : ℕ) :
    WT E F n →ₗ[ℂ] ⋀[ℂ]^n (E × F) := ∑ i : Occ n, wed E F i.h ∘ₗ WT.pr i

lemma wedSum_apply (t : WT E F n) : wedSum E F n t = ∑ i : Occ n, wed E F i.h (WT.pr i t) := by simp [wedSum]

lemma wedSum_single (i : Occ n) (t : ⋀[ℂ]^i.1.1 E ⊗[ℂ] ⋀[ℂ]^i.1.2 F) :
    wedSum E F n (WT.single i t) = wed E F i.h t := by
  rw [wedSum_apply, Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)]
  · rw [WT.single_same]
  · rw [WT.single_ne hj, map_zero]

lemma wed_range (h : k + l = n) (t : ⋀[ℂ]^k E ⊗[ℂ] ⋀[ℂ]^l F) : wed E F h t ∈ LinearMap.range (wedSum E F n) :=
  ⟨WT.single (⟨(k, l), Finset.mem_antidiagonal.mpr h⟩ : Occ n) t, wedSum_single (n := n) ⟨(k, l), _⟩ t⟩

theorem wedSum_surjective (n : ℕ) : LinearMap.range (wedSum E F n) = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun w => ?_
  induction n with
  | zero =>
    obtain ⟨c, rfl⟩ := Sys.vac_span w
    refine Submodule.smul_mem _ c ?_
    have e : wed E F (add_zero 0) (ιMulti ℂ 0 0 ⊗ₜ ιMulti ℂ 0 0) = ιMulti ℂ 0 0 := by
      apply Subtype.ext
      rw [wed_tmul, pair_coe, map_apply_ιMulti, map_apply_ιMulti, ιMulti_apply_coe, ιMulti_apply_coe, ιMulti_apply_coe]
      simp
    exact e ▸ wed_range _ _
  | succ n ih =>
    refine det_induction (P := fun w => w ∈ LinearMap.range (wedSum E F (n + 1))) (fun a => ?_)
      (fun _ _ => Submodule.add_mem _) (fun c _ => Submodule.smul_mem _ c) w
    rw [show a = Matrix.vecCons (a 0) (Matrix.vecTail a) from (Matrix.cons_head_tail a).symm, ← create_det]
    obtain ⟨t, ht⟩ := ih (ιMulti ℂ n (Matrix.vecTail a))
    rw [← ht, wedSum_apply, TensorProduct.tmul_sum, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    generalize WT.pr i t = s
    induction s using TensorProduct.inductionOn with
    | add s s' hs hs' => rw [map_add, TensorProduct.tmul_add, map_add]; exact Submodule.add_mem _ hs hs'
    | tmul x y =>
      have hv : (a 0 : E × F) = ((a 0).1, 0) + (0, (a 0).2) := by simp
      have hi := i.h
      rw [hv, TensorProduct.add_tmul, map_add, create_inl i.h (by omega), create_inr i.h (by omega)]
      exact Submodule.add_mem _ (wed_range _ _) (Submodule.smul_mem _ _ (wed_range _ _))

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

lemma finrank_occ (n : ℕ) : Module.finrank ℂ (WT E F n) = Module.finrank ℂ (⋀[ℂ]^n (E × F)) := by
  refine Eq.trans (show _ = Module.finrank ℂ (∀ i : Occ n, ⋀[ℂ]^i.1.1 E ⊗[ℂ] ⋀[ℂ]^i.1.2 F) from rfl) ?_
  have h1 : ∀ i : Occ n, Module.finrank ℂ (⋀[ℂ]^i.1.1 E ⊗[ℂ] ⋀[ℂ]^i.1.2 F)
      = (Module.finrank ℂ E).choose i.1.1 * (Module.finrank ℂ F).choose i.1.2 := fun i => by
    rw [Module.finrank_tensorProduct, exteriorPower.finrank_eq, exteriorPower.finrank_eq]
  rw [Module.finrank_pi_fintype, exteriorPower.finrank_eq, Module.finrank_prod, Nat.add_choose_eq,
    Finset.sum_congr rfl fun i _ => h1 i]
  exact Finset.sum_coe_sort (Finset.antidiagonal n) fun p =>
    (Module.finrank ℂ E).choose p.1 * (Module.finrank ℂ F).choose p.2

/-- Surjective and equal dimensions. -/
lemma bijective_of_dim {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [FiniteDimensional ℂ A] [FiniteDimensional ℂ B] (f : A →ₗ[ℂ] B) (hd : Module.finrank ℂ A = Module.finrank ℂ B)
    (hs : LinearMap.range f = ⊤) : Function.Bijective f :=
  have h := LinearMap.range_eq_top.mp hs
  ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr h, h⟩

theorem wedSum_bijective (n : ℕ) : Function.Bijective (wedSum E F n) :=
  bijective_of_dim _ (finrank_occ n) (wedSum_surjective n)

/-- The projection to an occupation. -/
noncomputable def wedPr (E F : Type*) [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] (n : ℕ) (i : Occ n) :
    ⋀[ℂ]^n (E × F) →ₗ[ℂ] ⋀[ℂ]^i.1.1 E ⊗[ℂ] ⋀[ℂ]^i.1.2 F :=
  WT.pr i ∘ₗ (LinearEquiv.ofBijective _ (wedSum_bijective (E := E) (F := F) n)).symm.toLinearMap

lemma wedPr_wed (i j : Occ n) (t : ⋀[ℂ]^j.1.1 E ⊗[ℂ] ⋀[ℂ]^j.1.2 F) :
    wedPr E F n i (wed E F j.h t) = WT.pr i (WT.single j t) := by
  rw [← wedSum_single]
  exact congrArg (WT.pr i)
    ((LinearEquiv.ofBijective _ (wedSum_bijective (E := E) (F := F) n)).symm_apply_apply (WT.single j t))

theorem wedPr_same (i : Occ n) (t : ⋀[ℂ]^i.1.1 E ⊗[ℂ] ⋀[ℂ]^i.1.2 F) : wedPr E F n i (wed E F i.h t) = t := by
  rw [wedPr_wed, WT.single_same]

theorem wedPr_ne {i j : Occ n} (hj : i ≠ j) (t : ⋀[ℂ]^j.1.1 E ⊗[ℂ] ⋀[ℂ]^j.1.2 F) :
    wedPr E F n i (wed E F j.h t) = 0 := by
  rw [wedPr_wed, WT.single_ne hj]

theorem wed_complete (w : ⋀[ℂ]^n (E × F)) : ∑ i : Occ n, wed E F i.h (wedPr E F n i w) = w :=
  (wedSum_apply _).symm.trans ((LinearEquiv.ofBijective _ (wedSum_bijective (E := E) (F := F) n)).apply_symm_apply w)

lemma comm_wedPr (hg : IsGrading anti) (ρ : Cor anti E) (σ : Cor anti F) (i : Occ n) :
    Comm (extCor hg (sumCor ρ σ) n) ((extCor hg ρ i.1.1).tprod (extCor hg σ i.1.2)) (wedPr E F n i) := fun g w => by
  conv_lhs => rw [← wed_complete w]
  rw [map_sum, map_sum, Finset.sum_eq_single i _ (by simp)]
  · rw [← comm_wed hg ρ σ, wedPr_same]
  · intro j _ hj
    rw [← comm_wed hg ρ σ, wedPr_ne hj.symm]

/-! ### The form -/

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

/-- The form of the orbitals of both shells. -/
noncomputable def prodForm (β : Bil E) (γ : Bil F) : Bil (E × F) :=
  β.compl₁₂ (LinearMap.fst ℂ E F) (LinearMap.fst ℂ E F) + γ.compl₁₂ (LinearMap.snd ℂ E F) (LinearMap.snd ℂ E F)

lemma prodForm_apply (β : Bil E) (γ : Bil F) (u v : E × F) : prodForm β γ u v = β u.1 v.1 + γ u.2 v.2 := rfl

lemma wed_det (h : k + l = n) (a : Fin k → E) (b : Fin l → F) : wed E F h (ιMulti ℂ k a ⊗ₜ ιMulti ℂ l b)
    = ιMulti ℂ n (Fin.append (fun i => (a i, (0 : F))) (fun i => ((0 : E), b i)) ∘ Fin.cast h.symm) := by
  subst h
  rw [wed_tmul, map_apply_ιMulti, map_apply_ιMulti]
  exact wedge_det _ _

/-- **The form of a product is the product of the forms.** -/
theorem form_wed (β : Bil E) (γ : Bil F) (h : k + l = n) (x x' : ⋀[ℂ]^k E) (y y' : ⋀[ℂ]^l F) :
    extForm (prodForm β γ) n (wed E F h (x ⊗ₜ y)) (wed E F h (x' ⊗ₜ y')) = extForm β k x x' * extForm γ l y y' := by
  refine det_induction (P := fun x => extForm (prodForm β γ) n (wed E F h (x ⊗ₜ y)) (wed E F h (x' ⊗ₜ y'))
    = extForm β k x x' * extForm γ l y y') (fun a => ?_)
    (fun p q hp hq => by simp only [TensorProduct.add_tmul, map_add, LinearMap.add_apply, hp, hq, add_mul])
    (fun c p hp => by simp only [← TensorProduct.smul_tmul', map_smul, LinearMap.smul_apply, hp, smul_eq_mul,
        mul_assoc]) x
  refine det_induction (P := fun x' => extForm (prodForm β γ) n (wed E F h (_ ⊗ₜ y)) (wed E F h (x' ⊗ₜ y'))
    = extForm β k _ x' * extForm γ l y y') (fun a' => ?_)
    (fun p q hp hq => by simp only [TensorProduct.add_tmul, map_add, hp, hq, add_mul])
    (fun c p hp => by simp only [← TensorProduct.smul_tmul', map_smul, hp, smul_eq_mul, mul_assoc]) x'
  refine det_induction (P := fun y => extForm (prodForm β γ) n (wed E F h (_ ⊗ₜ y)) (wed E F h (_ ⊗ₜ y'))
    = extForm β k _ _ * extForm γ l y y') (fun b => ?_)
    (fun p q hp hq => by simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, hp, hq, mul_add])
    (fun c p hp => by simp only [TensorProduct.tmul_smul, map_smul, LinearMap.smul_apply, hp, smul_eq_mul]; ring) y
  refine det_induction (P := fun y' => extForm (prodForm β γ) n (wed E F h (_ ⊗ₜ _)) (wed E F h (_ ⊗ₜ y'))
    = extForm β k _ _ * extForm γ l _ y') (fun b' => ?_)
    (fun p q hp hq => by simp only [TensorProduct.tmul_add, map_add, hp, hq, mul_add])
    (fun c p hp => by simp only [TensorProduct.tmul_smul, map_smul, hp, smul_eq_mul]; ring) y'
  subst h
  rw [wed_det, wed_det, extForm_det, extForm_det, extForm_det, ← Matrix.det_fromBlocks_zero₂₁ _ 0,
    ← Matrix.det_submatrix_equiv_self finSumFinEquiv]
  congr 1
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [prodForm_apply]

lemma form_map {β : Bil E} {f g : E →ₗ[ℂ] E} (hfg : ∀ u w, β (f u) w = β u (g w)) (n : ℕ) (x y : ⋀[ℂ]^n E) :
    extForm β n (exteriorPower.map n f x) y = extForm β n x (exteriorPower.map n g y) :=
  LinearMap.congr_fun₂ (f := extForm β n ∘ₗ exteriorPower.map n f) (g := (extForm β n).compl₂ (exteriorPower.map n g))
    (det_ext₂ fun a b => by
      change extForm β n (exteriorPower.map n f _) _ = extForm β n _ (exteriorPower.map n g _)
      rw [map_apply_ιMulti, map_apply_ιMulti, extForm_det, extForm_det]
      congr 1; ext i j; exact hfg _ _) x y

/-- The first shell scaled by 2 counts its electrons. -/
lemma scale_wed (h : k + l = n) (t : ⋀[ℂ]^k E ⊗[ℂ] ⋀[ℂ]^l F) :
    exteriorPower.map n (((2 : ℂ) • LinearMap.id (M := E)).prodMap (LinearMap.id (M := F))) (wed E F h t)
      = (2 : ℂ) ^ k • wed E F h t := by
  set m := exteriorPower.map n (((2 : ℂ) • (LinearMap.id : E →ₗ[ℂ] E)).prodMap (LinearMap.id : F →ₗ[ℂ] F))
  induction t using TensorProduct.inductionOn with
  | add p q hp hq => rw [map_add, map_add, hp, hq, smul_add]
  | tmul x y =>
    refine det_induction (P := fun x => m (wed E F h (x ⊗ₜ y)) = (2 : ℂ) ^ k • wed E F h (x ⊗ₜ y)) (fun a => ?_)
      (fun p q hp hq => by simp only [TensorProduct.add_tmul, map_add, hp, hq, smul_add])
      (fun c p hp => by simp only [← TensorProduct.smul_tmul', map_smul, hp]; rw [smul_comm]) x
    refine det_induction (P := fun y => m (wed E F h (ιMulti ℂ k a ⊗ₜ y)) = (2 : ℂ) ^ k • wed E F h (ιMulti ℂ k a ⊗ₜ y))
        (fun b => ?_)
      (fun p q hp hq => by simp only [TensorProduct.tmul_add, map_add, hp, hq, smul_add])
      (fun c p hp => by simp only [TensorProduct.tmul_smul, map_smul, hp]; rw [smul_comm]) y
    have e : (2 : ℂ) ^ k • ιMulti ℂ k a = ιMulti ℂ k fun i => (2 : ℂ) • a i := by
      rw [(ιMulti ℂ k).map_smul_univ (fun _ => (2 : ℂ)) a]; simp
    rw [← map_smul, TensorProduct.smul_tmul', e, wed_det, wed_det, map_apply_ιMulti]
    congr 1
    funext i
    subst h
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

/-- **Different occupations are orthogonal.** -/
theorem form_wed_ne (β : Bil E) (γ : Bil F) {k' l' : ℕ} (h : k + l = n) (h' : k' + l' = n) (hk : k ≠ k')
    (t : ⋀[ℂ]^k E ⊗[ℂ] ⋀[ℂ]^l F) (t' : ⋀[ℂ]^k' E ⊗[ℂ] ⋀[ℂ]^l' F) :
    extForm (prodForm β γ) n (wed E F h t) (wed E F h' t') = 0 := by
  have e := form_map (β := prodForm β γ) (f := ((2 : ℂ) • LinearMap.id).prodMap LinearMap.id)
    (g := ((2 : ℂ) • LinearMap.id).prodMap LinearMap.id) (fun u w => by simp [prodForm_apply]) n (wed E F h t)
        (wed E F h' t')
  rw [scale_wed, scale_wed, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← sub_eq_zero,
    ← sub_mul] at e
  refine (mul_eq_zero.mp e).resolve_left fun h0 => hk ?_
  have h2 : (2 : ℕ) ^ k = 2 ^ k' := by exact_mod_cast sub_eq_zero.mp h0
  exact Nat.pow_right_injective le_rfl h2

end Corep
