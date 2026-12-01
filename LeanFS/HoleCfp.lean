import LeanFS.Holes

/-!
# The wedge product into a fixed top, and moving one electron across

* `create_hole` : `(v ∧ x) ∧ y = (-1)^k x ∧ (v ∧ y)`; `pair_left`, `pair_right` : nondegenerate.
-/

open TensorProduct exteriorPower Corep

namespace Su2Corep

/-! ### The wedge product into a fixed top -/

section Cast

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- Equal numbers of electrons. -/
noncomputable def castE {a b : ℕ} (h : a = b) : ⋀[ℂ]^a E →ₗ[ℂ] ⋀[ℂ]^b E :=
  h ▸ LinearMap.id

lemma castE_coe {a b : ℕ} (h : a = b) (x : ⋀[ℂ]^a E) :
    (castE h x : ExteriorAlgebra ℂ E) = x := by subst h; rfl

/-- The wedge product into `⋀ⁿ`. -/
noncomputable def pair {k l n : ℕ} (h : k + l = n) : ⋀[ℂ]^k E →ₗ[ℂ] ⋀[ℂ]^l E →ₗ[ℂ] ⋀[ℂ]^n E :=
  (wedge ℂ E k l).compr₂ (castE h)

lemma pair_coe {k l n : ℕ} (h : k + l = n) (x : ⋀[ℂ]^k E) (y : ⋀[ℂ]^l E) :
    (pair h x y : ExteriorAlgebra ℂ E) = x * y := castE_coe h _

lemma create_coe (n : ℕ) (v : E) (x : ⋀[ℂ]^n E) :
    (create E n (v ⊗ₜ x) : ExteriorAlgebra ℂ E) = ExteriorAlgebra.ι ℂ v * x :=
  det_induction (P := fun x => (create E n (v ⊗ₜ x) : ExteriorAlgebra ℂ E) = ExteriorAlgebra.ι ℂ v * x)
    (fun a => by rw [create_det]; exact ExteriorAlgebra.ιMulti_succ_apply _)
    (fun x y hx hy => by
      rw [TensorProduct.tmul_add, map_add, Submodule.coe_add, hx, hy, Submodule.coe_add, mul_add])
    (fun c x hx => by
      rw [TensorProduct.tmul_smul, map_smul, Submodule.coe_smul, hx, Submodule.coe_smul,
        mul_smul_comm]) x

lemma ι_comm (k : ℕ) (v : E) (x : ⋀[ℂ]^k E) : (ExteriorAlgebra.ι ℂ v * x : ExteriorAlgebra ℂ E)
    = (-1 : ℂ) ^ k • (x * ExteriorAlgebra.ι ℂ v) := by
  refine det_induction (P := fun x : ⋀[ℂ]^k E => (ExteriorAlgebra.ι ℂ v * x : ExteriorAlgebra ℂ E)
    = (-1 : ℂ) ^ k • (x * ExteriorAlgebra.ι ℂ v)) (fun a => ?_) (fun x y hx hy => ?_)
    (fun c x hx => ?_) x
  · rw [ιMulti_apply_coe]
    induction k with
    | zero => simp
    | succ k ih =>
      have hs : (ExteriorAlgebra.ι ℂ v * ExteriorAlgebra.ι ℂ (a 0) : ExteriorAlgebra ℂ E)
          = -(ExteriorAlgebra.ι ℂ (a 0) * ExteriorAlgebra.ι ℂ v) :=
        eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap v (a 0))
      rw [ExteriorAlgebra.ιMulti_succ_apply, ← mul_assoc, hs, neg_mul, mul_assoc,
        ih (ιMulti ℂ k (Matrix.vecTail a)) (Matrix.vecTail a), mul_smul_comm, pow_succ, mul_assoc]
      module
  · rw [Submodule.coe_add, mul_add, hx, hy, add_mul, smul_add]
  · rw [Submodule.coe_smul, mul_smul_comm, hx, smul_mul_assoc, smul_comm]

/-- **An electron is moved across.** -/
theorem create_hole {k l n : ℕ} (h : k + 1 + l = n) (h' : k + (l + 1) = n) (v : E) (x : ⋀[ℂ]^k E)
    (y : ⋀[ℂ]^l E) : pair h (create E k (v ⊗ₜ x)) y
      = (-1 : ℂ) ^ k • pair h' x (create E l (v ⊗ₜ y)) := by
  apply Subtype.ext
  rw [Submodule.coe_smul, pair_coe, pair_coe, create_coe, create_coe, ι_comm, smul_mul_assoc,
    mul_assoc]

variable {G : Type*} [Group G] {anti : G → Bool}

lemma comm_pair {hg : IsGrading anti} {ρ : Cor anti E} {k l n : ℕ} (h : k + l = n) (g : G)
    (x : ⋀[ℂ]^k E) (y : ⋀[ℂ]^l E) : pair h ((extCor hg ρ k).op g x) ((extCor hg ρ l).op g y)
      = (extCor hg ρ n).op g (pair h x y) := by
  subst h; exact comm_wedge k l g x y

/-- The swap of the first two factors. -/
lemma comm_leftComm {F W : Type*} [AddCommGroup F] [Module ℂ F] [AddCommGroup W] [Module ℂ W]
    (ρ : Cor anti E) (σ : Cor anti F) (ω : Cor anti W) : Comm (ρ.tprod (σ.tprod ω))
      (σ.tprod (ρ.tprod ω)) (TensorProduct.leftComm ℂ E F W).toLinearMap := by
  refine comm_of_tmul fun g u t => ?_
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, TensorProduct.tmul_add] at hx hy ⊢; rw [hx, hy]
  | tmul v w =>
    rw [tprod_tmul]
    change σ.op g v ⊗ₜ (ρ.op g u ⊗ₜ ω.op g w) = (σ.tprod (ρ.tprod ω)).op g (v ⊗ₜ (u ⊗ₜ w))
    rw [tprod_tmul, tprod_tmul]

/-- `u, v, w ↦ g (f (v ⊗ u) ⊗ w)`. -/
noncomputable def leftMap {E F W X Y : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F]
    [Module ℂ F] [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X] [AddCommGroup Y]
    [Module ℂ Y] (f : F ⊗[ℂ] E →ₗ[ℂ] X) (g : X ⊗[ℂ] W →ₗ[ℂ] Y) : E ⊗[ℂ] (F ⊗[ℂ] W) →ₗ[ℂ] Y :=
  g ∘ₗ f.rTensor W ∘ₗ (TensorProduct.assoc ℂ F E W).symm.toLinearMap ∘ₗ
    (TensorProduct.leftComm ℂ E F W).toLinearMap

lemma comm_left {F W X Y : Type*} [AddCommGroup F] [Module ℂ F] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y] {ρ : Cor anti E} {σ : Cor anti F}
    {ω : Cor anti W} {ξ : Cor anti X} {η : Cor anti Y} {f : F ⊗[ℂ] E →ₗ[ℂ] X}
    {g : X ⊗[ℂ] W →ₗ[ℂ] Y} (hf : Comm (σ.tprod ρ) ξ f) (hg : Comm (ξ.tprod ω) η g) :
    Comm (ρ.tprod (σ.tprod ω)) η (leftMap f g) :=
  Comm.comp hg (Comm.comp (comm_rTensor ω hf)
    (Comm.comp (Comm.symm (comm_assoc σ ρ ω)) (comm_leftComm ρ σ ω)))

/-- Nondegenerate on both sides. -/
lemma pair_left {k l n : ℕ} (h : k + l = n) (b : Module.Basis (Fin n) ℂ E) (x : ⋀[ℂ]^k E)
    (hx : ∀ y : ⋀[ℂ]^l E, pair h x y = 0) : x = 0 := by
  subst h; exact wedge_nondegenerate b x hx

lemma pair_comm {k l n : ℕ} (h : k + l = n) (h' : l + k = n) (x : ⋀[ℂ]^k E) (y : ⋀[ℂ]^l E) :
    pair h x y = (-1 : ℂ) ^ (k * l) • pair h' y x := by
  refine det_induction (P := fun x => pair h x y = (-1 : ℂ) ^ (k * l) • pair h' y x) (fun a => ?_)
    (fun u w hu hw => by rw [map_add, LinearMap.add_apply, hu, hw, map_add, smul_add])
    (fun c u hu => by rw [map_smul, LinearMap.smul_apply, hu, map_smul, smul_comm]) x
  apply Subtype.ext
  rw [Submodule.coe_smul, pair_coe, pair_coe, ιMulti_apply_coe]
  clear h h' x
  induction k with
  | zero => simp
  | succ k ih =>
    have hy := ι_comm l (a 0) y
    have hsq : ((-1 : ℂ) ^ l) * (-1) ^ l = 1 := by rw [← mul_pow]; norm_num
    have hy' : (y * ExteriorAlgebra.ι ℂ (a 0) : ExteriorAlgebra ℂ E)
        = (-1 : ℂ) ^ l • (ExteriorAlgebra.ι ℂ (a 0) * y) := by rw [hy, smul_smul, hsq, one_smul]
    rw [ExteriorAlgebra.ιMulti_succ_apply, mul_assoc, ih, ← mul_assoc (y : ExteriorAlgebra ℂ E), hy',
      smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, show (k + 1) * l = k * l + l by ring,
      pow_add, mul_assoc, hsq, mul_one]

lemma pair_right {k l n : ℕ} (h : k + l = n) (b : Module.Basis (Fin n) ℂ E) (y : ⋀[ℂ]^l E)
    (hy : ∀ x : ⋀[ℂ]^k E, pair h x y = 0) : y = 0 :=
  pair_left ((Nat.add_comm l k).trans h) b y fun x => by
    rw [pair_comm _ h, hy, smul_zero]

/-- A matrix with trivial kernel has a left inverse. -/
lemma left_inverse {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (M : Matrix A B ℝ) (h : ∀ c : B → ℝ, M.mulVec c = 0 → c = 0) : ∃ Q : Matrix B A ℝ, Q * M = 1 := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.toLin' M)
    (LinearMap.ker_eq_bot'.mpr fun c hc => h c (by rwa [Matrix.toLin'_apply] at hc))
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  have := congrArg LinearMap.toMatrix' hg
  rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id] at this

end Cast

end Su2Corep
