import LeanFS.Seniority

/-!
# Seniority: invariance and conventions

* `con_coe` : `con` of `Star` is the contraction `iw` in the exterior algebra.
* `iw_ext` : a state of `n + 1` electrons is `0` if all its contractions are; `iw_ωp` : `ι(w) ω = 2 w`.
* `ωp_inv` : **`ω` is invariant** under the group, linear and antilinear elements.
* `comm_Lsub`, `Λ_adjoint`, `comm_Λsub` : **`L` and `Λ` commute with the group**; `Λ` is `-L` transposed.
* `subCor`, `Decomp.sum2` : a corepresentation on an invariant subspace; a convention of a sum of two spaces.
* `senDecomp` : **conventions with seniority**: `m + 2` electrons (`2m < N`) from conventions of the primitive states
  (seniority `m + 2`) and of `m` electrons through `L`. Repeated, every state has a seniority label.
-/

open TensorProduct exteriorPower
open Su2Corep (create_coe)

namespace Corep

variable {E : Type*} [AddCommGroup E] [Module ℂ E] {β : Bil E}

/-- **`con` is the contraction.** -/
lemma con_coe (w : E) (n : ℕ) (x : ⋀[ℂ]^(n + 1) E) : (con β w n x : ExteriorAlgebra ℂ E) = iw β w x := by
  induction n with
  | zero =>
    refine det_induction (P := fun x : ⋀[ℂ]^(0 + 1) E => (con β w 0 x : ExteriorAlgebra ℂ E) = iw β w x)
      (fun a => ?_) (fun x y hx hy => by rw [map_add, Submodule.coe_add, hx, hy, Submodule.coe_add, map_add])
      (fun c x hx => by rw [map_smul, Submodule.coe_smul, hx, Submodule.coe_smul, map_smul]) x
    have e := create_det (E := E) 0 (a 0) (Matrix.vecTail a)
    rw [show Matrix.vecCons (a 0) (Matrix.vecTail a) = a from Matrix.cons_head_tail a] at e
    rw [← e, con_create_zero, Submodule.coe_smul, create_coe, iw_ι_mul]
    have h0 : iw β w (ιMulti ℂ 0 (Matrix.vecTail a) : ExteriorAlgebra ℂ E) = 0 := (iw_mem w (Submodule.coe_mem _)).2 rfl
    rw [h0, mul_zero, sub_zero]
  | succ n ih =>
    refine det_induction (P := fun x : ⋀[ℂ]^(n + 1 + 1) E => (con β w (n + 1) x : ExteriorAlgebra ℂ E) = iw β w x)
      (fun a => ?_) (fun x y hx hy => by rw [map_add, Submodule.coe_add, hx, hy, Submodule.coe_add, map_add])
      (fun c x hx => by rw [map_smul, Submodule.coe_smul, hx, Submodule.coe_smul, map_smul]) x
    have e := create_det (E := E) (n + 1) (a 0) (Matrix.vecTail a)
    rw [show Matrix.vecCons (a 0) (Matrix.vecTail a) = a from Matrix.cons_head_tail a] at e
    rw [← e, eq_sub_of_add_eq (con_create β (a 0) w n _), Submodule.coe_sub, Submodule.coe_smul, create_coe, ih,
      create_coe, iw_ι_mul]

lemma one_mem0 : (1 : ExteriorAlgebra ℂ E) ∈ ⋀[ℂ]^0 E := by
  rw [ExteriorAlgebra.exteriorPower, pow_zero]; exact Submodule.one_le.mp le_rfl

lemma ιι_mem (a b : E) : ExteriorAlgebra.ι ℂ a * ExteriorAlgebra.ι ℂ b ∈ ⋀[ℂ]^2 E := by
  have := ι_mul_mem a (ι_mul_mem b (one_mem0 (E := E)))
  rwa [mul_one] at this

/-- The contraction of a sum of pairs. -/
lemma iw_pairs {N : ℕ} (f h : Fin N → E) (hf : ∀ w, ∑ i, β w (f i) • h i = w) (hh : ∀ w, ∑ i, β w (h i) • f i = -w)
    (w : E) : iw β w (∑ i, ExteriorAlgebra.ι ℂ (f i) * ExteriorAlgebra.ι ℂ (h i)) =
        (2 : ℂ) • ExteriorAlgebra.ι ℂ w := by
  have e1 : ∀ i, iw β w (ExteriorAlgebra.ι ℂ (f i) * ExteriorAlgebra.ι ℂ (h i))
      = β w (f i) • ExteriorAlgebra.ι ℂ (h i) - β w (h i) • ExteriorAlgebra.ι ℂ (f i) := fun i => by
    rw [iw_ι_mul, iw, CliffordAlgebra.contractLeft_ι, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
  rw [map_sum, Finset.sum_congr rfl fun i _ => e1 i, Finset.sum_sub_distrib]
  simp only [← map_smul, ← map_sum, hf, hh, map_neg, sub_neg_eq_add, two_smul, map_add]

variable {N : ℕ} (e : Module.Basis (Fin N) ℂ E) (bs : Fin N → E)
variable (hβ : ∀ u w, β w u = -β u w) (hn : Nondeg β) (hd : ∀ i j, β (bs i) (e j) = if i = j then 1 else 0)
include hd

/-- A state of `n + 1` electrons with all contractions `0` is `0`. -/
lemma iw_ext {n : ℕ} {x : ExteriorAlgebra ℂ E} (hx : x ∈ ⋀[ℂ]^(n + 1) E) (h : ∀ w, iw β w x = 0) : x = 0 := by
  have := numOp_scalar β e bs 1 (fun v => by rw [expand₁ e bs hd, one_smul]) (n + 1) ⟨x, hx⟩
  simp only [numOp, h, mul_zero, Finset.sum_const_zero] at this
  exact (smul_eq_zero.mp this.symm).resolve_left (by norm_cast)

include hβ hn in
lemma ωp_fam : (∀ w, ∑ i, β w (e i) • bs i = w) ∧ ∀ w, ∑ i, β w (bs i) • e i = -w := by
  refine ⟨fun w => ?_, fun w => ?_⟩
  · have := expand₂ e bs hβ hn hd w
    simp only [hβ w] at this
    simpa [neg_smul, Finset.sum_neg_distrib] using this
  · rw [Finset.sum_congr rfl fun i _ => by rw [hβ (bs i) w, neg_smul], Finset.sum_neg_distrib, expand₁ e bs hd w]

variable {G : Type*} [Group G] {anti : G → Bool} {ρ : Cor anti E}

include hβ hn in
/-- **The pair `ω` is invariant.** -/
theorem ωp_inv (hinv : Inv ρ β) (g : G) :
    ∑ i, ExteriorAlgebra.ι ℂ (ρ.op g (e i)) * ExteriorAlgebra.ι ℂ (ρ.op g (bs i)) = ωp e bs := by
  obtain ⟨h1, h2⟩ := ωp_fam e bs hβ hn hd
  have hg : ∀ w, ρ.op g (ρ.op g⁻¹ w) = w := fun w => by
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl
  have semi : ∀ (c : Fin N → ℂ) (v : Fin N → E), ∑ i, cj (anti g) (c i) • ρ.op g (v i) = ρ.op g (∑ i, c i • v i) := by
    intro c v; rw [map_sum]; simp only [op_cj]
  have hi : ∀ u v, β (ρ.op g u) (ρ.op g v) = cj (anti g) (β u v) := hinv g
  have hf : ∀ w, ∑ i, β w (ρ.op g (e i)) • ρ.op g (bs i) = w := fun w => by
    rw [← hg w]; simp only [hi]; rw [semi, h1]
  have hh : ∀ w, ∑ i, β w (ρ.op g (bs i)) • ρ.op g (e i) = -w := fun w => by
    rw [← hg w]; simp only [hi]; rw [semi, h2, map_neg]
  have hm : ∑ i, ExteriorAlgebra.ι ℂ (ρ.op g (e i)) * ExteriorAlgebra.ι ℂ (ρ.op g (bs i)) - ωp e bs ∈ ⋀[ℂ]^(1 + 1) E :=
    Submodule.sub_mem _ (Submodule.sum_mem _ fun i _ => ιι_mem _ _) (Submodule.sum_mem _ fun i _ => ιι_mem _ _)
  refine sub_eq_zero.mp (iw_ext e bs hd hm fun w => ?_)
  rw [map_sub, iw_pairs _ _ hf hh, ωp, iw_pairs _ _ h1 h2, sub_self]

omit hd in
/-- `L` on `n` electrons. -/
noncomputable def Lsub (n : ℕ) : ⋀[ℂ]^n E →ₗ[ℂ] ⋀[ℂ]^(n + 2) E :=
  ((LpL e bs).domRestrict (⋀[ℂ]^n E)).codRestrict (⋀[ℂ]^(n + 2) E) fun x => by
    rw [LinearMap.domRestrict_apply, LpL_apply]; exact Lp_mem e bs x.2

omit hd in
lemma Lsub_coe (n : ℕ) (x : ⋀[ℂ]^n E) : (Lsub e bs n x : ExteriorAlgebra ℂ E) = Lp e bs x := LpL_apply e bs _

omit hd in
lemma Lsub_det (n : ℕ) (a : Fin n → E) (f h : Fin N → E) :
    (∑ i, ExteriorAlgebra.ι ℂ (f i) * ExteriorAlgebra.ι ℂ (h i)) * (ιMulti ℂ n a : ExteriorAlgebra ℂ E)
      = ((∑ i, ιMulti ℂ (n + 2) (Matrix.vecCons (f i) (Matrix.vecCons (h i) a)) : ⋀[ℂ]^(n + 2) E) : _) := by
  simp only [Finset.sum_mul, Submodule.coe_sum, ιMulti_apply_coe, ExteriorAlgebra.ιMulti_succ_apply, mul_assoc]
  rfl

variable {hg : IsGrading anti}

include hβ hn in
/-- **`L` commutes with the group**, linear and antilinear elements. -/
theorem comm_Lsub (hinv : Inv ρ β) (n : ℕ) : Comm (extCor hg ρ n) (extCor hg ρ (n + 2)) (Lsub e bs n) :=
  comm_of_det fun g a => by
    have hL : ∀ b : Fin n → E, Lsub e bs n (ιMulti ℂ n b)
        = ∑ i, ιMulti ℂ (n + 2) (Matrix.vecCons (e i) (Matrix.vecCons (bs i) b)) := fun b =>
      Subtype.ext (by rw [Lsub_coe, Lp_eq, ωp, Lsub_det])
    have hL' : Lsub e bs n (ιMulti ℂ n fun k => ρ.op g (a k))
        = ∑ i, ιMulti ℂ (n + 2) (Matrix.vecCons (ρ.op g (e i))
            (Matrix.vecCons (ρ.op g (bs i)) fun k => ρ.op g (a k))) :=
      Subtype.ext (by rw [Lsub_coe, Lp_eq, ← ωp_inv e bs hβ hn hd hinv g, Lsub_det])
    rw [ext_det, hL', hL, map_sum]
    simp only [ext_det]
    refine Finset.sum_congr rfl fun i _ => congrArg _ (funext fun k => ?_)
    exact Fin.cases rfl (fun k => Fin.cases rfl (fun k => rfl) k) k

omit hd in
/-- `Λ` on `n + 2` electrons. -/
noncomputable def Λsub (β : Bil E) (n : ℕ) : ⋀[ℂ]^(n + 2) E →ₗ[ℂ] ⋀[ℂ]^n E :=
  ∑ j, con β (e j) n ∘ₗ con β (bs j) (n + 1)

omit hd in
lemma Λsub_coe (n : ℕ) (y : ⋀[ℂ]^(n + 2) E) : (Λsub e bs β n y : ExteriorAlgebra ℂ E) = Λp e bs β y := by
  simp only [Λsub, LinearMap.sum_apply, LinearMap.comp_apply, Submodule.coe_sum, con_coe, Λp]

omit hd in
lemma Lsub_create (n : ℕ) (x : ⋀[ℂ]^n E) :
    Lsub e bs n x = ∑ i, create E (n + 1) (e i ⊗ₜ create E n (bs i ⊗ₜ x)) :=
  Subtype.ext (by simp only [Lsub_coe, Lp, Submodule.coe_sum, create_coe])

omit hd in
/-- **`Λ` is `-L` transposed.** -/
lemma Λ_adjoint (n : ℕ) (x : ⋀[ℂ]^n E) (y : ⋀[ℂ]^(n + 2) E) :
    extForm β n x (Λsub e bs β n y) = -extForm β (n + 2) (Lsub e bs n x) y := by
  rw [Lsub_create, map_sum, LinearMap.sum_apply, Λsub, LinearMap.sum_apply, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [con_adjoint, con_adjoint, LinearMap.comp_apply]
  have hc : con β (bs i) n (con β (e i) (n + 1) y) = -con β (e i) n (con β (bs i) (n + 1) y) := Subtype.ext (by
    rw [Submodule.coe_neg, con_coe, con_coe, con_coe, con_coe, iw, iw, CliffordAlgebra.contractLeft_comm])
  rw [hc, map_neg, neg_neg]

include hβ hn in
/-- **`Λ` commutes with the group.** -/
theorem comm_Λsub [FiniteDimensional ℂ E] (hinv : Inv ρ β) (n : ℕ) :
    Comm (extCor hg ρ (n + 2)) (extCor hg ρ n) (Λsub e bs β n) := fun g y => by
  have hB := ext_nondeg hn n
  have hI := ext_inv (hg := hg) hinv
  have hL := comm_Lsub e bs hβ hn hd (hg := hg) hinv n
  refine sub_eq_zero.mp (hB _ fun x => ?_)
  obtain ⟨u, rfl⟩ : ∃ u, (extCor hg ρ n).op g u = x := ⟨(extCor hg ρ n).op g⁻¹ x, by
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl⟩
  rw [map_sub, Λ_adjoint, hL, hI, hI, Λ_adjoint, map_neg, sub_neg_eq_add, neg_add_cancel]

/-! ### Conventions with seniority -/

/-- The corepresentation on an invariant subspace. -/
def subCor {W : Type*} [AddCommGroup W] [Module ℂ W] (ω : Cor anti W) (p : Submodule ℂ W)
    (hp : ∀ g, ∀ v ∈ p, ω.op g v ∈ p) : Cor anti p :=
  Cor.ofAct (fun g => AddMonoidHom.mk' (fun v => ⟨ω.op g v, hp g v v.2⟩) fun a b => Subtype.ext (map_add _ _ _))
    (fun v => Subtype.ext (by simp)) (fun g h v => Subtype.ext (by simp [map_mul]))
    (fun g c v => Subtype.ext (op_cj ω g c v))

variable {C : Type*} {X : C → Type*} [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {W W₀ W₁ : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W₀] [Module ℂ W₀] [AddCommGroup W₁]
  [Module ℂ W₁] {ω : Cor anti W} {ω₀ : Cor anti W₀} {ω₁ : Cor anti W₁}
variable {R₀ R₁ : C → Type*} [∀ x, Fintype (R₀ x)] [∀ x, DecidableEq (R₀ x)] [Fintype (Σ x, R₀ x)]
  [∀ x, Fintype (R₁ x)] [∀ x, DecidableEq (R₁ x)] [Fintype (Σ x, R₁ x)]

/-- Labels of a sum of two. -/
def sum2Lab (R₀ R₁ : C → Type*) : (Σ x, R₀ x) ⊕ (Σ x, R₁ x) ≃ Σ x, R₀ x ⊕ R₁ x where
  toFun := Sum.elim (fun i => ⟨i.1, .inl i.2⟩) fun i => ⟨i.1, .inr i.2⟩
  invFun j := match j with | ⟨x, .inl r⟩ => .inl ⟨x, r⟩ | ⟨x, .inr r⟩ => .inr ⟨x, r⟩
  left_inv i := by rcases i with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl
  right_inv j := by rcases j with ⟨_, _ | _⟩ <;> rfl

instance : Fintype (Σ x, R₀ x ⊕ R₁ x) := Fintype.ofEquiv _ (sum2Lab R₀ R₁)

/-- **A convention of a sum of two spaces.** -/
noncomputable def Decomp.sum2 (D₀ : Decomp ω₀ τ R₀) (D₁ : Decomp ω₁ τ R₁) (w₀ : W₀ →ₗ[ℂ] W) (w₁ : W₁ →ₗ[ℂ] W)
    (p₀ : W →ₗ[ℂ] W₀) (p₁ : W →ₗ[ℂ] W₁) (hw₀ : Comm ω₀ ω w₀) (hw₁ : Comm ω₁ ω w₁) (hp₀ : Comm ω ω₀ p₀)
    (hp₁ : Comm ω ω₁ p₁) (hc : ∀ v, w₀ (p₀ v) + w₁ (p₁ v) = v) (h₀ : ∀ t, p₀ (w₀ t) = t) (h₁ : ∀ t, p₁ (w₁ t) = t)
    (h₀₁ : ∀ t, p₀ (w₁ t) = 0) (h₁₀ : ∀ t, p₁ (w₀ t) = 0) : Decomp ω τ (fun x => R₀ x ⊕ R₁ x) where
  a x := Sum.elim (fun r => D₀.a x r ∘ₗ p₀) fun r => D₁.a x r ∘ₗ p₁
  b x := Sum.elim (fun r => w₀ ∘ₗ D₀.b x r) fun r => w₁ ∘ₗ D₁.b x r
  ha x r := by rcases r with r | r; exacts [Comm.comp (D₀.ha x r) hp₀, Comm.comp (D₁.ha x r) hp₁]
  hb x r := by rcases r with r | r; exacts [Comm.comp hw₀ (D₀.hb x r), Comm.comp hw₁ (D₁.hb x r)]
  complete v := by
    rw [← (sum2Lab R₀ R₁).sum_comp, Fintype.sum_sum_type]
    refine Eq.trans ?_ (hc v)
    change ∑ i : Σ x, R₀ x, w₀ (D₀.b i.1 i.2 (D₀.a i.1 i.2 (p₀ v))) + ∑ i : Σ x, R₁ x, w₁
        (D₁.b i.1 i.2 (D₁.a i.1 i.2 (p₁ v))) = _
    rw [← map_sum, ← map_sum, D₀.complete, D₁.complete]
  orth x r s v := by
    rcases r with r | r <;> rcases s with s | s <;>
      simp [LinearMap.comp_apply, h₀, h₁, h₀₁, h₁₀, D₀.orth, D₁.orth]

section Step

variable [FiniteDimensional ℂ E] (hinv : Inv ρ β) {m : ℕ} (hm : 2 * m < N)

omit hd in
/-- The primitive states of `m + 2` electrons: seniority `m + 2`. -/
noncomputable abbrev Prim (m : ℕ) : Submodule ℂ (⋀[ℂ]^(m + 2) E) := LinearMap.ker (Λsub e bs β m)

include hβ hn hinv in
lemma prim_inv : ∀ g, ∀ v ∈ Prim e bs (β := β) m, (extCor hg ρ (m + 2)).op g v ∈ Prim e bs (β := β) m :=
  fun g v hv => by
    rw [LinearMap.mem_ker, comm_Λsub e bs hβ hn hd hinv m g v, LinearMap.mem_ker.mp hv, map_zero]

include hβ hn hm in
lemma T_bij : Function.Bijective (Λsub e bs β m ∘ₗ Lsub e bs m) := by
  have hi : Function.Injective (Λsub e bs β m ∘ₗ Lsub e bs m) := (injective_iff_map_eq_zero _).mpr fun y hy => by
    have h0 := ΛL_inj e bs hβ hn hd m hm 0 le_rfl y y.2 (by
      rw [Complex.ofReal_zero, zero_smul, add_zero, ← Lsub_coe, ← Λsub_coe]
      exact congrArg Subtype.val hy)
    exact Subtype.ext h0
  exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩

/-- `T⁻¹ Λ`: the part of `L`. -/
noncomputable def p₁ : ⋀[ℂ]^(m + 2) E →ₗ[ℂ] ⋀[ℂ]^m E :=
  (LinearEquiv.ofBijective _ (T_bij e bs hβ hn hd hm)).symm.toLinearMap ∘ₗ Λsub e bs β m

lemma T_p₁ (x : ⋀[ℂ]^(m + 2) E) : Λsub e bs β m (Lsub e bs m (p₁ e bs hβ hn hd hm x)) = Λsub e bs β m x :=
  (LinearEquiv.ofBijective _ (T_bij e bs hβ hn hd hm)).apply_symm_apply _

lemma p₁_L (y : ⋀[ℂ]^m E) : p₁ e bs hβ hn hd hm (Lsub e bs m y) = y :=
  (LinearEquiv.ofBijective _ (T_bij e bs hβ hn hd hm)).symm_apply_apply y

/-- The primitive part. -/
noncomputable def p₀ : ⋀[ℂ]^(m + 2) E →ₗ[ℂ] Prim e bs (β := β) m :=
  (LinearMap.id - Lsub e bs m ∘ₗ p₁ e bs hβ hn hd hm).codRestrict _ fun x => by
    simp [LinearMap.mem_ker, T_p₁]

include hinv in
lemma comm_p₁ : Comm (extCor hg ρ (m + 2)) (extCor hg ρ m) (p₁ e bs hβ hn hd hm) := fun g x => by
  apply (T_bij e bs hβ hn hd hm).1
  simp only [LinearMap.comp_apply]
  rw [T_p₁, comm_Lsub e bs hβ hn hd hinv, comm_Λsub e bs hβ hn hd hinv, comm_Λsub e bs hβ hn hd hinv, T_p₁]

/-- **Conventions with seniority**: `m + 2` electrons from the primitive states and `L` of `m` electrons. -/
noncomputable def senDecomp {R₀ R₁ : C → Type*} [∀ x, Fintype (R₀ x)] [∀ x, DecidableEq (R₀ x)] [Fintype (Σ x, R₀ x)]
    [∀ x, Fintype (R₁ x)] [∀ x, DecidableEq (R₁ x)] [Fintype (Σ x, R₁ x)]
    (DP : Decomp (subCor (extCor hg ρ (m + 2)) _ (prim_inv e bs hβ hn hd hinv)) τ R₀)
    (Dm : Decomp (extCor hg ρ m) τ R₁) : Decomp (extCor hg ρ (m + 2)) τ (fun x => R₀ x ⊕ R₁ x) :=
  Decomp.sum2 DP Dm (Prim e bs (β := β) m).subtype (Lsub e bs m) (p₀ e bs hβ hn hd hm) (p₁ e bs hβ hn hd hm)
    (fun _ _ => rfl) (comm_Lsub e bs hβ hn hd hinv m)
    (fun g x => Subtype.ext (by
      change (extCor hg ρ (m + 2)).op g x - Lsub e bs m (p₁ e bs hβ hn hd hm ((extCor hg ρ (m + 2)).op g x))
        = (extCor hg ρ (m + 2)).op g (x - Lsub e bs m (p₁ e bs hβ hn hd hm x))
      rw [comm_p₁ e bs hβ hn hd hinv hm, comm_Lsub e bs hβ hn hd hinv, map_sub]))
    (comm_p₁ e bs hβ hn hd hinv hm)
    (fun v => by simp [p₀])
    (fun t => Subtype.ext (by
      have : p₁ e bs hβ hn hd hm t = 0 := by
        apply (T_bij e bs hβ hn hd hm).1
        simp [T_p₁, LinearMap.mem_ker.mp t.2]
      simp [p₀, this]))
    (p₁_L e bs hβ hn hd hm)
    (fun t => Subtype.ext (by simp [p₀, p₁_L]))
    (fun t => by
      apply (T_bij e bs hβ hn hd hm).1
      simp [T_p₁, LinearMap.mem_ker.mp t.2])

end Step

end Corep
