import LeanFS.Seniority
import LeanFS.ProdHom

/-!
# Quasi-spin on the Fock space of a shell (stage 157, Q1)

A shell `E` (a degenerate orbital with spin, `Γ ⊗ 1/2`, or a channel of a double group such as `U = Γ₈`) with an
antisymmetric nondegenerate form `β`, a basis `e` and its dual `b*` (`β(b*ᵢ, eⱼ) = δᵢⱼ`). The pair operators of
`Seniority`, `L = ∑ eᵢ ∧ b*ᵢ ∧` and `Λ = ∑ ι(eᵢ) ι(b*ᵢ)`, generate the quasi-spin.

* `canon`, `canon_unique` : **the pair `∑ eᵢ ⊗ b*ᵢ` does not depend on the basis**: it is the element of `E ⊗ E`
  whose contraction with `β(w, ·)` is `-w`.
* `Lp_eq`, `Λp_eq`, `Lp_indep`, `Λp_indep` : so `L` and `Λ` do not depend on the basis.
* `iw_map`, `Lp_map`, `Λp_map` : **an invertible linear map preserving `β` commutes with `L` and `Λ`** on the
  exterior algebra.
* `ext_lin`, `Lp_ext`, `Λp_ext` : on `n` electrons, the linear elements of a corepresentation that preserve `β`
  commute with `L` and `Λ` (spatial group and spin act on the quasi-spin multiplets).
* **The quasi-spin doublet** `(a†_v, ã_v)` with `ã_v = ι(v)`: `[L, a†_v] = 0` (`Lp_ι`), `[Λ, ã_v] = 0` (`Λp_iw`),
  `[Λ, a†_v] = 2 ã_v` (`Λp_ι`), `[ã_v, L] = 2 a†_v` (`iw_Lp`).
-/

open TensorProduct

namespace Corep

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- Anticommutation of two orbitals. -/
lemma ι_swap (a b : E) :
    ExteriorAlgebra.ι ℂ a * ExteriorAlgebra.ι ℂ b = -(ExteriorAlgebra.ι ℂ b * ExteriorAlgebra.ι ℂ a) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap a b)

/-- A pair passes an orbital. -/
lemma pass2 (a b v : E) (x : ExteriorAlgebra ℂ E) :
    ExteriorAlgebra.ι ℂ a * (ExteriorAlgebra.ι ℂ b * (ExteriorAlgebra.ι ℂ v * x)) =
      ExteriorAlgebra.ι ℂ v * (ExteriorAlgebra.ι ℂ a * (ExteriorAlgebra.ι ℂ b * x)) := by
  calc ExteriorAlgebra.ι ℂ a * (ExteriorAlgebra.ι ℂ b * (ExteriorAlgebra.ι ℂ v * x))
      = ExteriorAlgebra.ι ℂ a * ((ExteriorAlgebra.ι ℂ b * ExteriorAlgebra.ι ℂ v) * x) := by rw [mul_assoc]
    _ = -((ExteriorAlgebra.ι ℂ a * ExteriorAlgebra.ι ℂ v) * (ExteriorAlgebra.ι ℂ b * x)) := by
        rw [ι_swap b v]; simp only [neg_mul, mul_neg, mul_assoc]
    _ = ExteriorAlgebra.ι ℂ v * (ExteriorAlgebra.ι ℂ a * (ExteriorAlgebra.ι ℂ b * x)) := by
        rw [ι_swap a v]; simp only [neg_mul, neg_neg, mul_assoc]

/-- Contractions anticommute. -/
lemma iw_comm (β : Bil E) (a b : E) (x : ExteriorAlgebra ℂ E) : iw β a (iw β b x) = -iw β b (iw β a x) :=
  CliffordAlgebra.contractLeft_comm (Q := 0) _ _ x

lemma iw_add (β : Bil E) (a b : E) (x : ExteriorAlgebra ℂ E) : iw β (a + b) x = iw β a x + iw β b x := by
  simp [iw]

lemma iw_neg (β : Bil E) (a : E) (x : ExteriorAlgebra ℂ E) : iw β (-a) x = -iw β a x := by
  simp [iw]

/-- `∑ cᵢ (wᵢ ∧ x) = (∑ cᵢ wᵢ) ∧ x`. -/
lemma ι_sum {ι : Type*} (s : Finset ι) (c : ι → ℂ) (w : ι → E) (x : ExteriorAlgebra ℂ E) :
    ∑ i ∈ s, c i • (ExteriorAlgebra.ι ℂ (w i) * x) = ExteriorAlgebra.ι ℂ (∑ i ∈ s, c i • w i) * x := by
  simp only [map_sum, map_smul, Finset.sum_mul, smul_mul_assoc]

/-! ### The pair does not depend on the basis -/

/-- The pair `∑ eᵢ ⊗ b*ᵢ`. -/
noncomputable def canon {N : ℕ} (e bs : Fin N → E) : E ⊗[ℂ] E := ∑ i, e i ⊗ₜ bs i

variable {β : Bil E}

/-- Contracting the pair with `β(w, ·)` gives `-w`. -/
lemma contract_canon (hβ : ∀ u w, β w u = -β u w) {N : ℕ} (e : Module.Basis (Fin N) ℂ E) (bs : Fin N → E)
    (hd : ∀ i j, β (bs i) (e j) = if i = j then 1 else 0) (w : E) :
    TensorProduct.rid ℂ E ((β w).lTensor E (canon e bs)) = -w := by
  simp only [canon, map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
  rw [Finset.sum_congr rfl fun i _ => by rw [hβ (bs i) w, neg_smul]]
  rw [Finset.sum_neg_distrib, expand₁ e bs hd]

/-- **The pair does not depend on the basis.** -/
theorem canon_unique (hβ : ∀ u w, β w u = -β u w) {N N' : ℕ} (e : Module.Basis (Fin N) ℂ E)
    (bs : Fin N → E) (hd : ∀ i j, β (bs i) (e j) = if i = j then 1 else 0) (e' : Module.Basis (Fin N') ℂ E)
    (bs' : Fin N' → E) (hd' : ∀ i j, β (bs' i) (e' j) = if i = j then 1 else 0) :
    canon e bs = canon e' bs' := by
  have : FiniteDimensional ℂ E := Module.Finite.of_basis e
  have hb : ∀ j, β (bs j) = e.coord j := fun j => e.ext fun i => by
    rw [hd, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    exact if_congr eq_comm rfl rfl
  rw [← sub_eq_zero]
  refine eq_zero_of_pair fun α φ => ?_
  have hw : β (∑ j, φ (e j) • bs j) = φ := by
    rw [map_sum]
    simp only [map_smul, hb]
    exact e.sum_dual_apply_smul_coord φ
  rw [map_sub, ← pair_rid, ← pair_rid, ← hw, contract_canon hβ e bs hd, contract_canon hβ e' bs' hd', sub_self]

/-- `u ⊗ v ↦ u ∧ v`. -/
noncomputable def wedge2 : E ⊗[ℂ] E →ₗ[ℂ] ExteriorAlgebra ℂ E :=
  TensorProduct.lift (((LinearMap.mul ℂ (ExteriorAlgebra ℂ E)).comp (ExteriorAlgebra.ι ℂ)).compl₂
    (ExteriorAlgebra.ι ℂ))

/-- `ι : E → End`, the contraction as a linear map. -/
noncomputable def iwL (β : Bil E) : E →ₗ[ℂ] Module.End ℂ (ExteriorAlgebra ℂ E) :=
  (CliffordAlgebra.contractLeft (Q := 0)).comp β

/-- `u ⊗ v ↦ ι(u) ι(v)`. -/
noncomputable def iw2 (β : Bil E) : E ⊗[ℂ] E →ₗ[ℂ] Module.End ℂ (ExteriorAlgebra ℂ E) :=
  TensorProduct.lift (((LinearMap.mul ℂ (Module.End ℂ (ExteriorAlgebra ℂ E))).comp (iwL β)).compl₂ (iwL β))

lemma ωp_canon {N : ℕ} (e : Module.Basis (Fin N) ℂ E) (bs : Fin N → E) : ωp e bs = wedge2 (canon e bs) := by
  simp [ωp, canon, wedge2, map_sum]

lemma Λp_canon {N : ℕ} (e : Module.Basis (Fin N) ℂ E) (bs : Fin N → E) (x : ExteriorAlgebra ℂ E) :
    Λp e bs β x = iw2 β (canon e bs) x := by
  simp [Λp, canon, iw2, iwL, iw, map_sum, LinearMap.sum_apply]

/-- **`L` does not depend on the basis.** -/
theorem Lp_indep (hβ : ∀ u w, β w u = -β u w) {N N' : ℕ} (e : Module.Basis (Fin N) ℂ E)
    (bs : Fin N → E) (hd : ∀ i j, β (bs i) (e j) = if i = j then 1 else 0) (e' : Module.Basis (Fin N') ℂ E)
    (bs' : Fin N' → E) (hd' : ∀ i j, β (bs' i) (e' j) = if i = j then 1 else 0) (x : ExteriorAlgebra ℂ E) :
    Lp e bs x = Lp e' bs' x := by
  rw [Lp_eq, Lp_eq, ωp_canon, ωp_canon, canon_unique hβ e bs hd e' bs' hd']

/-- **`Λ` does not depend on the basis.** -/
theorem Λp_indep (hβ : ∀ u w, β w u = -β u w) {N N' : ℕ} (e : Module.Basis (Fin N) ℂ E)
    (bs : Fin N → E) (hd : ∀ i j, β (bs i) (e j) = if i = j then 1 else 0) (e' : Module.Basis (Fin N') ℂ E)
    (bs' : Fin N' → E) (hd' : ∀ i j, β (bs' i) (e' j) = if i = j then 1 else 0) (x : ExteriorAlgebra ℂ E) :
    Λp e bs β x = Λp e' bs' β x := by
  rw [Λp_canon, Λp_canon, canon_unique hβ e bs hd e' bs' hd']

/-! ### Invariance -/

/-- Contraction is natural for maps preserving `β`. -/
lemma iw_map (g : E →ₗ[ℂ] E) (hg : ∀ u v, β (g u) (g v) = β u v) (w : E) (x : ExteriorAlgebra ℂ E) :
    ExteriorAlgebra.map g (iw β w x) = iw β (g w) (ExteriorAlgebra.map g x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    simp only [iw, CliffordAlgebra.contractLeft_algebraMap, map_zero, AlgHom.commutes]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | ι_mul x m hx =>
    change ExteriorAlgebra.map g (iw β w (ExteriorAlgebra.ι ℂ m * x)) =
      iw β (g w) (ExteriorAlgebra.map g (ExteriorAlgebra.ι ℂ m * x))
    rw [iw_ι_mul, map_mul, ExteriorAlgebra.map_apply_ι, iw_ι_mul, map_sub, map_smul, map_mul,
      ExteriorAlgebra.map_apply_ι, hx, hg]

variable (hβ : ∀ u w, β w u = -β u w) (hn : Nondeg β) {N : ℕ} (e : Module.Basis (Fin N) ℂ E) (bs : Fin N → E)
  (hd : ∀ i j, β (bs i) (e j) = if i = j then 1 else 0)

include hd in
/-- The transformed basis and its dual. -/
lemma dual_map (g : E ≃ₗ[ℂ] E) (hg : ∀ u v, β (g u) (g v) = β u v) :
    ∀ i j, β (g (bs i)) ((e.map g) j) = if i = j then 1 else 0 := by
  intro i j
  rw [Module.Basis.map_apply, hg, hd]

include hβ hd in
/-- **An invertible linear map preserving `β` commutes with `L`.** -/
theorem Lp_map (g : E ≃ₗ[ℂ] E) (hg : ∀ u v, β (g u) (g v) = β u v) (x : ExteriorAlgebra ℂ E) :
    ExteriorAlgebra.map (g : E →ₗ[ℂ] E) (Lp e bs x) = Lp e bs (ExteriorAlgebra.map (g : E →ₗ[ℂ] E) x) := by
  have h : ExteriorAlgebra.map (g : E →ₗ[ℂ] E) (Lp e bs x) =
      Lp (e.map g) (fun i => g (bs i)) (ExteriorAlgebra.map (g : E →ₗ[ℂ] E) x) := by
    simp [Lp, map_sum, map_mul, ExteriorAlgebra.map_apply_ι, Module.Basis.map_apply]
  rw [h, Lp_indep hβ (e.map g) (fun i => g (bs i)) (dual_map e bs hd g hg) e bs hd]

include hβ hd in
/-- **An invertible linear map preserving `β` commutes with `Λ`.** -/
theorem Λp_map (g : E ≃ₗ[ℂ] E) (hg : ∀ u v, β (g u) (g v) = β u v) (x : ExteriorAlgebra ℂ E) :
    ExteriorAlgebra.map (g : E →ₗ[ℂ] E) (Λp e bs β x) = Λp e bs β (ExteriorAlgebra.map (g : E →ₗ[ℂ] E) x) := by
  have h : ExteriorAlgebra.map (g : E →ₗ[ℂ] E) (Λp e bs β x) =
      Λp (e.map g) (fun i => g (bs i)) β (ExteriorAlgebra.map (g : E →ₗ[ℂ] E) x) := by
    simp only [Λp, map_sum, iw_map (g : E →ₗ[ℂ] E) hg, Module.Basis.map_apply, LinearEquiv.coe_coe]
  rw [h, Λp_indep hβ (e.map g) (fun i => g (bs i)) (dual_map e bs hd g hg) e bs hd]

/-! ### On `n` electrons -/

section Ext

variable {G : Type*} [Group G] {anti : G → Bool}

/-- A linear element as a complex-linear map. -/
def linG (ρ : Cor anti E) (g : G) (hg : anti g = false) : E →ₗ[ℂ] E where
  toFun := ρ.op g
  map_add' := map_add _
  map_smul' c v := by rw [ρ.semilinear, hg]; rfl

omit hβ hn hd in
/-- **On `n` electrons a linear element acts as the map of the exterior algebra.** -/
theorem ext_lin (hgr : IsGrading anti) (ρ : Cor anti E) {g : G} (hg : anti g = false) (n : ℕ)
    (x : ⋀[ℂ]^n E) :
    (((extCor hgr ρ n).op g x : ⋀[ℂ]^n E) : ExteriorAlgebra ℂ E) =
      ExteriorAlgebra.map (linG ρ g hg) (x : ExteriorAlgebra ℂ E) := by
  refine det_induction (P := fun x : ⋀[ℂ]^n E => (((extCor hgr ρ n).op g x : ⋀[ℂ]^n E) : ExteriorAlgebra ℂ E) =
      ExteriorAlgebra.map (linG ρ g hg) (x : ExteriorAlgebra ℂ E)) (fun v => ?_) (fun x y hx hy => ?_)
    (fun c x hx => ?_) x
  · rw [ext_det, exteriorPower.ιMulti_apply_coe, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.map_apply_ιMulti]
    rfl
  · rw [map_add, Submodule.coe_add, Submodule.coe_add, hx, hy, map_add]
  · rw [(extCor hgr ρ n).semilinear, hg, Submodule.coe_smul, Submodule.coe_smul, hx, map_smul]
    rfl

omit hn in
include hβ hd in
/-- **On `n` electrons, the linear elements preserving `β` commute with `L`.** -/
theorem Lp_ext (hgr : IsGrading anti) (ρ : Cor anti E) {g : G} (hg : anti g = false)
    (hinv : ∀ u v, β (ρ.op g u) (ρ.op g v) = β u v) (n : ℕ) (x : ⋀[ℂ]^n E) :
    Lp e bs (((extCor hgr ρ n).op g x : ⋀[ℂ]^n E) : ExteriorAlgebra ℂ E) =
      ExteriorAlgebra.map (linG ρ g hg) (Lp e bs (x : ExteriorAlgebra ℂ E)) := by
  have hb : Function.Bijective (linG ρ g hg) := Function.bijective_iff_has_inverse.mpr
    ⟨ρ.op g⁻¹, fun v => by
      change ρ.op g⁻¹ (ρ.op g v) = v
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl,
    fun v => by
      change ρ.op g (ρ.op g⁻¹ v) = v
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl⟩
  let eg := LinearEquiv.ofBijective (linG ρ g hg) hb
  have heq : (eg : E →ₗ[ℂ] E) = linG ρ g hg := LinearMap.ext fun _ => rfl
  rw [ext_lin hgr ρ hg n x, ← heq, Lp_map hβ e bs hd eg fun u v => hinv u v]

omit hn in
include hβ hd in
/-- **On `n` electrons, the linear elements preserving `β` commute with `Λ`.** -/
theorem Λp_ext (hgr : IsGrading anti) (ρ : Cor anti E) {g : G} (hg : anti g = false)
    (hinv : ∀ u v, β (ρ.op g u) (ρ.op g v) = β u v) (n : ℕ) (x : ⋀[ℂ]^n E) :
    Λp e bs β (((extCor hgr ρ n).op g x : ⋀[ℂ]^n E) : ExteriorAlgebra ℂ E) =
      ExteriorAlgebra.map (linG ρ g hg) (Λp e bs β (x : ExteriorAlgebra ℂ E)) := by
  have hb : Function.Bijective (linG ρ g hg) := Function.bijective_iff_has_inverse.mpr
    ⟨ρ.op g⁻¹, fun v => by
      change ρ.op g⁻¹ (ρ.op g v) = v
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl,
    fun v => by
      change ρ.op g (ρ.op g⁻¹ v) = v
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl⟩
  let eg := LinearEquiv.ofBijective (linG ρ g hg) hb
  have heq : (eg : E →ₗ[ℂ] E) = linG ρ g hg := LinearMap.ext fun _ => rfl
  rw [ext_lin hgr ρ hg n x, ← heq, Λp_map hβ e bs hd eg fun u v => hinv u v]

end Ext

/-! ### The quasi-spin doublet -/

omit hβ hn hd in
/-- `[L, a†_v] = 0`. -/
theorem Lp_ι (v : E) (x : ExteriorAlgebra ℂ E) :
    Lp e bs (ExteriorAlgebra.ι ℂ v * x) = ExteriorAlgebra.ι ℂ v * Lp e bs x := by
  simp only [Lp, Finset.mul_sum, pass2]

omit hβ hn hd in
/-- `[Λ, ã_v] = 0`. -/
theorem Λp_iw (v : E) (x : ExteriorAlgebra ℂ E) : Λp e bs β (iw β v x) = iw β v (Λp e bs β x) := by
  simp only [Λp, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iw_comm β (bs j) v, map_neg, iw_comm β (e j) v, neg_neg]

include hβ hn hd in
/-- **`[Λ, a†_v] = 2 ã_v`.** -/
theorem Λp_ι (v : E) (x : ExteriorAlgebra ℂ E) :
    Λp e bs β (ExteriorAlgebra.ι ℂ v * x) = ExteriorAlgebra.ι ℂ v * Λp e bs β x + (2 : ℂ) • iw β v x := by
  have h1 : ∑ j, β (bs j) v • iw β (e j) x = iw β v x := by rw [iw_sum, expand₁ e bs hd]
  have h2 : ∑ j, β (e j) v • iw β (bs j) x = -iw β v x := by rw [iw_sum, expand₂ e bs hβ hn hd, iw_neg]
  have h : Λp e bs β (ExteriorAlgebra.ι ℂ v * x) = ∑ j, (β (bs j) v • iw β (e j) x -
      (β (e j) v • iw β (bs j) x - ExteriorAlgebra.ι ℂ v * iw β (e j) (iw β (bs j) x))) := by
    simp only [Λp, iw_ι_mul, map_sub, map_smul]
  rw [h, Finset.sum_sub_distrib, Finset.sum_sub_distrib, h1, h2, Λp, Finset.mul_sum]
  module

include hβ hn hd in
/-- **`[ã_v, L] = 2 a†_v`.** -/
theorem iw_Lp (v : E) (x : ExteriorAlgebra ℂ E) :
    iw β v (Lp e bs x) = Lp e bs (iw β v x) + (2 : ℂ) • (ExteriorAlgebra.ι ℂ v * x) := by
  have h1 : ∑ i, β v (e i) • (ExteriorAlgebra.ι ℂ (bs i) * x) = ExteriorAlgebra.ι ℂ v * x := by
    rw [ι_sum]
    congr 2
    rw [Finset.sum_congr rfl fun i _ => by rw [hβ (e i) v, neg_smul], Finset.sum_neg_distrib,
      expand₂ e bs hβ hn hd, neg_neg]
  have h2 : ∑ i, β v (bs i) • (ExteriorAlgebra.ι ℂ (e i) * x) = -(ExteriorAlgebra.ι ℂ v * x) := by
    rw [ι_sum, Finset.sum_congr rfl fun i _ => by rw [hβ (bs i) v, neg_smul], Finset.sum_neg_distrib,
      expand₁ e bs hd, map_neg, neg_mul]
  have h : iw β v (Lp e bs x) = ∑ i, (β v (e i) • (ExteriorAlgebra.ι ℂ (bs i) * x) -
      ExteriorAlgebra.ι ℂ (e i) * (β v (bs i) • x - ExteriorAlgebra.ι ℂ (bs i) * iw β v x)) := by
    simp only [Lp, map_sum, iw_ι_mul]
  have h' : ∀ i, ExteriorAlgebra.ι ℂ (e i) * (β v (bs i) • x - ExteriorAlgebra.ι ℂ (bs i) * iw β v x) =
      β v (bs i) • (ExteriorAlgebra.ι ℂ (e i) * x) -
        ExteriorAlgebra.ι ℂ (e i) * (ExteriorAlgebra.ι ℂ (bs i) * iw β v x) := fun i => by
    rw [mul_sub, mul_smul_comm]
  rw [h]
  simp only [h']
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, h1, h2]
  unfold Lp
  module

end Corep
