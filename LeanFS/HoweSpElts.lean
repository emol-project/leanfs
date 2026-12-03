import LeanFS.HoweDarboux
import LeanFS.CatHowe

/-!
# Howe duality, the symplectic side, S2: elements of `Sp(E, β)` (stage 193)

The irreducibility of `P_m` (stage S4) uses four kinds of elements of `SpG β` and the operators they give on `⋀E`.

* `dv β v` : **`D_v = a†_v ã_v`**, `x ↦ v ∧ ι(v) x` (`dv_ι_mul`: a derivation along `x ↦ β(v, x) v`).
* `transv hβ v` : **the transvection** `x ↦ x + β(v, x) v`, in `SpG β` (`transv_mem`), and
  **`⋀T_v = 1 + D_v`** (`map_transv`; `(v ∧ ι(v))(v ∧ ι(v)) = 0` is not needed, only `v ∧ v = 0`). So a subspace
  invariant under `SpG β` (`SpInv`) is invariant under every `D_v` (`dv_mem`) and under
  `D_{u,w} = a†_u ã_w + a†_w ã_u` (`dpair`, `dpair_apply`, `dpair_mem`); `D_v` commutes with `L` and `Λ`
  (`dv_Lp`, `dv_Λp`) and maps `P_m` into itself (`dv_primS`).
* `Darboux.equivTo` : the linear map taking one Darboux basis to another, in `SpG β` (`equivTo_mem`;
  `vec_vec`: the values of `β` on a Darboux basis are fixed). Instances: **the torus** `eᵢ ↦ cᵢ eᵢ`,
  `fᵢ ↦ cᵢ⁻¹ fᵢ` (`Darboux.torus`), **the permutations** (`Darboux.perm`), **the Weyl element** `eᵢ ↦ fᵢ`,
  `fᵢ ↦ -eᵢ` (`Darboux.flip`).
* `mono l` : the product `l₁ ∧ … ∧ l_k`; `map_mono`.
-/

open TensorProduct

namespace Corep

section SpElts

variable {E : Type} [AddCommGroup E] [Module ℂ E] {β : Bil E}

/-- **`D_v = a†_v ã_v`**: `x ↦ v ∧ ι(v) x`. -/
noncomputable def dv (β : Bil E) (v : E) : ExteriorAlgebra ℂ E →ₗ[ℂ] ExteriorAlgebra ℂ E :=
  LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ v) ∘ₗ iw β v

lemma dv_apply (v : E) (x : ExteriorAlgebra ℂ E) : dv β v x = ExteriorAlgebra.ι ℂ v * iw β v x := rfl

/-- `D_v` is the derivation of `x ↦ β(v, x) v`. -/
lemma dv_ι_mul (v w : E) (y : ExteriorAlgebra ℂ E) :
    dv β v (ExteriorAlgebra.ι ℂ w * y)
      = ExteriorAlgebra.ι ℂ (β v w • v) * y + ExteriorAlgebra.ι ℂ w * dv β v y := by
  rw [dv_apply, dv_apply, iw_ι_mul, mul_sub, mul_smul_comm, ← mul_assoc, ι_swap v w, neg_mul, mul_assoc,
    sub_neg_eq_add, map_smul, smul_mul_assoc]

lemma dv_algebraMap (v : E) (r : ℂ) : dv β v (algebraMap ℂ (ExteriorAlgebra ℂ E) r) = 0 := by
  simp [dv_apply, iw, CliffordAlgebra.contractLeft_algebraMap]

/-- `D_{u,w} = a†_u ã_w + a†_w ã_u`, the polarization of `D_v`. -/
noncomputable def dpair (β : Bil E) (u w : E) : ExteriorAlgebra ℂ E →ₗ[ℂ] ExteriorAlgebra ℂ E :=
  dv β (u + w) - dv β u - dv β w

lemma dpair_apply (u w : E) (x : ExteriorAlgebra ℂ E) :
    dpair β u w x = ExteriorAlgebra.ι ℂ u * iw β w x + ExteriorAlgebra.ι ℂ w * iw β u x := by
  simp only [dpair, LinearMap.sub_apply, dv_apply, iw, map_add, LinearMap.add_apply, add_mul, mul_add]
  abel

variable (hβ : ∀ u w, β w u = -β u w)
include hβ

/-- **The transvection** `x ↦ x + β(v, x) v`. -/
noncomputable def transv (v : E) : E ≃ₗ[ℂ] E where
  toFun x := x + β v x • v
  invFun x := x - β v x • v
  map_add' x y := by simp only [map_add, add_smul]; abel
  map_smul' c x := by simp only [map_smul, smul_eq_mul, smul_add, mul_smul, RingHom.id_apply]
  left_inv x := by simp [self_zero hβ v]
  right_inv x := by simp [self_zero hβ v]

lemma transv_apply (v x : E) : transv hβ v x = x + β v x • v := rfl

/-- The transvection preserves `β`. -/
lemma transv_pres (v : E) (x y : E) : β (transv hβ v x) (transv hβ v y) = β x y := by
  simp only [transv_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    self_zero hβ v, hβ x v]
  ring

lemma transv_mem (v : E) : transv hβ v ∈ SpG β := transv_pres hβ v

/-- **`⋀T_v = 1 + D_v`.** -/
theorem map_transv (v : E) (x : ExteriorAlgebra ℂ E) :
    ExteriorAlgebra.map (transv hβ v : E →ₗ[ℂ] E) x = x + dv β v x := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => rw [AlgHom.commutes, dv_algebraMap, add_zero]
  | add x y hx hy => rw [map_add, hx, hy, map_add]; abel
  | ι_mul x m hx =>
    change ExteriorAlgebra.map (transv hβ v : E →ₗ[ℂ] E) (ExteriorAlgebra.ι ℂ m * x) =
      ExteriorAlgebra.ι ℂ m * x + dv β v (ExteriorAlgebra.ι ℂ m * x)
    rw [map_mul, ExteriorAlgebra.map_apply_ι, hx, dv_ι_mul, LinearEquiv.coe_coe, transv_apply, map_add,
      add_mul, mul_add, mul_add]
    have h0 : ExteriorAlgebra.ι ℂ (β v m • v) * dv β v x = 0 := by
      rw [dv_apply, map_smul, smul_mul_assoc, ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul, smul_zero]
    rw [h0]
    abel

lemma dv_eq (v : E) (x : ExteriorAlgebra ℂ E) :
    dv β v x = ExteriorAlgebra.map (transv hβ v : E →ₗ[ℂ] E) x - x := by
  rw [map_transv]; abel

/-- A subspace invariant under `SpG β`. -/
abbrev SpInv (β : Bil E) (U : Submodule ℂ (ExteriorAlgebra ℂ E)) : Prop :=
  ∀ g ∈ SpG β, ∀ x ∈ U, ExteriorAlgebra.map (g : E →ₗ[ℂ] E) x ∈ U

lemma dv_mem {U : Submodule ℂ (ExteriorAlgebra ℂ E)} (hU : SpInv β U) (v : E) {x : ExteriorAlgebra ℂ E}
    (hx : x ∈ U) : dv β v x ∈ U := by
  rw [dv_eq hβ]
  exact U.sub_mem (hU _ (transv_mem hβ v) x hx) hx

lemma dpair_mem {U : Submodule ℂ (ExteriorAlgebra ℂ E)} (hU : SpInv β U) (u w : E) {x : ExteriorAlgebra ℂ E}
    (hx : x ∈ U) : dpair β u w x ∈ U := by
  simp only [dpair, LinearMap.sub_apply]
  exact U.sub_mem (U.sub_mem (dv_mem hβ hU _ hx) (dv_mem hβ hU _ hx)) (dv_mem hβ hU _ hx)

section Basis

variable {N : ℕ} (e : Module.Basis (Fin N) ℂ E) (bs : Fin N → E)
  (hd : ∀ i j, β (bs i) (e j) = if i = j then 1 else 0)
include hd

/-- `D_v` commutes with `L`. -/
lemma dv_Lp (v : E) (x : ExteriorAlgebra ℂ E) : Lp e bs (dv β v x) = dv β v (Lp e bs x) := by
  have h := Lp_map hβ e bs hd (transv hβ v) (transv_pres hβ v) x
  rw [map_transv, map_transv] at h
  have hadd : Lp e bs (x + dv β v x) = Lp e bs x + Lp e bs (dv β v x) := by
    simpa [LpL_apply] using (LpL e bs).map_add x (dv β v x)
  exact (add_left_cancel (h.trans hadd)).symm

/-- `D_v` commutes with `Λ`. -/
lemma dv_Λp (v : E) (x : ExteriorAlgebra ℂ E) : Λp e bs β (dv β v x) = dv β v (Λp e bs β x) := by
  have h := Λp_map hβ e bs hd (transv hβ v) (transv_pres hβ v) x
  rw [map_transv, map_transv] at h
  have hadd : Λp e bs β (x + dv β v x) = Λp e bs β x + Λp e bs β (dv β v x) := by
    simpa [ΛpL_apply] using (ΛpL e bs β).map_add x (dv β v x)
  exact (add_left_cancel (h.trans hadd)).symm

/-- `D_v` maps `P_m` into itself. -/
lemma dv_primS (v : E) {m : ℕ} {x : ExteriorAlgebra ℂ E} (hx : x ∈ primS e bs β m) :
    dv β v x ∈ primS e bs β m := by
  rw [dv_eq hβ]
  refine Submodule.sub_mem _ ?_ hx
  rw [mem_primS] at hx ⊢
  exact ⟨map_mem (transv hβ v) hx.1, by
    rw [← Λp_map hβ e bs hd (transv hβ v) (transv_pres hβ v), hx.2, map_zero]⟩

end Basis

namespace Darboux

variable {Ω : ℕ} (D : Darboux β Ω)

/-- The values of `β` on a Darboux basis. -/
def gram : Fin Ω ⊕ Fin Ω → Fin Ω ⊕ Fin Ω → ℂ
  | .inl i, .inr j => if i = j then 1 else 0
  | .inr i, .inl j => if i = j then -1 else 0
  | _, _ => 0

lemma vec_vec (a b : Fin Ω ⊕ Fin Ω) : β (D.vec a) (D.vec b) = gram a b := by
  rcases a with i | i <;> rcases b with j | j
  · simp [vec, gram, D.ee]
  · simp [vec, gram, D.ef]
  · simp [vec, gram, D.fe hβ]
  · simp [vec, gram, D.ff]

variable [FiniteDimensional ℂ E] (h : Module.finrank ℂ E = 2 * Ω)

/-- The linear map taking the Darboux basis `D` to `D'`. -/
noncomputable def equivTo (D' : Darboux β Ω) : E ≃ₗ[ℂ] E :=
  (D.basis hβ h).equiv (D'.basis hβ h) (Equiv.refl _)

lemma equivTo_vec (D' : Darboux β Ω) (a : Fin Ω ⊕ Fin Ω) : D.equivTo hβ h D' (D.vec a) = D'.vec a := by
  rw [← D.basis_apply hβ h, equivTo, Module.Basis.equiv_apply, Equiv.refl_apply, D'.basis_apply hβ h]

lemma equivTo_e (D' : Darboux β Ω) (i : Fin Ω) : D.equivTo hβ h D' (D.e i) = D'.e i :=
  D.equivTo_vec hβ h D' (.inl i)

lemma equivTo_f (D' : Darboux β Ω) (i : Fin Ω) : D.equivTo hβ h D' (D.f i) = D'.f i :=
  D.equivTo_vec hβ h D' (.inr i)

/-- **A map between Darboux bases preserves `β`.** -/
lemma equivTo_mem (D' : Darboux β Ω) : D.equivTo hβ h D' ∈ SpG β := by
  intro x y
  have := LinearMap.ext_basis (B := β.compl₁₂ (D.equivTo hβ h D' : E →ₗ[ℂ] E) (D.equivTo hβ h D' : E →ₗ[ℂ] E))
    (B' := β) (D.basis hβ h) (D.basis hβ h) fun a b => by
      simp only [LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, D.basis_apply hβ h, equivTo_vec,
        D'.vec_vec hβ, D.vec_vec hβ]
  exact congrArg (fun B : Bil E => B x y) this

omit [FiniteDimensional ℂ E] in
/-- **The torus** `eᵢ ↦ cᵢ eᵢ`, `fᵢ ↦ cᵢ⁻¹ fᵢ`. -/
noncomputable def torus (c : Fin Ω → ℂ) (hc : ∀ i, c i ≠ 0) : Darboux β Ω where
  e i := c i • D.e i
  f i := (c i)⁻¹ • D.f i
  ef i j := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, D.ef]
    by_cases hij : i = j
    · subst hij; simp [hc i]
    · simp [hij]
  ee i j := by simp [D.ee]
  ff i j := by simp [D.ff]

omit [FiniteDimensional ℂ E] in
/-- **A permutation** of the pairs. -/
def perm (σ : Equiv.Perm (Fin Ω)) : Darboux β Ω where
  e i := D.e (σ i)
  f i := D.f (σ i)
  ef i j := by simp [D.ef]
  ee i j := D.ee _ _
  ff i j := D.ff _ _

omit [FiniteDimensional ℂ E] in
/-- **The Weyl element** `eᵢ ↦ fᵢ`, `fᵢ ↦ -eᵢ`. -/
def flip : Darboux β Ω where
  e i := D.f i
  f i := -D.e i
  ef i j := by
    simp only [map_neg, D.fe hβ]
    split_ifs <;> simp
  ee i j := D.ff _ _
  ff i j := by simp [D.ee]

end Darboux

omit hβ in
/-- The product `l₁ ∧ … ∧ l_k`. -/
noncomputable def mono (l : List E) : ExteriorAlgebra ℂ E := (l.map (ExteriorAlgebra.ι ℂ)).prod

omit hβ in
lemma map_mono (g : E →ₗ[ℂ] E) (l : List E) : ExteriorAlgebra.map g (mono l) = mono (l.map g) := by
  simp only [mono, map_list_prod, List.map_map]
  congr 1

end SpElts

end Corep
