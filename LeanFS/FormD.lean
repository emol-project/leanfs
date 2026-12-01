import LeanFS.Hermitian

/-!
# Invariant forms over a division algebra `D`

No reality (`D = ℝ`), no multiplicity freedom, no self-duality is assumed. `f : E ⊗ F → W` is an invariant
form into a one-dimensional space `W`, nonzero, with `E` and `F` irreducible.
* `nondeg_left`, `nondeg_right` : `f` is nondegenerate on both sides.
* `factor` : **every invariant `g : E ⊗ F' → W` is `f ∘ (1 ⊗ d)` for exactly one intertwiner `d : F' → F`**
  (`factor_spec`, `factor_comm`, `factor_unique`). For channels, `d = 0` unless `F'` is the dual channel of `E`,
  and then `d` lies in the division algebra `endo σ`: the hole matrices are `D`-valued (`factor_zero`).
* `adj` : the adjoint `d ↦ d†` of `endo ρ` to `endo σ`, `f (d u, w) = f (u, d† w)`; it reverses products
  (`adj_mul`), an anti-isomorphism `D_E ≅ D_Fᵒᵖ` (`adj_one`).
-/

open TensorProduct Corep

namespace Corep

variable {G : Type*} [Group G] {anti : G → Bool}
variable {E F F' W : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
variable [AddCommGroup F'] [Module ℂ F'] [AddCommGroup W] [Module ℂ W]
variable {ρ : Cor anti E} {σ : Cor anti F} {σ' : Cor anti F'} {ω : Cor anti W}

lemma op_inv' (ρ : Cor anti E) (g : G) (v : E) : ρ.op g (ρ.op g⁻¹ v) = v := by
  exact op_inv (ρ := ρ) g v

/-- The vectors `w` with `f (u ⊗ w) = 0` for all `u`. -/
def kerR (f : E ⊗[ℂ] F →ₗ[ℂ] W) : Submodule ℂ F where
  carrier := {w | ∀ u, f (u ⊗ₜ w) = 0}
  add_mem' ha hb u := by rw [tmul_add, map_add, ha, hb, add_zero]
  zero_mem' u := by rw [tmul_zero, map_zero]
  smul_mem' c w hw u := by rw [tmul_smul, map_smul, hw, smul_zero]

/-- The vectors `u` with `f (u ⊗ w) = 0` for all `w`. -/
def kerL (f : E ⊗[ℂ] F →ₗ[ℂ] W) : Submodule ℂ E where
  carrier := {u | ∀ w, f (u ⊗ₜ w) = 0}
  add_mem' ha hb w := by rw [add_tmul, map_add, ha, hb, add_zero]
  zero_mem' w := by rw [zero_tmul, map_zero]
  smul_mem' c u hu w := by rw [← smul_tmul', map_smul, hu, smul_zero]

lemma eq_zero_of_tmul {f : E ⊗[ℂ] F →ₗ[ℂ] W} (h : ∀ u w, f (u ⊗ₜ w) = 0) : f = 0 :=
  TensorProduct.ext' h

/-- An invariant nonzero form of an irreducible `F` is nondegenerate in `F`. -/
theorem nondeg_right {f : E ⊗[ℂ] F →ₗ[ℂ] W} (hf : Comm (ρ.tprod σ) ω f) (hσ : Irreducible σ) (h0 : f ≠ 0)
    {w : F} (hw : ∀ u, f (u ⊗ₜ w) = 0) : w = 0 := by
  rcases hσ.2 (kerR f) (fun g w hw u => by
      rw [← op_inv' ρ g u, ← tprod_tmul, hf, hw, map_zero]) with h | h
  · exact (Submodule.eq_bot_iff _).mp h w hw
  · exact absurd (eq_zero_of_tmul fun u w => (h ▸ Submodule.mem_top : w ∈ kerR f) u) h0

/-- An invariant nonzero form of an irreducible `E` is nondegenerate in `E`. -/
theorem nondeg_left {f : E ⊗[ℂ] F →ₗ[ℂ] W} (hf : Comm (ρ.tprod σ) ω f) (hρ : Irreducible ρ) (h0 : f ≠ 0)
    {u : E} (hu : ∀ w, f (u ⊗ₜ w) = 0) : u = 0 := by
  rcases hρ.2 (kerL f) (fun g u hu w => by
      rw [← op_inv' σ g w, ← tprod_tmul, hf, hu, map_zero]) with h | h
  · exact (Submodule.eq_bot_iff _).mp h u hu
  · exact absurd (eq_zero_of_tmul fun u w => (h ▸ Submodule.mem_top : u ∈ kerL f) w) h0

/-- `w ↦ f (· ⊗ w)`. -/
noncomputable def flat (f : E ⊗[ℂ] F →ₗ[ℂ] W) : F →ₗ[ℂ] E →ₗ[ℂ] W := (TensorProduct.mk ℂ E F).compr₂ f |>.flip

@[simp] lemma flat_apply (f : E ⊗[ℂ] F →ₗ[ℂ] W) (w : F) (u : E) : flat f w u = f (u ⊗ₜ w) := rfl

/-- Uniqueness of the factor. -/
theorem factor_unique {f : E ⊗[ℂ] F →ₗ[ℂ] W} (hf : Comm (ρ.tprod σ) ω f) (hσ : Irreducible σ) (h0 : f ≠ 0)
    {d d' : F' →ₗ[ℂ] F} (h : ∀ u w, f (u ⊗ₜ d w) = f (u ⊗ₜ d' w)) : d = d' :=
  LinearMap.ext fun w => sub_eq_zero.mp <| nondeg_right hf hσ h0 fun u => by
    rw [tmul_sub, map_sub, h, sub_self]

lemma comm_adjForm' {f : E ⊗[ℂ] F →ₗ[ℂ] W} (hf : Comm (ρ.tprod σ) ω f) {d : E →ₗ[ℂ] E} (hd : Comm ρ ρ d) :
    Comm (ρ.tprod σ) ω (f ∘ₗ d.rTensor F) :=
  Comm.comp hf (comm_rTensor σ hd)

section Factor

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] [FiniteDimensional ℂ W]
variable {f : E ⊗[ℂ] F →ₗ[ℂ] W} (hf : Comm (ρ.tprod σ) ω f) (hρ : Irreducible ρ) (hσ : Irreducible σ)
  (h0 : f ≠ 0) (hW : Module.finrank ℂ W = 1)

include hf hρ hσ h0 hW in
lemma flat_bijective : Function.Bijective (flat f) := by
  have hi : Function.Injective (flat f) := fun a b hab => by
    rw [← sub_eq_zero]
    refine nondeg_right hf hσ h0 fun u => ?_
    rw [tmul_sub, map_sub, ← flat_apply, ← flat_apply, hab, sub_self]
  let fl := flat (f ∘ₗ (TensorProduct.comm ℂ F E).toLinearMap)
  have hi' : Function.Injective fl := fun a b hab => by
    rw [← sub_eq_zero]
    refine nondeg_left hf hρ h0 fun w => ?_
    have := LinearMap.congr_fun hab w
    simp only [fl, flat_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul] at this
    rw [sub_tmul, map_sub, this, sub_self]
  have e1 := LinearMap.finrank_le_finrank_of_injective hi
  have e2 := LinearMap.finrank_le_finrank_of_injective hi'
  rw [Module.finrank_linearMap, hW, mul_one] at e1 e2
  refine ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hi⟩
  rw [Module.finrank_linearMap, hW, mul_one]
  omega

/-- The factor `d` of `g = f ∘ (1 ⊗ d)`. -/
noncomputable def factor (g : E ⊗[ℂ] F' →ₗ[ℂ] W) : F' →ₗ[ℂ] F :=
  (LinearEquiv.ofBijective _ (flat_bijective hf hρ hσ h0 hW)).symm.toLinearMap ∘ₗ flat g

lemma factor_spec (g : E ⊗[ℂ] F' →ₗ[ℂ] W) (u : E) (w : F') :
    f (u ⊗ₜ factor hf hρ hσ h0 hW g w) = g (u ⊗ₜ w) := by
  change flat f (factor hf hρ hσ h0 hW g w) u = flat g w u
  unfold factor
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe]
  exact LinearMap.congr_fun ((LinearEquiv.ofBijective _ (flat_bijective hf hρ hσ h0 hW)).apply_symm_apply _) u

include hf hρ hσ h0 hW

/-- **The factor of an invariant form is an intertwiner.** -/
theorem factor_comm {g : E ⊗[ℂ] F' →ₗ[ℂ] W} (hg : Comm (ρ.tprod σ') ω g) :
    Comm σ' σ (factor hf hρ hσ h0 hW g) := fun t w => by
  set d := factor hf hρ hσ h0 hW g
  refine sub_eq_zero.mp <| nondeg_right hf hσ h0 fun u => ?_
  rw [tmul_sub, map_sub, factor_spec, sub_eq_zero, ← op_inv' ρ t u, ← tprod_tmul, hg, ← factor_spec hf hρ hσ h0 hW,
    ← hf, tprod_tmul]

/-- For channels: the factor vanishes unless `F'` is equivalent to `F` (the dual channel of `E`). -/
theorem factor_zero (hσ' : Irreducible σ') {g : E ⊗[ℂ] F' →ₗ[ℂ] W} (hg : Comm (ρ.tprod σ') ω g)
    (hne : ∀ d : F' →ₗ[ℂ] F, Comm σ' σ d → ¬ Function.Bijective d) : g = 0 := by
  have h := (schur hσ' hσ _ (factor_comm hf hρ hσ h0 hW hg)).resolve_right (hne _ (factor_comm hf hρ hσ h0 hW hg))
  refine eq_zero_of_tmul fun u w => ?_
  rw [← factor_spec hf hρ hσ h0 hW g, h, LinearMap.zero_apply, tmul_zero, map_zero]

/-! ### The adjoint `D_E → D_F` -/

/-- The adjoint: `f (d u ⊗ w) = f (u ⊗ d† w)`. -/
noncomputable def adj (d : endo ρ) : endo σ :=
  ⟨factor hf hρ hσ h0 hW (f ∘ₗ (d : E →ₗ[ℂ] E).rTensor F), factor_comm hf hρ hσ h0 hW (comm_adjForm' hf d.2)⟩

theorem adj_spec (d : endo ρ) (u : E) (w : F) :
    f (u ⊗ₜ (adj hf hρ hσ h0 hW d : F →ₗ[ℂ] F) w) = f ((d : E →ₗ[ℂ] E) u ⊗ₜ w) :=
  factor_spec hf hρ hσ h0 hW _ u w

theorem adj_one : adj hf hρ hσ h0 hW 1 = 1 :=
  Subtype.ext <| factor_unique hf hσ h0 fun u w => by
    rw [adj_spec]; rfl

/-- **The adjoint reverses products**: `(d e)† = e† d†`. -/
theorem adj_mul (d e : endo ρ) :
    adj hf hρ hσ h0 hW (d * e) = adj hf hρ hσ h0 hW e * adj hf hρ hσ h0 hW d :=
  Subtype.ext <| factor_unique hf hσ h0 fun u w => by
    change _ = f (u ⊗ₜ (adj hf hρ hσ h0 hW e : F →ₗ[ℂ] F) ((adj hf hρ hσ h0 hW d : F →ₗ[ℂ] F) w))
    rw [adj_spec, adj_spec, adj_spec]; rfl

theorem adj_add (d e : endo ρ) :
    adj hf hρ hσ h0 hW (d + e) = adj hf hρ hσ h0 hW d + adj hf hρ hσ h0 hW e :=
  Subtype.ext <| factor_unique hf hσ h0 fun u w => by
    change _ = f (u ⊗ₜ ((adj hf hρ hσ h0 hW d : F →ₗ[ℂ] F) w + (adj hf hρ hσ h0 hW e : F →ₗ[ℂ] F) w))
    rw [adj_spec, tmul_add, map_add, adj_spec, adj_spec]
    change f ((d.1 u + e.1 u) ⊗ₜ w) = _
    rw [add_tmul, map_add]

theorem adj_injective : Function.Injective (adj hf hρ hσ h0 hW) := fun d e hde =>
  Subtype.ext <| LinearMap.ext fun u => sub_eq_zero.mp <| nondeg_left hf hρ h0 fun w => by
    rw [sub_tmul, map_sub, ← adj_spec hf hρ hσ h0 hW, ← adj_spec hf hρ hσ h0 hW, hde, sub_self]

end Factor

end Corep
