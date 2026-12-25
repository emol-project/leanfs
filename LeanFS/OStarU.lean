import LeanFS.OStarBranch

/-!
# The couplings `U ⊗ x` of `O*`

* `DUs m` : **`U ⊗ spin m/2`** for `m ≤ 3` (`U ⊗ A₁`, `U ⊗ E₁`, `U ⊗ T₁`, `U ⊗ U`): the SU(2) coupling seen by `O*`,
  refined by the branching `brO` of each spin. The labels of a channel are the SU(2) spins `N/2` it comes from.
* `Decomp.twist`, `Decomp.relabel` : couplings of `χ ⊗ ω` from those of `ω`; renaming the channels by isomorphisms.
* `swO`, `psiO` : `χ ⊗ A₁ = A₂`, `χ ⊗ E₁ = E₂`, `χ ⊗ T₁ = T₂`, and back (`χ² = 1`); `χ ⊗ E ≅ E`, `χ ⊗ U ≅ U` by the
  transvectant `(v, xy(x⁴ - y⁴))₃` (`psiE`, `psiU`).
* `DUt m` : **`U ⊗ A₂`, `U ⊗ E₂`, `U ⊗ T₂`**.
-/

open MvPolynomial ComplexConjugate TensorProduct

namespace Corep

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} {X : C → Type*} [∀ x, AddCommGroup (X x)]
  [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)} {W : Type*} [AddCommGroup W] [Module ℂ W] {ω : Cor anti W}
  {R : C → Type*} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]

/-- **Couplings of `χ ⊗ ω`**: the same maps, the channels `χ ⊗ τ x`. -/
def Decomp.twist (χ : G →* ℝ) (D : Decomp ω τ R) : Decomp (ω.twist χ) (fun x => (τ x).twist χ) R where
  a := D.a
  b := D.b
  ha x r := (comm_twist χ).mpr (D.ha x r)
  hb x r := (comm_twist χ).mpr (D.hb x r)
  complete := D.complete
  orth := D.orth

variable {X' : C → Type*} [∀ x, AddCommGroup (X' x)] [∀ x, Module ℂ (X' x)] {τ' : ∀ x, Cor anti (X' x)}

instance relabelFintype (e : C ≃ C) : Fintype (Σ x, R (e x)) :=
  Fintype.ofEquiv _ (Equiv.sigmaCongrLeft (β := R) e).symm

/-- **Renaming the channels**: isomorphisms `τ' (e x) ≅ τ x`. -/
noncomputable def Decomp.relabel (e : C ≃ C) (ψ : ∀ x, X' (e x) ≃ₗ[ℂ] X x)
    (hψ : ∀ x, Comm (τ' (e x)) (τ x) (ψ x).toLinearMap) (D : Decomp ω τ' R) : Decomp ω τ (fun x => R (e x)) where
  a x r := (ψ x).toLinearMap ∘ₗ D.a (e x) r
  b x r := D.b (e x) r ∘ₗ (ψ x).symm.toLinearMap
  ha x r := Comm.comp (hψ x) (D.ha (e x) r)
  hb x r := Comm.comp (D.hb (e x) r) (Comm.symm (hψ x))
  complete w := by
    refine (Fintype.sum_equiv (Equiv.sigmaCongrLeft (β := R) e) _
      (fun i : Σ y, R y => D.b i.1 i.2 (D.a i.1 i.2 w)) fun i => ?_).trans (D.complete w)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rfl
  orth x r s v := by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, D.orth]
    split_ifs <;> simp

section OfA

variable [DecidableEq C] {I : Type*} [Fintype I] [DecidableEq I] {c : I → C}

omit [DecidableEq C] [Fintype I] in
/-- **Nonzero maps onto pairwise different irreducible channels are jointly surjective.** -/
lemma pi_surj (hτ : Distinct τ) (hc : Function.Injective c) (a : ∀ i, W →ₗ[ℂ] X (c i))
    (ha : ∀ i, Comm ω (τ (c i)) (a i)) (h0 : ∀ i, a i ≠ 0) (s : Finset I) :
    ∀ v : ∀ i, X (c i), ∃ w, ∀ i ∈ s, a i w = v i := by
  induction s using Finset.induction_on with
  | empty => exact fun v => ⟨0, by simp⟩
  | insert j s hj ih =>
    let K : Submodule ℂ W :=
      { carrier := {w | ∀ i ∈ s, a i w = 0}
        add_mem' := fun hx hy i hi => by rw [map_add, hx i hi, hy i hi, add_zero]
        zero_mem' := fun i _ => map_zero _
        smul_mem' := fun c x hx i hi => by rw [map_smul, hx i hi, smul_zero] }
    have hK : ∀ g, ∀ w ∈ K, ω.op g w ∈ K := fun g w hw i hi => by
      rw [ha, show a i w = 0 from hw i hi, map_zero]
    have hImg : K.map (a j) = ⊤ := by
      rcases (hτ.1 (c j)).2 (K.map (a j)) (by
        rintro g _ ⟨w, hw, rfl⟩
        exact ⟨ω.op g w, hK g w hw, ha j g w⟩) with h | h
      · exfalso
        have hvan : ∀ w w', (∀ k ∈ s, a k w = a k w') → a j w = a j w' := fun w w' hww => by
          have : w - w' ∈ K := fun k hk => by rw [map_sub, hww k hk, sub_self]
          have h1 : a j (w - w') ∈ K.map (a j) := ⟨_, this, rfl⟩
          rw [h, Submodule.mem_bot, map_sub, sub_eq_zero] at h1
          exact h1
        let sel : ∀ i, X (c i) → W := fun i v => Classical.choose (ih (Pi.single i v))
        have hsel : ∀ i v, ∀ k ∈ s, a k (sel i v) = Pi.single (M := fun i => X (c i)) i v k :=
          fun i v => Classical.choose_spec (ih (Pi.single i v))
        let ψ : ∀ i, X (c i) →ₗ[ℂ] X (c j) := fun i =>
          { toFun := fun v => a j (sel i v)
            map_add' := fun v v' => by
              rw [← map_add]
              exact hvan _ _ fun k hk => by
                rw [map_add, hsel _ _ k hk, hsel _ _ k hk, hsel _ _ k hk, Pi.single_add, Pi.add_apply]
            map_smul' := fun r v => by
              rw [RingHom.id_apply, ← map_smul]
              exact hvan _ _ fun k hk => by
                rw [map_smul, hsel _ _ k hk, hsel _ _ k hk, Pi.single_smul, Pi.smul_apply] }
        have hψ : ∀ i, Comm (τ (c i)) (τ (c j)) (ψ i) := fun i g v => by
          change a j (sel i ((τ (c i)).op g v)) = (τ (c j)).op g (a j (sel i v))
          rw [← ha]
          refine hvan _ _ fun k hk => ?_
          rw [ha, hsel _ _ k hk, hsel _ _ k hk]
          by_cases hki : k = i
          · subst hki
            simp
          · simp [Pi.single_eq_of_ne hki]
        obtain ⟨w, hw⟩ : ∃ w, a j w ≠ 0 := by
          by_contra hall
          push Not at hall
          exact h0 j (LinearMap.ext hall)
        have hsum : a j w = ∑ i ∈ s, ψ i (a i w) := by
          change a j w = ∑ i ∈ s, a j (sel i (a i w))
          rw [← map_sum]
          refine hvan _ _ fun k hk => ?_
          rw [map_sum, Finset.sum_eq_single k (fun i _ hik => by rw [hsel _ _ k hk, Pi.single_eq_of_ne' hik])
            (fun h' => absurd hk h'), hsel _ _ k hk, Pi.single_eq_same]
        obtain ⟨i, hi, hne⟩ : ∃ i ∈ s, ψ i (a i w) ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hw (hsum.trans (Finset.sum_eq_zero hall))
        have hψ0 : ψ i ≠ 0 := fun h' => hne (by rw [h', LinearMap.zero_apply])
        have hij : c i ≠ c j := fun e => hj (hc e ▸ hi)
        exact hτ.2 _ _ hij _ (hψ i) ((schur (hτ.1 _) (hτ.1 _) _ (hψ i)).resolve_left hψ0)
      · exact h
    intro v
    obtain ⟨w₀, hw₀⟩ := ih v
    obtain ⟨k, hk, hkv⟩ : ∃ k ∈ K, a j k = v j - a j w₀ := by
      have : v j - a j w₀ ∈ K.map (a j) := hImg ▸ Submodule.mem_top
      exact this
    refine ⟨w₀ + k, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rw [map_add, hkv, add_sub_cancel]
    · rw [map_add, hw₀ i hi, show a i k = 0 from hk i hi, add_zero]

/-- **A complete set of couplings from maps onto the channels**: nonzero intertwiners `a i : W → X (c i)` onto
pairwise different channels, with the right total dimension. -/
noncomputable def decompOfA [∀ x, FiniteDimensional ℂ (X x)] [FiniteDimensional ℂ W] (hτ : Distinct τ)
    (hc : Function.Injective c) (a : ∀ i, W →ₗ[ℂ] X (c i)) (ha : ∀ i, Comm ω (τ (c i)) (a i)) (h0 : ∀ i, a i ≠ 0)
    (hdim : ∑ i, Module.finrank ℂ (X (c i)) = Module.finrank ℂ W) : Decomp ω τ (fun x => {i : I // c i = x}) :=
  let A : W →ₗ[ℂ] ∀ i, X (c i) := LinearMap.pi a
  have hs : Function.Surjective A := fun v => by
    obtain ⟨w, hw⟩ := pi_surj hτ hc a ha h0 Finset.univ v
    exact ⟨w, funext fun i => hw i (Finset.mem_univ i)⟩
  have hb : Function.Bijective A := ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Module.finrank_pi_fintype, hdim])).mpr hs, hs⟩
  let e := LinearEquiv.ofBijective A hb
  have he : ∀ i v j, a j (e.symm (Pi.single i v)) = Pi.single (M := fun i => X (c i)) i v j := fun i v j => by
    have := e.apply_symm_apply (Pi.single i v)
    exact congrFun this j
  decompOf hc (fun i => e.symm.toLinearMap ∘ₗ LinearMap.single ℂ (fun i => X (c i)) i)
    (fun i g v => by
      apply e.injective
      funext j
      change a j (e.symm (Pi.single i ((τ (c i)).op g v))) = a j (ω.op g (e.symm (Pi.single i v)))
      rw [ha, he, he]
      by_cases hji : j = i
      · subst hji
        simp
      · simp [Pi.single_eq_of_ne hji])
    (by
      have ht : total (fun i => e.symm.toLinearMap ∘ₗ LinearMap.single ℂ (fun i => X (c i)) i) =
          e.symm.toLinearMap := by
        refine LinearMap.ext fun f => ?_
        rw [total_apply]
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.coe_single, ← map_sum]
        congr 1
        exact (Finset.univ_sum_single f)
      rw [ht]
      exact e.symm.bijective)

/-- **The couplings of `decompOfA` are the given maps.** -/
lemma decompOfA_a [∀ x, FiniteDimensional ℂ (X x)] [FiniteDimensional ℂ W] (hτ : Distinct τ)
    (hc : Function.Injective c) (a : ∀ i, W →ₗ[ℂ] X (c i)) (ha : ∀ i, Comm ω (τ (c i)) (a i)) (h0 : ∀ i, a i ≠ 0)
    (hdim : ∑ i, Module.finrank ℂ (X (c i)) = Module.finrank ℂ W) (i : I) (w : W) :
    (decompOfA hτ hc a ha h0 hdim).a (c i) ⟨i, rfl⟩ w = a i w := by
  unfold decompOfA decompOf
  dsimp only
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe]
  generalize_proofs h0 h1 h2
  have hw : (LinearEquiv.ofBijective (total fun i =>
      (LinearEquiv.ofBijective (LinearMap.pi a) h1).symm.toLinearMap ∘ₗ LinearMap.single ℂ (fun i => X (c i)) i) h2)
      (LinearMap.pi a w) = w := by
    rw [LinearEquiv.ofBijective_apply, total_apply]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.coe_single, ← map_sum]
    rw [Finset.univ_sum_single]
    exact (LinearEquiv.ofBijective (LinearMap.pi a) h1).symm_apply_apply w
  conv_lhs => rw [← hw, LinearEquiv.symm_apply_apply]
  rfl

end OfA

end Corep

namespace OStar

open Corep Su2Corep SpinRestrict Trv

/-! ### `U ⊗ spin m/2` -/

lemma chan_le {m : ℕ} (hm : m ≤ 3) (i : Σ N, Lab 3 m N) : i.1 ≤ 6 := by
  obtain ⟨N, p, hp⟩ := i
  change N ≤ 6
  simp only [chan] at hp
  omega

/-- The labels of `U ⊗ spin m/2`: an SU(2) spin and a channel of it. -/
abbrev LabUs (m : ℕ) (x : Ch) := Σ i : (Σ N, Lab 3 m N), {j : Fin (kO i.1) // cO i.1 j = x}

/-- **`U ⊗ spin m/2`**, `m ≤ 3`. -/
noncomputable def DUs (m : ℕ) (hm : m ≤ 3) : Decomp ((spinH Ostar 3).tprod (spinH Ostar m)) τO (LabUs m) :=
  (coupO 3 m).refine (fun _ _ h r s v => coupO_cross 3 m h r s v) (fun i => brO i.1 (chan_le hm i))

/-! ### The twisted channels -/

lemma chi_sq (g : Ostar) : (chi g : ℂ) * (chi g : ℂ) = 1 := by
  rw [chi_apply, chiF]
  split_ifs <;> norm_num

/-- `χ ⊗ (χ ⊗ ρ) = ρ`. -/
lemma comm_tw_tw {E : Type*} [AddCommGroup E] [Module ℂ E] (ρ : Cor (antiT (G₀ := Ostar)) E) :
    Comm ((ρ.twist chiT).twist chiT) ρ LinearMap.id := fun g v => by
  change ((ρ.twist chiT).twist chiT).op g v = ρ.op g v
  rw [twist_op, twist_op, smul_smul]
  change ((chi g.1 : ℂ) * (chi g.1 : ℂ)) • _ = _
  rw [chi_sq, one_smul]

/-- `ρ ⊗ (χ ⊗ σ) = χ ⊗ (ρ ⊗ σ)`. -/
lemma comm_tprod_tw {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    (ρ : Cor (antiT (G₀ := Ostar)) E) (σ : Cor (antiT (G₀ := Ostar)) F) :
    Comm (ρ.tprod (σ.twist chiT)) ((ρ.tprod σ).twist chiT) (LinearEquiv.refl ℂ (E ⊗[ℂ] F)).toLinearMap :=
  comm_of_tmul fun g v w => by
    simp only [LinearEquiv.refl_toLinearMap, LinearMap.id_apply, tprod_tmul, twist_op, tmul_smul]

/-- The isomorphism `χ ⊗ U → U`: `(v, xy(x⁴ - y⁴))₃`. -/
noncomputable def tU : V 3 →ₗ[ℂ] V 3 := trvV 3 pA2_hom 3 3 rfl

lemma comm_tU : Comm (cU.twist chiT) cU tU := comm_trv chi 3 pA2_hom chi_spec T_A2 3 3 rfl

lemma tU_ne : tU ≠ 0 := ne_of_val _ (by
  rw [tU, trv_val]
  simp only [trv_succ, trv_zero]
  norm_num [pA2, pderiv_X])

noncomputable def psiU : V 3 ≃ₗ[ℂ] V 3 :=
  LinearEquiv.ofBijective tU ((schur (irr_twist chiT irr_U) irr_U tU comm_tU).resolve_left tU_ne)

/-- `(v, xy(x⁴ - y⁴))₃` on `E`: `x⁴ + y⁴ ↦ -2880 x²y²`, `x²y² ↦ 240 (x⁴ + y⁴)`. -/
lemma trv_q1 : trv 3 pA2 q1 = -2880 * q2 := by
  simp only [trv_succ, trv_zero]
  simp [pA2, q1, q2, pderiv_X]
  ring

lemma trv_q2 : trv 3 pA2 q2 = 240 * q1 := by
  simp only [trv_succ, trv_zero]
  simp [pA2, q1, q2, pderiv_X]
  ring

/-- `(v, xy(x⁴ - y⁴))₃ : V 4 → V 4`. -/
noncomputable def tV4 : V 4 →ₗ[ℂ] V 4 := trvV 3 pA2_hom 4 4 rfl

lemma tV4_mem (v : pE) : tV4 v.1 ∈ pE := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp v.2
  rw [← hc, Fin.sum_univ_two, map_add, map_smul, map_smul]
  have h1 : tV4 e1 = (-2880 : ℂ) • e2 := Subtype.ext (by
    rw [tV4, trvV_val]
    change trv 3 pA2 q1 = (-2880 : ℂ) • q2
    rw [trv_q1, smul_eq_C_mul, map_neg, map_ofNat])
  have h2 : tV4 e2 = (240 : ℂ) • e1 := Subtype.ext (by
    rw [tV4, trvV_val]
    change trv 3 pA2 q2 = (240 : ℂ) • q1
    rw [trv_q2, smul_eq_C_mul, map_ofNat])
  change c 0 • tV4 e1 + c 1 • tV4 e2 ∈ pE
  rw [h1, h2]
  exact pE.add_mem (pE.smul_mem _ (pE.smul_mem _ e2_mem)) (pE.smul_mem _ (pE.smul_mem _ e1_mem))

/-- The isomorphism `χ ⊗ E → E`. -/
noncomputable def tE : pE →ₗ[ℂ] pE := (tV4 ∘ₗ pE.subtype).codRestrict pE tV4_mem

lemma comm_tE : Comm (cE.twist chiT) cE tE := fun g v => Subtype.ext (by
  have h := comm_trv chi 3 pA2_hom chi_spec T_A2 4 4 rfl g v.1
  rw [twist_op] at h ⊢
  exact h)

lemma tE_ne : tE ≠ 0 := fun h => by
  have h0 : tV4 e2 = 0 := congrArg Subtype.val (LinearMap.congr_fun h ⟨e2, e2_mem⟩)
  have := congrArg Subtype.val h0
  change trv 3 pA2 q2 = 0 at this
  rw [trv_q2] at this
  have h1 := congrArg (eval ![1, 1]) this
  norm_num [q1] at h1

noncomputable def psiE : pE ≃ₗ[ℂ] pE :=
  LinearEquiv.ofBijective tE ((schur (irr_twist chiT irr_E) irr_E tE comm_tE).resolve_left tE_ne)

/-- The channel `χ ⊗ x`. -/
def swF : Ch → Ch
  | .a1 => .a2
  | .a2 => .a1
  | .e => .e
  | .t1 => .t2
  | .t2 => .t1
  | .e1 => .e2
  | .e2 => .e1
  | .u => .u

/-- `x ↦ χ ⊗ x`, an involution. -/
def swO : Ch ≃ Ch where
  toFun := swF
  invFun := swF
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

/-- **The isomorphisms `χ ⊗ (χ ⊗ x) ≅ x`**, as maps `X (χ ⊗ x) → X x`. -/
noncomputable def psiO : ∀ x, XO (swO x) ≃ₗ[ℂ] XO x
  | .a1 => LinearEquiv.refl ℂ (V 0)
  | .a2 => LinearEquiv.refl ℂ (V 0)
  | .e => psiE
  | .t1 => LinearEquiv.refl ℂ (V 2)
  | .t2 => LinearEquiv.refl ℂ (V 2)
  | .e1 => LinearEquiv.refl ℂ (V 1)
  | .e2 => LinearEquiv.refl ℂ (V 1)
  | .u => psiU

lemma comm_psiO : ∀ x, Comm ((τO (swO x)).twist chiT) (τO x) (psiO x).toLinearMap
  | .a1 => comm_tw_tw _
  | .a2 => Comm.id
  | .e => comm_tE
  | .t1 => comm_tw_tw _
  | .t2 => Comm.id
  | .e1 => comm_tw_tw _
  | .e2 => Comm.id
  | .u => comm_tU

/-- **`U ⊗ (χ ⊗ spin m/2)`** (`U ⊗ A₂`, `U ⊗ E₂`, `U ⊗ T₂` for `m = 0, 1, 2`); the label of `x` is the label of
`χ ⊗ x` in `U ⊗ spin m/2`. -/
noncomputable def DUt (m : ℕ) (hm : m ≤ 3) :
    Decomp ((spinH Ostar 3).tprod ((spinH Ostar m).twist chiT)) τO (fun x => LabUs m (swO x)) :=
  (((DUs m hm).twist chiT).pull (LinearEquiv.refl ℂ _) (comm_tprod_tw _ _)).relabel swO psiO comm_psiO

/-! ### `U ⊗ E` -/

lemma comm_tw_tw' {E : Type*} [AddCommGroup E] [Module ℂ E] (ρ : Cor (antiT (G₀ := Ostar)) E) :
    Comm ρ ((ρ.twist chiT).twist chiT) LinearMap.id := fun g v => by
  change ρ.op g v = ((ρ.twist chiT).twist chiT).op g v
  rw [twist_op, twist_op, smul_smul]
  change _ = ((chi g.1 : ℂ) * (chi g.1 : ℂ)) • _
  rw [chi_sq, one_smul]

/-- `U ⊗ E → U ⊗ spin 2`. -/
noncomputable def inE : V 3 ⊗[ℂ] pE →ₗ[ℂ] V 3 ⊗[ℂ] V 4 := TensorProduct.map LinearMap.id pE.subtype

lemma comm_inE : Comm (cU.tprod cE) ((spinH Ostar 3).tprod (spinH Ostar 4)) inE :=
  comm_of_tmul fun g u w => by
    rw [inE, TensorProduct.map_tmul, TensorProduct.map_tmul, tprod_tmul]
    rfl

/-- `U ⊗ E → E₁`: `u ⊗ w ↦ (u, w)₃`. -/
noncomputable def aE1 : V 3 ⊗[ℂ] pE →ₗ[ℂ] V 1 := trvB 3 3 4 1 rfl ∘ₗ inE
/-- `U ⊗ E → U`: `u ⊗ w ↦ (u, w)₂`. -/
noncomputable def aU : V 3 ⊗[ℂ] pE →ₗ[ℂ] V 3 := trvB 2 3 4 3 rfl ∘ₗ inE
/-- `U ⊗ E → E₂`: `u ⊗ w ↦ ((u, w)₁, xy(x⁴ - y⁴))₅`. -/
noncomputable def aE2 : V 3 ⊗[ℂ] pE →ₗ[ℂ] V 1 := trvV 5 pA2_hom 5 1 rfl ∘ₗ trvB 1 3 4 5 rfl ∘ₗ inE

lemma comm_aE1 : Comm (cU.tprod cE) cE1 aE1 := Comm.comp (comm_trvB 3 3 4 1 rfl) comm_inE
lemma comm_aU : Comm (cU.tprod cE) cU aU := Comm.comp (comm_trvB 2 3 4 3 rfl) comm_inE
lemma comm_aE2 : Comm (cU.tprod cE) cE2 aE2 := by
  have h := Comm.comp ((comm_twist chiT).mpr (comm_trv chi 5 pA2_hom chi_spec T_A2 5 1 rfl)) (comm_tw_tw' _)
  rw [LinearMap.comp_id] at h
  exact Comm.comp h (Comm.comp (comm_trvB 1 3 4 5 rfl) comm_inE)

lemma aE1_ne : aE1 ≠ 0 := fun h => by
  have := congrArg (fun φ : V 3 ⊗[ℂ] pE →ₗ[ℂ] V 1 => eval ![1, 1] (φ (mono 3 0 ⊗ₜ ⟨e1, e1_mem⟩)).1) h
  simp only [aE1, LinearMap.comp_apply, inE, TensorProduct.map_tmul, LinearMap.id_apply, Submodule.subtype_apply,
    trvB_tmul, LinearMap.zero_apply, ZeroMemClass.coe_zero, map_zero] at this
  change eval ![1, 1] (trv 3 q1 (X 0 ^ (3 - 0) * X 1 ^ 0)) = 0 at this
  simp only [trv_succ, trv_zero] at this
  norm_num [q1, pderiv_X] at this

lemma aU_ne : aU ≠ 0 := fun h => by
  have := congrArg (fun φ : V 3 ⊗[ℂ] pE →ₗ[ℂ] V 3 => eval ![1, 1] (φ (mono 3 0 ⊗ₜ ⟨e1, e1_mem⟩)).1) h
  simp only [aU, LinearMap.comp_apply, inE, TensorProduct.map_tmul, LinearMap.id_apply, Submodule.subtype_apply,
    trvB_tmul, LinearMap.zero_apply, ZeroMemClass.coe_zero, map_zero] at this
  change eval ![1, 1] (trv 2 q1 (X 0 ^ (3 - 0) * X 1 ^ 0)) = 0 at this
  simp only [trv_succ, trv_zero] at this
  norm_num [q1, pderiv_X] at this

lemma aE2_ne : aE2 ≠ 0 := fun h => by
  have := congrArg (fun φ : V 3 ⊗[ℂ] pE →ₗ[ℂ] V 1 => eval ![1, 1] (φ (mono 3 0 ⊗ₜ ⟨e2, e2_mem⟩)).1) h
  simp only [aE2, LinearMap.comp_apply, inE, TensorProduct.map_tmul, LinearMap.id_apply, Submodule.subtype_apply,
    trvV_val, trvB_tmul, LinearMap.zero_apply, ZeroMemClass.coe_zero, map_zero] at this
  change eval ![1, 1] (trv 5 pA2 (trv 1 q2 (X 0 ^ (3 - 0) * X 1 ^ 0))) = 0 at this
  simp only [trv_succ, trv_zero] at this
  norm_num [pA2, q2, pderiv_X] at this

/-- The channels of `U ⊗ E`. -/
def cUE : Fin 3 → Ch := ![.e1, .e2, .u]

/-- **`U ⊗ E = E₁ + E₂ + U`.** -/
noncomputable def DUE : Decomp (cU.tprod cE) τO (fun x => {i : Fin 3 // cUE i = x}) :=
  decompOfA distinct (by decide) (Fin.cases aE1 (Fin.cases aE2 (Fin.cases aU finZeroElim)))
    (Fin.cases comm_aE1 (Fin.cases comm_aE2 (Fin.cases comm_aU finZeroElim)))
    (Fin.cases aE1_ne (Fin.cases aE2_ne (Fin.cases aU_ne finZeroElim)))
    (by
      have : Module.Free ℂ pE := Module.Free.of_divisionRing ℂ pE
      rw [Fin.sum_univ_three, finrank_XO, finrank_XO, finrank_XO, Module.finrank_tensorProduct, finrank_V,
        finrank_pE]
      rfl)

/-! ### Multiplicities -/

/-- **`U ⊗ T₁` contains `U` twice** (from the SU(2) spins `5/2` and `3/2`). -/
theorem mult_UT1 : Fintype.card (LabUs 2 .u) = 2 := by decide
/-- **`U ⊗ T₂` contains `U` twice.** -/
theorem mult_UT2 : Fintype.card (LabUs 2 (swO .u)) = 2 := by decide
/-- **`U ⊗ U` contains `T₁` and `T₂` twice each**, and `A₁`, `A₂`, `E` once. -/
theorem mult_UU : Fintype.card (LabUs 3 .t1) = 2 ∧ Fintype.card (LabUs 3 .t2) = 2 ∧
    Fintype.card (LabUs 3 .a1) = 1 ∧ Fintype.card (LabUs 3 .a2) = 1 ∧ Fintype.card (LabUs 3 .e) = 1 := by
  decide

end OStar
