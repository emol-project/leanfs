import LeanFS.TwoBodyWedge
import LeanFS.OStarWedge
import LeanFS.OStarON

/-!
# The two-body operators of `Uⁿ` have three parameters (stage 250)

A two-body operator `twoBody n g` sees only the antisymmetric pairs, **on both sides**: `twoBody_antisym` (stage 225)
is the output side, `twoBody_antisym_in` the input side, from `split₂_swap` (`split₂` is antisymmetric in the two
electrons it splits off; a double alternatization of a symmetric map is `0`,
`AlternatingMap.alternatizeUncurryFin_alternatizeUncurryFinLM_comp_of_symmetric`). Without the input side the count
would be `4`: `T₂` of `Sym² U` goes to `T₂` of `⋀² U` (`check_coulomb_three.py`).

In `U` of `O*`, `⋀² U = A₁ + E + T₂` (`DW2`), each once, with `D = ℝ` (time reversal). So:

* `qW : U ⊗ U → ⋀² U`, `u ⊗ w ↦ u ∧ w`; `preW (qW x) = x - swap x`, `qW (preW w) = 2 w`.
* `prW k` : the projection of `⋀² U` onto its channel `cW2 k` (`A₁`, `E`, `T₂`); `gO k = preW ∘ prW k ∘ qW`, an
  invariant pair operator.
* `wedge2_endo` : an invariant endomorphism of `⋀² U` is `∑ r_k prW k` with `r_k` real.
* **`coulomb_three`** : **for every `n` and every invariant `g`, `twoBody n g = ∑_k r_k twoBody n (gO k)` with real
  `r_k`**: the Coulomb interaction (or any invariant two-body operator) in `Uⁿ` has at most three parameters.
* `twoBody_gO` : on `U²`, `twoBody 0 (gO k) = 4 prW k`; **`gO_indep`** : the three are linearly independent there, so
  the count is exactly three.
-/

open TensorProduct exteriorPower

namespace Corep

section Swap

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- `(x, y) ↦ (x ⊗ y + y ⊗ x) ⊗ (·)`, a symmetric map into the alternating maps. -/
noncomputable def symPair (n : ℕ) : E →ₗ[ℂ] E →ₗ[ℂ] E [⋀^Fin n]→ₗ[ℂ] ((E ⊗[ℂ] E) ⊗[ℂ] ⋀[ℂ]^n E) :=
  LinearMap.mk₂ ℂ
    (fun x y => (TensorProduct.mk ℂ (E ⊗[ℂ] E) (⋀[ℂ]^n E) (x ⊗ₜ y + y ⊗ₜ x)).compAlternatingMap (ιMulti ℂ n))
    (fun x x' y => AlternatingMap.ext fun v => by
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, LinearMap.compAlternatingMap_apply,
        TensorProduct.mk_apply, add_apply]
      abel)
    (fun c x y => AlternatingMap.ext fun v => by
      simp only [LinearMap.compAlternatingMap_apply, TensorProduct.mk_apply, smul_apply,
        TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', ← smul_add])
    (fun x y y' => AlternatingMap.ext fun v => by
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, LinearMap.compAlternatingMap_apply,
        TensorProduct.mk_apply, add_apply]
      abel)
    (fun c x y => AlternatingMap.ext fun v => by
      simp only [LinearMap.compAlternatingMap_apply, TensorProduct.mk_apply, smul_apply,
        TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', ← smul_add])

lemma symPair_symm (n : ℕ) (x y : E) : symPair n x y = symPair n y x :=
  AlternatingMap.ext fun v => by
    simp only [symPair, LinearMap.mk₂_apply, LinearMap.compAlternatingMap_apply, TensorProduct.mk_apply, add_comm]

lemma split₂_add_swap (n : ℕ) (v : Fin (n + 2) → E) :
    split₂ E n (ιMulti ℂ (n + 2) v) + (TensorProduct.comm ℂ E E).toLinearMap.rTensor _ (split₂ E n (ιMulti ℂ (n + 2) v))
      = AlternatingMap.alternatizeUncurryFin (AlternatingMap.alternatizeUncurryFinLM ∘ₗ symPair n) v := by
  simp only [AlternatingMap.alternatizeUncurryFin_apply, LinearMap.comp_apply,
    AlternatingMap.alternatizeUncurryFinLM_apply, symPair, LinearMap.mk₂_apply, LinearMap.compAlternatingMap_apply,
    TensorProduct.mk_apply, split₂, split_det, LinearEquiv.coe_coe, map_sum, map_zsmul, LinearMap.lTensor_tmul,
    TensorProduct.tmul_sum, TensorProduct.tmul_smul, TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul,
    TensorProduct.comm_tmul]
  simp only [TensorProduct.add_tmul, zsmul_add, Finset.sum_add_distrib]

/-- **`split₂` is antisymmetric in the two electrons it splits off.** -/
theorem split₂_swap (n : ℕ) (w : ⋀[ℂ]^(n + 2) E) :
    (TensorProduct.comm ℂ E E).toLinearMap.rTensor _ (split₂ E n w) = -split₂ E n w := by
  refine eq_neg_of_add_eq_zero_left ((add_comm _ _).trans ?_)
  refine det_induction (P := fun w => split₂ E n w + (TensorProduct.comm ℂ E E).toLinearMap.rTensor _
    (split₂ E n w) = 0) (fun v => ?_) (fun x y hx hy => ?_) (fun c x hx => ?_) w
  · rw [split₂_add_swap,
      AlternatingMap.alternatizeUncurryFin_alternatizeUncurryFinLM_comp_of_symmetric (symPair_symm n)]
    rfl
  · rw [map_add, map_add, add_add_add_comm, hx, hy, add_zero]
  · rw [map_smul, map_smul, ← smul_add, hx, smul_zero]

lemma twoBody_add (n : ℕ) (g h : E ⊗[ℂ] E →ₗ[ℂ] E ⊗[ℂ] E) : twoBody n (g + h) = twoBody n g + twoBody n h :=
  LinearMap.ext fun w => by
    simp only [twoBody, LinearMap.comp_apply, LinearMap.rTensor_add, LinearMap.add_apply, map_add]

lemma twoBody_smul (n : ℕ) (c : ℂ) (g : E ⊗[ℂ] E →ₗ[ℂ] E ⊗[ℂ] E) : twoBody n (c • g) = c • twoBody n g :=
  LinearMap.ext fun w => by
    simp only [twoBody, LinearMap.comp_apply, LinearMap.rTensor_smul, LinearMap.smul_apply, map_smul]

variable (E) in
/-- `g ↦ twoBody n g` is linear. -/
noncomputable def twoBodyL (n : ℕ) : (E ⊗[ℂ] E →ₗ[ℂ] E ⊗[ℂ] E) →ₗ[ℂ] (⋀[ℂ]^(n + 2) E →ₗ[ℂ] ⋀[ℂ]^(n + 2) E) where
  toFun := twoBody n
  map_add' := twoBody_add n
  map_smul' := twoBody_smul n

lemma twoBody_sum {ι : Type*} (n : ℕ) (s : Finset ι) (g : ι → E ⊗[ℂ] E →ₗ[ℂ] E ⊗[ℂ] E) :
    twoBody n (∑ i ∈ s, g i) = ∑ i ∈ s, twoBody n (g i) :=
  map_sum (twoBodyL E n) g s

lemma rTensor_antisym_split₂ (n : ℕ) (w : ⋀[ℂ]^(n + 2) E) :
    (antisym E).rTensor _ (split₂ E n w) = split₂ E n w := by
  rw [antisym, LinearMap.rTensor_smul, LinearMap.rTensor_sub, LinearMap.rTensor_id, LinearMap.smul_apply,
    LinearMap.sub_apply, LinearMap.id_apply, split₂_swap, sub_neg_eq_add, ← two_smul ℂ, smul_smul]
  norm_num

/-- **The input side**: `twoBody n (g ∘ antisym) = twoBody n g`, for every `g`. -/
theorem twoBody_antisym_in (n : ℕ) (g : E ⊗[ℂ] E →ₗ[ℂ] E ⊗[ℂ] E) :
    twoBody n (g ∘ₗ antisym E) = twoBody n g := by
  refine LinearMap.ext fun w => ?_
  simp only [twoBody, LinearMap.comp_apply, LinearMap.rTensor_comp, rTensor_antisym_split₂]

/-- **Both sides**: `twoBody n (antisym ∘ g ∘ antisym) = twoBody n g`. -/
theorem twoBody_antisym₂ (n : ℕ) (g : E ⊗[ℂ] E →ₗ[ℂ] E ⊗[ℂ] E) :
    twoBody n (antisym E ∘ₗ g ∘ₗ antisym E) = twoBody n g := by
  rw [twoBody_antisym, twoBody_antisym_in]

/-! ### Two electrons -/

variable (E) in
/-- `u ⊗ w ↦ u ∧ w`. -/
noncomputable def pairWedge : E ⊗[ℂ] E →ₗ[ℂ] ⋀[ℂ]^2 E :=
  create E 1 ∘ₗ (oneEquiv ℂ E).symm.toLinearMap.lTensor E

variable (E) in
/-- `u ∧ w ↦ u ⊗ w - w ⊗ u`. -/
noncomputable def pairSplit : ⋀[ℂ]^2 E →ₗ[ℂ] E ⊗[ℂ] E :=
  (oneEquiv ℂ E).toLinearMap.lTensor E ∘ₗ split E 1

lemma pairWedge_tmul (u w : E) : pairWedge E (u ⊗ₜ w) = ιMulti ℂ 2 ![u, w] := by
  have hs : (oneEquiv ℂ E).symm w = ιMulti ℂ 1 ![w] := by
    rw [LinearEquiv.symm_apply_eq, oneEquiv_ιMulti]
    rfl
  rw [pairWedge, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe, hs, create_det]

lemma create₂_zero (x : E ⊗[ℂ] E) : create₂ E 0 (x ⊗ₜ ιMulti ℂ 0 ![]) = pairWedge E x := by
  induction x using TensorProduct.inductionOn with
  | tmul u w => rw [create₂_det, pairWedge_tmul]
  | add x y hx hy => rw [TensorProduct.add_tmul, map_add, map_add, hx, hy]

lemma split₂_zero (v : Fin 2 → E) :
    split₂ E 0 (ιMulti ℂ 2 v) = pairSplit E (ιMulti ℂ 2 v) ⊗ₜ ιMulti ℂ 0 ![] := by
  have h0 : ∀ f : Fin 0 → E, ιMulti ℂ 0 f = ιMulti ℂ 0 ![] := fun f => congrArg _ (Subsingleton.elim _ _)
  simp [split₂, pairSplit, split_det, h0, oneEquiv_ιMulti, TensorProduct.add_tmul, TensorProduct.neg_tmul,
    Fin.removeNth, Fin.tail]

/-- On two electrons, `twoBody 0 g = pairWedge ∘ g ∘ pairSplit`. -/
theorem twoBody_zero_eq (g : E ⊗[ℂ] E →ₗ[ℂ] E ⊗[ℂ] E) (w : ⋀[ℂ]^2 E) :
    twoBody 0 g w = pairWedge E (g (pairSplit E w)) := by
  refine det_induction (P := fun w : ⋀[ℂ]^2 E => twoBody 0 g w = pairWedge E (g (pairSplit E w))) (fun v => ?_)
    (fun x y hx hy => by rw [map_add, map_add, hx, hy, map_add, map_add]) (fun c x hx => by
      rw [map_smul, map_smul, hx, map_smul, map_smul]) w
  rw [twoBody, LinearMap.comp_apply, LinearMap.comp_apply, split₂_zero, LinearMap.rTensor_tmul, create₂_zero]

end Swap

end Corep

namespace OStar

open Corep Su2Corep SpinRestrict

/-! ### `U ⊗ U → ⋀² U` -/

/-- `u ⊗ w ↦ u ∧ w`. -/
noncomputable abbrev qW : V 3 ⊗[ℂ] V 3 →ₗ[ℂ] ⋀[ℂ]^2 (V 3) := pairWedge (V 3)

lemma comm_qW : Comm ((τO .u).tprod (τO .u)) (extCor gradingT (τO .u) 2) qW :=
  Comm.comp (comm_create 1) (comm_lTensor (τO .u) (Comm.symm (comm_one gradingT (τO .u))))

lemma qW_tmul (u w : V 3) : qW (u ⊗ₜ w) = ιMulti ℂ 2 ![u, w] := pairWedge_tmul u w

lemma preW_qW (x : V 3 ⊗[ℂ] V 3) : preW (qW x) = x - TensorProduct.comm ℂ (V 3) (V 3) x := by
  induction x using TensorProduct.inductionOn with
  | tmul u w => rw [qW_tmul, preW_det, TensorProduct.comm_tmul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]; abel

lemma qW_preW (w : ⋀[ℂ]^2 (V 3)) : qW (preW w) = (2 : ℂ) • w := by
  refine det_induction (P := fun w => qW (preW w) = (2 : ℂ) • w) (fun v => ?_)
    (fun x y hx hy => by rw [map_add, map_add, hx, hy, smul_add]) (fun c x hx => by
      rw [map_smul, map_smul, hx, smul_comm]) w
  have hv : ![v 0, v 1] = v := by
    funext i
    fin_cases i <;> rfl
  have hsw : ιMulti ℂ 2 ![v 1, v 0] = -ιMulti ℂ 2 ![v 0, v 1] := by
    rw [show ![v 1, v 0] = ![v 0, v 1] ∘ Equiv.swap 0 1 from vecCons_swap01 (v 0) (v 1) ![],
      AlternatingMap.map_swap _ _ zero_ne_one]
  rw [preW_det', map_sub, qW_tmul, qW_tmul, hsw, sub_neg_eq_add, ← two_smul ℂ, hv]

lemma antisym_eq : antisym (V 3) = (1 / 2 : ℂ) • (preW ∘ₗ qW) := by
  rw [antisym]
  congr 1
  refine LinearMap.ext fun x => ?_
  change x - TensorProduct.comm ℂ (V 3) (V 3) x = preW (qW x)
  rw [preW_qW]

/-! ### The invariant endomorphisms of `⋀² U` -/

lemma cW2_inj : Function.Injective cW2 := by decide

/-- The projection of `⋀² U` onto its channel `cW2 k` (`A₁`, `E`, `T₂`). -/
noncomputable def prW (k : Fin 3) : ⋀[ℂ]^2 (V 3) →ₗ[ℂ] ⋀[ℂ]^2 (V 3) :=
  DW2.b (cW2 k) ⟨k, rfl⟩ ∘ₗ DW2.a (cW2 k) ⟨k, rfl⟩

lemma comm_prW (k : Fin 3) : Comm (extCor gradingT (τO .u) 2) (extCor gradingT (τO .u) 2) (prW k) :=
  Comm.comp (DW2.hb _ _) (DW2.ha _ _)

/-- **An invariant endomorphism of `⋀² U` is a real combination of the three projections.** -/
theorem wedge2_endo {h : ⋀[ℂ]^2 (V 3) →ₗ[ℂ] ⋀[ℂ]^2 (V 3)}
    (hh : Comm (extCor gradingT (τO .u) 2) (extCor gradingT (τO .u) 2) h) :
    ∃ r : Fin 3 → ℝ, h = ∑ k, (r k : ℂ) • prW k := by
  have hs : ∀ x, Subsingleton {i : Fin 3 // cW2 i = x} := fun x =>
    ⟨fun r s => Subtype.ext (cW2_inj (r.2.trans s.2.symm))⟩
  choose r hr using fun k : Fin 3 => endo_real (cW2 k)
    (Comm.comp (DW2.ha (cW2 k) ⟨k, rfl⟩) (Comm.comp hh (DW2.hb (cW2 k) ⟨k, rfl⟩)))
  refine ⟨r, LinearMap.ext fun w => ?_⟩
  conv_lhs => rw [← DW2.complete (h w)]
  rw [LinearMap.sum_apply]
  refine (Fintype.sum_equiv (Equiv.sigmaFiberEquiv cW2) _
    (fun k => DW2.b (cW2 k) ⟨k, rfl⟩ (DW2.a (cW2 k) ⟨k, rfl⟩ (h w))) (by rintro ⟨_, k, rfl⟩; rfl)).trans
    (Finset.sum_congr rfl fun k _ => ?_)
  rw [LinearMap.smul_apply, prW, LinearMap.comp_apply, ← map_smul]
  congr 1
  have := hs (cW2 k)
  have e := DW2.expand distinct (cW2 k) (DW2.a (cW2 k) ⟨k, rfl⟩ ∘ₗ h) (Comm.comp (DW2.ha _ _) hh) w
  rw [LinearMap.comp_apply, Fintype.sum_subsingleton _ ⟨k, rfl⟩] at e
  rw [e]
  exact hr k _

/-! ### Three operators -/

/-- The pair operator of the channel `cW2 k`: `U ⊗ U → ⋀² U → cW2 k → ⋀² U → U ⊗ U`. -/
noncomputable def gO (k : Fin 3) : V 3 ⊗[ℂ] V 3 →ₗ[ℂ] V 3 ⊗[ℂ] V 3 := preW ∘ₗ prW k ∘ₗ qW

lemma comm_gO (k : Fin 3) : Comm ((τO .u).tprod (τO .u)) ((τO .u).tprod (τO .u)) (gO k) :=
  Comm.comp comm_preW (Comm.comp (comm_prW k) comm_qW)

/-- **Three parameters**: for every `n`, every invariant two-body operator on `Uⁿ⁺²` (the Coulomb interaction, or any
other) is a real combination of the three `twoBody n (gO k)`. -/
theorem coulomb_three (n : ℕ) {g : V 3 ⊗[ℂ] V 3 →ₗ[ℂ] V 3 ⊗[ℂ] V 3}
    (hg : Comm ((τO .u).tprod (τO .u)) ((τO .u).tprod (τO .u)) g) :
    ∃ r : Fin 3 → ℝ, twoBody n g = ∑ k, (r k : ℂ) • twoBody n (gO k) := by
  obtain ⟨r, hr⟩ := wedge2_endo (Comm.comp comm_qW (Comm.comp hg comm_preW))
  refine ⟨fun k => r k / 4, ?_⟩
  have e : antisym (V 3) ∘ₗ g ∘ₗ antisym (V 3) = ∑ k, ((r k / 4 : ℝ) : ℂ) • gO k := by
    rw [antisym_eq]
    refine LinearMap.ext fun x => ?_
    have h1 := congrArg (fun f => preW (f (qW x))) hr
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul] at h1
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_smul, gO]
    rw [h1, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul, smul_smul]
    congr 1
    push_cast
    ring
  rw [← twoBody_antisym₂ n g, e, twoBody_sum]
  simp only [twoBody_smul]

/-! ### On `U²` the three are independent -/

/-- On two electrons, `twoBody 0 g = qW ∘ g ∘ preW`. -/
theorem twoBody_zero_U (g : V 3 ⊗[ℂ] V 3 →ₗ[ℂ] V 3 ⊗[ℂ] V 3) (w : ⋀[ℂ]^2 (V 3)) :
    twoBody 0 g w = qW (g (preW w)) :=
  twoBody_zero_eq g w

/-- **On `U²` the three operators are four times the projections onto `A₁`, `E`, `T₂`.** -/
theorem twoBody_gO (k : Fin 3) : twoBody 0 (gO k) = (4 : ℂ) • prW k := by
  refine LinearMap.ext fun w => ?_
  rw [twoBody_zero_U, LinearMap.smul_apply]
  simp only [gO, LinearMap.comp_apply, qW_preW, map_smul, smul_smul]
  norm_num

lemma prW_b (j k : Fin 3) (v : XO (cW2 j)) :
    prW k (DW2.b (cW2 j) ⟨j, rfl⟩ v) = if k = j then DW2.b (cW2 j) ⟨j, rfl⟩ v else 0 := by
  split_ifs with hkj
  · subst hkj
    simp [prW, DW2.orth]
  · have hf := Comm.comp (DW2.ha (cW2 k) ⟨k, rfl⟩) (DW2.hb (cW2 j) ⟨j, rfl⟩)
    have h0 := (schur (distinct.1 _) (distinct.1 _) _ hf).resolve_right
      (distinct.2 _ _ (fun h => hkj (cW2_inj h.symm)) _ hf)
    rw [prW, LinearMap.comp_apply, ← LinearMap.comp_apply (DW2.a (cW2 k) ⟨k, rfl⟩), h0, LinearMap.zero_apply,
      map_zero]

/-- **On `U²` the three `twoBody 0 (gO k)` are linearly independent** (over `ℂ`): the Coulomb interaction in `Uⁿ` has exactly
three parameters (for `n = 2`; `⋀³ U = U` and `⋀⁴ U = A₁` are single channels). -/
theorem gO_indep (c : Fin 3 → ℂ) (hc : ∑ k, c k • twoBody 0 (gO k) = 0) (j : Fin 3) : c j = 0 := by
  obtain ⟨u, w, hu⟩ := βO_ne (cW2 j)
  have hu0 : u ≠ 0 := fun h => hu (by rw [h, map_zero, LinearMap.zero_apply])
  have hb : DW2.b (cW2 j) ⟨j, rfl⟩ u ≠ 0 := fun h0 => hu0 (by
    have := DW2.orth (cW2 j) ⟨j, rfl⟩ ⟨j, rfl⟩ u
    rw [h0, map_zero] at this
    simpa using this.symm)
  have h := LinearMap.congr_fun hc (DW2.b (cW2 j) ⟨j, rfl⟩ u)
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, twoBody_gO, LinearMap.zero_apply] at h
  have h' : ∀ k, c k • (4 : ℂ) • prW k (DW2.b (cW2 j) ⟨j, rfl⟩ u) =
      if k = j then c j • (4 : ℂ) • DW2.b (cW2 j) ⟨j, rfl⟩ u else 0 := fun k => by
    rw [prW_b j k u]
    split_ifs with hk
    · rw [hk]
    · rw [smul_zero, smul_zero]
  rw [Finset.sum_congr rfl fun k _ => h' k, Finset.sum_ite_eq'] at h
  simp only [Finset.mem_univ, ite_true] at h
  rcases smul_eq_zero.mp h with h1 | h1
  · exact h1
  · rcases smul_eq_zero.mp h1 with h2 | h2
    · norm_num at h2
    · exact absurd h2 hb

end OStar
