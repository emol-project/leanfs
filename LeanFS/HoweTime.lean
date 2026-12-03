import LeanFS.HoweHoleSys
import LeanFS.SeniorityConv

/-!
# Howe duality, symplectic side S7: time reversal and the quasi-spin group

For a group `ρ` of the shell, linear and antilinear elements, preserving `β` (`Inv ρ β`), and an antilinear `t`:
* `extAll` : an element of the group on the whole exterior algebra, degree by degree (`extAll_of_mem`).
* `extAll_Lpow`, `extAll_prim` : it commutes with `Lᵏ` and keeps `P_m`; `extAll_sq` : if `t² = -1` on `E`, then
  `t² = (-1)ⁿ` on `⋀ⁿ`.
* `extAll_Ψ` : on `⊕ P_m ⊗ V(Ωo - m)` it is `t ⊗ κ`, `κ` the complex conjugation of the coefficients of `x^(d-k) yᵏ`.
* **`qsGrp_conj`** : **`t qsGrp(g) t⁻¹ = qsGrp(ḡ)`**: time reversal acts on `SU(2)_Q` by complex conjugation, so
  the group with time reversal is a semidirect product, not a direct one.
* `qsGrp_weyl_comm` : `qsGrp(J) ∘ t` (`J = weylQ 1`) commutes with `SU(2)_Q` (the direct-product form; by
  `extAll_Ψ` it acts on the second factors as `J κ`, compare `Su2Corep.T`), but it maps `⋀ⁿ` to `⋀^(N-n)`.
-/

open TensorProduct exteriorPower ComplexConjugate MvPolynomial

namespace Corep

open Su2Corep

section Time

variable {E : Type} [AddCommGroup E] [Module ℂ E]
variable {G : Type*} [Group G] {anti : G → Bool} (hgr : IsGrading anti) (ρ : Cor anti E)

/-- **An element of the group on the whole exterior algebra**, degree by degree. -/
noncomputable def extAll (g : G) : ExteriorAlgebra ℂ E →+ ExteriorAlgebra ℂ E where
  toFun x := ∑ n ∈ Finset.range (Module.finrank ℂ E + 1),
    (((extCor hgr ρ n).op g (DirectSum.decompose (fun i : ℕ => ⋀[ℂ]^i E) x n) : ⋀[ℂ]^n E) : ExteriorAlgebra ℂ E)
  map_zero' := by simp
  map_add' x y := by
    simp only [DirectSum.decompose_add, DirectSum.add_apply, map_add, Submodule.coe_add, Finset.sum_add_distrib]

lemma extAll_apply (g : G) (x : ExteriorAlgebra ℂ E) : extAll hgr ρ g x = ∑ n ∈ Finset.range (Module.finrank ℂ E + 1),
    (((extCor hgr ρ n).op g (DirectSum.decompose (fun i : ℕ => ⋀[ℂ]^i E) x n) : ⋀[ℂ]^n E) : ExteriorAlgebra ℂ E) :=
  rfl

lemma extAll_of_mem (g : G) {n : ℕ} {x : ExteriorAlgebra ℂ E} (hx : x ∈ ⋀[ℂ]^n E) (hn : n ≤ Module.finrank ℂ E) :
    extAll hgr ρ g x = (((extCor hgr ρ n).op g ⟨x, hx⟩ : ⋀[ℂ]^n E) : ExteriorAlgebra ℂ E) := by
  rw [extAll_apply, Finset.sum_eq_single n]
  · rw [show DirectSum.decompose (fun i : ℕ => ⋀[ℂ]^i E) x n = ⟨x, hx⟩ from
      Subtype.ext (DirectSum.decompose_of_mem_same _ hx)]
  · intro b _ hb
    rw [show DirectSum.decompose (fun i : ℕ => ⋀[ℂ]^i E) x b = 0 from
      Subtype.ext (DirectSum.decompose_of_mem_ne _ hx (Ne.symm hb)), map_zero]
    rfl
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

lemma extAll_smul (g : G) (c : ℂ) (x : ExteriorAlgebra ℂ E) :
    extAll hgr ρ g (c • x) = cj (anti g) c • extAll hgr ρ g x := by
  rw [extAll_apply, extAll_apply]
  simp only [DirectSum.decompose_smul, DirectSum.smul_apply, op_cj, Submodule.coe_smul, Finset.smul_sum]

/-- If `t² = -1` on `E`, then `t² = (-1)ⁿ` on `⋀ⁿ`. -/
lemma op_sq {t : G} (htt : ∀ v, ρ.op t (ρ.op t v) = -v) (n : ℕ) (z : ⋀[ℂ]^n E) :
    (extCor hgr ρ n).op t ((extCor hgr ρ n).op t z) = ((-1 : ℂ) ^ n) • z := by
  refine det_induction (P := fun z : ⋀[ℂ]^n E => (extCor hgr ρ n).op t ((extCor hgr ρ n).op t z) = ((-1 : ℂ) ^ n) • z)
    (fun a => ?_) (fun x y hx hy => by rw [map_add, map_add, hx, hy, smul_add]) (fun c x hx => ?_) z
  · rw [ext_det, ext_det]
    have : (fun i => ρ.op t (ρ.op t (a i))) = fun i => (-1 : ℂ) • a i := funext fun i => by rw [htt, neg_one_smul]
    rw [this, AlternatingMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · rw [op_cj, op_cj, cj_cj, Bool.xor_self, hx]
    simp only [cj_eq, Bool.false_eq_true, ↓reduceIte]
    exact smul_comm _ _ _

include hgr in
/-- **`t² = (-1)ⁿ` on `⋀ⁿ`.** -/
theorem extAll_sq {t : G} (htt : ∀ v, ρ.op t (ρ.op t v) = -v) {n : ℕ} {x : ExteriorAlgebra ℂ E}
    (hx : x ∈ ⋀[ℂ]^n E) (hn : n ≤ Module.finrank ℂ E) :
    extAll hgr ρ t (extAll hgr ρ t x) = ((-1 : ℂ) ^ n) • x := by
  rw [extAll_of_mem hgr ρ t hx hn, extAll_of_mem hgr ρ t (Submodule.coe_mem _) hn, Subtype.coe_eta, op_sq hgr ρ htt]
  rfl

variable {β : Bil E} {N : ℕ} (e : Module.Basis (Fin N) ℂ E) (bs : Fin N → E)
variable (hβ : ∀ u w, β w u = -β u w) (hn : Nondeg β) (hd : ∀ i j, β (bs i) (e j) = if i = j then 1 else 0)

include e in
lemma finrank_basis : Module.finrank ℂ E = N := (Module.finrank_eq_card_basis e).trans (Fintype.card_fin N)

include hβ hn hd in
/-- **The group commutes with `Lᵏ`** on the whole exterior algebra. -/
theorem extAll_Lpow (hinv : Inv ρ β) (t : G) {m : ℕ} {p : ExteriorAlgebra ℂ E} (hp : p ∈ ⋀[ℂ]^m E) (k : ℕ)
    (hk : m + 2 * k ≤ N) : extAll hgr ρ t ((Lp e bs)^[k] p) = (Lp e bs)^[k] (extAll hgr ρ t p) := by
  have hf := finrank_basis e
  induction k with
  | zero => rfl
  | succ k ih =>
    have hy := Lp_pow_mem e bs hp k
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih (by omega),
      extAll_of_mem hgr ρ t (Lp_mem e bs hy) (by omega), extAll_of_mem hgr ρ t hy (by omega), ← Lsub_coe e bs,
      comm_Lsub e bs hβ hn hd (hg := hgr) hinv (m + 2 * k) t ⟨_, hy⟩]
    congr 2
    exact Subtype.ext (Lsub_coe e bs (m + 2 * k) ⟨_, hy⟩).symm

include hβ hn hd in
/-- **The group keeps `P_m`.** -/
theorem extAll_prim (hinv : Inv ρ β) (t : G) {m : ℕ} (hm : m ≤ N) {p : ExteriorAlgebra ℂ E}
    (hp : p ∈ primS e bs β m) : extAll hgr ρ t p ∈ primS e bs β m := by
  have : FiniteDimensional ℂ E := Module.Finite.of_basis e
  obtain ⟨hpm, hΛ⟩ := (mem_primS e bs).mp hp
  rw [extAll_of_mem hgr ρ t hpm (hm.trans_eq (finrank_basis e).symm)]
  refine (mem_primS e bs).mpr ⟨Submodule.coe_mem _, ?_⟩
  rcases Nat.lt_or_ge m 2 with h | h
  · exact (Λp_mem e bs (Submodule.coe_mem _)).2 h
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
    have h0 : Λsub e bs β m' ⟨p, hpm⟩ = 0 := Subtype.ext (by rw [Λsub_coe]; exact hΛ)
    rw [← Λsub_coe e bs, comm_Λsub e bs hβ hn hd (hg := hgr) hinv m' t ⟨p, hpm⟩, h0, map_zero]
    rfl

/-- `t` on `P_m`. -/
noncomputable def primT (hinv : Inv ρ β) (t : G) {Ωo : ℕ} (hN : N = 2 * Ωo) (m : Fin (Ωo + 1))
    (p : primS e bs β m) : primS e bs β m :=
  ⟨extAll hgr ρ t p, extAll_prim hgr ρ e bs hβ hn hd hinv t (by omega) p.2⟩

/-- `κ`: complex conjugation of the coefficients, on `V d`. -/
noncomputable def kapV (d : ℕ) : V d →+ V d where
  toFun v := ⟨kap v, (mem_homogeneousSubmodule d _).mpr (((mem_homogeneousSubmodule d _).mp v.2).map _)⟩
  map_zero' := Subtype.ext (map_zero kap)
  map_add' _ _ := Subtype.ext (map_add kap _ _)

lemma kapV_smul (d : ℕ) (c : ℂ) (v : V d) : kapV d (c • v) = conj c • kapV d v := Subtype.ext (by
  change kap (c • (v : P)) = conj c • kap (v : P)
  simp [kap, smul_eq_C_mul])

lemma kapV_mono (d : ℕ) (k : Fin (d + 1)) : kapV d (monoBasis d k) = monoBasis d k := Subtype.ext (by
  change kap ((monoBasis d k : V d) : P) = _
  simp [monoBasis_apply, Su2Corep.mono, kap])

/-- `κ g = ḡ κ`. -/
lemma kapV_spinL {g h : SU2} (hgh : h.1 = g.1.map (starRingEnd ℂ)) (d : ℕ) (v : V d) :
    kapV d (spinL d g v) = spinL d h (kapV d v) := Subtype.ext (by
  change kap ((spinL d g v : V d) : P) = ((spinL d h (kapV d v) : V d) : P)
  rw [spinL_apply, spin_op, act_su2, spinL_apply, spin_op, act_su2, hgh]
  exact RingHom.congr_fun (kap_sub g.1) _)

lemma cc_conj (d k : ℕ) : conj (cc d k) = cc d k := by rw [cc, map_mul, map_pow, map_natCast, map_ofNat]

lemma Ψ_single_sum {Ωo : ℕ} (m : Fin (Ωo + 1)) (q : primS e bs β m) (w : V (Ωo - m)) :
    howeΨ e bs β Ωo (Pi.single m (q ⊗ₜ w)) =
      ∑ k, ((monoBasis _).repr w k * (cc (Ωo - m) k)⁻¹) • (Lp e bs)^[k] (q : ExteriorAlgebra ℂ E) := by
  let F : V (Ωo - m) →ₗ[ℂ] ExteriorAlgebra ℂ E := howeΨ e bs β Ωo ∘ₗ
    LinearMap.single ℂ (fun m' : Fin (Ωo + 1) => primS e bs β m' ⊗[ℂ] V (Ωo - m')) m ∘ₗ TensorProduct.mk ℂ _ _ q
  have hF : ∀ w, F w = howeΨ e bs β Ωo (Pi.single m (q ⊗ₜ w)) := fun _ => rfl
  conv_lhs => rw [← hF, ← (monoBasis _).sum_repr w]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, hF, howeΨ_single, smul_smul]

include hβ hn hd in
/-- **On `⊕ P_m ⊗ V(Ωo - m)` an antilinear `t` is `t ⊗ κ`.** -/
theorem extAll_Ψ (hinv : Inv ρ β) {t : G} (ht : anti t = true) {Ωo : ℕ} (hN : N = 2 * Ωo) (m : Fin (Ωo + 1))
    (p : primS e bs β m) (v : V (Ωo - m)) :
    extAll hgr ρ t (howeΨ e bs β Ωo (Pi.single m (p ⊗ₜ v))) =
      howeΨ e bs β Ωo (Pi.single m (primT hgr ρ e bs hβ hn hd hinv t hN m p ⊗ₜ kapV _ v)) := by
  have hk : kapV _ v = ∑ k, conj ((monoBasis _).repr v k) • monoBasis (Ωo - m) k := by
    conv_lhs => rw [← (monoBasis _).sum_repr v]
    rw [map_sum]
    simp only [kapV_smul, kapV_mono]
  rw [Ψ_single_sum e bs, Ψ_single_sum e bs, hk, (monoBasis _).repr_sum_self, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hp := ((mem_primS e bs).mp p.2).1
  have h1 := k.2
  have h2 := m.2
  rw [extAll_smul, extAll_Lpow hgr ρ e bs hβ hn hd hinv t hp k (by omega), ht]
  congr 1
  simp [cj, cc_conj]

include hβ hn hd in
/-- **Time reversal on the quasi-spin group: `t qsGrp(g) t⁻¹ = qsGrp(ḡ)`.** -/
theorem qsGrp_conj (hinv : Inv ρ β) {t : G} (ht : anti t = true) {Ωo : ℕ} (hN : N = 2 * Ωo) {g h : SU2}
    (hgh : h.1 = g.1.map (starRingEnd ℂ)) (x : ExteriorAlgebra ℂ E) :
    extAll hgr ρ t (qsGrp e bs hβ hn hd hN g x) = qsGrp e bs hβ hn hd hN h (extAll hgr ρ t x) := by
  obtain ⟨q, rfl⟩ := (howeΨ_bijective e bs hβ hn hd hN).2 x
  rw [qsGrp_Ψ, ← Finset.univ_sum_single q]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  induction q m using TensorProduct.inductionOn with
  | tmul p v =>
    rw [qRep_single, LinearMap.lTensor_tmul, extAll_Ψ hgr ρ e bs hβ hn hd hinv ht hN,
      extAll_Ψ hgr ρ e bs hβ hn hd hinv ht hN, qsGrp_Ψ, qRep_single, LinearMap.lTensor_tmul, kapV_spinL hgh]
  | add a b ha hb => simp only [Pi.single_add, map_add, ha, hb]

lemma weyl_conj (g : SU2) :
    (weylQ (-1) (by simp) * g * weylQ 1 (by simp)).1 = g.1.map (starRingEnd ℂ) := by
  obtain ⟨h1, h2⟩ := su2_form g
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [weylQ, Su2Corep.mk, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h1, h2]

include hβ hn hd in
/-- **`qsGrp(J) ∘ t` commutes with `SU(2)_Q`** (`J = weylQ 1`): the direct-product form, which maps `⋀ⁿ` to
`⋀^(N-n)`. -/
theorem qsGrp_weyl_comm (hinv : Inv ρ β) {t : G} (ht : anti t = true) {Ωo : ℕ} (hN : N = 2 * Ωo) (g : SU2)
    (x : ExteriorAlgebra ℂ E) :
    qsGrp e bs hβ hn hd hN (weylQ 1 (by simp)) (extAll hgr ρ t (qsGrp e bs hβ hn hd hN g x)) =
      qsGrp e bs hβ hn hd hN g (qsGrp e bs hβ hn hd hN (weylQ 1 (by simp)) (extAll hgr ρ t x)) := by
  have key : weylQ 1 (by simp) * (weylQ (-1) (by simp) * g * weylQ 1 (by simp)) = g * weylQ 1 (by simp) := by
    rw [← mul_assoc, ← mul_assoc, weylQ_one_mul, one_mul]
  rw [qsGrp_conj hgr ρ e bs hβ hn hd hinv ht hN (weyl_conj g), ← mul_apply_eq_comp, ← map_mul,
    ← mul_apply_eq_comp, ← map_mul, key]

end Time

end Corep
