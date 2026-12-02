import LeanFS.HoweGrp
import LeanFS.QuasiSpinNorm

/-!
# Howe duality, part 3: the commutant of the quasi-spin and the multiplicity spaces (stage 183)

* `mem_of_qsH` : the eigenspaces of `h = n - Ωo` are the `⋀ⁿ`.
* **`qs_commutant`** : **a linear map commutes with `L` and `Λ` iff it is `⊕_m A_m ⊗ 1` through `Ψ`**, with `A_m` any
  linear map of the primitive states `P_m` (`aQ`): the commutant of the quasi-spin `sl₂` is `⊕_m End(P_m)`.
* **`multEquiv`** : **the multiplicity space of spin `(Ωo - m)/2` in the shell is `P_m`**: the intertwiners of
  `sl₂` triples from `V(Ωo - m)` to `⋀E` (`sl2Hom`) are `v ↦ Ψ(p ⊗ v)`, `p ∈ P_m`, read off at `x^(Ωo - m)`;
  `finrank_sl2Hom`.
* **`fst_eq_Ψ`** (the bridge to `senConv_b_up`) : the normalized multiplet state `f_k(p) = Lᵏ p / √P_A(k)`
  (`A = N - 2m = 2d`) is `√C(d, k) Ψ(p ⊗ x^(d-k) yᵏ)`: the seniority conventions are the standard spin basis on the
  second factor (`ladP_choose`).

Not done here: seniority conventions above half filling (holes) as a `Decomp`, and time reversal.
-/

open TensorProduct exteriorPower MvPolynomial Su2Corep

namespace Corep

variable {E : Type*} [AddCommGroup E] [Module ℂ E]
variable {β : Bil E} {N : ℕ} (e : Module.Basis (Fin N) ℂ E) (bs : Fin N → E)
variable (hβ : ∀ u w, β w u = -β u w) (hn : Nondeg β) (hd : ∀ i j, β (bs i) (e j) = if i = j then 1 else 0)

/-! ### The eigenspaces of `h` -/

include hβ hn hd in
lemma decompose_qsH {Ωo : ℕ} (hN : N = 2 * Ωo) (n : ℕ) (y : ExteriorAlgebra ℂ E) :
    (DirectSum.decompose (fun i : ℕ => ⋀[ℂ]^i E) (qsH e bs β y) n : ExteriorAlgebra ℂ E) =
      ((n : ℂ) - Ωo) • (DirectSum.decompose (fun i : ℕ => ⋀[ℂ]^i E) y n : ExteriorAlgebra ℂ E) := by
  induction y using DirectSum.Decomposition.inductionOn (fun i : ℕ => ⋀[ℂ]^i E) with
  | zero => simp
  | add a b ha hb => rw [map_add, DirectSum.decompose_add, DirectSum.decompose_add, DirectSum.add_apply,
      DirectSum.add_apply, Submodule.coe_add, Submodule.coe_add, ha, hb, smul_add]
  | @homogeneous i x =>
    obtain ⟨x, hx⟩ := x
    simp only
    rw [qsH_apply e bs hβ hn hd hN hx, DirectSum.decompose_smul, DirectSum.smul_apply, Submodule.coe_smul]
    by_cases h : i = n
    · subst h; rfl
    · rw [DirectSum.decompose_of_mem_ne (fun i : ℕ => ⋀[ℂ]^i E) hx h, smul_zero, smul_zero]

include hβ hn hd in
/-- **The eigenspace of `h` for `m - Ωo` is `⋀ᵐ`.** -/
theorem mem_of_qsH {Ωo m : ℕ} (hN : N = 2 * Ωo) {y : ExteriorAlgebra ℂ E}
    (hy : qsH e bs β y = ((m : ℂ) - Ωo) • y) : y ∈ ⋀[ℂ]^m E := by
  classical
  have h0 : ∀ n, n ≠ m → (DirectSum.decompose (fun i : ℕ => ⋀[ℂ]^i E) y n : ExteriorAlgebra ℂ E) = 0 := by
    intro n hnm
    have h := decompose_qsH e bs hβ hn hd hN n y
    rw [hy, DirectSum.decompose_smul, DirectSum.smul_apply, Submodule.coe_smul, ← sub_eq_zero, ← sub_smul] at h
    refine (smul_eq_zero.mp h).resolve_left fun h' => hnm ?_
    have : (m : ℂ) = n := by linear_combination h'
    exact_mod_cast this.symm
  rw [← DirectSum.sum_support_decompose (fun i : ℕ => ⋀[ℂ]^i E) y]
  refine Submodule.sum_mem _ fun n _ => ?_
  by_cases h : n = m
  · subst h; exact (DirectSum.decompose (fun i : ℕ => ⋀[ℂ]^i E) y n).2
  · rw [h0 n h]; exact Submodule.zero_mem _

/-! ### The commutant of the quasi-spin -/

lemma rl_comm {P V : Type*} [AddCommGroup P] [Module ℂ P] [AddCommGroup V] [Module ℂ V] (A : Module.End ℂ P)
    (B : Module.End ℂ V) (t : P ⊗[ℂ] V) : A.rTensor V (B.lTensor P t) = B.lTensor P (A.rTensor V t) := by
  rw [← LinearMap.comp_apply (A.rTensor V), LinearMap.rTensor_comp_lTensor, ← LinearMap.comp_apply (B.lTensor P),
    LinearMap.lTensor_comp_rTensor]

/-- `⊕_m A_m ⊗ 1` on the domain. -/
noncomputable def aQ {Ωo : ℕ} (A : ∀ m : Fin (Ωo + 1), Module.End ℂ (primS e bs β m)) :
    Module.End ℂ (QDom e bs β Ωo) :=
  LinearMap.pi fun m => ((A m).rTensor _) ∘ₗ LinearMap.proj m

lemma aQ_single {Ωo : ℕ} (A : ∀ m : Fin (Ωo + 1), Module.End ℂ (primS e bs β m)) (m : Fin (Ωo + 1))
    (t : primS e bs β m ⊗[ℂ] V (Ωo - m)) : aQ e bs A (Pi.single m t) = Pi.single m ((A m).rTensor _ t) := by
  ext m'; by_cases h : m' = m
  · subst h; simp [aQ]
  · simp [aQ, Pi.single_eq_of_ne h]

lemma aQ_e {Ωo : ℕ} (A : ∀ m : Fin (Ωo + 1), Module.End ℂ (primS e bs β m)) :
    aQ e bs A ∘ₗ (qDomTrip e bs β Ωo).e = (qDomTrip e bs β Ωo).e ∘ₗ aQ e bs A :=
  LinearMap.ext fun q => funext fun m => by
    simp [aQ, qDomTrip, Sl2Trip.pi, Sl2Trip.lTensor, rl_comm]

lemma aQ_f {Ωo : ℕ} (A : ∀ m : Fin (Ωo + 1), Module.End ℂ (primS e bs β m)) :
    aQ e bs A ∘ₗ (qDomTrip e bs β Ωo).f = (qDomTrip e bs β Ωo).f ∘ₗ aQ e bs A :=
  LinearMap.ext fun q => funext fun m => by
    simp [aQ, qDomTrip, Sl2Trip.pi, Sl2Trip.lTensor, rl_comm]

lemma LpL_eq : LpL e bs = (2 : ℂ) • qsE e bs := by
  rw [qsE, smul_smul]; norm_num
lemma ΛpL_eq : ΛpL e bs β = (-2 : ℂ) • qsF e bs β := by
  rw [qsF, smul_smul]; norm_num

lemma comm_iter {T : Module.End ℂ (ExteriorAlgebra ℂ E)} (hL : T ∘ₗ LpL e bs = LpL e bs ∘ₗ T) (k : ℕ)
    (x : ExteriorAlgebra ℂ E) : T ((Lp e bs)^[k] x) = (Lp e bs)^[k] (T x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, ← LpL_apply, ← LpL_apply]
    exact LinearMap.congr_fun hL _

include hβ hn hd in
/-- **The commutant of the quasi-spin `sl₂` is `⊕_m End(P_m)`**: `T` commutes with `L` and `Λ` iff
`T Ψ = Ψ (⊕_m A_m ⊗ 1)` for linear maps `A_m` of the primitive states. -/
theorem qs_commutant {Ωo : ℕ} (hN : N = 2 * Ωo) (T : Module.End ℂ (ExteriorAlgebra ℂ E)) :
    (T ∘ₗ LpL e bs = LpL e bs ∘ₗ T ∧ T ∘ₗ ΛpL e bs β = ΛpL e bs β ∘ₗ T) ↔
      ∃ A : ∀ m : Fin (Ωo + 1), Module.End ℂ (primS e bs β m),
        T ∘ₗ howeΨ e bs β Ωo = howeΨ e bs β Ωo ∘ₗ aQ e bs A := by
  constructor
  · rintro ⟨hL, hΛ⟩
    have hE : ∀ x, T (qsE e bs x) = qsE e bs (T x) := fun x => by
      simp only [qsE, LinearMap.smul_apply, map_smul]; congr 1; exact LinearMap.congr_fun hL x
    have hF : ∀ x, T (qsF e bs β x) = qsF e bs β (T x) := fun x => by
      simp only [qsF, LinearMap.smul_apply, map_smul]; congr 1; exact LinearMap.congr_fun hΛ x
    have hH : ∀ x, T (qsH e bs β x) = qsH e bs β (T x) := fun x => by
      simp only [qsH, LinearMap.sub_apply, Module.End.mul_eq_comp, LinearMap.comp_apply, map_sub, hE, hF]
    have hmem : ∀ m : ℕ, ∀ x ∈ primS e bs β m, T x ∈ primS e bs β m := fun m x hx => by
      rw [mem_primS] at hx ⊢
      refine ⟨mem_of_qsH e bs hβ hn hd hN ?_, ?_⟩
      · rw [← hH, qsH_apply e bs hβ hn hd hN hx.1, map_smul]
      · rw [← ΛpL_apply, ← LinearMap.comp_apply, ← hΛ, LinearMap.comp_apply, ΛpL_apply, hx.2, map_zero]
    refine ⟨fun m => T.restrict (hmem m), ?_⟩
    refine LinearMap.pi_ext' fun m => TensorProduct.ext (LinearMap.ext fun p => (monoBasis _).ext fun k => ?_)
    simp only [LinearMap.compr₂ₛₗ_apply, TensorProduct.mk_apply, LinearMap.comp_apply, LinearMap.coe_single,
      aQ_single, LinearMap.rTensor_tmul, howeΨ_single, map_smul, comm_iter e bs hL]
    rfl
  · rintro ⟨A, hA⟩
    have hΨ := howeΨ_hom e bs hβ hn hd hN
    have hs := (howeΨ_bijective e bs hβ hn hd hN).2
    have key : ∀ (X : Module.End ℂ (ExteriorAlgebra ℂ E)) (Y : Module.End ℂ (QDom e bs β Ωo)),
        X ∘ₗ howeΨ e bs β Ωo = howeΨ e bs β Ωo ∘ₗ Y → aQ e bs A ∘ₗ Y = Y ∘ₗ aQ e bs A →
        T ∘ₗ X = X ∘ₗ T := fun X Y hXY hY => LinearMap.ext fun x => by
      obtain ⟨q, rfl⟩ := hs x
      have h1 := LinearMap.congr_fun hXY; have h2 := LinearMap.congr_fun hA; have h3 := LinearMap.congr_fun hY
      simp only [LinearMap.comp_apply] at h1 h2 h3 ⊢
      rw [h1, h2, h3, ← h1, ← h2]
    refine ⟨?_, ?_⟩
    · rw [LpL_eq]
      refine key _ ((2 : ℂ) • (qDomTrip e bs β Ωo).e) ?_ ?_
      · rw [LinearMap.smul_comp, LinearMap.comp_smul]; exact congrArg _ hΨ.1.symm
      · rw [LinearMap.smul_comp, LinearMap.comp_smul, aQ_e]
    · rw [ΛpL_eq]
      refine key _ ((-2 : ℂ) • (qDomTrip e bs β Ωo).f) ?_ ?_
      · rw [LinearMap.smul_comp, LinearMap.comp_smul]; exact congrArg _ hΨ.2.1.symm
      · rw [LinearMap.smul_comp, LinearMap.comp_smul, aQ_f]

/-! ### The multiplicity spaces -/

/-- The intertwiners of two `sl₂` triples. -/
def sl2Hom {M M' : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup M'] [Module ℂ M'] (S : Sl2Trip M)
    (S' : Sl2Trip M') : Submodule ℂ (M →ₗ[ℂ] M') where
  carrier := {φ | S.IsHom S' φ}
  add_mem' := fun {φ ψ} hφ hψ => ⟨by rw [LinearMap.add_comp, LinearMap.comp_add, hφ.1, hψ.1],
    by rw [LinearMap.add_comp, LinearMap.comp_add, hφ.2.1, hψ.2.1],
    by rw [LinearMap.add_comp, LinearMap.comp_add, hφ.2.2, hψ.2.2]⟩
  zero_mem' := ⟨by simp, by simp, by simp⟩
  smul_mem' := fun c φ hφ => ⟨by rw [LinearMap.smul_comp, LinearMap.comp_smul, hφ.1],
    by rw [LinearMap.smul_comp, LinearMap.comp_smul, hφ.2.1], by rw [LinearMap.smul_comp, LinearMap.comp_smul, hφ.2.2]⟩

lemma vF_mono0 (d : ℕ) : (vTrip d).f (monoBasis d 0) = 0 := by rw [vF_mono]; simp

lemma vH_mono0 (d : ℕ) : (vTrip d).h (monoBasis d 0) = -((d : ℂ) • monoBasis d 0) := by
  rw [← (vTrip d).ef, LinearMap.sub_apply, Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.comp_apply,
    LinearMap.comp_apply, vF_mono0, map_zero, zero_sub, vE_mono]
  split_ifs with h
  · rw [map_smul, vF_mono]
    simp only [Fin.val_zero, zero_add, Nat.lt_add_one, dite_true, Nat.cast_one, one_smul, CharP.cast_eq_zero, sub_zero]
    rfl
  · rw [map_zero, show d = 0 by simp at h; omega]; simp

/-- `v ↦ Ψ(p ⊗ v)`. -/
noncomputable def psiOf {Ωo : ℕ} (m : Fin (Ωo + 1)) (p : primS e bs β m) : V (Ωo - m) →ₗ[ℂ] ExteriorAlgebra ℂ E :=
  howeΨ e bs β Ωo ∘ₗ LinearMap.single ℂ (fun m : Fin (Ωo + 1) => primS e bs β m ⊗[ℂ] V (Ωo - m)) m ∘ₗ
    TensorProduct.mk ℂ _ _ p

include hβ hn hd in
lemma psiOf_hom {Ωo : ℕ} (hN : N = 2 * Ωo) (m : Fin (Ωo + 1)) (p : primS e bs β m) :
    psiOf e bs m p ∈ sl2Hom (vTrip (Ωo - m)) (qsTrip e bs hβ hn hd hN) := by
  have hΨ := howeΨ_hom e bs hβ hn hd hN
  refine Sl2Trip.IsHom.of_ef (LinearMap.ext fun v => ?_) (LinearMap.ext fun v => ?_)
  · have := LinearMap.congr_fun hΨ.1 (Pi.single m (p ⊗ₜ v))
    simp only [LinearMap.comp_apply, qDomTrip, Sl2Trip.pi_e_single, Sl2Trip.lTensor,
      LinearMap.lTensor_tmul] at this
    simpa [psiOf] using this
  · have := LinearMap.congr_fun hΨ.2.1 (Pi.single m (p ⊗ₜ v))
    simp only [LinearMap.comp_apply, qDomTrip, Sl2Trip.pi_f_single, Sl2Trip.lTensor,
      LinearMap.lTensor_tmul] at this
    simpa [psiOf] using this

lemma psiOf_mono0 {Ωo : ℕ} (m : Fin (Ωo + 1)) (p : primS e bs β m) :
    psiOf e bs m p (monoBasis (Ωo - m) 0) = p := by
  simp only [psiOf, LinearMap.comp_apply, TensorProduct.mk_apply, LinearMap.coe_single]
  rw [howeΨ_single]; simp [cc]

include hβ hn hd in
/-- The value at `x^(Ωo - m)` of an intertwiner is a primitive state of `m` electrons. -/
lemma hom_mono0_mem {Ωo : ℕ} (hN : N = 2 * Ωo) (m : Fin (Ωo + 1)) {φ : V (Ωo - m) →ₗ[ℂ] ExteriorAlgebra ℂ E}
    (hφ : φ ∈ sl2Hom (vTrip (Ωo - m)) (qsTrip e bs hβ hn hd hN)) :
    φ (monoBasis (Ωo - m) 0) ∈ primS e bs β m := by
  rw [mem_primS]
  refine ⟨mem_of_qsH e bs hβ hn hd hN ?_, ?_⟩
  · have := LinearMap.congr_fun hφ.2.2 (monoBasis (Ωo - m) 0)
    simp only [LinearMap.comp_apply, vH_mono0, map_neg, map_smul] at this
    change (qsTrip e bs hβ hn hd hN).h _ = _
    rw [← this, Nat.cast_sub (show (m : ℕ) ≤ Ωo by omega)]
    module
  · have := LinearMap.congr_fun hφ.2.1 (monoBasis (Ωo - m) 0)
    simp only [LinearMap.comp_apply, vF_mono0, map_zero] at this
    change 0 = qsF e bs β _ at this
    simp only [qsF, LinearMap.smul_apply, ΛpL_apply] at this
    exact (smul_eq_zero.mp this.symm).resolve_left (by norm_num)

include hβ hn hd in
/-- Two intertwiners from `V d` that agree at `x^d` agree. -/
lemma hom_ext_mono0 {Ωo : ℕ} (hN : N = 2 * Ωo) (m : Fin (Ωo + 1)) {φ ψ : V (Ωo - m) →ₗ[ℂ] ExteriorAlgebra ℂ E}
    (hφ : φ ∈ sl2Hom (vTrip (Ωo - m)) (qsTrip e bs hβ hn hd hN))
    (hψ : ψ ∈ sl2Hom (vTrip (Ωo - m)) (qsTrip e bs hβ hn hd hN))
    (h0 : φ (monoBasis (Ωo - m) 0) = ψ (monoBasis (Ωo - m) 0)) : φ = ψ := by
  refine (monoBasis _).ext fun k => ?_
  obtain ⟨k, hk⟩ := k
  induction k with
  | zero => exact h0
  | succ k ih =>
    have he : (vTrip (Ωo - m)).e (monoBasis (Ωo - m) ⟨k, by omega⟩) =
        (((Ωo - m : ℕ) : ℂ) - k) • monoBasis (Ωo - m) ⟨k + 1, hk⟩ := by
      rw [vE_mono, dite_eq_left_of_eq_true (eq_true hk)]
    have hc : ((Ωo - m : ℕ) : ℂ) - k ≠ 0 := by
      rw [sub_ne_zero]; exact_mod_cast (show Ωo - (m : ℕ) ≠ k by omega)
    have e1 := LinearMap.congr_fun hφ.1 (monoBasis (Ωo - m) ⟨k, by omega⟩)
    have e2 := LinearMap.congr_fun hψ.1 (monoBasis (Ωo - m) ⟨k, by omega⟩)
    simp only [LinearMap.comp_apply, he, map_smul] at e1 e2
    rw [ih (by omega)] at e1
    exact smul_right_injective _ hc (e1.trans e2.symm)

include hβ hn hd in
/-- **The multiplicity space of spin `(Ωo - m)/2` in the shell is `P_m`.** -/
noncomputable def multEquiv {Ωo : ℕ} (hN : N = 2 * Ωo) (m : Fin (Ωo + 1)) :
    sl2Hom (vTrip (Ωo - m)) (qsTrip e bs hβ hn hd hN) ≃ₗ[ℂ] primS e bs β m where
  toFun φ := ⟨φ.1 (monoBasis (Ωo - m) 0), hom_mono0_mem e bs hβ hn hd hN m φ.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := ⟨psiOf e bs m p, psiOf_hom e bs hβ hn hd hN m p⟩
  left_inv φ := Subtype.ext (hom_ext_mono0 e bs hβ hn hd hN m (psiOf_hom e bs hβ hn hd hN m _) φ.2
    (psiOf_mono0 e bs m _))
  right_inv p := Subtype.ext (psiOf_mono0 e bs m p)

include hβ hn hd in
theorem finrank_sl2Hom {Ωo : ℕ} (hN : N = 2 * Ωo) (m : Fin (Ωo + 1)) (h2 : 2 ≤ (m : ℕ)) :
    Module.finrank ℂ (sl2Hom (vTrip (Ωo - m)) (qsTrip e bs hβ hn hd hN)) + N.choose (m - 2) = N.choose m := by
  rw [(multEquiv e bs hβ hn hd hN m).finrank_eq]
  exact finrank_primS e bs hβ hn hd hN (by omega) h2

/-! ### The bridge to the seniority conventions -/

/-- `P_(2d)(k) C(d, k) = (2ᵏ d!/(d-k)!)²`. -/
lemma ladP_choose (d k : ℕ) (hk : k ≤ d) :
    ladP (2 * (d : ℝ)) k * (d.choose k : ℝ) = (2 ^ k * (d.descFactorial k : ℝ)) ^ 2 := by
  induction k with
  | zero => simp [ladP]
  | succ k ih =>
    have h1 : (d.choose (k + 1) : ℝ) * (k + 1) = d.choose k * ((d : ℝ) - k) := by
      have := Nat.choose_succ_right_eq d k
      rw [← Nat.cast_sub (by omega : k ≤ d)]; exact_mod_cast this
    rw [ladP_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega : k ≤ d)]
    linear_combination (4 * ladP (2 * (d : ℝ)) k * ((d : ℝ) - k)) * h1 + (4 * ((d : ℝ) - k) ^ 2) * ih (by omega)

/-- `(√P_(2d)(k))⁻¹ = √C(d, k) / (2ᵏ d!/(d-k)!)`. -/
lemma sqrt_ladP_inv (d k : ℕ) (hk : k ≤ d) :
    (Real.sqrt (ladP (2 * (d : ℝ)) k))⁻¹ = Real.sqrt (d.choose k) * (2 ^ k * (d.descFactorial k : ℝ))⁻¹ := by
  have hL := ladP_choose d k hk
  have hc : (0 : ℝ) < 2 ^ k * (d.descFactorial k : ℝ) :=
    mul_pos (by positivity) (by exact_mod_cast Nat.descFactorial_pos.mpr hk)
  have hP : 0 < ladP (2 * (d : ℝ)) k := ladP_pos (by have : (k : ℝ) ≤ d := (by exact_mod_cast hk); linarith)
  have hs : Real.sqrt (ladP (2 * (d : ℝ)) k) * Real.sqrt (d.choose k) = 2 ^ k * (d.descFactorial k : ℝ) := by
    rw [← Real.sqrt_mul hP.le, hL, Real.sqrt_sq hc.le]
  rw [← hs]
  have h1 : Real.sqrt (ladP (2 * (d : ℝ)) k) ≠ 0 := (Real.sqrt_pos.mpr hP).ne'
  have h2 : Real.sqrt (d.choose k) ≠ 0 := by
    rw [Real.sqrt_ne_zero']; exact_mod_cast d.choose_pos hk
  field_simp

/-- **The normalized multiplet state is `√C(d, k)` times `Ψ(p ⊗ x^(d-k) yᵏ)`** (`A = N - 2m = 2d`). With
`senConv_b_up`: the coupling of `up t k` in the seniority conventions is `√C(d, k) Ψ(b_t ⊗ x^(d-k) yᵏ)`. -/
theorem fst_eq_Ψ {Ωo : ℕ} (hN : N = 2 * Ωo) (m : Fin (Ωo + 1)) (p : primS e bs β m) (k : Fin (Ωo - m + 1)) :
    fst e bs ((N : ℝ) - 2 * (m : ℕ)) k (p : ExteriorAlgebra ℂ E) =
      ((Real.sqrt ((Ωo - m).choose k) : ℝ) : ℂ) • howeΨ e bs β Ωo (Pi.single m (p ⊗ₜ monoBasis (Ωo - m) k)) := by
  rw [howeΨ_single, smul_smul, fst, nfac]
  congr 1
  have hA : (N : ℝ) - 2 * (m : ℕ) = 2 * ((Ωo - m : ℕ) : ℝ) := by
    rw [hN, Nat.cast_sub (show (m : ℕ) ≤ Ωo by omega)]; push_cast; ring
  rw [hA, sqrt_ladP_inv _ _ (show (k : ℕ) ≤ Ωo - m by omega), cc]
  push_cast; rfl

end Corep
