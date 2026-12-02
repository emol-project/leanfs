import LeanFS.HoweLef
import LeanFS.Su2Corep
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Howe duality, part 2a: quasi-spin as an `sl₂` triple (stage 181)

* `Sl2Trip M` : endomorphisms `e`, `f`, `h` of `M` with `[e, f] = h`, `[h, e] = 2e`, `[h, f] = -2f`;
  `Sl2Trip.IsHom` (an intertwiner of `e` and `f` intertwines `h`), `restrict`, `lTensor`, `pi`.
* **`qsTrip`** : on the shell `⋀E`, `e = L/2`, `f = -Λ/2`, `h = n - Ωo` on `n` electrons (`qsH_apply`).
* **`vTrip d`** : on spin `d/2` (`V d`, homogeneous polynomials of degree `d` in `x`, `y`), `e = y ∂ₓ`,
  `f = x ∂_y`, `h = y ∂_y - x ∂ₓ` (`polyTrip` on all polynomials, restricted); on the monomials
  `x^(d-k) y^k` : `e` raises `k` with `d - k`, `f` lowers it with `k` (`vE_mono`, `vF_mono`).
* **`howeΨ`** : `⊕_{m ≤ Ωo} P_m ⊗ V(Ωo - m) ≅ ⋀E`, `p ⊗ x^(d-k) y^k ↦ Lᵏ p / (2ᵏ d!/(d-k)!)` (`howeΨ_single`), a
  bijection (`howeΨ_bijective`) and **an intertwiner of the triples** (`howeΨ_hom`): the quasi-spin of the shell is
  the spin `(Ωo - m)/2` on the second factor, the seniority `m` labels the first.
-/

open TensorProduct exteriorPower MvPolynomial Su2Corep

namespace Corep

/-! ### `sl₂` triples -/

/-- **An `sl₂` triple** acting on `M`. -/
structure Sl2Trip (M : Type*) [AddCommGroup M] [Module ℂ M] where
  e : Module.End ℂ M
  f : Module.End ℂ M
  h : Module.End ℂ M
  ef : e * f - f * e = h
  he : h * e - e * h = (2 : ℂ) • e
  hf : h * f - f * h = -((2 : ℂ) • f)

namespace Sl2Trip

variable {M M' : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup M'] [Module ℂ M']

/-- `φ` intertwines the triples. -/
def IsHom (S : Sl2Trip M) (S' : Sl2Trip M') (φ : M →ₗ[ℂ] M') : Prop :=
  φ ∘ₗ S.e = S'.e ∘ₗ φ ∧ φ ∘ₗ S.f = S'.f ∘ₗ φ ∧ φ ∘ₗ S.h = S'.h ∘ₗ φ

/-- It suffices to intertwine `e` and `f`. -/
lemma IsHom.of_ef {S : Sl2Trip M} {S' : Sl2Trip M'} {φ : M →ₗ[ℂ] M'} (he : φ ∘ₗ S.e = S'.e ∘ₗ φ)
    (hf : φ ∘ₗ S.f = S'.f ∘ₗ φ) : IsHom S S' φ := by
  refine ⟨he, hf, ?_⟩
  rw [← S.ef, ← S'.ef]
  ext x
  have h1 := LinearMap.congr_fun he; have h2 := LinearMap.congr_fun hf
  simp only [LinearMap.comp_apply] at h1 h2
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, Module.End.mul_eq_comp, LinearMap.comp_apply, map_sub, h1, h2]

/-- The restriction to an invariant subspace. -/
def restrict (S : Sl2Trip M) (W : Submodule ℂ M) (he : ∀ x ∈ W, S.e x ∈ W) (hf : ∀ x ∈ W, S.f x ∈ W) :
    Sl2Trip W where
  e := S.e.restrict he
  f := S.f.restrict hf
  h := S.h.restrict fun x hx => by
    rw [← S.ef]; exact Submodule.sub_mem _ (he _ (hf x hx)) (hf _ (he x hx))
  ef := by ext x; simp [LinearMap.restrict_apply, ← S.ef]
  he := by ext x; simpa [LinearMap.restrict_apply] using LinearMap.congr_fun S.he x
  hf := by ext x; simpa [LinearMap.restrict_apply] using LinearMap.congr_fun S.hf x

/-- `1 ⊗ S` on `P ⊗ M`. -/
noncomputable def lTensor (S : Sl2Trip M) (P : Type*) [AddCommGroup P] [Module ℂ P] : Sl2Trip (P ⊗[ℂ] M) where
  e := S.e.lTensor P
  f := S.f.lTensor P
  h := S.h.lTensor P
  ef := by rw [← LinearMap.lTensor_mul, ← LinearMap.lTensor_mul, ← LinearMap.lTensor_sub, S.ef]
  he := by rw [← LinearMap.lTensor_mul, ← LinearMap.lTensor_mul, ← LinearMap.lTensor_sub, S.he,
    LinearMap.lTensor_smul]
  hf := by rw [← LinearMap.lTensor_mul, ← LinearMap.lTensor_mul, ← LinearMap.lTensor_sub, S.hf,
    LinearMap.lTensor_neg, LinearMap.lTensor_smul]

/-- The triple on a product, acting componentwise. -/
noncomputable def pi {ι : Type*} {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
    (S : ∀ i, Sl2Trip (M i)) : Sl2Trip (Π i, M i) where
  e := LinearMap.pi fun i => (S i).e ∘ₗ LinearMap.proj i
  f := LinearMap.pi fun i => (S i).f ∘ₗ LinearMap.proj i
  h := LinearMap.pi fun i => (S i).h ∘ₗ LinearMap.proj i
  ef := by ext x i; simpa using LinearMap.congr_fun (S i).ef (x i)
  he := by ext x i; simpa using LinearMap.congr_fun (S i).he (x i)
  hf := by ext x i; simpa using LinearMap.congr_fun (S i).hf (x i)

lemma pi_e_single {ι : Type*} [DecidableEq ι] {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
    (S : ∀ i, Sl2Trip (M i)) (i : ι) (x : M i) : (pi S).e (Pi.single i x) = Pi.single i ((S i).e x) := by
  ext j; by_cases h : j = i
  · subst h; simp [pi]
  · simp [pi, Pi.single_eq_of_ne h]

lemma pi_f_single {ι : Type*} [DecidableEq ι] {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
    (S : ∀ i, Sl2Trip (M i)) (i : ι) (x : M i) : (pi S).f (Pi.single i x) = Pi.single i ((S i).f x) := by
  ext j; by_cases h : j = i
  · subst h; simp [pi]
  · simp [pi, Pi.single_eq_of_ne h]

end Sl2Trip

/-! ### The quasi-spin triple of the shell -/

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

section Shell

variable {β : Bil E} {N : ℕ} (e : Module.Basis (Fin N) ℂ E) (bs : Fin N → E)
variable (hβ : ∀ u w, β w u = -β u w) (hn : Nondeg β) (hd : ∀ i j, β (bs i) (e j) = if i = j then 1 else 0)

/-- `e = L/2`, `f = -Λ/2`. -/
noncomputable def qsE : Module.End ℂ (ExteriorAlgebra ℂ E) := (1 / 2 : ℂ) • LpL e bs
noncomputable def qsF (β : Bil E) : Module.End ℂ (ExteriorAlgebra ℂ E) := (-1 / 2 : ℂ) • ΛpL e bs β
noncomputable def qsH (β : Bil E) : Module.End ℂ (ExteriorAlgebra ℂ E) := qsE e bs * qsF e bs β - qsF e bs β * qsE e bs

include hβ hn hd in
/-- **`h = n - Ωo`** on `n` electrons. -/
theorem qsH_apply {Ωo n : ℕ} (hN : N = 2 * Ωo) {x : ExteriorAlgebra ℂ E} (hx : x ∈ ⋀[ℂ]^n E) :
    qsH e bs β x = ((n : ℂ) - Ωo) • x := by
  simp only [qsH, qsE, qsF, LinearMap.sub_apply, Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.smul_apply, map_smul, LpL_apply,
    ΛpL_apply, quasispin' e bs hβ hn hd hx, hN]
  push_cast
  module

lemma qsE_mem {n : ℕ} {x : ExteriorAlgebra ℂ E} (hx : x ∈ ⋀[ℂ]^n E) : qsE e bs x ∈ ⋀[ℂ]^(n + 2) E := by
  simp only [qsE, LinearMap.smul_apply, LpL_apply]; exact Submodule.smul_mem _ _ (Lp_mem e bs hx)

include hβ hn hd in
/-- **The quasi-spin `sl₂` of the shell.** -/
noncomputable def qsTrip {Ωo : ℕ} (hN : N = 2 * Ωo) : Sl2Trip (ExteriorAlgebra ℂ E) where
  e := qsE e bs
  f := qsF e bs β
  h := qsH e bs β
  ef := rfl
  he := by
    refine LinearMap.ext fun x => ?_
    induction x using DirectSum.Decomposition.inductionOn (fun i : ℕ => ⋀[ℂ]^i E) with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | @homogeneous n x =>
      obtain ⟨x, hx⟩ := x
      simp only [LinearMap.sub_apply, Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.smul_apply,
        qsH_apply e bs hβ hn hd hN (qsE_mem e bs hx), qsH_apply e bs hβ hn hd hN hx, map_smul]
      push_cast; module
  hf := by
    refine LinearMap.ext fun x => ?_
    induction x using DirectSum.Decomposition.inductionOn (fun i : ℕ => ⋀[ℂ]^i E) with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | @homogeneous n x =>
      obtain ⟨x, hx⟩ := x
      simp only [LinearMap.sub_apply, Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.neg_apply,
        qsH_apply e bs hβ hn hd hN hx, map_smul]
      by_cases hn2 : n < 2
      · simp [qsF, ΛpL_apply, (Λp_mem (β := β) e bs hx).2 hn2]
      · have hf : qsF e bs β x ∈ ⋀[ℂ]^(n - 2) E := by
          simp only [qsF, LinearMap.smul_apply, ΛpL_apply]
          exact Submodule.smul_mem _ _ (Λp_mem e bs hx).1
        rw [qsH_apply e bs hβ hn hd hN hf, Nat.cast_sub (by omega)]
        push_cast; module

end Shell

/-! ### Spin `d/2`: `e = y ∂ₓ`, `f = x ∂_y` -/

/-- `y ∂ₓ` and `x ∂_y`. -/
noncomputable def dE : Derivation ℂ P P := (X 1 : P) • (pderiv 0 : Derivation ℂ P P)
noncomputable def dF : Derivation ℂ P P := (X 0 : P) • (pderiv 1 : Derivation ℂ P P)

lemma dE_X (i : Fin 2) : dE (X i) = if i = 0 then X 1 else 0 := by
  fin_cases i <;> simp [dE, pderiv_X]
lemma dF_X (i : Fin 2) : dF (X i) = if i = 1 then X 0 else 0 := by
  fin_cases i <;> simp [dF, pderiv_X]

/-- The triple on all polynomials. -/
noncomputable def polyTrip : Sl2Trip P where
  e := (dE : P →ₗ[ℂ] P)
  f := (dF : P →ₗ[ℂ] P)
  h := (dE : P →ₗ[ℂ] P) * dF - dF * dE
  ef := rfl
  he := by
    refine LinearMap.ext fun p => ?_
    have h := congrArg (fun D : Derivation ℂ P P => D p)
      (show ⁅⁅dE, dF⁆, dE⁆ = (2 : ℂ) • dE from MvPolynomial.derivation_ext fun i => by
        fin_cases i <;> simp [Derivation.commutator_apply, dE_X, dF_X, two_smul])
    simpa [Derivation.commutator_apply] using h
  hf := by
    refine LinearMap.ext fun p => ?_
    have h := congrArg (fun D : Derivation ℂ P P => D p)
      (show ⁅⁅dE, dF⁆, dF⁆ = -((2 : ℂ) • dF) from MvPolynomial.derivation_ext fun i => by
        fin_cases i <;> simp [Derivation.commutator_apply, dE_X, dF_X, two_smul, sub_eq_add_neg])
    simpa [Derivation.commutator_apply] using h

lemma dE_mono (a k : ℕ) : dE (X 0 ^ a * X 1 ^ k : P) = (a : ℂ) • (X 0 ^ (a - 1) * X 1 ^ (k + 1)) := by
  simp only [Derivation.leibniz, Derivation.leibniz_pow, dE_X]
  simp only [ite_true, one_ne_zero, ite_false, smul_eq_mul, nsmul_eq_mul]
  rw [smul_eq_C_mul]; simp only [map_natCast]; ring

lemma dF_mono (a k : ℕ) : dF (X 0 ^ a * X 1 ^ k : P) = (k : ℂ) • (X 0 ^ (a + 1) * X 1 ^ (k - 1)) := by
  simp only [Derivation.leibniz, Derivation.leibniz_pow, dF_X]
  simp only [ite_true, zero_ne_one, ite_false, smul_eq_mul, nsmul_eq_mul]
  rw [smul_eq_C_mul]; simp only [map_natCast]; ring

/-- The monomials `x^(d-k) y^k` as a basis of `V d`. -/
noncomputable def monoBasis (d : ℕ) : Module.Basis (Fin (d + 1)) ℂ (V d) :=
  Module.Basis.mk (v := mono d) (Fintype.linearIndependent_iff.mpr fun g hg k =>
    (smul_eq_zero.mp ((Submodule.mem_bot ℂ).mp (extract ⊥ (fun v hv => by
      rw [(Submodule.mem_bot ℂ).mp hv, map_zero]; exact Submodule.zero_mem _) Finset.univ g
        ((Submodule.mem_bot ℂ).mpr hg) k (Finset.mem_univ k)))).resolve_right (mono_ne d k))
    fun p _ => mono_span d p

lemma monoBasis_apply (d : ℕ) (k : Fin (d + 1)) : monoBasis d k = mono d k := Module.Basis.mk_apply _ _ _

lemma mono_coe (d : ℕ) (k : Fin (d + 1)) : (mono d k : P) = X 0 ^ (d - k) * X 1 ^ (k : ℕ) := rfl

/-- `y ∂ₓ x^(d-k) y^k = (d - k) x^(d-k-1) y^(k+1)`, `0` at the top. -/
lemma dE_monoV (d : ℕ) (k : Fin (d + 1)) :
    dE (mono d k : P) = if h : (k : ℕ) + 1 < d + 1 then ((d : ℂ) - k) • (mono d ⟨k + 1, h⟩ : P) else 0 := by
  rw [mono_coe, dE_mono]
  split_ifs with h
  · rw [mono_coe, Nat.cast_sub (by omega : (k : ℕ) ≤ d)]
    congr 2
  · rw [show d - (k : ℕ) = 0 by omega]; simp

/-- `x ∂_y x^(d-k) y^k = k x^(d-k+1) y^(k-1)`, `0` at the bottom. -/
lemma dF_monoV (d : ℕ) (k : Fin (d + 1)) :
    dF (mono d k : P) = if h : 0 < (k : ℕ) then (k : ℂ) • (mono d ⟨k - 1, by omega⟩ : P) else 0 := by
  rw [mono_coe, dF_mono]
  split_ifs with h
  · rw [mono_coe, show d - ((k : ℕ) - 1) = d - k + 1 by omega]
  · rw [show (k : ℕ) = 0 by omega]; simp

lemma d_mem (D : Derivation ℂ P P) (hD : ∀ k : Fin (d + 1), D (mono d k : P) ∈ V d) {x : P} (hx : x ∈ V d) :
    D x ∈ V d := by
  have := (monoBasis d).sum_repr ⟨x, hx⟩
  rw [show x = ((⟨x, hx⟩ : V d) : P) from rfl, ← this, Submodule.coe_sum, map_sum]
  refine Submodule.sum_mem _ fun k _ => ?_
  rw [Submodule.coe_smul, Derivation.map_smul, monoBasis_apply]
  exact Submodule.smul_mem _ _ (hD k)

lemma dE_memV (d : ℕ) {x : P} (hx : x ∈ V d) : dE x ∈ V d := d_mem dE (fun k => by
  rw [dE_monoV]; split_ifs
  · exact Submodule.smul_mem _ _ (mono d _).2
  · exact Submodule.zero_mem _) hx

lemma dF_memV (d : ℕ) {x : P} (hx : x ∈ V d) : dF x ∈ V d := d_mem dF (fun k => by
  rw [dF_monoV]; split_ifs
  · exact Submodule.smul_mem _ _ (mono d _).2
  · exact Submodule.zero_mem _) hx

/-- **Spin `d/2` as an `sl₂` triple**: `e = y ∂ₓ`, `f = x ∂_y` on `V d`. -/
noncomputable def vTrip (d : ℕ) : Sl2Trip (V d) :=
  polyTrip.restrict (V d) (fun _ hx => dE_memV d hx) (fun _ hx => dF_memV d hx)

lemma vE_mono (d : ℕ) (k : Fin (d + 1)) :
    (vTrip d).e (monoBasis d k) =
      if h : (k : ℕ) + 1 < d + 1 then ((d : ℂ) - k) • monoBasis d ⟨k + 1, h⟩ else 0 := by
  apply Subtype.ext
  rw [monoBasis_apply]
  change dE (mono d k : P) = _
  rw [dE_monoV]; split_ifs <;> simp [monoBasis_apply]

lemma vF_mono (d : ℕ) (k : Fin (d + 1)) :
    (vTrip d).f (monoBasis d k) =
      if h : 0 < (k : ℕ) then (k : ℂ) • monoBasis d ⟨k - 1, by omega⟩ else 0 := by
  apply Subtype.ext
  rw [monoBasis_apply]
  change dF (mono d k : P) = _
  rw [dF_monoV]; split_ifs <;> simp [monoBasis_apply]

/-! ### `⊕_m P_m ⊗ V(Ωo - m) ≅ ⋀E` intertwines the triples -/

/-- `2ᵏ d!/(d-k)!`. -/
noncomputable def cc (d k : ℕ) : ℂ := 2 ^ k * (d.descFactorial k : ℂ)

lemma cc_ne {d k : ℕ} (hk : k ≤ d) : cc d k ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ two_ne_zero) (by exact_mod_cast (Nat.descFactorial_pos.mpr hk).ne')

lemma cc_succ (d k : ℕ) : cc d (k + 1) = 2 * ((d : ℂ) - k) * cc d k := by
  rw [cc, cc, Nat.descFactorial_succ, pow_succ]
  rcases le_or_gt k d with h | h
  · push_cast [Nat.cast_sub h]; ring
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h]; simp

section Psi

variable {β : Bil E} {N : ℕ} (e : Module.Basis (Fin N) ℂ E) (bs : Fin N → E)
variable (hβ : ∀ u w, β w u = -β u w) (hn : Nondeg β) (hd : ∀ i j, β (bs i) (e j) = if i = j then 1 else 0)

/-- The domain: `P_m ⊗ V(Ωo - m)` for each seniority `m ≤ Ωo`. -/
abbrev QDom (β : Bil E) (Ωo : ℕ) := Π m : Fin (Ωo + 1), primS e bs β m ⊗[ℂ] V (Ωo - m)

/-- `P ⊗ V d ≃ (Fin (d + 1) → P)`, `p ⊗ x^(d-k) y^k ↦ p / cc d k` at `k`. -/
noncomputable def qEquivM {Ωo : ℕ} (m : Fin (Ωo + 1)) :
    primS e bs β m ⊗[ℂ] V (Ωo - m) ≃ₗ[ℂ] (Fin (Ωo - m + 1) → primS e bs β m) :=
  (LinearEquiv.lTensor _ (monoBasis (Ωo - m)).equivFun).trans
    ((TensorProduct.piScalarRight ℂ ℂ (primS e bs β m) (Fin (Ωo - m + 1))).trans
      (LinearEquiv.piCongrRight fun k => LinearEquiv.smulOfNeZero ℂ _ (cc (Ωo - m) k)⁻¹
        (inv_ne_zero (cc_ne (by omega)))))

lemma qEquivM_tmul {Ωo : ℕ} (m : Fin (Ωo + 1)) (p : primS e bs β m) (k : Fin (Ωo - m + 1)) :
    qEquivM e bs m (p ⊗ₜ monoBasis (Ωo - m) k) = Pi.single k ((cc (Ωo - m) k)⁻¹ • p) := by
  ext k'
  by_cases h : k' = k
  · subst h; simp [qEquivM]
  · simp [qEquivM, Finsupp.single_apply, Ne.symm h]

/-- **`Ψ = Φ ∘ (⊕ qEquivM)`.** -/
noncomputable def howeΨ (β : Bil E) (Ωo : ℕ) : QDom e bs β Ωo →ₗ[ℂ] ExteriorAlgebra ℂ E :=
  howeΦ e bs β Ωo ∘ₗ (LinearEquiv.piCongrRight fun m => qEquivM e bs m).toLinearMap

include hβ hn hd in
theorem howeΨ_bijective {Ωo : ℕ} (hN : N = 2 * Ωo) : Function.Bijective (howeΨ e bs β Ωo) :=
  (howeΦ_bijective e bs hβ hn hd hN).comp (LinearEquiv.bijective _)

lemma howeΦ_single {Ωo : ℕ} (m : Fin (Ωo + 1)) (k : Fin (Ωo - m + 1)) (q : primS e bs β m) :
    howeΦ e bs β Ωo (Pi.single m (Pi.single k q)) = (Lp e bs)^[k] (q : ExteriorAlgebra ℂ E) := by
  rw [howeΦ_apply, Finset.sum_eq_single m (fun b _ hb => by simp [Pi.single_eq_of_ne hb, Lpow_zero])
    (fun h => absurd (Finset.mem_univ _) h)]
  rw [Finset.sum_eq_single k (fun b _ hb => by simp [Pi.single_eq_of_ne hb, Lpow_zero])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp

/-- **`Ψ (p ⊗ x^(d-k) y^k) = Lᵏ p / cc d k`.** -/
lemma howeΨ_single {Ωo : ℕ} (m : Fin (Ωo + 1)) (p : primS e bs β m) (k : Fin (Ωo - m + 1)) :
    howeΨ e bs β Ωo (Pi.single m (p ⊗ₜ monoBasis (Ωo - m) k)) =
      (cc (Ωo - m) k)⁻¹ • (Lp e bs)^[k] (p : ExteriorAlgebra ℂ E) := by
  have h : (LinearEquiv.piCongrRight fun m => qEquivM e bs m) (Pi.single m (p ⊗ₜ monoBasis (Ωo - m) k)) =
      Pi.single m (Pi.single k ((cc (Ωo - m) k)⁻¹ • p)) := by
    ext m' : 1
    by_cases hm : m' = m
    · subst hm; simp [qEquivM_tmul]
    · simp [Pi.single_eq_of_ne hm]
  rw [howeΨ, LinearMap.comp_apply, LinearEquiv.coe_coe, h, howeΦ_single]
  simp [Lpow_smul]

/-- The triple on the domain: spin `(Ωo - m)/2` on the second factor. -/
noncomputable def qDomTrip (β : Bil E) (Ωo : ℕ) : Sl2Trip (QDom e bs β Ωo) :=
  Sl2Trip.pi fun m => (vTrip (Ωo - m)).lTensor _

lemma Ψ_smul_single {Ωo : ℕ} (m : Fin (Ωo + 1)) (p : primS e bs β m) (c : ℂ) (v : V (Ωo - m)) :
    howeΨ e bs β Ωo (Pi.single m (p ⊗ₜ (c • v))) = c • howeΨ e bs β Ωo (Pi.single m (p ⊗ₜ v)) := by
  rw [tmul_smul, Pi.single_smul, map_smul]

include hβ hn hd in
/-- **`Ψ` intertwines the quasi-spin triple of the shell with spin `(Ωo - m)/2` on the second factors.** -/
theorem howeΨ_hom {Ωo : ℕ} (hN : N = 2 * Ωo) :
    (qDomTrip e bs β Ωo).IsHom (qsTrip e bs hβ hn hd hN) (howeΨ e bs β Ωo) := by
  refine Sl2Trip.IsHom.of_ef ?_ ?_ <;>
  refine LinearMap.pi_ext' fun m => TensorProduct.ext (LinearMap.ext fun p => (monoBasis _).ext fun k => ?_) <;>
  simp only [LinearMap.compr₂ₛₗ_apply, TensorProduct.mk_apply, LinearMap.comp_apply, LinearMap.coe_single,
    qDomTrip, Sl2Trip.pi_e_single, Sl2Trip.pi_f_single, Sl2Trip.lTensor, LinearMap.lTensor_tmul, howeΨ_single]
  · -- `e`: raise the pair number
    have hp := (mem_primS e bs).mp p.2
    rw [vE_mono]
    change _ = qsE e bs _
    simp only [qsE, LinearMap.smul_apply, map_smul, LpL_apply, ← Function.iterate_succ_apply' (Lp e bs)]
    split_ifs with h
    · rw [Ψ_smul_single, howeΨ_single, smul_smul, smul_smul]
      congr 1
      have h1 : (k : ℕ) ≤ Ωo - m := by omega
      rw [show ((⟨k + 1, h⟩ : Fin _) : ℕ) = k + 1 from rfl, cc_succ]
      have hc := cc_ne h1
      have hdk : ((Ωo - m : ℕ) : ℂ) - k ≠ 0 := by
        rw [sub_ne_zero]; exact_mod_cast (show Ωo - (m : ℕ) ≠ k by omega)
      field_simp
    · rw [tmul_zero, Pi.single_zero, map_zero,
        show (k : ℕ).succ = Ωo - m + 1 by omega, Lpow_top e bs hβ hn hd hN (by omega) hp.1 hp.2, smul_zero,
        smul_zero]
  · -- `f`: lower it
    have hp := (mem_primS e bs).mp p.2
    rw [vF_mono]
    change _ = qsF e bs β _
    simp only [qsF, LinearMap.smul_apply, map_smul, ΛpL_apply]
    split_ifs with h
    · obtain ⟨j, hj⟩ : ∃ j, (k : ℕ) = j + 1 := ⟨k - 1, by omega⟩
      have hL : Λp e bs β ((Lp e bs)^[(k : ℕ)] (p : ExteriorAlgebra ℂ E)) =
          ((2 * (j + 1) : ℂ) * (2 * (m : ℕ) - N + 2 * j)) • (Lp e bs)^[j] (p : ExteriorAlgebra ℂ E) := by
        rw [hj]; exact Λ_Lpow e bs hβ hn hd hp.1 hp.2 j
      have hcc : cc (Ωo - m) k = cc (Ωo - m) (j + 1) := by rw [hj]
      have hkc : ((k : ℕ) : ℂ) = j + 1 := by rw [hj]; push_cast; rfl
      have hj' : ((⟨(k : ℕ) - 1, by omega⟩ : Fin (Ωo - m + 1)) : ℕ) = j := by simp only; omega
      rw [Ψ_smul_single, howeΨ_single, smul_smul, hL, hj', hcc, hkc, smul_smul, smul_smul]
      congr 1
      rw [cc_succ, hN]
      have hc := cc_ne (show j ≤ Ωo - m by omega)
      have hdk : ((Ωo - m : ℕ) : ℂ) - j ≠ 0 := by
        rw [sub_ne_zero]; exact_mod_cast (show Ωo - (m : ℕ) ≠ j by omega)
      rw [Nat.cast_sub (show (m : ℕ) ≤ Ωo by omega)] at hdk ⊢
      field_simp
      push_cast
      ring
    · rw [tmul_zero, Pi.single_zero, map_zero, show (k : ℕ) = 0 by omega, Function.iterate_zero, id, hp.2,
        smul_zero, smul_zero]

end Psi

end Corep
