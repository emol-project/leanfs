import LeanFS.HoweQ
import LeanFS.QuasiSpin

/-!
# Howe duality, part 2b: the quasi-spin group `SU(2)_Q` (stage 182)

* `spinL d` : `SU(2)` on spin `d/2` (`V d`) as complex linear maps; `qRep` : on `⊕_m P_m ⊗ V(Ωo - m)`, acting on the
  second factors.
* **`qsGrp`** : **the quasi-spin group on the shell**, `Ψ ∘ qRep g ∘ Ψ⁻¹`; `qsGrp_Ψ`.
* `howeΦ_deg` : in `Φ (p_{m,k}) ∈ ⋀ⁿ` only the components with `m + 2k = n` are nonzero.
* **`qsGrp_torus`** : the torus `diag(a, ā)` acts on `n` electrons by **`a^Ωo ā^n`** (`qsGrp_torus_Lpow` on `Lᵏ p`).
* **`qsGrp_comm`** : an invertible linear map preserving `β` (the linear elements of `G × SU(2)_S`) commutes with
  every `qsGrp h`: it acts on the first factors `P_m` (`mapP`, `howeΨ_map`), `SU(2)_Q` on the second.
-/

open TensorProduct exteriorPower MvPolynomial Su2Corep ComplexConjugate

namespace Corep

/-! ### `SU(2)` on spin `d/2`, linearly -/

lemma anti_su2 (g : SU2) : anti ((g, 1) : Gr) = false := rfl

/-- `SU(2)` on `V d` as complex linear maps. -/
noncomputable def spinL (d : ℕ) : SU2 →* Module.End ℂ (V d) where
  toFun g :=
    { toFun := fun v => (spin d).op (g, 1) v
      map_add' := fun u v => map_add ((spin d).op (g, 1)) u v
      map_smul' := fun c v => by
        rw [RingHom.id_apply, (spin d).semilinear, anti_su2]
        simp only [Bool.false_eq_true, ite_false] }
  map_one' := LinearMap.ext fun v => by
    change (spin d).op 1 v = v
    rw [map_one]; rfl
  map_mul' := fun g h => LinearMap.ext fun v => by
    have hgh : ((g * h, 1) : Gr) = (g, 1) * (h, 1) := by rw [Prod.mk_mul_mk, mul_one]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Module.End.mul_eq_comp, LinearMap.comp_apply]
    rw [hgh, map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply]

lemma spinL_apply (d : ℕ) (g : SU2) (v : V d) : spinL d g v = (spin d).op (g, 1) v := rfl

/-- The torus element `diag(a, ā)`. -/
def torQ (a : ℂ) (ha : a * conj a = 1) : SU2 := mk a 0 (by simp [ha])

/-- `diag(a, ā)` on `x^(d-k) y^k` is `a^(d-k) ā^k`. -/
lemma spinL_torus (d : ℕ) {a : ℂ} (ha : a * conj a = 1) (k : Fin (d + 1)) :
    spinL d (torQ a ha) (monoBasis d k) = (a ^ (d - k) * conj a ^ (k : ℕ)) • monoBasis d k := by
  apply Subtype.ext
  rw [spinL_apply, spin_op, monoBasis_apply, act_su2]
  change sub _ (X 0 ^ (d - k) * X 1 ^ (k : ℕ)) = (a ^ (d - k) * conj a ^ (k : ℕ)) • (X 0 ^ (d - k) * X 1 ^ (k : ℕ) : P)
  rw [map_mul, map_pow, map_pow, sub_X, sub_X, smul_eq_C_mul]
  simp [torQ, Su2Corep.mk, Fin.sum_univ_two, mul_pow]
  ring

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

section Grp

variable {β : Bil E} {N : ℕ} (e : Module.Basis (Fin N) ℂ E) (bs : Fin N → E)
variable (hβ : ∀ u w, β w u = -β u w) (hn : Nondeg β) (hd : ∀ i j, β (bs i) (e j) = if i = j then 1 else 0)

/-- `SU(2)_Q` on `⊕_m P_m ⊗ V(Ωo - m)`, on the second factors. -/
noncomputable def qRep (β : Bil E) (Ωo : ℕ) : SU2 →* Module.End ℂ (QDom e bs β Ωo) where
  toFun g := LinearMap.pi fun m => ((spinL (Ωo - m) g).lTensor _) ∘ₗ LinearMap.proj m
  map_one' := LinearMap.ext fun q => funext fun m => by simp [Module.End.one_eq_id]
  map_mul' := fun g h => LinearMap.ext fun q => funext fun m => by
    simp [Module.End.mul_eq_comp, LinearMap.lTensor_comp]

lemma qRep_single {Ωo : ℕ} (g : SU2) (m : Fin (Ωo + 1)) (t : primS e bs β m ⊗[ℂ] V (Ωo - m)) :
    qRep e bs β Ωo g (Pi.single m t) = Pi.single m ((spinL (Ωo - m) g).lTensor _ t) := by
  ext m'; by_cases h : m' = m
  · subst h; simp [qRep]
  · simp [qRep, Pi.single_eq_of_ne h]

/-- `Ψ` as a linear equivalence. -/
noncomputable def howeΨe {Ωo : ℕ} (hN : N = 2 * Ωo) : QDom e bs β Ωo ≃ₗ[ℂ] ExteriorAlgebra ℂ E :=
  LinearEquiv.ofBijective (howeΨ e bs β Ωo) (howeΨ_bijective e bs hβ hn hd hN)

/-- **The quasi-spin group `SU(2)_Q` on the shell.** -/
noncomputable def qsGrp {Ωo : ℕ} (hN : N = 2 * Ωo) : SU2 →* Module.End ℂ (ExteriorAlgebra ℂ E) where
  toFun g := (howeΨe e bs hβ hn hd hN).toLinearMap ∘ₗ qRep e bs β Ωo g ∘ₗ
    (howeΨe e bs hβ hn hd hN).symm.toLinearMap
  map_one' := LinearMap.ext fun x => by simp
  map_mul' := fun g h => LinearMap.ext fun x => by simp [map_mul, Module.End.mul_eq_comp]

lemma qsGrp_Ψ {Ωo : ℕ} (hN : N = 2 * Ωo) (g : SU2) (q : QDom e bs β Ωo) :
    qsGrp e bs hβ hn hd hN g (howeΨ e bs β Ωo q) = howeΨ e bs β Ωo (qRep e bs β Ωo g q) := by
  rw [show howeΨ e bs β Ωo q = howeΨe e bs hβ hn hd hN q from rfl]
  change howeΨe e bs hβ hn hd hN ((qRep e bs β Ωo g ∘ₗ (howeΨe e bs hβ hn hd hN).symm.toLinearMap)
    (howeΨe e bs hβ hn hd hN q)) = _
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]; rfl

/-! ### The torus: `a^Ωo ā^n` on `n` electrons -/

/-- `diag(a, ā)` on `Lᵏ p`, `p ∈ P_m`, is `a^(Ωo - m - k) ā^k`. -/
lemma qsGrp_torus_Lpow {Ωo : ℕ} (hN : N = 2 * Ωo) {a : ℂ} (ha : a * conj a = 1) (m : Fin (Ωo + 1))
    (q : primS e bs β m) (k : Fin (Ωo - m + 1)) :
    qsGrp e bs hβ hn hd hN (torQ a ha) ((Lp e bs)^[k] (q : ExteriorAlgebra ℂ E)) =
      (a ^ (Ωo - m - k) * conj a ^ (k : ℕ)) • (Lp e bs)^[k] (q : ExteriorAlgebra ℂ E) := by
  have hc := cc_ne (show (k : ℕ) ≤ Ωo - m by omega)
  have hL : (Lp e bs)^[k] (q : ExteriorAlgebra ℂ E) =
      cc (Ωo - m) k • howeΨ e bs β Ωo (Pi.single m (q ⊗ₜ monoBasis (Ωo - m) k)) := by
    rw [howeΨ_single, smul_smul, mul_inv_cancel₀ hc, one_smul]
  rw [hL, map_smul, qsGrp_Ψ, qRep_single, LinearMap.lTensor_tmul, spinL_torus, Ψ_smul_single, smul_comm]

include hβ hn hd in
/-- **Only `m + 2k = n` contributes** to `Φ (p_{m,k}) ∈ ⋀ⁿ`. -/
theorem howeΦ_deg {Ωo n : ℕ} (hN : N = 2 * Ωo) (p : HDom e bs β Ωo) (hx : howeΦ e bs β Ωo p ∈ ⋀[ℂ]^n E) :
    ∀ m k, m + 2 * k ≠ n → famΦ e bs p m k = 0 := by
  let q : ℕ → ℕ → ExteriorAlgebra ℂ E := fun m k => if m + 2 * k = n then 0 else famΦ e bs p m k
  have hf := isFam_famΦ e bs p
  have hq : IsFam e bs β Ωo q := by
    refine ⟨fun m k => ?_, fun m k hmk => ?_⟩
    · simp only [q]; split_ifs
      · exact ⟨Submodule.zero_mem _, by rw [← ΛpL_apply, map_zero]⟩
      · exact hf.1 m k
    · simp only [q]; split_ifs
      · rfl
      · exact hf.2 m k hmk
  let S := ∑ m ∈ Finset.range (Ωo + 1), ∑ k ∈ Finset.range (Ωo + 1), (Lp e bs)^[k] (q m k)
  let T := ∑ m ∈ Finset.range (Ωo + 1), ∑ k ∈ Finset.range (Ωo + 1),
    (if m + 2 * k = n then (Lp e bs)^[k] (famΦ e bs p m k) else 0)
  have hST : howeΦ e bs β Ωo p = S + T := by
    rw [howeΦ_fam, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [q]; split_ifs <;> simp [Lpow_zero]
  have hT : T ∈ ⋀[ℂ]^n E := Submodule.sum_mem _ fun m _ => Submodule.sum_mem _ fun k _ => by
    split_ifs with h
    · have := Lp_pow_mem e bs (hf.1 m k).1 k; rwa [h] at this
    · exact Submodule.zero_mem _
  have hS : S ∈ ⋀[ℂ]^n E := by
    have := Submodule.sub_mem _ hx hT; rwa [hST, add_sub_cancel_right] at this
  have hS0 : S = 0 := by
    rw [← DirectSum.decompose_of_mem_same (fun i : ℕ => ⋀[ℂ]^i E) hS]
    simp only [S, DirectSum.decompose_sum, DirectSum.sum_apply, Submodule.coe_sum]
    refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun k _ => ?_
    by_cases h : m + 2 * k = n
    · simp [q, h, Lpow_zero]
    · exact DirectSum.decompose_of_mem_ne (fun i : ℕ => ⋀[ℂ]^i E) (Lp_pow_mem e bs (hq.1 m k).1 k) h
  have h0 := fam_indep e bs hβ hn hd hN Ωo q hq (fun m k hk => hq.2 m k (by omega)) hS0
  intro m k hmk
  have := h0 m k
  simp only [q, hmk, ite_false] at this
  exact this

include hβ hn hd in
/-- **The torus of `SU(2)_Q` on `n` electrons is `a^Ωo ā^n`.** -/
theorem qsGrp_torus {Ωo n : ℕ} (hN : N = 2 * Ωo) {a : ℂ} (ha : a * conj a = 1) {x : ExteriorAlgebra ℂ E}
    (hx : x ∈ ⋀[ℂ]^n E) : qsGrp e bs hβ hn hd hN (torQ a ha) x = (a ^ Ωo * conj a ^ n) • x := by
  obtain ⟨p, rfl⟩ := howeΦ_surjective e bs hβ hn hd hN x
  have hdeg := howeΦ_deg e bs hβ hn hd hN p hx
  rw [howeΦ_apply, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hz : ((p m k : primS e bs β m) : ExteriorAlgebra ℂ E) = 0
  · rw [hz, Lpow_zero, map_zero, smul_zero]
  have hmk : (m : ℕ) + 2 * k = n := by
    by_contra hne
    have := hdeg m k hne
    rw [famΦ_pos e bs p ⟨m.2, k.2⟩] at this
    exact hz this
  rw [qsGrp_torus_Lpow]
  congr 1
  have e1 : a ^ Ωo = a ^ (Ωo - m - k) * a ^ ((m : ℕ) + k) := by rw [← pow_add]; congr 1; have := k.2; omega
  have e2 : conj a ^ n = conj a ^ (k : ℕ) * conj a ^ ((m : ℕ) + k) := by rw [← pow_add]; congr 1; omega
  rw [e1, e2, show a ^ (Ωo - m - k) * a ^ ((m : ℕ) + k) * (conj a ^ (k : ℕ) * conj a ^ ((m : ℕ) + k)) =
    a ^ (Ωo - m - k) * conj a ^ (k : ℕ) * (a * conj a) ^ ((m : ℕ) + k) by ring, ha, one_pow, mul_one]

/-! ### The group of `β` commutes with `SU(2)_Q` -/

variable (g : E ≃ₗ[ℂ] E) (hg : ∀ u v, β (g u) (g v) = β u v)

/-- `g` on the exterior algebra keeps the number of electrons. -/
lemma map_mem {m : ℕ} {x : ExteriorAlgebra ℂ E} (hx : x ∈ ⋀[ℂ]^m E) :
    ExteriorAlgebra.map (g : E →ₗ[ℂ] E) x ∈ ⋀[ℂ]^m E := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r => rw [AlgHom.commutes]; exact SetLike.algebraMap_mem_graded _ r
  | add x y _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | mem_mul a ha i x _ ih =>
    obtain ⟨v, rfl⟩ := ha
    rw [map_mul, ExteriorAlgebra.map_apply_ι]
    exact ι_mul_mem (g v) ih

include hβ hd hg in
lemma map_Lpow (k : ℕ) (x : ExteriorAlgebra ℂ E) :
    ExteriorAlgebra.map (g : E →ₗ[ℂ] E) ((Lp e bs)^[k] x) = (Lp e bs)^[k] (ExteriorAlgebra.map (g : E →ₗ[ℂ] E) x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Lp_map hβ e bs hd g hg, ih]

include hβ hd hg in
/-- `g` on the primitive states `P_m`. -/
noncomputable def mapP (m : ℕ) : primS e bs β m →ₗ[ℂ] primS e bs β m :=
  (ExteriorAlgebra.map (g : E →ₗ[ℂ] E)).toLinearMap.restrict fun x hx => by
    rw [mem_primS] at hx ⊢
    exact ⟨map_mem g hx.1, by
      change Λp e bs β (ExteriorAlgebra.map (g : E →ₗ[ℂ] E) x) = 0
      rw [← Λp_map hβ e bs hd g hg, hx.2, map_zero]⟩

/-- `g` on `⊕_m P_m ⊗ V(Ωo - m)`, on the first factors. -/
noncomputable def gQ (Ωo : ℕ) : Module.End ℂ (QDom e bs β Ωo) :=
  LinearMap.pi fun m => ((mapP e bs hβ hd g hg m).rTensor _) ∘ₗ LinearMap.proj m

lemma gQ_single {Ωo : ℕ} (m : Fin (Ωo + 1)) (t : primS e bs β m ⊗[ℂ] V (Ωo - m)) :
    gQ e bs hβ hd g hg Ωo (Pi.single m t) = Pi.single m ((mapP e bs hβ hd g hg m).rTensor _ t) := by
  ext m'; by_cases h : m' = m
  · subst h; simp [gQ]
  · simp [gQ, Pi.single_eq_of_ne h]

/-- **`Ψ` carries `g` on the first factors to `g` on the shell.** -/
theorem howeΨ_map {Ωo : ℕ} :
    howeΨ e bs β Ωo ∘ₗ gQ e bs hβ hd g hg Ωo = (ExteriorAlgebra.map (g : E →ₗ[ℂ] E)).toLinearMap ∘ₗ howeΨ e bs β Ωo := by
  refine LinearMap.pi_ext' fun m => TensorProduct.ext (LinearMap.ext fun p => (monoBasis _).ext fun k => ?_)
  simp only [LinearMap.compr₂ₛₗ_apply, TensorProduct.mk_apply, LinearMap.comp_apply, LinearMap.coe_single,
    gQ_single, LinearMap.rTensor_tmul, howeΨ_single, AlgHom.toLinearMap_apply, map_smul]
  rw [map_Lpow e bs hβ hd g hg]
  rfl

lemma gQ_qRep {Ωo : ℕ} (h : SU2) :
    gQ e bs hβ hd g hg Ωo ∘ₗ qRep e bs β Ωo h = qRep e bs β Ωo h ∘ₗ gQ e bs hβ hd g hg Ωo := by
  refine LinearMap.ext fun q => funext fun m => ?_
  simp only [gQ, qRep, LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.proj_apply, MonoidHom.coe_mk,
    OneHom.coe_mk]
  rw [← LinearMap.comp_apply (LinearMap.rTensor _ _), LinearMap.rTensor_comp_lTensor,
    ← LinearMap.comp_apply (LinearMap.lTensor _ _), LinearMap.lTensor_comp_rTensor]

include hn hg in
/-- **An invertible linear map preserving `β` commutes with the quasi-spin group.** -/
theorem qsGrp_comm {Ωo : ℕ} (hN : N = 2 * Ωo) (h : SU2) (x : ExteriorAlgebra ℂ E) :
    qsGrp e bs hβ hn hd hN h (ExteriorAlgebra.map (g : E →ₗ[ℂ] E) x) =
      ExteriorAlgebra.map (g : E →ₗ[ℂ] E) (qsGrp e bs hβ hn hd hN h x) := by
  obtain ⟨q, rfl⟩ := (howeΨ_bijective e bs hβ hn hd hN).2 x
  have hm := fun q => LinearMap.congr_fun (howeΨ_map e bs hβ hd g hg (Ωo := Ωo)) q
  have hc := fun q => LinearMap.congr_fun (gQ_qRep e bs hβ hd g hg (Ωo := Ωo) h) q
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at hm hc
  rw [← hm, qsGrp_Ψ, qsGrp_Ψ, ← hc, hm]

end Grp

end Corep
