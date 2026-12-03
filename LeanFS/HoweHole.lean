import LeanFS.CatHoweFFT

/-!
# Howe duality, symplectic side S6: particles and holes

* `weylQ` : the Weyl elements `!![0, -b̄; b, 0]` of `SU(2)`; `spinL_weyl` : on `x^(d-k) y^k` it is
  `b^(d-k) (-b̄)^k x^k y^(d-k)`.
* **`qsGrp_weyl_Lpow`** : on the shell, `Lᵏ p ↦ c · L^(Ωo - m - k) p` for `p ∈ P_m`: the seniority `m` is kept and
  `k ↦ Ωo - m - k`.
* **`qsGrp_weyl_mem`**, **`holeEquiv`** : **the particle-hole map is the Weyl element of `SU(2)_Q`**,
  `⋀ⁿ ≃ ⋀^(N-n)`.
* **`seniority_all`** : for every number `n` of electrons (above half filling too) a state is uniquely
  `∑ Lᵏ p_{m,k}` with `p_{m,k} ∈ P_m` and `m + 2k = n`.
* **`hole_pair`** : with `hole_seniority`, the pairing `x ∧ ω y` into `⋀ᴺ` is diagonal in the seniority, and on
  seniority `v` it is a multiple of `p ∧ L^(Ωo - v) q`.
-/

open TensorProduct exteriorPower Su2Corep ComplexConjugate MvPolynomial

namespace Corep

/-- **The Weyl elements** `!![0, -b̄; b, 0]` of `SU(2)`. -/
def weylQ (b : ℂ) (hb : b * conj b = 1) : SU2 := Su2Corep.mk 0 b (by simp [hb])

/-- The Weyl element on `x^(d-k) y^k`. -/
lemma spinL_weyl (d : ℕ) {b : ℂ} (hb : b * conj b = 1) (k : Fin (d + 1)) :
    spinL d (weylQ b hb) (monoBasis d k) = (b ^ (d - k) * (-conj b) ^ (k : ℕ)) • monoBasis d k.rev := by
  apply Subtype.ext
  have hr : ((k.rev : Fin (d + 1)) : ℕ) = d - k := by rw [Fin.val_rev]; omega
  rw [spinL_apply, spin_op, monoBasis_apply, monoBasis_apply, act_su2]
  change sub _ (X 0 ^ (d - k) * X 1 ^ (k : ℕ)) =
    (b ^ (d - k) * (-conj b) ^ (k : ℕ)) • (X 0 ^ (d - k.rev) * X 1 ^ (k.rev : ℕ) : P)
  rw [hr, show d - (d - k) = (k : ℕ) by omega, map_mul, map_pow, map_pow, sub_X, sub_X, smul_eq_C_mul]
  simp [weylQ, Su2Corep.mk, Fin.sum_univ_two, mul_pow]
  ring

lemma weylQ_mul_one : weylQ (-1) (by simp) * weylQ 1 (by simp) = 1 := Subtype.ext (by
  ext i j; fin_cases i <;> fin_cases j <;> simp [weylQ, Su2Corep.mk])

lemma weylQ_one_mul : weylQ 1 (by simp) * weylQ (-1) (by simp) = 1 := Subtype.ext (by
  ext i j; fin_cases i <;> fin_cases j <;> simp [weylQ, Su2Corep.mk])

section Hole

variable {E : Type} [AddCommGroup E] [Module ℂ E]
variable {β : Bil E} {N : ℕ} (e : Module.Basis (Fin N) ℂ E) (bs : Fin N → E)
variable (hβ : ∀ u w, β w u = -β u w) (hn : Nondeg β) (hd : ∀ i j, β (bs i) (e j) = if i = j then 1 else 0)

/-- **The Weyl element on `Lᵏ p`**, `p ∈ P_m`: `k ↦ Ωo - m - k`, the seniority `m` kept. -/
lemma qsGrp_weyl_Lpow {Ωo : ℕ} (hN : N = 2 * Ωo) {b : ℂ} (hb : b * conj b = 1) (m : Fin (Ωo + 1))
    (q : primS e bs β m) (k : Fin (Ωo - m + 1)) :
    qsGrp e bs hβ hn hd hN (weylQ b hb) ((Lp e bs)^[k] (q : ExteriorAlgebra ℂ E)) =
      (b ^ (Ωo - m - k) * (-conj b) ^ (k : ℕ) * cc (Ωo - m) k * (cc (Ωo - m) k.rev)⁻¹) •
        (Lp e bs)^[k.rev] (q : ExteriorAlgebra ℂ E) := by
  have hc := cc_ne (show (k : ℕ) ≤ Ωo - m by omega)
  have hL : (Lp e bs)^[k] (q : ExteriorAlgebra ℂ E) =
      cc (Ωo - m) k • howeΨ e bs β Ωo (Pi.single m (q ⊗ₜ monoBasis (Ωo - m) k)) := by
    rw [howeΨ_single, smul_smul, mul_inv_cancel₀ hc, one_smul]
  rw [hL, map_smul, qsGrp_Ψ, qRep_single, LinearMap.lTensor_tmul, spinL_weyl, Ψ_smul_single, howeΨ_single,
    smul_smul, smul_smul]
  congr 1; ring

include hβ hn hd in
/-- **The Weyl element of `SU(2)_Q` maps `⋀ⁿ` to `⋀^(N-n)`.** -/
theorem qsGrp_weyl_mem {Ωo n : ℕ} (hN : N = 2 * Ωo) {b : ℂ} (hb : b * conj b = 1) {x : ExteriorAlgebra ℂ E}
    (hx : x ∈ ⋀[ℂ]^n E) : qsGrp e bs hβ hn hd hN (weylQ b hb) x ∈ ⋀[ℂ]^(N - n) E := by
  obtain ⟨p, rfl⟩ := howeΦ_surjective e bs hβ hn hd hN x
  have hdeg := howeΦ_deg e bs hβ hn hd hN p hx
  rw [howeΦ_apply, map_sum]
  refine Submodule.sum_mem _ fun m _ => ?_
  rw [map_sum]
  refine Submodule.sum_mem _ fun k _ => ?_
  by_cases hz : ((p m k : primS e bs β m) : ExteriorAlgebra ℂ E) = 0
  · rw [hz, Lpow_zero, map_zero]; exact Submodule.zero_mem _
  have hmk : (m : ℕ) + 2 * k = n := by
    by_contra hne
    have := hdeg m k hne
    rw [famΦ_pos e bs p ⟨m.2, k.2⟩] at this
    exact hz this
  rw [qsGrp_weyl_Lpow]
  refine Submodule.smul_mem _ _ ?_
  have := Lp_pow_mem e bs ((mem_primS e bs).mp (p m k).2).1 (k.rev : ℕ)
  have h1 := k.2
  have h2 := m.2
  rwa [show (m : ℕ) + 2 * (k.rev : ℕ) = N - n by rw [Fin.val_rev]; omega] at this

lemma qsGrp_mul_eq {Ωo : ℕ} (hN : N = 2 * Ωo) {g h : SU2} (hgh : g * h = 1) (x : ExteriorAlgebra ℂ E) :
    qsGrp e bs hβ hn hd hN g (qsGrp e bs hβ hn hd hN h x) = x := by
  have := LinearMap.congr_fun (map_mul (qsGrp e bs hβ hn hd hN) g h) x
  rw [hgh, map_one] at this
  exact this.symm

include hβ hn hd in
/-- **Particles and holes**: the Weyl element of `SU(2)_Q` is a linear equivalence `⋀ⁿ ≃ ⋀^(N-n)`. -/
noncomputable def holeEquiv {Ωo n : ℕ} (hN : N = 2 * Ωo) (hnN : n ≤ N) : ⋀[ℂ]^n E ≃ₗ[ℂ] ⋀[ℂ]^(N - n) E where
  toFun x := ⟨qsGrp e bs hβ hn hd hN (weylQ 1 (by simp)) x, qsGrp_weyl_mem e bs hβ hn hd hN _ x.2⟩
  map_add' x y := Subtype.ext (map_add _ _ _)
  map_smul' c x := Subtype.ext (map_smul _ _ _)
  invFun y := ⟨qsGrp e bs hβ hn hd hN (weylQ (-1) (by simp)) y, by
    have := qsGrp_weyl_mem e bs hβ hn hd hN (n := N - n) (b := -1) (by simp) y.2
    rwa [Nat.sub_sub_self hnN] at this⟩
  left_inv x := Subtype.ext (qsGrp_mul_eq e bs hβ hn hd hN weylQ_mul_one x)
  right_inv y := Subtype.ext (qsGrp_mul_eq e bs hβ hn hd hN weylQ_one_mul y)

include hβ hn hd in
/-- **Seniority for every number of electrons**, above half filling too: `x ∈ ⋀ⁿ` is `∑ Lᵏ p_{m,k}` with
`p_{m,k} ∈ P_m` and `p_{m,k} = 0` unless `m + 2k = n`, and these `p_{m,k}` are unique. -/
theorem seniority_all {Ωo n : ℕ} (hN : N = 2 * Ωo) {x : ExteriorAlgebra ℂ E} (hx : x ∈ ⋀[ℂ]^n E) :
    ∃! p : HDom e bs β Ωo, (∀ (m : Fin (Ωo + 1)) (k : Fin (Ωo - m + 1)), (m : ℕ) + 2 * k ≠ n → p m k = 0) ∧ howeΦ e bs β Ωo p = x := by
  obtain ⟨p, rfl⟩ := howeΦ_surjective e bs hβ hn hd hN x
  refine ⟨p, ⟨fun m k hmk => Subtype.ext ?_, rfl⟩, fun p' hp' => howeΦ_injective e bs hβ hn hd hN hp'.2⟩
  have := howeΦ_deg e bs hβ hn hd hN p hx m k hmk
  rwa [famΦ_pos e bs p ⟨m.2, k.2⟩] at this

include hβ hn hd in
/-- **The particle-hole pairing is diagonal in the seniority** (`hole_seniority`): for `p ∈ P_v`, `q ∈ P_v'`
and `v + 2a = v' + 2k` electrons, `Lᵃ p ∧ ω(Lᵏ q)` is `0` for `v ≠ v'` and a multiple of `p ∧ L^(Ωo - v) q`
for `v = v'`. -/
theorem hole_pair {Ωo : ℕ} (hN : N = 2 * Ωo) {b : ℂ} (hb : b * conj b = 1) (v v' : Fin (Ωo + 1))
    (p : primS e bs β v) (q : primS e bs β v') (a : ℕ) (k : Fin (Ωo - v' + 1)) (h : (v : ℕ) + 2 * a = v' + 2 * k) :
    (Lp e bs)^[a] (p : ExteriorAlgebra ℂ E) * qsGrp e bs hβ hn hd hN (weylQ b hb) ((Lp e bs)^[k] (q : ExteriorAlgebra ℂ E)) =
      if (v : ℕ) = v' then
        (b ^ (Ωo - v' - k) * (-conj b) ^ (k : ℕ) * cc (Ωo - v') k * (cc (Ωo - v') k.rev)⁻¹) •
          ((p : ExteriorAlgebra ℂ E) * (Lp e bs)^[Ωo - v] (q : ExteriorAlgebra ℂ E))
      else 0 := by
  have h1 := k.2
  have h2 := v.2
  have h3 := v'.2
  rw [qsGrp_weyl_Lpow, mul_smul_comm, hole_seniority e bs hβ hn hd hN (Nat.lt_succ_iff.mp v.2)
    (Nat.lt_succ_iff.mp v'.2) (by rw [Fin.val_rev]; omega) ((mem_primS e bs).mp p.2).1 ((mem_primS e bs).mp p.2).2
    ((mem_primS e bs).mp q.2).1 ((mem_primS e bs).mp q.2).2]
  split_ifs with hvv
  · rw [show a + (k.rev : ℕ) = Ωo - v by rw [Fin.val_rev]; omega]
  · rw [smul_zero]

end Hole

end Corep
