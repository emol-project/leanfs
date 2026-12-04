import LeanFS.HoweSenNorm

/-!
# Howe duality: the seniority conventions above half filling (stage 214)

The conventions `senConv` of `ShellSen` are built for `n ≤ N/2`: the embeddings are the normalized states
`f_a(p) = Lᵃ p / √(P_{2d}(a))` of primitive `p ∈ P_v`, `d = Ωo - v` (`senConv_b_up`). Above half filling the conventions
of holes `holeD` (stage 197) of `senConv` are again of this form:

* `nfac_hole` : `nfac(2d, a) cc(d, a) / cc(d, d - a) = nfac(2d, d - a)` (the squares agree by `cc_self_split`).
* **`qsGrp_weyl_fst`** : **the Weyl element of `SU(2)_Q` maps `f_a(p)` to `(-1)ᵃ f_{d-a}(p)`**.
* **`Sys.holeD_senConv_b`** : in the convention `holeD (senConv (v + 2a))` of `N - v - 2a` electrons, the embedding of
  `up r a` (`r` primitive, `v` electrons) is **`(-1)ᵃ f_{d-a}`** of the embedding of `r` in `senConv v`: the seniority
  is `v` and the multiplet state is the normalized one, `N - v - 2a = v + 2(d - a)`, up to the sign `(-1)ᵃ`.
* `Sys.senHi` (stage 224) : `holeD (senConv m)` with the label `r` multiplied by `(-1)^(depth r)` (`senSign`).
* **`Sys.senHi_b_up`** : in `senHi (v + 2a)` the embedding of `up r a` is **exactly `f_{d-a}`** of the embedding of
  `r`: with `senConv` below half filling, normalized seniority conventions for every number of electrons.
-/

open TensorProduct exteriorPower ComplexConjugate

namespace Corep

/-- `nfac(2d, a) cc(d, a) / cc(d, d - a) = nfac(2d, d - a)`. -/
lemma nfac_hole {d a : ℕ} (ha : a ≤ d) :
    nfac (2 * (d : ℝ)) a * cc d a * (cc d (d - a))⁻¹ = nfac (2 * (d : ℝ)) (d - a) := by
  have h1 := cc_ne ha
  have h2 := cc_ne (show d - a ≤ d by omega)
  have h3 := cc_ne (le_refl a)
  have h4 := cc_ne (le_refl (d - a))
  have s1 := cc_self_split ha
  have s2 := cc_self_split (show d - a ≤ d by omega)
  rw [Nat.sub_sub_self ha] at s2
  have hsq : (nfac (2 * (d : ℝ)) a * cc d a * (cc d (d - a))⁻¹) ^ 2 = nfac (2 * (d : ℝ)) (d - a) ^ 2 := by
    rw [mul_pow, mul_pow, sq (nfac _ a), nfac_mul_self ha, sq (nfac _ (d - a)),
      nfac_mul_self (show d - a ≤ d by omega), ladP_cc, ladP_cc]
    field_simp
    linear_combination s2.symm.trans s1
  set x : ℝ := (Real.sqrt (ladP (2 * (d : ℝ)) a))⁻¹ * (2 ^ a * (d.descFactorial a : ℝ)) *
    (2 ^ (d - a) * (d.descFactorial (d - a) : ℝ))⁻¹
  have hx : nfac (2 * (d : ℝ)) a * cc d a * (cc d (d - a))⁻¹ = (x : ℂ) := by
    simp only [x, nfac, cc]; push_cast; ring
  have hx0 : 0 ≤ x := by positivity
  have hy0 : 0 ≤ (Real.sqrt (ladP (2 * (d : ℝ)) (d - a)))⁻¹ := by positivity
  rw [hx] at hsq ⊢
  rw [nfac] at hsq ⊢
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow] at hsq
  exact congrArg _ ((pow_left_inj₀ hx0 hy0 two_ne_zero).mp (Complex.ofReal_injective hsq))

section Weyl

variable {E : Type} [AddCommGroup E] [Module ℂ E]
variable {β : Bil E} {N : ℕ} (e : Module.Basis (Fin N) ℂ E) (bs : Fin N → E)
variable (hβ : ∀ u w, β w u = -β u w) (hn : Nondeg β) (hd : ∀ i j, β (bs i) (e j) = if i = j then 1 else 0)

/-- **The Weyl element on the normalized states**: for `p ∈ P_v`, `d = Ωo - v`, `a ≤ d`,
`qsGrp(weylQ 1) f_a(p) = (-1)ᵃ f_{d-a}(p)`. -/
theorem qsGrp_weyl_fst {Ωo : ℕ} (hN : N = 2 * Ωo) (v : Fin (Ωo + 1)) (q : primS e bs β v) (a : ℕ)
    (ha : a ≤ Ωo - v) :
    qsGrp e bs hβ hn hd hN (weylQ 1 (by simp)) (fst e bs (2 * ((Ωo - v : ℕ) : ℝ)) a (q : ExteriorAlgebra ℂ E)) =
      ((-1) ^ a : ℂ) • fst e bs (2 * ((Ωo - v : ℕ) : ℝ)) (Ωo - v - a) (q : ExteriorAlgebra ℂ E) := by
  have h := qsGrp_weyl_Lpow e bs hβ hn hd hN (b := 1) (by simp) v q ⟨a, by omega⟩
  have hr : ((⟨a, by omega⟩ : Fin (Ωo - v + 1)).rev : ℕ) = Ωo - v - a := by simp only [Fin.val_rev]; omega
  simp only [hr] at h
  rw [fst, fst, map_smul, h, smul_smul, smul_smul, ← nfac_hole ha]
  congr 1
  simp only [map_one, one_pow, one_mul]
  ring

end Weyl

end Corep

namespace Sys

open Corep

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} [DecidableEq C] {X : C → Type}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {hg : IsGrading anti} {c : C} {β : Bil (X c)} {N : ℕ} [FiniteDimensional ℂ (X c)]
variable (eb : Module.Basis (Fin N) ℂ (X c)) (bs : Fin N → X c) (hβ : ∀ u w, β w u = -β u w) (hn : Nondeg β)
variable (hd : ∀ i j, β (bs i) (eb j) = if i = j then 1 else 0) (hinv : Inv (τ c) β)
variable {RP0 RP1 : C → Type} {RPs : ℕ → C → Type}
  [∀ x, Fintype (RP0 x)] [∀ x, Fintype (RP1 x)] [∀ m x, Fintype (RPs m x)]
  [∀ x, DecidableEq (RP0 x)] [∀ x, DecidableEq (RP1 x)] [∀ m x, DecidableEq (RPs m x)]
  [Fintype (Σ x, RP0 x)] [Fintype (Σ x, RP1 x)] [∀ m, Fintype (Σ x, RPs m x)]
variable (DP0 : Decomp (extCor hg (τ c) 0) τ RP0) (DP1 : Decomp (extCor hg (τ c) 1) τ RP1)
  (DPs : ∀ m, Decomp (subCor (extCor hg (τ c) (m + 2)) _ (prim_inv eb bs hβ hn hd hinv (m := m))) τ (RPs m))

set_option hygiene false in
local notation "DE" => senConv eb bs hβ hn hd hinv DP0 DP1 DPs

omit [DecidableEq C] in
/-- **The seniority conventions above half filling**: in the convention `holeD (senConv (v + 2a))` of `N - v - 2a`
electrons, the embedding of `up r a`, `r` a primitive label of `v` electrons, is `(-1)ᵃ f_{d-a}` of the embedding of
`r` in `senConv v`, `d = Ωo - v`: the normalized multiplet state of seniority `v`, up to the sign `(-1)ᵃ`. -/
theorem holeD_senConv_b {Ωo a : ℕ} (hN : N = 2 * Ωo) (v : Fin (Ωo + 1)) (hv : 2 * (v : ℕ) ≤ N)
    (hva : 2 * ((v : ℕ) + 2 * a) ≤ N) (hlin : ∀ g, anti g = false) {J : C} (r : senLab RP0 RP1 RPs v J)
    (hr : senLab.dep v r = 0) (u : X J) :
    (((holeD eb bs hβ hn hd hg (τ c) hN (by omega) hlin (inv_of_lin hinv hlin) (DE (v + 2 * a) hva)).b J
        (senLab.up r a) u : ⋀[ℂ]^(N - (v + 2 * a)) (X c)) : ExteriorAlgebra ℂ (X c)) =
      ((-1) ^ a : ℂ) • fst eb bs (2 * ((Ωo - v : ℕ) : ℝ)) (Ωo - v - a) ((DE v hv).b J r u : ExteriorAlgebra ℂ (X c)) := by
  have hvO : (v : ℕ) ≤ Ωo := by omega
  have hA : (N : ℝ) - 2 * ((v : ℕ) : ℝ) = 2 * ((Ωo - v : ℕ) : ℝ) := by
    rw [Nat.cast_sub hvO, hN]; push_cast; ring
  rw [holeD_b, senConv_b_up eb bs hβ hn hd hinv DP0 DP1 DPs hv r hr u a hva, hA]
  have hp := senConv_prim eb bs hβ hn hd hinv DP0 DP1 DPs hv r hr u
  exact qsGrp_weyl_fst eb bs hβ hn hd hN v
    ⟨_, (mem_primS eb bs).mpr ⟨((DE v hv).b J r u).2, hp⟩⟩ a (by omega)

variable (RP0 RP1 RPs) in
/-- The sign `(-1)^(depth)` on the labels of `senLab m`, as a diagonal matrix. -/
noncomputable def senSign (m : ℕ) (J : C) : Matrix (senLab RP0 RP1 RPs m J) (senLab RP0 RP1 RPs m J) ℝ :=
  Matrix.diagonal fun r => (-1) ^ senLab.dep m r

omit [DecidableEq C] [Fintype (Σ x, RP0 x)] [Fintype (Σ x, RP1 x)] [∀ m, Fintype (Σ x, RPs m x)] in
lemma senSign_mul (m : ℕ) (J : C) : senSign RP0 RP1 RPs m J * senSign RP0 RP1 RPs m J = 1 := by
  rw [senSign, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext r; rw [← mul_pow]; norm_num

/-- **The normalized seniority conventions above half filling**: the holes `holeD (senConv m)` of `N - m` electrons,
`2m ≤ N`, with the label `r` multiplied by `(-1)^(depth r)`. -/
noncomputable def senHi {Ωo : ℕ} (hN : N = 2 * Ωo) (m : ℕ) (hm : 2 * m ≤ N) (hlin : ∀ g, anti g = false) :
    Decomp (extCor hg (τ c) (N - m)) τ (senLab RP0 RP1 RPs m) :=
  (holeD eb bs hβ hn hd hg (τ c) hN (by omega) hlin (inv_of_lin hinv hlin) (DE m hm)).gauge
    (senSign RP0 RP1 RPs m) (senSign RP0 RP1 RPs m) (senSign_mul m)

omit [DecidableEq C] in
/-- **The seniority conventions above half filling, without the sign**: in `senHi (v + 2a)`, of
`N - v - 2a = v + 2(d - a)` electrons, the embedding of `up r a`, `r` a primitive label of `v` electrons, is the
normalized multiplet state `f_{d-a}` of the embedding of `r` in `senConv v`, `d = Ωo - v`: the same form as
`senConv_b_up` below half filling. -/
theorem senHi_b_up {Ωo a : ℕ} (hN : N = 2 * Ωo) (v : Fin (Ωo + 1)) (hv : 2 * (v : ℕ) ≤ N)
    (hva : 2 * ((v : ℕ) + 2 * a) ≤ N) (hlin : ∀ g, anti g = false) {J : C} (r : senLab RP0 RP1 RPs v J)
    (hr : senLab.dep v r = 0) (u : X J) :
    (((senHi eb bs hβ hn hd hinv DP0 DP1 DPs hN (v + 2 * a) hva hlin).b J (senLab.up r a) u :
        ⋀[ℂ]^(N - (v + 2 * a)) (X c)) : ExteriorAlgebra ℂ (X c)) =
      fst eb bs (2 * ((Ωo - v : ℕ) : ℝ)) (Ωo - v - a) ((DE v hv).b J r u : ExteriorAlgebra ℂ (X c)) := by
  have hb : (senHi eb bs hβ hn hd hinv DP0 DP1 DPs hN (v + 2 * a) hva hlin).b J (senLab.up r a) u =
      (((-1) ^ a : ℝ) : ℂ) • (holeD eb bs hβ hn hd hg (τ c) hN (by omega) hlin (inv_of_lin hinv hlin)
        (DE (v + 2 * a) hva)).b J (senLab.up r a) u := by
    simp only [senHi, Decomp.gauge, senSign, LinearMap.smul_apply, Matrix.diagonal_apply,
      apply_ite Complex.ofReal, Complex.ofReal_zero, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, senLab.dep_up, hr, zero_add]
  rw [hb, Submodule.coe_smul, holeD_senConv_b eb bs hβ hn hd hinv DP0 DP1 DPs hN v hv hva hlin r hr u, smul_smul]
  push_cast
  rw [← mul_pow]; norm_num

end Sys
