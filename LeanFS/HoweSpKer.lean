import LeanFS.HoweSpElts

/-!
# Howe duality, the symplectic side, S3: the kernel of the raising operators (stage 194)

In a Darboux basis `e₁, …, e_Ω`, `f₁, …, f_Ω` the operators `Xᵢⱼ = D_{eᵢ,eⱼ}` (replace an `f` by an `e`) raise the
weight. A primitive state killed by all of them has no `f` at all.

* `exists_common_ker` : pairwise commuting operators of square zero that preserve `U` have a common nonzero kernel
  vector in `U` (if `U ≠ 0`).
* `CarD` : operators `a, b` (creation of `e`, `f`) and `α, φ` (contraction with `β(e, ·)`, `β(f, ·)`) with the
  anticommutators of a Darboux basis, in any ring; **`CarD.cas`** :
  `∑ᵢⱼ Yᵢⱼ Xᵢⱼ = -2((Ω + 1) N_B + N_A' N_B + P Q)` with `Xᵢⱼ = aᵢαⱼ + aⱼαᵢ`, `Yᵢⱼ = bᵢφⱼ + bⱼφᵢ`,
  `N_B = ∑ bⱼαⱼ` (the number of `f`), `N_A' = ∑ aᵢφᵢ` (minus the number of `e`), `P = ∑ bᵢaᵢ`, `Q = ∑ φⱼαⱼ`
  (`L/2` and `Λ/2`).
* `Darboux.car` : these operators on `⋀E`; `num_split` : `N_B - N_A' = n` on `n` electrons.
* **`noF`**, **`noF_primS`** : **for `m ≤ Ω`, a primitive state of `m` electrons with `Xᵢⱼ x = 0` for all `i, j` has
  `ι(eₖ) x = 0` for all `k`**: it contains no `f` (it lies in `⋀ᵐA`, `A` the span of the `e`). The proof: by
  `CarD.cas`, `(Ω + 1) N_B x + N_A' N_B x = 0`; if also `ι(eᵢ) ι(eₖ) x = 0`, then `N_B N_B x = N_B x` and so
  `(Ω + 2 - m) N_B x = 0`, `N_B x = 0`, `ι(eₖ) x = ι(eₖ) N_B x = 0` (`top_noF`); induction on `m`, since `ι(eₖ)`
  commutes with `Λ` and the `Xᵢⱼ`.
-/

namespace Corep

section SpKer

lemma endMul {M : Type*} [AddCommGroup M] [Module ℂ M] (S T : Module.End ℂ M) (x : M) : (S * T) x = S (T x) := rfl

/-- **A common kernel vector** of pairwise commuting operators of square zero. -/
theorem exists_common_ker {M : Type*} [AddCommGroup M] [Module ℂ M] (U : Submodule ℂ M) (l : List (Module.End ℂ M))
    (hU : ∀ T ∈ l, ∀ x ∈ U, T x ∈ U) (hsq : ∀ T ∈ l, T * T = 0) (hc : ∀ S ∈ l, ∀ T ∈ l, S * T = T * S)
    {x : M} (hx : x ∈ U) (hx0 : x ≠ 0) : ∃ y ∈ U, y ≠ 0 ∧ ∀ T ∈ l, T y = 0 := by
  induction l with
  | nil => exact ⟨x, hx, hx0, by simp⟩
  | cons T l ih =>
    obtain ⟨y, hy, hy0, hl⟩ := ih (fun S hS => hU S (List.mem_cons_of_mem _ hS))
      (fun S hS => hsq S (List.mem_cons_of_mem _ hS))
      (fun S hS R hR => hc S (List.mem_cons_of_mem _ hS) R (List.mem_cons_of_mem _ hR))
    by_cases hT : T y = 0
    · refine ⟨y, hy, hy0, fun S hS => ?_⟩
      rcases List.mem_cons.mp hS with rfl | hS
      · exact hT
      · exact hl S hS
    · refine ⟨T y, hU T List.mem_cons_self y hy, hT, fun S hS => ?_⟩
      rcases List.mem_cons.mp hS with rfl | hS'
      · rw [← endMul, hsq S List.mem_cons_self]; rfl
      · rw [← endMul, hc S hS T List.mem_cons_self, endMul, hl S hS', map_zero]

/-- Creation `a`, `b` and contraction `α`, `φ` for a Darboux basis, with the anticommutators that are used. -/
structure CarD (R : Type*) [Ring R] (Ω : ℕ) where
  a : Fin Ω → R
  b : Fin Ω → R
  α : Fin Ω → R
  φ : Fin Ω → R
  ba : ∀ i j, b j * a i = -(a i * b j)
  φa : ∀ i j, φ j * a i = -(a i * φ j) - if i = j then 1 else 0
  φb : ∀ i j, φ i * b j = -(b j * φ i)
  αa : ∀ i j, α j * a i = -(a i * α j)
  αφ : ∀ i j, α j * φ i = -(φ i * α j)
  αb : ∀ i j, α j * b i = -(b i * α j) + if i = j then 1 else 0
  αα : ∀ i j, α j * α i = -(α i * α j)

namespace CarD

variable {R : Type*} [Ring R] {Ω : ℕ} (C : CarD R Ω)

/-- The number of `f`. -/
def nb : R := ∑ j, C.b j * C.α j
/-- Minus the number of `e`. -/
def na : R := ∑ i, C.a i * C.φ i
/-- `∑ bᵢ aᵢ`. -/
def p : R := ∑ i, C.b i * C.a i
/-- `∑ φⱼ αⱼ`. -/
def q : R := ∑ j, C.φ j * C.α j

lemma t1_eq (i j : Fin Ω) : (C.b i * C.φ j) * (C.a i * C.α j)
    = -((C.b i * C.a i) * (C.φ j * C.α j)) - if i = j then C.b i * C.α j else 0 := by
  rw [show (C.b i * C.φ j) * (C.a i * C.α j) = C.b i * (C.φ j * C.a i) * C.α j by simp only [mul_assoc], C.φa]
  split_ifs <;> noncomm_ring

lemma t3_eq (i j : Fin Ω) : (C.b j * C.φ i) * (C.a i * C.α j)
    = -((C.a i * C.φ i) * (C.b j * C.α j)) - C.b j * C.α j := by
  rw [show (C.b j * C.φ i) * (C.a i * C.α j) = C.b j * (C.φ i * C.a i) * C.α j by simp only [mul_assoc], C.φa]
  simp only [ite_true]
  have h1 : C.b j * C.φ i = -(C.φ i * C.b j) := by rw [C.φb, neg_neg]
  have hc : C.b j * (C.a i * C.φ i) = C.a i * C.φ i * C.b j := by
    rw [← mul_assoc, C.ba, neg_mul, mul_assoc, h1, mul_neg, neg_neg, mul_assoc]
  calc C.b j * (-(C.a i * C.φ i) - 1) * C.α j = -((C.b j * (C.a i * C.φ i)) * C.α j) - C.b j * C.α j := by
        noncomm_ring
    _ = _ := by rw [hc]; noncomm_ring

/-- **The identity**: `∑ᵢⱼ Yᵢⱼ Xᵢⱼ = -2((Ω + 1) N_B + N_A' N_B + P Q)`. -/
theorem cas : ∑ i, ∑ j, (C.b i * C.φ j + C.b j * C.φ i) * (C.a i * C.α j + C.a j * C.α i)
    = -(2 • ((Ω + 1) • C.nb + C.na * C.nb + C.p * C.q)) := by
  have e1 : ∀ i j, (C.b i * C.φ j + C.b j * C.φ i) * (C.a i * C.α j + C.a j * C.α i)
      = ((C.b i * C.φ j) * (C.a i * C.α j) + (C.b j * C.φ i) * (C.a j * C.α i))
        + ((C.b j * C.φ i) * (C.a i * C.α j) + (C.b i * C.φ j) * (C.a j * C.α i)) := fun i j => by
    noncomm_ring
  simp only [e1, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => (C.b j * C.φ i) * (C.a j * C.α i)),
    Finset.sum_comm (f := fun i j => (C.b i * C.φ j) * (C.a j * C.α i))]
  have s1 : ∑ i, ∑ j, (C.b i * C.φ j) * (C.a i * C.α j) = -(C.p * C.q) - C.nb := by
    simp only [t1_eq, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [p, q, nb, Finset.sum_mul_sum]
  have s3 : ∑ i, ∑ j, (C.b j * C.φ i) * (C.a i * C.α j) = -(C.na * C.nb) - Ω • C.nb := by
    simp only [t3_eq, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
    rw [na, nb, Finset.sum_mul_sum]
  rw [s1, s3, add_nsmul, one_nsmul]
  abel

end CarD

variable {E : Type} [AddCommGroup E] [Module ℂ E] {β : Bil E} (hβ : ∀ u w, β w u = -β u w)

namespace Darboux

variable {Ω : ℕ} (D : Darboux β Ω)
include hβ

/-- The operators of a Darboux basis on `⋀E`. -/
noncomputable def car : CarD (Module.End ℂ (ExteriorAlgebra ℂ E)) Ω where
  a i := LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (D.e i))
  b i := LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (D.f i))
  α i := iw β (D.e i)
  φ i := iw β (D.f i)
  ba i j := LinearMap.ext fun x => by
    change ExteriorAlgebra.ι ℂ (D.f j) * (ExteriorAlgebra.ι ℂ (D.e i) * x)
      = -(ExteriorAlgebra.ι ℂ (D.e i) * (ExteriorAlgebra.ι ℂ (D.f j) * x))
    rw [← mul_assoc, ι_swap, neg_mul, mul_assoc]
  φa i j := LinearMap.ext fun x => by
    change iw β (D.f j) (ExteriorAlgebra.ι ℂ (D.e i) * x)
      = -(ExteriorAlgebra.ι ℂ (D.e i) * iw β (D.f j) x) - (if i = j then (1 : Module.End ℂ _) else 0) x
    rw [iw_ι_mul, D.fe hβ]
    by_cases hij : i = j
    · subst hij; simp; abel
    · simp [hij, Ne.symm hij]
  φb i j := LinearMap.ext fun x => by
    change iw β (D.f i) (ExteriorAlgebra.ι ℂ (D.f j) * x) = -(ExteriorAlgebra.ι ℂ (D.f j) * iw β (D.f i) x)
    rw [iw_ι_mul, D.ff, zero_smul, zero_sub]
  αa i j := LinearMap.ext fun x => by
    change iw β (D.e j) (ExteriorAlgebra.ι ℂ (D.e i) * x) = -(ExteriorAlgebra.ι ℂ (D.e i) * iw β (D.e j) x)
    rw [iw_ι_mul, D.ee, zero_smul, zero_sub]
  αφ i j := LinearMap.ext fun x => CliffordAlgebra.contractLeft_comm _ _ _
  αb i j := LinearMap.ext fun x => by
    change iw β (D.e j) (ExteriorAlgebra.ι ℂ (D.f i) * x)
      = -(ExteriorAlgebra.ι ℂ (D.f i) * iw β (D.e j) x) + (if i = j then (1 : Module.End ℂ _) else 0) x
    rw [iw_ι_mul, D.ef]
    by_cases hij : i = j
    · subst hij; simp; abel
    · simp [hij, Ne.symm hij]
  αα i j := LinearMap.ext fun x => CliffordAlgebra.contractLeft_comm _ _ _

lemma car_X (i j : Fin Ω) : (D.car hβ).a i * (D.car hβ).α j + (D.car hβ).a j * (D.car hβ).α i
    = dpair β (D.e i) (D.e j) := LinearMap.ext fun x => (dpair_apply _ _ x).symm

lemma car_Y (i j : Fin Ω) : (D.car hβ).b i * (D.car hβ).φ j + (D.car hβ).b j * (D.car hβ).φ i
    = dpair β (D.f i) (D.f j) := LinearMap.ext fun x => (dpair_apply _ _ x).symm

omit hβ in
lemma αb_apply (i j : Fin Ω) (y : ExteriorAlgebra ℂ E) :
    iw β (D.e j) (ExteriorAlgebra.ι ℂ (D.f i) * y)
      = -(ExteriorAlgebra.ι ℂ (D.f i) * iw β (D.e j) y) + if i = j then y else 0 := by
  rw [iw_ι_mul, D.ef]
  by_cases hij : i = j
  · subst hij; simp; abel
  · simp [hij, Ne.symm hij]

lemma nb_apply (y : ExteriorAlgebra ℂ E) :
    (D.car hβ).nb y = ∑ j, ExteriorAlgebra.ι ℂ (D.f j) * iw β (D.e j) y := by
  simp [CarD.nb, car, LinearMap.sum_apply]

lemma nb_mem {m : ℕ} {y : ExteriorAlgebra ℂ E} (hy : y ∈ ⋀[ℂ]^m E) : (D.car hβ).nb y ∈ ⋀[ℂ]^m E := by
  rw [nb_apply]
  refine Submodule.sum_mem _ fun j _ => ?_
  rcases m with _ | m
  · rw [(iw_mem (β := β) (D.e j) hy).2 rfl, mul_zero]; exact Submodule.zero_mem _
  · exact ι_mul_mem _ (iw_mem (β := β) (D.e j) hy).1

variable {N : ℕ} (eb : Module.Basis (Fin N) ℂ E) (hN : N = 2 * Ω)

include eb hN in
/-- **`N_B - N_A' = n`** on `n` electrons. -/
lemma num_split {m : ℕ} {y : ExteriorAlgebra ℂ E} (hy : y ∈ ⋀[ℂ]^m E) :
    (D.car hβ).nb y - (D.car hβ).na y = (m : ℂ) • y := by
  have h := numOp_scalar β (D.basisN hβ eb hN) (D.bsN hN) 1
    (fun v => by rw [expand₁ (D.basisN hβ eb hN) (D.bsN hN) (D.hdN hβ eb hN), one_smul]) m ⟨y, hy⟩
  rw [mul_one] at h
  rw [← h, numOp, ← (Darboux.idxN hN).sum_comp, Fintype.sum_sum_type]
  simp only [Darboux.basisN_apply, Darboux.bsN, Function.comp_apply, Equiv.symm_apply_apply, Darboux.vec,
    Darboux.dualv, Sum.elim_inl, Sum.elim_inr, CarD.nb, CarD.na, car, LinearMap.sum_apply,
    endMul, LinearMap.mulLeft_apply]
  have hneg : ∀ i, iw β (-D.f i) y = -iw β (D.f i) y := fun i => by simp [iw]
  simp only [hneg, mul_neg, Finset.sum_neg_distrib]
  abel

include eb hN in
/-- **The top step**: no `f` in a state killed by the raising operators and by two contractions. -/
lemma top_noF {m : ℕ} (hm : m ≤ Ω) {z : ExteriorAlgebra ℂ E} (hz : z ∈ ⋀[ℂ]^m E)
    (hcas : (Ω + 1) • (D.car hβ).nb z + (D.car hβ).na ((D.car hβ).nb z) = 0)
    (hαα : ∀ i k, iw β (D.e i) (iw β (D.e k) z) = 0) (k : Fin Ω) : iw β (D.e k) z = 0 := by
  set w := (D.car hβ).nb z with hw
  have hww : (D.car hβ).nb w = w := by
    rw [nb_apply, hw, nb_apply]
    simp only [map_sum, D.αb_apply, hαα, mul_zero, neg_zero, zero_add, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hna : (D.car hβ).na w = w - (m : ℂ) • w := by
    have := D.num_split hβ eb hN (D.nb_mem hβ hz)
    rw [← hw, hww] at this
    rw [← this]; abel
  rw [hna] at hcas
  have hw0 : w = 0 := by
    have h2 : (((Ω + 2 - m : ℕ) : ℂ)) • w = 0 := by
      rw [← hcas, Nat.cast_sub (by omega), ← Nat.cast_smul_eq_nsmul ℂ (Ω + 1) w]
      push_cast
      module
    exact (smul_eq_zero.mp h2).resolve_left (Nat.cast_ne_zero.mpr (by omega))
  have hk : iw β (D.e k) w = iw β (D.e k) z := by
    rw [hw, nb_apply, map_sum]
    simp only [D.αb_apply, hαα, mul_zero, neg_zero, zero_add, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← hk, hw0, map_zero]

variable (bs : Fin N → E) (hd : ∀ i j, β (bs i) (eb j) = if i = j then 1 else 0)

omit hβ in
/-- The contractions commute with `Λ`. -/
lemma iw_Λp (w : E) (y : ExteriorAlgebra ℂ E) : iw β w (Λp eb bs β y) = Λp eb bs β (iw β w y) := by
  simp only [Λp, map_sum, iw]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [CliffordAlgebra.contractLeft_comm (β w) (β (eb j)), CliffordAlgebra.contractLeft_comm (β w) (β (bs j)),
    map_neg, neg_neg]

omit hβ in
/-- The contraction with `β(eₖ, ·)` commutes with `Xᵢⱼ`. -/
lemma iw_dpair (i j k : Fin Ω) (y : ExteriorAlgebra ℂ E) :
    iw β (D.e k) (dpair β (D.e i) (D.e j) y) = dpair β (D.e i) (D.e j) (iw β (D.e k) y) := by
  simp only [dpair_apply, map_add, iw_ι_mul, D.ee, zero_smul, zero_sub]
  simp only [iw]
  rw [CliffordAlgebra.contractLeft_comm (d := β (D.e k)) (d' := β (D.e j)),
    CliffordAlgebra.contractLeft_comm (d := β (D.e k)) (d' := β (D.e i))]
  simp only [mul_neg, neg_neg]

omit hβ in
lemma two_smul_cancel {x : ExteriorAlgebra ℂ E} (h : (2 : ℕ) • x = 0) : x = 0 := by
  rw [← Nat.cast_smul_eq_nsmul ℂ] at h
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

include hd hN in
/-- `(Ω + 1) N_B z + N_A' N_B z = 0` for a primitive state killed by the raising operators. -/
lemma kerCas {z : ExteriorAlgebra ℂ E} (hΛ : Λp eb bs β z = 0) (hX : ∀ i j, dpair β (D.e i) (D.e j) z = 0) :
    (Ω + 1) • (D.car hβ).nb z + (D.car hβ).na ((D.car hβ).nb z) = 0 := by
  have h := congrArg (· z) (D.car hβ).cas
  simp only [D.car_X hβ, D.car_Y hβ, LinearMap.sum_apply, endMul, hX, map_zero, Finset.sum_const_zero,
    LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.add_apply] at h
  have hq : (D.car hβ).q z = 0 := by
    have hl := Λp_darboux eb bs hβ hd D hN z
    rw [hΛ] at hl
    have hs : ∑ i, iw β (D.e i) (iw β (D.f i) z) = 0 := by
      have h3 := hl.symm
      rw [neg_smul, neg_eq_zero] at h3
      exact two_smul_cancel h3
    simp only [CarD.q, car, LinearMap.sum_apply, endMul]
    rw [← neg_eq_zero, ← Finset.sum_neg_distrib, ← hs]
    exact Finset.sum_congr rfl fun i _ => (CliffordAlgebra.contractLeft_comm _ _ _).symm
  rw [hq, map_zero, add_zero] at h
  have h2 : (2 : ℕ) • ((Ω + 1) • (D.car hβ).nb z + (D.car hβ).na ((D.car hβ).nb z)) = 0 := by
    rw [← neg_eq_zero]; exact h.symm
  exact two_smul_cancel h2

include hd hN in
/-- **No `f` in a primitive state killed by the raising operators**, for `m ≤ Ω`. -/
theorem noF {m : ℕ} (hm : m ≤ Ω) {z : ExteriorAlgebra ℂ E} (hz : z ∈ ⋀[ℂ]^m E) (hΛ : Λp eb bs β z = 0)
    (hX : ∀ i j, dpair β (D.e i) (D.e j) z = 0) (k : Fin Ω) : iw β (D.e k) z = 0 := by
  induction m generalizing z k with
  | zero => exact (iw_mem (β := β) (D.e k) hz).2 rfl
  | succ m ih =>
    refine D.top_noF hβ eb hN hm hz (D.kerCas hβ eb hN bs hd hΛ hX) (fun i k' => ?_) k
    refine ih (by omega) (iw_mem (β := β) (D.e k') hz).1 ?_ (fun i' j' => ?_) i
    · rw [← iw_Λp, hΛ, map_zero]
    · rw [← D.iw_dpair, hX, map_zero]

include hd hN in
/-- `noF` on `P_m`. -/
theorem noF_primS {m : ℕ} (hm : m ≤ Ω) {z : ExteriorAlgebra ℂ E} (hz : z ∈ primS eb bs β m)
    (hX : ∀ i j, dpair β (D.e i) (D.e j) z = 0) (k : Fin Ω) : iw β (D.e k) z = 0 :=
  D.noF hβ eb hN bs hd hm ((mem_primS eb bs).mp hz).1 ((mem_primS eb bs).mp hz).2 hX k

end Darboux

end SpKer

end Corep
