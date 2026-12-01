import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Tactic

/-!
# Frobenius: a finite-dimensional real division algebra has dimension 1, 2 or 4

Used for corepresentations: the self-intertwiners of an irreducible corepresentation.
Proof: take `i` with `i² = -1`; elements that commute with `i` are `ℝ + ℝ i`; elements that
anticommute with `i` are `j (ℝ + ℝ i)` for one fixed `j`.
-/

namespace Frobenius

variable {D : Type*} [DivisionRing D] [Algebra ℝ D] [FiniteDimensional ℝ D]

/-- A real number in `D`. -/
local notation "r(" a ")" => algebraMap ℝ D a

/-- Every element satisfies a real quadratic equation. -/
lemma quadratic (x : D) : ∃ b c : ℝ, x * x + r(b) * x + r(c) = 0 := by
  have hi : IsIntegral ℝ x := Algebra.IsIntegral.isIntegral x
  have hirr := minpoly.irreducible hi
  have hm := minpoly.monic hi
  have hd := hirr.degree_le_two
  have hn : (minpoly ℝ x).natDegree ≤ 2 := Polynomial.natDegree_le_of_degree_le hd
  have h0 := minpoly.aeval ℝ x
  have hpos : 0 < (minpoly ℝ x).natDegree := minpoly.natDegree_pos hi
  rw [Polynomial.aeval_eq_sum_range] at h0
  have hlc : (minpoly ℝ x).coeff (minpoly ℝ x).natDegree = 1 := hm.coeff_natDegree
  rcases (show (minpoly ℝ x).natDegree = 1 ∨ (minpoly ℝ x).natDegree = 2 by omega) with h | h
  · rw [h] at h0 hlc
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, hlc,
      one_smul] at h0
    refine ⟨(minpoly ℝ x).coeff 0, 0, ?_⟩
    have e : r((minpoly ℝ x).coeff 0) + x = 0 := by
      rw [Algebra.algebraMap_eq_smul_one]; exact h0
    rw [(algebraMap ℝ D).map_zero, add_zero, ← add_mul, add_comm x, e, zero_mul]
  · rw [h] at h0 hlc
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, hlc,
      one_smul, pow_two] at h0
    refine ⟨(minpoly ℝ x).coeff 1, (minpoly ℝ x).coeff 0, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      ← h0]
    abel

/-- Completing the square: `(2x + b)² = d` with `d` real. -/
lemma square (x : D) : ∃ b d : ℝ, (2 * x + r(b)) * (2 * x + r(b)) = r(d) := by
  obtain ⟨b, c, h⟩ := quadratic x
  refine ⟨b, b * b - 4 * c, ?_⟩
  have hb : x * r(b) = r(b) * x := (Algebra.commutes b x).symm
  have e : (2 * x + r(b)) * (2 * x + r(b)) = 4 * (x * x + r(b) * x) + r(b) * r(b) := by
    have : (2 * x + r(b)) * (2 * x + r(b))
        = 2 * (x * 2) * x + 2 * (x * r(b)) + r(b) * 2 * x + r(b) * r(b) := by noncomm_ring
    rw [this, hb]
    noncomm_ring
  have h' : x * x + r(b) * x = -r(c) := eq_neg_of_add_eq_zero_left h
  rw [e, h', map_sub, map_mul, map_mul, map_ofNat]
  noncomm_ring

omit [FiniteDimensional ℝ D] in
lemma two_ne : (2 : D) ≠ 0 := by
  have : r(2) ≠ 0 := by
    rw [Ne, map_eq_zero]; norm_num
  rwa [map_ofNat] at this

omit [FiniteDimensional ℝ D] in
/-- From `2x + b = z` with `z = p + q i`, `x` is of the same form. -/
lemma solve {i x z : D} {b p q : ℝ} (hz : 2 * x + r(b) = z) (hpq : z = r(p) + r(q) * i) :
    x = r((p - b) / 2) + r(q / 2) * i := by
  have h2 : (2 : D) = r(2) := by rw [map_ofNat]
  have e : 2 * x = r(p - b) + r(q) * i := by
    rw [eq_sub_of_add_eq (hz.trans hpq), map_sub]; abel
  apply mul_left_cancel₀ (two_ne (D := D))
  rw [e, mul_add, ← mul_assoc, h2, ← map_mul, ← map_mul]
  congr 2 <;> ring_nf

omit [Algebra ℝ D] [FiniteDimensional ℝ D] in
lemma dsq {z w : D} (hc : w * z = z * w) : (z - w) * (z + w) = z * z - w * w := by
  rw [sub_mul, mul_add, mul_add, hc]; abel

/-- Elements that commute with `i` are `p + q i`. -/
lemma commuting {i : D} (hi : i * i = -1) {x : D} (hx : x * i = i * x) :
    ∃ p q : ℝ, x = r(p) + r(q) * i := by
  obtain ⟨b, d, h⟩ := square x
  set z := 2 * x + r(b) with hz
  have hzi : z * i = i * z := by
    have hbi : r(b) * i = i * r(b) := Algebra.commutes b i
    rw [hz, add_mul, mul_add, hbi, mul_assoc, hx, ← mul_assoc, ← mul_assoc]
    congr 2
    exact (Commute.ofNat_left 2 i).eq
  rcases le_or_gt 0 d with hd | hd
  · -- z = ± √d
    set s := Real.sqrt d with hs
    have hss : s * s = d := Real.mul_self_sqrt hd
    have hf : (z - r(s)) * (z + r(s)) = 0 := by
      have hc : r(s) * z = z * r(s) := Algebra.commutes s z
      rw [dsq hc, h, ← map_mul, hss, sub_self]
    rcases mul_eq_zero.mp hf with h1 | h1
    · exact ⟨_, _, solve hz.symm (p := s) (q := 0) (by rw [sub_eq_zero.mp h1]; simp)⟩
    · exact ⟨_, _, solve hz.symm (p := -s) (q := 0) (by rw [eq_neg_of_add_eq_zero_left h1]; simp)⟩
  · set s := Real.sqrt (-d) with hs
    have hss : s * s = -d := Real.mul_self_sqrt (by linarith)
    have hsi : (r(s) * i) * (r(s) * i) = r(d) := by
      have hc : i * r(s) = r(s) * i := (Algebra.commutes s i).symm
      calc (r(s) * i) * (r(s) * i) = r(s) * (i * r(s)) * i := by noncomm_ring
        _ = (r(s) * r(s)) * (i * i) := by rw [hc]; noncomm_ring
        _ = r(d) := by rw [← map_mul, hss, hi, map_neg]; noncomm_ring
    have hcz : (r(s) * i) * z = z * (r(s) * i) := by
      rw [mul_assoc, ← hzi, ← mul_assoc, Algebra.commutes s z, mul_assoc]
    have hf : (z - r(s) * i) * (z + r(s) * i) = 0 := by
      rw [dsq hcz, h, hsi, sub_self]
    rcases mul_eq_zero.mp hf with h1 | h1
    · exact ⟨_, _, solve hz.symm (p := 0) (q := s) (by rw [sub_eq_zero.mp h1]; simp)⟩
    · exact ⟨_, _, solve hz.symm (p := 0) (q := -s)
        (by rw [eq_neg_of_add_eq_zero_left h1]; simp)⟩

/-- Either everything is real, or there is `i` with `i² = -1`. -/
lemma real_or_i : (∀ x : D, ∃ p : ℝ, x = r(p)) ∨ ∃ i : D, i * i = -1 := by
  by_cases hall : ∀ x : D, ∃ p : ℝ, x = r(p)
  · exact Or.inl hall
  right
  push Not at hall
  obtain ⟨x, hx⟩ := hall
  obtain ⟨b, d, h⟩ := square x
  set z := 2 * x + r(b) with hz
  have hd : d < 0 := by
    by_contra hd
    rw [not_lt] at hd
    set s := Real.sqrt d with hs
    have hss : s * s = d := Real.mul_self_sqrt hd
    have hf : (z - r(s)) * (z + r(s)) = 0 := by
      have hc : r(s) * z = z * r(s) := Algebra.commutes s z
      rw [dsq hc, h, ← map_mul, hss, sub_self]
    rcases mul_eq_zero.mp hf with h1 | h1
    · have := solve hz.symm (i := 0) (p := s) (q := 0) (by rw [sub_eq_zero.mp h1]; simp)
      exact hx _ (this.trans (by rw [mul_zero, add_zero]))
    · have := solve hz.symm (i := 0) (p := -s) (q := 0)
        (by rw [eq_neg_of_add_eq_zero_left h1]; simp)
      exact hx _ (this.trans (by rw [mul_zero, add_zero]))
  set s := Real.sqrt (-d) with hs
  have hss : s * s = -d := Real.mul_self_sqrt (by linarith)
  have hs0 : s ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  refine ⟨r(s⁻¹) * z, ?_⟩
  have hc : z * r(s⁻¹) = r(s⁻¹) * z := (Algebra.commutes _ z).symm
  calc (r(s⁻¹) * z) * (r(s⁻¹) * z) = r(s⁻¹) * (z * r(s⁻¹)) * z := by noncomm_ring
    _ = (r(s⁻¹) * r(s⁻¹)) * (z * z) := by rw [hc]; noncomm_ring
    _ = r(s⁻¹ * s⁻¹ * d) := by rw [h, ← map_mul, ← map_mul]
    _ = -1 := by
      have : s⁻¹ * s⁻¹ * d = -1 := by
        rw [show d = -(s * s) by linarith]; field_simp
      rw [this, map_neg, map_one]

omit [FiniteDimensional ℝ D] in
/-- `p + q i = 0` only for `p = q = 0`. -/
lemma indep {i : D} (hi : i * i = -1) {p q : ℝ} (h : r(p) + r(q) * i = 0) : p = 0 ∧ q = 0 := by
  have e : r(p * p + q * q) = 0 := by
    have hc : i * r(q) = r(q) * i := (Algebra.commutes q i).symm
    have hc2 : i * r(p) = r(p) * i := (Algebra.commutes p i).symm
    have : (r(p) - r(q) * i) * (r(p) + r(q) * i) = r(p * p + q * q) := by
      have a : (r(p) - r(q) * i) * (r(p) + r(q) * i)
          = r(p) * r(p) + r(p) * r(q) * i - r(q) * (i * r(p)) - r(q) * (i * r(q)) * i := by
        noncomm_ring
      have b : r(q) * r(p) = r(p) * r(q) := Algebra.commutes q _
      rw [a, hc, hc2, ← mul_assoc, b, ← mul_assoc, mul_assoc (r(q) * r(q)), hi, map_add, map_mul,
        map_mul]
      noncomm_ring
    rw [← this, h, mul_zero]
  rw [map_eq_zero] at e
  constructor <;> nlinarith [mul_self_nonneg p, mul_self_nonneg q]

/-- **Frobenius.** -/
theorem finrank_eq : Module.finrank ℝ D = 1 ∨ Module.finrank ℝ D = 2 ∨ Module.finrank ℝ D = 4 := by
  rcases real_or_i (D := D) with hall | ⟨i, hi⟩
  · left
    rw [finrank_eq_one_iff']
    refine ⟨1, one_ne_zero, fun x => ?_⟩
    obtain ⟨p, rfl⟩ := hall x
    exact ⟨p, (Algebra.algebraMap_eq_smul_one p).symm⟩
  right
  -- splitting into commuting and anticommuting parts
  have split : ∀ x : D, ∃ u v : D, u * i = i * u ∧ v * i = -(i * v) ∧ x = u + v := by
    intro x
    have ha : ∀ y : D, i * (i * y) = -y := fun y => by rw [← mul_assoc, hi, neg_one_mul]
    have hb : ∀ y : D, y * i * i = -y := fun y => by rw [mul_assoc, hi, mul_neg_one]
    refine ⟨r(1/2) * (x - i * x * i), r(1/2) * (x + i * x * i), ?_, ?_, ?_⟩
    · have hc : i * r(1/2) = r(1/2) * i := (Algebra.commutes _ i).symm
      have h1 : (x - i * x * i) * i = i * (x - i * x * i) := by
        have : i * (i * x * i) = -(x * i) := by rw [mul_assoc i x i, ha]
        rw [sub_mul, mul_sub, hb, this]; abel
      rw [mul_assoc, h1, ← mul_assoc, ← mul_assoc, hc]
    · have hc : i * r(1/2) = r(1/2) * i := (Algebra.commutes _ i).symm
      have h1 : (x + i * x * i) * i = -(i * (x + i * x * i)) := by
        have : i * (i * x * i) = -(x * i) := by rw [mul_assoc i x i, ha]
        rw [add_mul, mul_add, hb, this]; abel
      rw [mul_assoc, h1, mul_neg, ← mul_assoc, ← hc, mul_assoc i]
    · have : r(1/2) * (x - i * x * i) + r(1/2) * (x + i * x * i) = (r(1/2) + r(1/2)) * x := by
        noncomm_ring
      rw [this, ← map_add]
      norm_num
  by_cases hj : ∀ v : D, v * i = -(i * v) → v = 0
  · left
    let f : (Fin 2 → ℝ) →ₗ[ℝ] D :=
      { toFun := fun c => r(c 0) + r(c 1) * i
        map_add' := fun a b => by simp only [Pi.add_apply, map_add]; noncomm_ring
        map_smul' := fun a b => by
          simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, Algebra.smul_def]
          noncomm_ring }
    have hf : Function.Bijective f := by
      constructor
      · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        intro c hc
        obtain ⟨h0, h1⟩ := indep hi hc
        ext k; fin_cases k
        · exact h0
        · exact h1
      · intro x
        obtain ⟨u, v, hu, hv, rfl⟩ := split x
        obtain ⟨p, q, hpq⟩ := commuting hi hu
        refine ⟨![p, q], ?_⟩
        rw [hj v hv, add_zero, hpq]
        rfl
    rw [← (LinearEquiv.ofBijective f hf).finrank_eq]; simp
  · right
    push Not at hj
    obtain ⟨j, hj, hj0⟩ := hj
    let f : (Fin 4 → ℝ) →ₗ[ℝ] D :=
      { toFun := fun c => (r(c 0) + r(c 1) * i) + j * (r(c 2) + r(c 3) * i)
        map_add' := fun a b => by simp only [Pi.add_apply, map_add]; noncomm_ring
        map_smul' := fun a b => by
          have hc : j * r(a) = r(a) * j := (Algebra.commutes _ j).symm
          simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, Algebra.smul_def]
          have : j * (r(a) * r(b 2) + r(a) * r(b 3) * i)
              = (j * r(a)) * (r(b 2) + r(b 3) * i) := by noncomm_ring
          rw [this, hc]
          noncomm_ring }
    have hcomm : ∀ p q : ℝ, (r(p) + r(q) * i) * i = i * (r(p) + r(q) * i) := by
      intro p q
      rw [add_mul, mul_add, Algebra.commutes p i, mul_assoc, ← mul_assoc i, ← Algebra.commutes q i,
        mul_assoc]
    have hf : Function.Bijective f := by
      constructor
      · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        intro c hc
        set u := r(c 0) + r(c 1) * i with hu
        set w := r(c 2) + r(c 3) * i with hw
        have hc' : u + j * w = 0 := hc
        have hui : u * i = i * u := hcomm _ _
        have hwi : w * i = i * w := hcomm _ _
        -- conjugation with i
        have h2 : u - j * w = 0 := by
          have e : (u + j * w) * i = i * (u - j * w) := by
            rw [add_mul, mul_sub, hui, mul_assoc, hwi, ← mul_assoc, hj]; noncomm_ring
          rw [hc', zero_mul] at e
          have hi0 : i ≠ 0 := by rintro rfl; simp at hi
          exact (mul_eq_zero.mp e.symm).resolve_left hi0
        have hu0 : u = 0 := by
          have : 2 * u = 0 := by
            have : 2 * u = (u + j * w) + (u - j * w) := by noncomm_ring
            rw [this, hc', h2, add_zero]
          exact (mul_eq_zero.mp this).resolve_left two_ne
        have hw0 : w = 0 := by
          rw [hu0, zero_add] at hc'
          exact (mul_eq_zero.mp hc').resolve_left hj0
        obtain ⟨a0, a1⟩ := indep hi hu0
        obtain ⟨a2, a3⟩ := indep hi hw0
        ext k; fin_cases k
        · exact a0
        · exact a1
        · exact a2
        · exact a3
      · intro x
        obtain ⟨u, v, hu, hv, rfl⟩ := split x
        obtain ⟨p, q, hpq⟩ := commuting hi hu
        have hvj : (j⁻¹ * v) * i = i * (j⁻¹ * v) := by
          apply mul_left_cancel₀ hj0
          have e1 : j * (j⁻¹ * v * i) = v * i := by
            rw [mul_assoc, mul_inv_cancel_left₀ hj0]
          have e2 : j * (i * (j⁻¹ * v)) = -(i * v) := by
            rw [← mul_assoc, hj, neg_mul, mul_assoc, mul_inv_cancel_left₀ hj0]
          rw [e1, e2, hv]
        obtain ⟨p', q', hpq'⟩ := commuting hi hvj
        refine ⟨![p, q, p', q'], ?_⟩
        have hv' : v = j * (r(p') + r(q') * i) := by
          rw [← hpq', mul_inv_cancel_left₀ hj0]
        rw [hpq, hv']
        rfl
    rw [← (LinearEquiv.ofBijective f hf).finrank_eq]; simp

end Frobenius
