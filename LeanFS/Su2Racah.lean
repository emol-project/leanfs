import LeanFS.Su2Coupling2
import LeanFS.Su2Coupling

/-!
# Racah's formula is the coupling of SU(2), for all spins

`v k = binom(n,k) x^(n-k) y^k` is the basis of `Sl2Rep`. The main result `emb_racah`:
`emb v_q = (N! p! / (n₁! n₂!)) ∑ racahV (a, b) v_a ⊗ v_b` for all `n₁ n₂ p q`, where `racahV` is
Racah's formula (Phys. Rev. 62, 438 (1942), Eq. (16)) in the unnormalized basis.
-/

open MvPolynomial TensorProduct

namespace Su2Corep

open Su2Coupling (racahSum racahV)

/-! ### Racah's sum with binomial coefficients -/

/-- The same sum, with integers. -/
def Z (n₁ n₂ p a b : ℕ) : ℤ := ∑ z ∈ Finset.range (p + 1),
  if z ≤ a ∧ p ≤ b + z then
    (-1) ^ z * (p.choose z * (n₁ - p).choose (a - z) * (n₂ - p).choose (b + z - p) : ℕ) else 0

/-- `1 / (k! (n-k)!) = binom(n,k) / n!`. -/
lemma choose_div {n k l : ℕ} (h : k + l = n) :
    (1 : ℚ) / (k.factorial * l.factorial) = n.choose k / n.factorial := by
  subst h
  rw [Nat.cast_add_choose]
  field_simp

theorem racahSum_eq {n₁ n₂ p a b : ℕ} (h₁ : p ≤ n₁) (h₂ : p ≤ n₂) :
    racahSum n₁ n₂ p a b
      = Z n₁ n₂ p a b / (p.factorial * (n₁ - p).factorial * (n₂ - p).factorial : ℕ) := by
  rw [racahSum, Z, Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hz' : z ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hz)
  by_cases hg : z ≤ a ∧ p ≤ b + z
  · rw [ite_eq_left hg]
    by_cases hf : z + b ≤ n₂ ∧ p + a ≤ n₁ + z
    · rw [ite_eq_left ⟨hg.1, hf.1, hf.2, hg.2⟩]
      have e1 := choose_div (n := p) (k := z) (l := p - z) (by omega)
      have e2 := choose_div (n := n₁ - p) (k := a - z) (l := n₁ + z - p - a) (by omega)
      have e3 := choose_div (n := n₂ - p) (k := b + z - p) (l := n₂ - b - z) (by omega)
      push_cast
      calc _ = (-1 : ℚ) ^ z * (1 / (z.factorial * (p - z).factorial)) *
            (1 / ((a - z).factorial * (n₁ + z - p - a).factorial)) *
            (1 / ((b + z - p).factorial * (n₂ - b - z).factorial)) := by field_simp
        _ = _ := by rw [e1, e2, e3]; field_simp
    · rw [ite_eq_right (fun h => hf ⟨h.2.1, h.2.2.1⟩)]
      have : (n₁ - p).choose (a - z) = 0 ∨ (n₂ - p).choose (b + z - p) = 0 := by
        rcases not_and_or.mp hf with h | h
        · exact Or.inr (Nat.choose_eq_zero_of_lt (by omega))
        · exact Or.inl (Nat.choose_eq_zero_of_lt (by omega))
      rcases this with h | h <;> simp [h]
  · rw [ite_eq_right hg, ite_eq_right (fun h => hg ⟨h.1, h.2.2.2⟩)]
    simp

/-- The identity of multinomial coefficients used below. -/
lemma multinom (i r s w : ℕ) :
    (i + r + s + w).choose (i + r) * ((s + w).choose s * (i + r).choose i)
      = (i + r + s + w).choose (i + s) * ((i + s).choose i * (r + w).choose r) := by
  have key : ((i + r + s + w).choose (i + r) * ((s + w).choose s * (i + r).choose i) : ℚ)
      = (i + r + s + w).choose (i + s) * ((i + s).choose i * (r + w).choose r) := by
    rw [show i + r + s + w = (i + r) + (s + w) by ring, Nat.cast_add_choose, Nat.cast_add_choose,
      Nat.cast_add_choose, show (i + r) + (s + w) = (i + s) + (r + w) by ring,
      Nat.cast_add_choose, Nat.cast_add_choose, Nat.cast_add_choose]
    field_simp
  exact_mod_cast key

/-! ### Coefficients -/

/-- The exponent of `x^α y^β`. -/
noncomputable def ex (α β : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 α + Finsupp.single 1 β

lemma xy_eq (α β : ℕ) : (X 0 ^ α * X 1 ^ β : P) = monomial (ex α β) 1 := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]; rfl

lemma coeff_xy (α β α' β' : ℕ) :
    (X 0 ^ α * X 1 ^ β : P).coeff (ex α' β') = if α = α' ∧ β = β' then 1 else 0 := by
  rw [xy_eq, coeff_monomial]
  have : ex α β = ex α' β' ↔ α = α' ∧ β = β' := by
    constructor
    · intro h
      exact ⟨by simpa [ex] using DFunLike.congr_fun h 0, by simpa [ex] using DFunLike.congr_fun h 1⟩
    · rintro ⟨rfl, rfl⟩; rfl
  simp only [this]

/-- The coefficient of `x^(n₁-a) y^a ⊗ x^(n₂-b) y^b`. -/
noncomputable def cf (n₁ n₂ a b : ℕ) : PP →ₗ[ℂ] ℂ := LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map
  (lcoeff ℂ (ex (n₁ - a) a)) (lcoeff ℂ (ex (n₂ - b) b))

lemma cf_tmul (n₁ n₂ a b : ℕ) (u v : P) :
    cf n₁ n₂ a b (u ⊗ₜ v) = u.coeff (ex (n₁ - a) a) * v.coeff (ex (n₂ - b) b) := rfl

/-- The inclusion of `V n₁ ⊗ V n₂`. -/
noncomputable def incl₂ (n₁ n₂ : ℕ) : V n₁ ⊗[ℂ] V n₂ →ₗ[ℂ] PP :=
  TensorProduct.map (V n₁).subtype (V n₂).subtype

/-- Taking the part of degree `(n₁, n₂)` does not change these coefficients. -/
lemma cf_part₂ {n₁ n₂ a b : ℕ} (ha : a ≤ n₁) (hb : b ≤ n₂) (t : PP) :
    cf n₁ n₂ a b (incl₂ n₁ n₂ (part₂ n₁ n₂ t)) = cf n₁ n₂ a b t := by
  have hd : ∀ {n k : ℕ}, k ≤ n → (ex (n - k) k).degree = n := fun {n k} h => by
    rw [ex, map_add, Finsupp.degree_single, Finsupp.degree_single]; omega
  induction t using TensorProduct.inductionOn with
  | tmul u v =>
    change (homogeneousComponent n₁ u).coeff _ * (homogeneousComponent n₂ v).coeff _ = _
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent, ite_eq_left (hd ha),
      ite_eq_left (hd hb)]
    rfl
  | add s t hs ht => simp only [map_add, hs, ht]

/-- One term of the expansion. -/
lemma term (p z k M i q : ℕ) :
    ((-(X 1 ⊗ₜ X 0 : PP)) ^ z * (X 0 ⊗ₜ X 1 : PP) ^ (p - z)) *
      ((X 0 ⊗ₜ (1 : P)) ^ k * ((1 : P) ⊗ₜ X 0) ^ (M - k)) *
        ((X 1 ⊗ₜ (1 : P)) ^ i * ((1 : P) ⊗ₜ X 1) ^ (q - i))
      = (-1 : ℂ) ^ z • ((X 0 ^ (p - z + k) * X 1 ^ (z + i)) ⊗ₜ
          (X 0 ^ (z + (M - k)) * X 1 ^ (p - z + (q - i)))) := by
  have hneg : (-(X 1 ⊗ₜ X 0 : PP)) ^ z = (-1 : ℂ) ^ z • (X 1 ⊗ₜ X 0 : PP) ^ z := by
    rw [← neg_one_smul ℂ (X 1 ⊗ₜ X 0 : PP), smul_pow]
  rw [hneg, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc]
  congr 1
  simp only [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_mul_tmul, one_pow, one_mul,
    mul_one]
  congr 1 <;> ring

/-- The value of `cf` on one term. -/
lemma cf_term {n₁ n₂ p q a b : ℕ} (z k i M : ℕ) :
    cf n₁ n₂ a b ((-1 : ℂ) ^ z • ((X 0 ^ (p - z + k) * X 1 ^ (z + i)) ⊗ₜ
      (X 0 ^ (z + (M - k)) * X 1 ^ (p - z + (q - i)))))
      = if (p - z + k = n₁ - a ∧ z + i = a) ∧ z + (M - k) = n₂ - b ∧ p - z + (q - i) = b
        then (-1) ^ z else 0 := by
  rw [map_smul, cf_tmul, coeff_xy, coeff_xy]
  by_cases h : p - z + k = n₁ - a ∧ z + i = a <;>
    by_cases h' : z + (M - k) = n₂ - b ∧ p - z + (q - i) = b <;> simp [h, h']

/-- The summand for `z`. -/
lemma sum_z {n₁ n₂ p q a b z : ℕ} (h₁ : p ≤ n₁) (h₂ : p ≤ n₂) (hq : q ≤ n₁ + n₂ - 2 * p)
    (ha : a ≤ n₁) (hb : b ≤ n₂) (hz : z ≤ p) :
    ((n₁ + n₂ - 2 * p).choose q : ℂ) *
      ∑ k ∈ Finset.range (n₁ + n₂ - 2 * p - q + 1), ∑ i ∈ Finset.range (q + 1),
      ((p.choose z * (n₁ + n₂ - 2 * p - q).choose k * q.choose i : ℕ) : ℂ) *
        (if (p - z + k = n₁ - a ∧ z + i = a) ∧ z + (n₁ + n₂ - 2 * p - q - k) = n₂ - b ∧
          p - z + (q - i) = b then (-1) ^ z else 0)
      = if a + b = p + q then ((n₁ + n₂ - 2 * p).choose (n₁ - p) : ℂ) *
          (if z ≤ a ∧ p ≤ b + z then (-1) ^ z * ((p.choose z * (n₁ - p).choose (a - z) *
            (n₂ - p).choose (b + z - p) : ℕ) : ℂ) else 0) else 0 := by
  by_cases hG : a + b = p + q ∧ z ≤ a ∧ p ≤ b + z ∧ p + a ≤ n₁ + z ∧ z + b ≤ n₂
  · obtain ⟨g0, g1, g2, g3, g4⟩ := hG
    rw [Finset.sum_eq_single (n₁ + z - p - a), Finset.sum_eq_single (a - z)]
    · rw [ite_eq_left (by omega), ite_eq_left g0, ite_eq_left ⟨g1, g2⟩]
      have hm := multinom (a - z) (b + z - p) (n₁ + z - p - a) (n₂ - b - z)
      rw [show a - z + (b + z - p) + (n₁ + z - p - a) + (n₂ - b - z) = n₁ + n₂ - 2 * p by omega,
        show a - z + (b + z - p) = q by omega,
        show n₁ + z - p - a + (n₂ - b - z) = n₁ + n₂ - 2 * p - q by omega,
        show a - z + (n₁ + z - p - a) = n₁ - p by omega,
        show b + z - p + (n₂ - b - z) = n₂ - p by omega] at hm
      have hm' : ((n₁ + n₂ - 2 * p).choose q * ((n₁ + n₂ - 2 * p - q).choose (n₁ + z - p - a) *
          q.choose (a - z)) : ℂ) = (n₁ + n₂ - 2 * p).choose (n₁ - p) *
            ((n₁ - p).choose (a - z) * (n₂ - p).choose (b + z - p)) := by exact_mod_cast hm
      push_cast
      linear_combination ((p.choose z : ℂ) * (-1) ^ z) * hm'
    · intro i _ hi
      rw [ite_eq_right (by omega), mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · intro k _ hk
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [ite_eq_right (by omega), mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [Finset.sum_eq_zero, mul_zero]
    · split_ifs with h0 h1
      · have : (n₁ - p).choose (a - z) = 0 ∨ (n₂ - p).choose (b + z - p) = 0 := by
          rcases lt_or_ge (n₁ + z) (p + a) with h | h
          · exact Or.inl (Nat.choose_eq_zero_of_lt (by omega))
          · exact Or.inr (Nat.choose_eq_zero_of_lt (by omega))
        rcases this with h | h <;> simp [h]
      · simp
      · rfl
    · intro k hk
      refine Finset.sum_eq_zero fun i hi => ?_
      have := Finset.mem_range.mp hk
      have := Finset.mem_range.mp hi
      rw [ite_eq_right (by omega), mul_zero]

/-- **The coefficients of `del^p · coproduct`** are Racah's sums. -/
theorem cf_main {n₁ n₂ p q a b : ℕ} (h₁ : p ≤ n₁) (h₂ : p ≤ n₂) (hq : q ≤ n₁ + n₂ - 2 * p)
    (ha : a ≤ n₁) (hb : b ≤ n₂) : ((n₁ + n₂ - 2 * p).choose q : ℂ) *
      cf n₁ n₂ a b (del ^ p * cop (X 0 ^ (n₁ + n₂ - 2 * p - q) * X 1 ^ q))
      = if a + b = p + q then ((n₁ + n₂ - 2 * p).choose (n₁ - p) : ℂ) * (Z n₁ n₂ p a b : ℂ)
        else 0 := by
  have e : del ^ p * cop (X 0 ^ (n₁ + n₂ - 2 * p - q) * X 1 ^ q)
      = ∑ z ∈ Finset.range (p + 1), ∑ k ∈ Finset.range (n₁ + n₂ - 2 * p - q + 1),
        ∑ i ∈ Finset.range (q + 1),
          ((p.choose z * (n₁ + n₂ - 2 * p - q).choose k * q.choose i : ℕ) : ℂ) •
            ((-1 : ℂ) ^ z • ((X 0 ^ (p - z + k) * X 1 ^ (z + i)) ⊗ₜ
              (X 0 ^ (z + (n₁ + n₂ - 2 * p - q - k)) * X 1 ^ (p - z + (q - i))) : PP)) := by
    rw [del, sub_eq_neg_add, map_mul, map_pow, map_pow, cop_X, cop_X, add_pow, add_pow, add_pow,
      ← mul_assoc, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    rw [← term, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
    push_cast
    ring
  rw [e, map_sum, Finset.mul_sum]
  have hz : ∀ z ∈ Finset.range (p + 1), _ := fun z hz =>
    sum_z h₁ h₂ hq ha hb (Nat.lt_succ_iff.mp (Finset.mem_range.mp hz))
  simp only [map_sum, map_smul (cf n₁ n₂ a b) ((_ : ℕ) : ℂ), cf_term, smul_eq_mul]
  rw [Finset.sum_congr rfl hz]
  split_ifs with h
  · rw [← Finset.mul_sum, Z]
    push_cast
    rfl
  · exact Finset.sum_const_zero

/-! ### The theorem -/

/-- The basis of `Sl2Rep`. -/
noncomputable def vk (n : ℕ) (k : Fin (n + 1)) : V n := (n.choose k : ℂ) • mono n k

lemma mono_expand {n : ℕ} (u : V n) : u = ∑ a : Fin (n + 1), u.1.coeff (ex (n - a) a) • mono n a := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (mono_span n u)
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  have h : (lcoeff ℂ (ex (n - a) a)) (∑ k, c k • mono n k : V n).1 = c a := by
    rw [AddSubmonoidClass.coe_finsetSum, map_sum, Finset.sum_eq_single a]
    · change c a * (X 0 ^ (n - a) * X 1 ^ (a : ℕ) : P).coeff (ex (n - a) a) = c a
      rw [coeff_xy, ite_eq_left ⟨rfl, rfl⟩, mul_one]
    · intro k _ hk
      change c k * (X 0 ^ (n - k) * X 1 ^ (k : ℕ) : P).coeff (ex (n - a) a) = 0
      rw [coeff_xy, ite_eq_right (fun q => hk (Fin.ext q.2)), mul_zero]
    · simp
  exact h.symm

/-- A vector of `V n₁ ⊗ V n₂` is determined by the coefficients `cf`. -/
lemma expand₂ {n₁ n₂ : ℕ} (w : V n₁ ⊗[ℂ] V n₂) : w = ∑ a : Fin (n₁ + 1), ∑ b : Fin (n₂ + 1),
    cf n₁ n₂ a b (incl₂ n₁ n₂ w) • (mono n₁ a ⊗ₜ[ℂ] mono n₂ b) := by
  induction w using TensorProduct.inductionOn with
  | tmul u v =>
    conv_lhs => rw [mono_expand u, mono_expand v, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [TensorProduct.smul_tmul_smul]; rfl
  | add s t hs ht =>
    conv_lhs => rw [hs, ht]
    simp only [map_add, add_smul, Finset.sum_add_distrib]

/-- The factors of the two sides. -/
lemma factors {n₁ n₂ p a b : ℕ} (h₁ : p ≤ n₁) (h₂ : p ≤ n₂) (ha : a ≤ n₁) (hb : b ≤ n₂) (z : ℚ) :
    ((n₁ + n₂ - 2 * p).choose (n₁ - p) : ℚ) * z
      = ((n₁ + n₂ - 2 * p).factorial * p.factorial) / (n₁.factorial * n₂.factorial) *
        (((a.factorial * (n₁ - a).factorial * b.factorial * (n₂ - b).factorial : ℕ) : ℚ) *
          (z / (p.factorial * (n₁ - p).factorial * (n₂ - p).factorial : ℕ)) *
            (n₁.choose a * n₂.choose b)) := by
  rw [Nat.cast_choose ℚ ha, Nat.cast_choose ℚ hb,
    Nat.cast_choose ℚ (show n₁ - p ≤ n₁ + n₂ - 2 * p by omega),
    show n₁ + n₂ - 2 * p - (n₁ - p) = n₂ - p by omega]
  push_cast
  field_simp

lemma cf_emb {n₁ n₂ a b : ℕ} (ha : a ≤ n₁) (hb : b ≤ n₂) (p N : ℕ) (k : Fin (N + 1)) :
    cf n₁ n₂ a b (incl₂ n₁ n₂ (emb n₁ n₂ p N (vk N k)))
      = (N.choose k : ℂ) * cf n₁ n₂ a b (del ^ p * cop (X 0 ^ (N - k) * X 1 ^ (k : ℕ))) := by
  rw [vk, map_smul, map_smul, map_smul, smul_eq_mul]
  congr 1
  exact cf_part₂ ha hb _

/-- **Racah's formula is the coupling of SU(2), for all spins.** -/
theorem emb_racah {n₁ n₂ p : ℕ} (h₁ : p ≤ n₁) (h₂ : p ≤ n₂) (q : Fin (n₁ + n₂ - 2 * p + 1)) :
    emb n₁ n₂ p (n₁ + n₂ - 2 * p) (vk _ q)
      = (((n₁ + n₂ - 2 * p).factorial * p.factorial : ℂ) / (n₁.factorial * n₂.factorial)) •
        ∑ a : Fin (n₁ + 1), ∑ b : Fin (n₂ + 1),
          (racahV n₁ n₂ p q (a, b) : ℂ) • (vk n₁ a ⊗ₜ[ℂ] vk n₂ b) := by
  have hm := fun (a : Fin (n₁ + 1)) (b : Fin (n₂ + 1)) =>
    cf_main h₁ h₂ (q := q) (a := a) (b := b) (by omega) (by omega) (by omega)
  have hN : ∀ a b : ℕ, a ≤ n₁ → b ≤ n₂ → _ := fun a b ha hb => cf_emb ha hb p (n₁ + n₂ - 2 * p) q
  rw [expand₂ (emb n₁ n₂ p (n₁ + n₂ - 2 * p) (vk _ q)), Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have ha : (a : ℕ) ≤ n₁ := by omega
  have hb : (b : ℕ) ≤ n₂ := by omega
  rw [hN a b ha hb, hm a b, vk, vk, TensorProduct.smul_tmul_smul, smul_smul, smul_smul]
  congr 1
  by_cases hab : (a : ℕ) + b = p + q
  · have hr : racahV n₁ n₂ p q (a, b) = ((((a : ℕ).factorial * (n₁ - a).factorial *
        (b : ℕ).factorial * (n₂ - b).factorial : ℕ) : ℚ) * (Z n₁ n₂ p a b /
          (p.factorial * (n₁ - p).factorial * (n₂ - p).factorial : ℕ))) := by
      rw [← racahSum_eq h₁ h₂]; exact ite_eq_left hab
    have hC := congrArg (fun r : ℚ => (r : ℂ)) (factors h₁ h₂ ha hb (Z n₁ n₂ p a b))
    rw [ite_eq_left hab, hr]
    simp only [Rat.cast_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_intCast] at hC ⊢
    exact hC.trans (mul_assoc _ _ _).symm
  · have hr : racahV n₁ n₂ p q (a, b) = 0 := ite_eq_right hab
    rw [ite_eq_right hab, hr, Rat.cast_zero, mul_zero, zero_mul]

end Su2Corep
