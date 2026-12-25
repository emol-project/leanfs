import LeanFS.NineEdmonds
import LeanFS.SixJZero

/-!
# The 9j with a column of zeros, and Edmonds' sum over all `k`

* `ninej_zero_col` : `{h 0 h; f 0 f; g 0 g} = 1/√([h][f][g])`, from the 6j with a zero (`sixj_zero`).
* `L1_eq` : **hexpr's `L_1` on the last orbital** (`Φ₀ = Ψ₀ = θ₀ = 0`),
  `√([h][Φ₀][g]) {h 0 h; f 0 f; g 0 g} ⟨g̃ h f⟩ = √([g]/[f]) r` with `⟨g̃ h f⟩ = √[g] r`: the start `R̂` of
  `stepU_hat`.
* `IsTri`, `sixjT` : the triangle condition, and the 6j set to zero when one of its four triangles fails (the
  convention of the standard 6j; Racah's formula `sixj` alone need not vanish there).
* `ninejStd` : Edmonds' formula with the sum over all `k ≤ d + h` and `sixjT`; `ninej_eq_std` : **`ninej` (the sum over
  the couplings of `k`) is `ninejStd`** when the rows and columns of the 9j are triangles.
-/

open Finset

namespace RacahGeneral

open Su2Corep Su2Coupling

/-! ### A column of zeros -/

/-- The coupling `f ⊗ 0 → f`. -/
def labF0 (f : ℕ) : Lab f 0 f := ⟨⟨0, by omega⟩, by simp [chan]⟩

/-- The coupling `0 ⊗ f → f`. -/
def lab0F (f : ℕ) : Lab 0 f f := ⟨⟨0, by omega⟩, by simp [chan]⟩

lemma sqrt_three' (h f g : ℕ) :
    √(((h + 1) * (f + 1) : ℕ) : ℝ) * √(((f + 1) * (0 + 1) : ℕ) : ℝ) * √(((g + 1) * (f + 1) : ℕ) : ℝ) =
      ((f + 1 : ℕ) : ℝ) * √(((h + 1) * (f + 1) * (g + 1) : ℕ) : ℝ) := by
  rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← Real.sqrt_mul (by positivity),
    show ((((h + 1) * (f + 1) : ℕ) : ℝ) * (((f + 1) * (0 + 1) : ℕ) : ℝ)) * (((g + 1) * (f + 1) : ℕ) : ℝ) =
      ((f + 1 : ℕ) : ℝ) ^ 2 * (((h + 1) * (f + 1) * (g + 1) : ℕ) : ℝ) by push_cast; ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]

/-- **The 9j with a column of zeros**: `{h 0 h; f 0 f; g 0 g} = 1/√([h][f][g])`. -/
theorem ninej_zero_col {h f g : ℕ} (p : Lab h f g) :
    ninej h 0 h f 0 f g 0 g = 1 / √(((h + 1) * (f + 1) * (g + 1) : ℕ) : ℝ) := by
  obtain ⟨p1, p2, p3⟩ := chan_eq p
  rw [ninej, Corep.sum_channel f _ fun i hi => absurd (by obtain ⟨_, h2, h3⟩ := chan_eq i.2; omega) hi,
    Fintype.sum_eq_single (labF0 f) fun q hq => absurd (sysSU2.uniq q _) hq]
  dsimp only
  rw [Fintype.sum_eq_single p fun q hq => absurd (sysSU2.uniq q p) hq,
    Fintype.sum_eq_single (lab0F f) fun q hq => absurd (sysSU2.uniq q _) hq,
    sixj_zero (u := p.1) (v := h - p.1) (w := f - p.1) (by omega) (by omega) (by omega),
    sixj_zero (u := 0) (v := f) (w := 0) (by omega) (by omega) (by omega),
    sixj_zero (u := f - p.1) (v := h - p.1) (w := p.1) (by omega) (by omega) (by omega)]
  have hs : (-1 : ℝ) ^ f * (-1) ^ ((p.1 : ℕ) + (h - p.1) + (f - p.1)) * (-1) ^ (0 + f + 0) *
      (-1) ^ (f - p.1 + (h - p.1) + p.1) = 1 := by
    rw [← pow_add, ← pow_add, ← pow_add,
      show f + ((p.1 : ℕ) + (h - p.1) + (f - p.1)) + (0 + f + 0) + (f - p.1 + (h - p.1) + p.1) =
        2 * (f + h + f - p.1) by omega, pow_mul]
    norm_num
  have h3 := sqrt_three' h f g
  have hq : 0 < √(((h + 1) * (f + 1) * (g + 1) : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have ha : 0 < √(((h + 1) * (f + 1) : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hb : 0 < √(((f + 1) * (0 + 1) : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hc : 0 < √(((g + 1) * (f + 1) : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hf : (0 : ℝ) < ((f + 1 : ℕ) : ℝ) := by positivity
  calc _ = ((-1 : ℝ) ^ f * (-1) ^ ((p.1 : ℕ) + (h - p.1) + (f - p.1)) * (-1) ^ (0 + f + 0) *
        (-1) ^ (f - p.1 + (h - p.1) + p.1)) * ((f + 1 : ℕ) : ℝ) / (√(((h + 1) * (f + 1) : ℕ) : ℝ) *
          √(((f + 1) * (0 + 1) : ℕ) : ℝ) * √(((g + 1) * (f + 1) : ℕ) : ℝ)) := by ring
    _ = _ := by
      rw [hs, h3]
      field_simp

/-- **hexpr's `L_1` on the last orbital**: with `Φ₀ = Ψ₀ = θ₀ = 0`, `θ₁ = h`, `Φ₁ = f`, `Ψ₁ = g`,
`√([θ₁][Φ₀][Ψ₁]) {h 0 h; f 0 f; g 0 g} ⟨g̃ h f⟩ = √([g]/[f]) r` (`⟨g̃ h f⟩ = √[g] r`), the `R̂` of `stepU_hat`. -/
theorem L1_eq {h f g : ℕ} (p : Lab h f g) (r : ℝ) :
    √(((h + 1) * (0 + 1) * (g + 1) : ℕ) : ℝ) * ninej h 0 h f 0 f g 0 g * (√((g + 1 : ℕ) : ℝ) * r) =
      √(((g + 1 : ℕ) : ℝ) / ((f + 1 : ℕ) : ℝ)) * r := by
  have key : √(((h + 1) * (0 + 1) * (g + 1) : ℕ) : ℝ) * (1 / √(((h + 1) * (f + 1) * (g + 1) : ℕ) : ℝ)) *
      √((g + 1 : ℕ) : ℝ) = √(((g + 1 : ℕ) : ℝ) / ((f + 1 : ℕ) : ℝ)) := by
    have hq : 0 < √(((h + 1) * (f + 1) * (g + 1) : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    refine (pow_left_inj₀ (by positivity) (Real.sqrt_nonneg _) two_ne_zero).mp ?_
    rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _),
      Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (by positivity)]
    push_cast
    field_simp
  rw [ninej_zero_col p, ← key]
  ring

/-! ### Edmonds' sum over all `k` -/

/-- The triangle condition of three doubled angular momenta. -/
def IsTri (x y z : ℕ) : Prop := (x + y + z) % 2 = 0 ∧ x ≤ y + z ∧ y ≤ x + z ∧ z ≤ x + y

instance (x y z : ℕ) : Decidable (IsTri x y z) := by unfold IsTri; infer_instance

lemma isTri_of_lab {x y z : ℕ} (p : Lab x y z) : IsTri x y z := by
  obtain ⟨h1, h2, h3⟩ := chan_eq p
  unfold IsTri
  omega

/-- The coupling of a triangle. -/
def labOfIsTri {x y z : ℕ} (h : IsTri x y z) : Lab x y z :=
  ⟨⟨(x + y - z) / 2, by unfold IsTri at h; omega⟩, by unfold IsTri at h; simp only [chan]; omega⟩

lemma sum_lab_ite {x y z : ℕ} (c : ℝ) : ∑ _p : Lab x y z, c = if IsTri x y z then c else 0 := by
  split_ifs with h
  · exact Fintype.sum_eq_single (labOfIsTri h) fun q hq => absurd (sysSU2.uniq q _) hq
  · have : IsEmpty (Lab x y z) := ⟨fun p => h (isTri_of_lab p)⟩
    simp

/-- A sum over the couplings `d ⊗ h → k` is a sum over the `k ≤ d + h` of the triangle. -/
lemma sum_sigma_lab (d h : ℕ) (G : ℕ → ℝ) :
    ∑ bk : Σ k, Lab d h k, G bk.1 = ∑ k ∈ range (d + h + 1), if IsTri d h k then G k else 0 := by
  calc ∑ bk : Σ k, Lab d h k, G bk.1 = ∑ q, G (chan d h q) :=
        Fintype.sum_equiv (Equiv.sigmaFiberEquiv (chan d h)) _ _ fun x => by
          obtain ⟨k, q, hq⟩ := x
          subst hq
          rfl
    _ = ∑ k ∈ univ.image (chan d h), G k := (Finset.sum_image fun x _ y _ hxy => chan_inj d h hxy).symm
    _ = _ := by
      rw [← Finset.sum_filter]
      congr 1
      ext k
      simp only [mem_image, mem_univ, true_and, mem_filter, mem_range]
      constructor
      · rintro ⟨q, rfl⟩
        have := q.2
        simp only [chan, IsTri]
        omega
      · rintro ⟨-, ht⟩
        exact ⟨(labOfIsTri ht).1, (labOfIsTri ht).2⟩

/-- **The 6j with the triangle conditions**: zero unless all four triangles hold. -/
noncomputable def sixjT (a b c d e f : ℕ) : ℝ :=
  if IsTri a b c ∧ IsTri a e f ∧ IsTri d b f ∧ IsTri d e c then sixj a b c d e f else 0

/-- **Edmonds' 9j with the sum over all `k`**: `Σ_k (-1)^(2k) [k] {a b c; f i k} {d e f; b k h} {g h i; k a d}`
(the terms with `k > d + h` vanish by the triangle `(d h k)`). -/
noncomputable def ninejStd (a b c d e f g h i : ℕ) : ℝ :=
  ∑ k ∈ range (d + h + 1),
    (-1) ^ k * ((k + 1 : ℕ) : ℝ) * sixjT a b c f i k * sixjT d e f b k h * sixjT g h i k a d

/-- **`ninej` is Edmonds' 9j** with the sum over all `k`, when the rows and the columns of the 9j are triangles. -/
theorem ninej_eq_std {a b c d e f g h i : ℕ} (h₁ : IsTri a b c) (h₂ : IsTri d e f) (h₃ : IsTri g h i)
    (h₄ : IsTri a d g) (h₅ : IsTri b e h) (h₆ : IsTri c f i) :
    ninej a b c d e f g h i = ninejStd a b c d e f g h i := by
  let G : ℕ → ℝ := fun k => if IsTri a k i then (if IsTri b f k then (-1) ^ k * ((k + 1 : ℕ) : ℝ) *
    sixj a b c f i k * sixj d e f b k h * sixj g h i k a d else 0) else 0
  have hsum : ∀ bk : Σ k, Lab d h k, ∑ _m : Lab a bk.1 i, ∑ _p : Lab b f bk.1, (-1) ^ bk.1 * ((bk.1 + 1 : ℕ) : ℝ) *
      sixj a b c f i bk.1 * sixj d e f b bk.1 h * sixj g h i bk.1 a d = G bk.1 := fun bk => by
    simp only [G, sum_lab_ite]
  rw [ninej, Finset.sum_congr rfl fun bk _ => hsum bk, sum_sigma_lab, ninejStd]
  refine Finset.sum_congr rfl fun k _ => ?_
  have t : ∀ {x y z : ℕ}, IsTri x y z →
      IsTri x z y ∧ IsTri y x z ∧ IsTri y z x ∧ IsTri z x y ∧ IsTri z y x := fun h => by
    unfold IsTri at *
    omega
  have z1 : ¬IsTri a k i → sixjT a b c f i k = 0 := fun hn => ite_eq_right fun hh => hn (t hh.2.1).1
  have z2 : ¬IsTri d h k → sixjT d e f b k h = 0 := fun hn => ite_eq_right fun hh => hn (t hh.2.1).1
  have z3 : ¬IsTri b f k → sixjT a b c f i k = 0 := fun hn => ite_eq_right fun hh => hn (t hh.2.2.1).2.1
  by_cases hd : IsTri d h k
  · by_cases ha : IsTri a k i
    · by_cases hb : IsTri b f k
      · simp only [G]
        rw [ite_eq_left hd, ite_eq_left ha, ite_eq_left hb, sixjT, sixjT, sixjT,
          ite_eq_left ⟨h₁, (t ha).1, (t hb).2.1, (t h₆).2.2.1⟩, ite_eq_left ⟨h₂, (t hd).1, h₅, (t hb).1⟩, ite_eq_left ⟨h₃, (t h₄).2.2.2.1, (t hd).2.2.2.2, (t ha).2.1⟩]
      · simp only [G]
        rw [ite_eq_left hd, ite_eq_left ha, ite_eq_right hb, z3 hb]
        ring
    · simp only [G]
      rw [ite_eq_left hd, ite_eq_right ha, z1 ha]
      ring
  · rw [ite_eq_right hd, z2 hd]
    ring

end RacahGeneral
