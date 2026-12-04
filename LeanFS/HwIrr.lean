import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Data.Fintype.Order
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Irreducibility by highest weight (stage 248, step C4c-13)

The method of stages 240–247 (an operator `H` with simple eigenvalues on a spanning family) fails as soon as
weights have multiplicities. Here the standard highest-weight argument is put in a form that needs only finitely
many checkable facts on a spanning family `w₀, …, w_n` with integer heights `h`:

* **`ker_of_rows`**: if for each `k ≠ 0` some raising operator `E_(rj k)` and a linear form `row k` satisfy
  `row k (E_(rj k) w_t) = rd_k [k = t]` (`rd_k ≠ 0`), then a vector of `span(w)` killed by all `E_j` is a multiple
  of `w₀`; **`li_of_rows`**: with `w₀ ≠ 0` the `w_t` are independent.
* **`hw_irr`**: if moreover each `E_j w_t` lies in the span of the `w_s` of larger height, and each `w_k` (`k ≠ 0`)
  is in the span of `F_j w_s` with `s < k`, then a nonzero subspace of `span(w)` stable under all `E_j` and `F_j`
  is `span(w)`: a nonzero `x` is raised (the height filtration ends) until all `E_j` kill it, which gives `w₀`,
  and the `F_j` give the rest.
-/

namespace G2Phi

open Submodule

section HW

variable {M : Type*} [AddCommGroup M] [Module ℚ M]

/-- **The common kernel of the raising operators is the line of `w₀`** (from the rows). -/
theorem ker_of_rows {n r : ℕ} (w : Fin (n + 1) → M) (E : Fin r → M →ₗ[ℚ] M) (row : Fin (n + 1) → M →ₗ[ℚ] ℚ)
    (rj : Fin (n + 1) → Fin r) (rd : Fin (n + 1) → ℚ)
    (hrow : ∀ k, k ≠ 0 → ∀ t, row k (E (rj k) (w t)) = if k = t then rd k else 0)
    (hrd : ∀ k, k ≠ 0 → rd k ≠ 0) {u : M} (hu : u ∈ span ℚ (Set.range w)) (hE : ∀ j, E j u = 0) :
    ∃ c : ℚ, u = c • w 0 := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hu
  have ha : ∀ k, k ≠ 0 → a k = 0 := fun k hk => by
    have h0 := congrArg (row k) (hE (rj k))
    simp only [map_sum, map_smul, hrow k hk, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, map_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_right (hrd k hk)
  refine ⟨a 0, ?_⟩
  rw [Finset.sum_eq_single 0 (fun k _ hk => by rw [ha k hk, zero_smul]) (fun h => absurd (Finset.mem_univ _) h)]

/-- **The spanning family is independent** (from the rows and `w₀ ≠ 0`). -/
theorem li_of_rows {n r : ℕ} (w : Fin (n + 1) → M) (E : Fin r → M →ₗ[ℚ] M) (row : Fin (n + 1) → M →ₗ[ℚ] ℚ)
    (rj : Fin (n + 1) → Fin r) (rd : Fin (n + 1) → ℚ)
    (hrow : ∀ k, k ≠ 0 → ∀ t, row k (E (rj k) (w t)) = if k = t then rd k else 0)
    (hrd : ∀ k, k ≠ 0 → rd k ≠ 0) (h0 : w 0 ≠ 0) : LinearIndependent ℚ w := by
  rw [Fintype.linearIndependent_iff]
  intro a hs
  have ha : ∀ k, k ≠ 0 → a k = 0 := fun k hk => by
    have e := congrArg (fun x => row k (E (rj k) x)) hs
    simp only [map_sum, map_smul, hrow k hk, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, map_zero] at e
    exact (mul_eq_zero.mp e).resolve_right (hrd k hk)
  have e0 : a 0 • w 0 = 0 := by
    rw [← hs, Finset.sum_eq_single 0 (fun k _ hk => by rw [ha k hk, zero_smul])
      (fun h => absurd (Finset.mem_univ _) h)]
  intro k
  by_cases hk : k = 0
  · subst hk
    exact (smul_eq_zero.mp e0).resolve_right h0
  · exact ha k hk

/-- **Irreducibility by highest weight.** -/
theorem hw_irr {n r q : ℕ} (w : Fin (n + 1) → M) (h : Fin (n + 1) → ℤ) (E : Fin r → M →ₗ[ℚ] M)
    (Fo : Fin q → M →ₗ[ℚ] M)
    (hE : ∀ j t, E j (w t) ∈ span ℚ (w '' {s | h t < h s}))
    (hker : ∀ u ∈ span ℚ (Set.range w), (∀ j, E j u = 0) → ∃ c : ℚ, u = c • w 0)
    (hgen : ∀ k, k ≠ 0 → w k ∈ span ℚ ((fun p : Fin q × Fin (n + 1) => Fo p.1 (w p.2)) '' {p | p.2 < k}))
    {S : Submodule ℚ M} (hS : S ≤ span ℚ (Set.range w)) (hSE : ∀ j, ∀ x ∈ S, E j x ∈ S)
    (hSF : ∀ j, ∀ x ∈ S, Fo j x ∈ S) (hne : S ≠ ⊥) : S = span ℚ (Set.range w) := by
  -- the height filtration
  let Fil : ℤ → Submodule ℚ M := fun m => span ℚ (w '' {s | m ≤ h s})
  have hFil_le : ∀ m, Fil m ≤ span ℚ (Set.range w) := fun m =>
    span_mono (Set.image_subset_iff.mpr fun s _ => ⟨s, rfl⟩)
  have hFilE : ∀ j m, ∀ x ∈ Fil m, E j x ∈ Fil (m + 1) := by
    intro j m x hx
    have hle : Submodule.map (E j) (Fil m) ≤ Fil (m + 1) := by
      rw [Submodule.map_span, span_le]
      rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      refine span_mono ?_ (hE j t)
      rintro _ ⟨s, hs, rfl⟩
      exact ⟨s, by simp only [Set.mem_ofPred_eq] at ht hs ⊢; omega, rfl⟩
    exact hle ⟨x, hx, rfl⟩
  obtain ⟨B, hB⟩ := Finite.exists_le h
  obtain ⟨L, hL⟩ := Finite.exists_ge h
  have hFil_top : Fil L = span ℚ (Set.range w) := by
    have e : w '' {s | L ≤ h s} = Set.range w := by
      ext x
      exact ⟨fun ⟨s, _, e⟩ => ⟨s, e⟩, fun ⟨s, e⟩ => ⟨s, hL s, e⟩⟩
    show span ℚ _ = _
    rw [e]
  have hFil_bot : ∀ m, B < m → Fil m = ⊥ := fun m hm => by
    have : w '' {s | m ≤ h s} = ∅ := by
      ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro s hs _
      have := hB s
      omega
    simp only [Fil, this, span_empty]
  -- raising reaches w₀
  have key : ∀ d : ℕ, ∀ m : ℤ, B + 1 - m = d → ∀ x ∈ S, x ∈ Fil m → x ≠ 0 → w 0 ∈ S := by
    intro d
    induction d with
    | zero =>
      intro m hm x _ hxF hx0
      rw [hFil_bot m (by omega), mem_bot] at hxF
      exact absurd hxF hx0
    | succ d ih =>
      intro m hm x hxS hxF hx0
      by_cases hall : ∀ j, E j x = 0
      · obtain ⟨c, hc⟩ := hker x (hFil_le m hxF) hall
        have hc0 : c ≠ 0 := by
          rintro rfl
          rw [zero_smul] at hc
          exact hx0 hc
        have : w 0 = c⁻¹ • x := by rw [hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
        rw [this]
        exact S.smul_mem _ hxS
      · push Not at hall
        obtain ⟨j, hj⟩ := hall
        exact ih (m + 1) (by omega) _ (hSE j x hxS) (hFilE j m x hxF) hj
  obtain ⟨x, hxS, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hw0 : w 0 ∈ S := key (B + 1 - L).toNat L (by have := hL 0; have := hB 0; omega) x hxS
    (by rw [hFil_top]; exact hS hxS) hx0
  -- lowering gives the rest
  have hall : ∀ n0 : ℕ, ∀ k : Fin (n + 1), k.val = n0 → w k ∈ S := by
    intro n0
    induction n0 using Nat.strong_induction_on with
    | _ n0 ih =>
      intro k hk
      by_cases hk0 : k = 0
      · rw [hk0]
        exact hw0
      refine (span_le.mpr ?_) (hgen k hk0)
      rintro _ ⟨⟨j, s⟩, hs, rfl⟩
      have hs' : s.val < n0 := by rw [← hk]; exact hs
      exact hSF j _ (ih s.val hs' s rfl)
  exact le_antisymm hS (span_le.mpr (Set.range_subset_iff.mpr fun k => hall _ k rfl))

end HW

end G2Phi
