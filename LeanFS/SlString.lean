import LeanFS.SoDec
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Irreducible `sl₂`-strings, `V₇` and the parts of `g₂`, `so(7)` (stage 236, step C4c-1)

**`string_irr`**: let `v₀, …, v_N` be vectors with `H v_k = h_k v_k` (`h` injective), `F v_k = v_{k+1}` and
`E v_{k+1} = c_k v_k` (`c_k ≠ 0`). Then a subspace `W ⊆ span(v)` stable under `E`, `F`, `H` is `0` or `span(v)`
(a nonzero `w ∈ W` gives some `v_k ∈ W` by applying `H - h_k` to shorten its support, `exists_mem_of_ne`; then `F`
and `E` give all `v_j`). No linear independence is needed.

Applications in the basis of `G2Phi`:
* **`V7_irr`**: `V₇ = ℚ⁷` is an irreducible `so(3)`-module (`l = 3`), hence irreducible for `g₂` and `so(7, B)`
  (`V7_irr_g2`, `V7_irr_soB`);
* **`V1_irr`**, **`V3_irr`**, **`V5_irr`**: the parts `V₁ = so(3)`, `V₃`, `V₅` of `so(B) = V₁ ⊕ V₃ ⊕ V₅` are
  irreducible under `ad so(3)` (strings `L₊, -2L_z, -2L₋`; `Z_k`; `Y_k`).
-/

namespace G2Phi

open Submodule Matrix

section String

variable {M : Type*} [AddCommGroup M] [Module ℚ M]

/-- **A nonzero subspace of `span(v)` stable under `H` contains some `v_k`.** -/
theorem exists_mem_of_ne {N : ℕ} {H : M →ₗ[ℚ] M} {v : Fin (N + 1) → M} {h : Fin (N + 1) → ℚ}
    (hinj : Function.Injective h) (hv : ∀ k, H (v k) = h k • v k)
    {W : Submodule ℚ M} (hW : W ≤ span ℚ (Set.range v)) (hH : ∀ x ∈ W, H x ∈ W) (hne : W ≠ ⊥) :
    ∃ k, v k ∈ W := by
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp (hW hw)
  suffices key : ∀ n (a : Fin (N + 1) → ℚ), (Finset.univ.filter (fun k => a k ≠ 0)).card = n →
      ∑ k, a k • v k ∈ W → a ≠ 0 → ∃ k, v k ∈ W from
    key _ a rfl hw (fun h0 => hw0 (by simp [h0]))
  intro n
  induction n with
  | zero =>
    intro a ha _ ha0
    exfalso
    apply ha0
    funext k
    by_contra hk
    have : k ∈ Finset.univ.filter (fun k => a k ≠ 0) := by simpa using hk
    rw [Finset.card_eq_zero.mp ha] at this
    simp at this
  | succ n ih =>
    intro a ha hmem ha0
    obtain ⟨k1, hk1⟩ : ∃ k1, a k1 ≠ 0 := by
      by_contra hc
      push Not at hc
      exact ha0 (funext hc)
    by_cases hone : ∀ k, k ≠ k1 → a k = 0
    · refine ⟨k1, ?_⟩
      have hs : ∑ k, a k • v k = a k1 • v k1 :=
        Finset.sum_eq_single k1 (fun k _ hk => by rw [hone k hk, zero_smul]) (by simp)
      rw [hs] at hmem
      have := W.smul_mem (a k1)⁻¹ hmem
      rwa [smul_smul, inv_mul_cancel₀ hk1, one_smul] at this
    · push Not at hone
      obtain ⟨k2, hk21, hk2⟩ := hone
      set a' : Fin (N + 1) → ℚ := fun k => (h k - h k1) * a k with ha'
      have hmem' : ∑ k, a' k • v k ∈ W := by
        have e : ∑ k, a' k • v k = H (∑ k, a k • v k) - h k1 • ∑ k, a k • v k := by
          simp only [map_sum, map_smul, hv, Finset.smul_sum, smul_smul, ← Finset.sum_sub_distrib, ha']
          exact Finset.sum_congr rfl fun k _ => by rw [← sub_smul, mul_comm (a k), sub_mul]
        rw [e]
        exact W.sub_mem (hH _ hmem) (W.smul_mem _ hmem)
      have hcard : (Finset.univ.filter (fun k => a' k ≠ 0)).card = n := by
        have : Finset.univ.filter (fun k => a' k ≠ 0) = (Finset.univ.filter (fun k => a k ≠ 0)).erase k1 := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ha', ne_eq, mul_eq_zero,
            sub_eq_zero, not_or]
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨fun e => h1 (by rw [e]), h2⟩
          · rintro ⟨h1, h2⟩
            exact ⟨fun e => h1 (hinj e), h2⟩
        rw [this, Finset.card_erase_of_mem (by simp [hk1]), ha]
        rfl
      have ha'0 : a' ≠ 0 := fun h0 => by
        have := congrFun h0 k2
        simp only [ha', Pi.zero_apply, mul_eq_zero, sub_eq_zero] at this
        rcases this with e | e
        · exact hk21 (hinj e)
        · exact hk2 e
      exact ih a' hcard hmem' ha'0

/-- **An `sl₂`-string spans an irreducible module.** -/
theorem string_irr {N : ℕ} {E F H : M →ₗ[ℚ] M} {v : Fin (N + 1) → M} {h : Fin (N + 1) → ℚ}
    (hinj : Function.Injective h) (hv : ∀ k, H (v k) = h k • v k)
    (fv : ∀ k : Fin N, F (v k.castSucc) = v k.succ) {c : Fin N → ℚ} (hc : ∀ k, c k ≠ 0)
    (ev : ∀ k : Fin N, E (v k.succ) = c k • v k.castSucc)
    {W : Submodule ℚ M} (hW : W ≤ span ℚ (Set.range v)) (hE : ∀ x ∈ W, E x ∈ W) (hF : ∀ x ∈ W, F x ∈ W)
    (hH : ∀ x ∈ W, H x ∈ W) (hne : W ≠ ⊥) : W = span ℚ (Set.range v) := by
  refine le_antisymm hW ?_
  obtain ⟨k, hk⟩ := exists_mem_of_ne hinj hv hW hH hne
  have up : ∀ m : ℕ, ∀ hm : k.val + m ≤ N, v ⟨k.val + m, by omega⟩ ∈ W := by
    intro m
    induction m with
    | zero => intro _; simpa using hk
    | succ m ih =>
      intro hm
      have h1 := hF _ (ih (by omega))
      have h2 := fv ⟨k.val + m, by omega⟩
      have e1 : v (Fin.castSucc ⟨k.val + m, by omega⟩) = v ⟨k.val + m, by omega⟩ := rfl
      rw [e1] at h2
      rw [h2] at h1
      exact h1
  have down : ∀ m : ℕ, ∀ hm : m ≤ k.val, v ⟨k.val - m, by omega⟩ ∈ W := by
    intro m
    induction m with
    | zero => intro _; simpa using hk
    | succ m ih =>
      intro hm
      have h1 := hE _ (ih (by omega))
      have h2 := ev ⟨k.val - (m + 1), by omega⟩
      have e1 : (⟨k.val - (m + 1), by omega⟩ : Fin N).succ = ⟨k.val - m, by omega⟩ := Fin.ext (by simp; omega)
      rw [e1] at h2
      rw [h2] at h1
      have := W.smul_mem (c ⟨k.val - (m + 1), by omega⟩)⁻¹ h1
      rw [smul_smul, inv_mul_cancel₀ (hc _), one_smul] at this
      exact this
  rw [Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  rcases le_total k j with hkj | hjk
  · have := up (j.val - k.val) (by omega)
    rwa [show (⟨k.val + (j.val - k.val), by omega⟩ : Fin (N + 1)) = j from Fin.ext (by simp; omega)] at this
  · have := down (k.val - j.val) (by omega)
    rwa [show (⟨k.val - (k.val - j.val), by omega⟩ : Fin (N + 1)) = j from Fin.ext (by simp; omega)] at this

end String

/-! ### `V₇` -/

theorem Lz_col : ∀ k i : Fin 7, Lz i k = if i = k then 3 - (k : ℤ) else 0 := by decide +kernel
theorem Lm_col : ∀ (k : Fin 6) (i : Fin 7), Lm i k.castSucc = if i = k.succ then 1 else 0 := by decide +kernel
theorem Lp_col : ∀ (k : Fin 6) (i : Fin 7), Lp i k.succ =
    if i = k.castSucc then ((k : ℤ) + 1) * (6 - k) else 0 := by decide +kernel

lemma mulVec_single (X : Matrix (Fin 7) (Fin 7) ℤ) (k : Fin 7) :
    q X *ᵥ Pi.single k (1 : ℚ) = fun i => (X i k : ℚ) := by
  funext i
  simp [Matrix.mulVec, dotProduct, Pi.single_apply, q]

/-- **`V₇` is an irreducible `so(3)`-module** (`l = 3`). -/
theorem V7_irr {W : Submodule ℚ (Fin 7 → ℚ)} (hp : ∀ x ∈ W, q Lp *ᵥ x ∈ W) (hm : ∀ x ∈ W, q Lm *ᵥ x ∈ W)
    (hz : ∀ x ∈ W, q Lz *ᵥ x ∈ W) : W = ⊥ ∨ W = ⊤ := by
  by_cases hne : W = ⊥
  · exact Or.inl hne
  right
  have hspan : span ℚ (Set.range fun k : Fin 7 => Pi.single k (1 : ℚ)) = ⊤ := by
    have := (Pi.basisFun ℚ (Fin 7)).span_eq
    rwa [show ⇑(Pi.basisFun ℚ (Fin 7)) = fun k : Fin 7 => Pi.single k (1 : ℚ) from
      funext fun k => Pi.basisFun_apply ℚ (Fin 7) k] at this
  rw [← hspan]
  refine string_irr (N := 6) (E := (q Lp).mulVecLin) (F := (q Lm).mulVecLin) (H := (q Lz).mulVecLin)
    (h := fun k => 3 - (k : ℚ)) (c := fun k => ((k : ℚ) + 1) * (6 - k)) ?_ ?_ ?_ ?_ ?_ (by rw [hspan]; exact le_top)
    hp hm hz hne
  · intro a b e
    simp only [sub_right_inj, Nat.cast_inj] at e
    exact Fin.ext e
  · intro k
    simp only [Matrix.mulVecLin_apply, mulVec_single, Lz_col]
    funext i
    simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    split_ifs <;> simp_all
  · intro k
    simp only [Matrix.mulVecLin_apply, mulVec_single, Lm_col]
    funext i
    simp only [Pi.single_apply]
    split_ifs <;> simp
  · intro k
    have : (k : ℚ) < 6 := by exact_mod_cast k.isLt
    positivity
  · intro k
    simp only [Matrix.mulVecLin_apply, mulVec_single, Lp_col]
    funext i
    simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    split_ifs <;> push_cast <;> simp

/-- **`V₇` is irreducible for `g₂`.** -/
theorem V7_irr_g2 {W : Submodule ℚ (Fin 7 → ℚ)} (hW : ∀ X ∈ g2, ∀ x ∈ W, X *ᵥ x ∈ W) : W = ⊥ ∨ W = ⊤ :=
  V7_irr (hW _ (bQ_mem (Sum.inl 0))) (hW _ (bQ_mem (Sum.inl 1))) (hW _ (bQ_mem (Sum.inl 2)))

/-- **`V₇` is irreducible for `so(7, B)`.** -/
theorem V7_irr_soB {W : Submodule ℚ (Fin 7 → ℚ)} (hW : ∀ X ∈ soB, ∀ x ∈ W, X *ᵥ x ∈ W) : W = ⊥ ∨ W = ⊤ :=
  V7_irr_g2 fun X hX => hW X (g2_le_soB hX)

/-! ### The parts of `so(B)` under `ad so(3)` -/

lemma adQ_q (A X : Matrix (Fin 7) (Fin 7) ℤ) : adQ (q A) (q X) = q (adZ A X) := by
  rw [adQ, brQ_apply, q_adZ]

/-- A subspace of `gl(7)` stable under `ad L₊`, `ad L₋`, `ad L_z`. -/
def AdStable (W : Submodule ℚ M7) : Prop :=
  ∀ x ∈ W, adQ (q Lp) x ∈ W ∧ adQ (q Lm) x ∈ W ∧ adQ (q Lz) x ∈ W

lemma h_inj (N : ℕ) (a : ℚ) : Function.Injective fun k : Fin (N + 1) => a - (k : ℚ) := by
  intro x y e
  simp only [sub_right_inj, Nat.cast_inj] at e
  exact Fin.ext e

/-- **`V₅` is irreducible under `ad so(3)`** (`l = 5`). -/
theorem V5_irr {W : Submodule ℚ M7} (hW : W ≤ V5) (hs : AdStable W) : W = ⊥ ∨ W = V5 := by
  by_cases hne : W = ⊥
  · exact Or.inl hne
  right
  refine string_irr (N := 10) (E := adQ (q Lp)) (F := adQ (q Lm)) (H := adQ (q Lz)) (v := fun k => q (Yv k))
    (h := fun k => 5 - (k : ℚ)) (c := fun k => ((k : ℚ) + 1) * (10 - k)) (h_inj 10 5) ?_ ?_ ?_ ?_ hW
    (fun x hx => (hs x hx).1) (fun x hx => (hs x hx).2.1) (fun x hx => (hs x hx).2.2) hne
  · intro k
    rw [adQ_q, Y_z, q_smul]
    push_cast
    rfl
  · intro k
    rw [adQ_q, Y_low]
  · intro k
    have : (k : ℚ) < 10 := by exact_mod_cast k.isLt
    positivity
  · intro k
    rw [adQ_q, Y_up, q_smul]
    push_cast
    rfl

/-- **`V₃` is irreducible under `ad so(3)`** (`l = 3`). -/
theorem V3_irr {W : Submodule ℚ M7} (hW : W ≤ V3) (hs : AdStable W) : W = ⊥ ∨ W = V3 := by
  by_cases hne : W = ⊥
  · exact Or.inl hne
  right
  refine string_irr (N := 6) (E := adQ (q Lp)) (F := adQ (q Lm)) (H := adQ (q Lz)) (v := fun k => q (Zv k))
    (h := fun k => 3 - (k : ℚ)) (c := fun k => ((k : ℚ) + 1) * (6 - k)) (h_inj 6 3) ?_ ?_ ?_ ?_ hW
    (fun x hx => (hs x hx).1) (fun x hx => (hs x hx).2.1) (fun x hx => (hs x hx).2.2) hne
  · intro k
    rw [adQ_q, Z_z, q_smul]
    push_cast
    rfl
  · intro k
    rw [adQ_q, Z_low]
  · intro k
    have : (k : ℚ) < 6 := by exact_mod_cast k.isLt
    positivity
  · intro k
    rw [adQ_q, Z_up, q_smul]
    push_cast
    rfl

/-- The `l = 1` string `L₊, [L₋, L₊] = -2L_z, [L₋, -2L_z] = -2L₋`. -/
def L1v : Fin 3 → Matrix (Fin 7) (Fin 7) ℤ := ![Lp, -2 • Lz, -2 • Lm]

theorem L1_z : ∀ k : Fin 3, adZ Lz (L1v k) = (1 - (k : ℤ)) • L1v k := by decide +kernel
theorem L1_low : ∀ k : Fin 2, adZ Lm (L1v k.castSucc) = L1v k.succ := by decide +kernel
theorem L1_up : ∀ k : Fin 2, adZ Lp (L1v k.succ) = (((k : ℤ) + 1) * (2 - k)) • L1v k.castSucc := by decide +kernel

lemma span_L1v : span ℚ (Set.range fun k => q (L1v k)) = V1 := by
  have hm : ∀ s, q (Lv s) ∈ V1 := fun s => Submodule.subset_span ⟨s, rfl⟩
  refine le_antisymm (span_le.mpr ?_) (span_le.mpr ?_)
  · rintro _ ⟨k, rfl⟩
    fin_cases k
    · exact hm 0
    · show q ((-2 : ℤ) • Lz) ∈ V1
      rw [q_smul]
      exact V1.smul_mem _ (hm 2)
    · show q ((-2 : ℤ) • Lm) ∈ V1
      rw [q_smul]
      exact V1.smul_mem _ (hm 1)
  · rintro _ ⟨s, rfl⟩
    have hv : ∀ k, q (L1v k) ∈ span ℚ (Set.range fun k => q (L1v k)) := fun k => subset_span ⟨k, rfl⟩
    fin_cases s
    · exact hv 0
    · have e : q Lm = (-1 / 2 : ℚ) • q (L1v 2) := by
        show q Lm = (-1 / 2 : ℚ) • q ((-2 : ℤ) • Lm)
        rw [q_smul, smul_smul]
        norm_num
      show q Lm ∈ _
      rw [e]
      exact (span ℚ (Set.range fun k => q (L1v k))).smul_mem _ (hv 2)
    · have e : q Lz = (-1 / 2 : ℚ) • q (L1v 1) := by
        show q Lz = (-1 / 2 : ℚ) • q ((-2 : ℤ) • Lz)
        rw [q_smul, smul_smul]
        norm_num
      show q Lz ∈ _
      rw [e]
      exact (span ℚ (Set.range fun k => q (L1v k))).smul_mem _ (hv 1)

/-- **`V₁ = so(3)` is irreducible under `ad so(3)`** (`l = 1`). -/
theorem V1_irr {W : Submodule ℚ M7} (hW : W ≤ V1) (hs : AdStable W) : W = ⊥ ∨ W = V1 := by
  by_cases hne : W = ⊥
  · exact Or.inl hne
  right
  rw [← span_L1v] at hW ⊢
  refine string_irr (N := 2) (E := adQ (q Lp)) (F := adQ (q Lm)) (H := adQ (q Lz)) (v := fun k => q (L1v k))
    (h := fun k => 1 - (k : ℚ)) (c := fun k => ((k : ℚ) + 1) * (2 - k)) (h_inj 2 1) ?_ ?_ ?_ ?_ hW
    (fun x hx => (hs x hx).1) (fun x hx => (hs x hx).2.1) (fun x hx => (hs x hx).2.2) hne
  · intro k
    rw [adQ_q, L1_z, q_smul]
    push_cast
    rfl
  · intro k
    rw [adQ_q, L1_low]
  · intro k
    have : (k : ℚ) < 2 := by exact_mod_cast k.isLt
    positivity
  · intro k
    rw [adQ_q, L1_up, q_smul]
    push_cast
    rfl

end G2Phi
