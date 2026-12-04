import LeanFS.SoIrr35Data
import LeanFS.SoCasimir

/-!
# `⋀³V₇` is irreducible under `so(7)`, and its Casimir is 6 (stage 247, step C4c-12)

Under `g₂`, `⋀³V₇ = 1 ⊕ 7 ⊕ 27` (`G2Irr27.wedge3_irr`); under `so(7, B)` it is one irreducible module, Racah's
`W = (111)` of the `f³` quartets.

* **`alt3_irr`**: an `so(7, B)`-stable subspace of `alt3` is `0` or `alt3`. As in `G2Irr27`: the five
  `so(3)`-strings `l = 6, 4, 3, 2, 0` (`vA`, 35 vectors) are eigenvectors of `H = L₊·L₋· + L_z·L_z·` with 35
  distinct eigenvalues (`HA_vA`), so a stable subspace contains each `v_j` occurring in one of its elements
  (`comp_mem`), and `L±` with one generator per top lead from any `v_k` to all (`reachA_zero`, `reachA_all`); the
  tops of the 7 and of the 1 are joined to the 27 by `Z₀ ∈ so(7) \ g₂`.
* **`casT_alt3`**: the `so(7)` Casimir of `SoCasimir` is `6` on `⋀³V₇` (Schur: `eig_line`, `eq_zero_of_irr`), and
  **`so7_casimir_W`**: the six values `0, 3, 5, 6, 7, 12` on `(000), (100), (110), (111), (200), (300)` are distinct
  (`C = 5 G(W)`).
-/

namespace G2Phi

open Submodule Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### The action in coordinates -/

lemma ev_actZ (X : Matrix (Fin 7) (Fin 7) ℤ) {T : T3} (hT : IsAlt T) (u : Fin 35) :
    ev (actQ (q X) T) u = ∑ s, ev T s * (actZ X (e3Z s) (tri u).1 (tri u).2.1 (tri u).2.2 : ℚ) := by
  have hTe : (fun a b c => ∑ s, ev T s * e3Q s a b c) = T := funext fun a => funext fun b => funext fun c =>
    (alt_expand hT a b c).symm
  have h := actQ_sum (q X) (ev T) e3Q (tri u).1 (tri u).2.1 (tri u).2.2
  rw [hTe] at h
  show actQ (q X) T (tri u).1 (tri u).2.1 (tri u).2.2 = _
  rw [h]
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  simp [actQ, actZ, e3Q, e3Z]

lemma act_toTZ (X : Matrix (Fin 7) (Fin 7) ℤ) (x : Fin 35 → ℚ) : actQ (q X) (toT x) =
    toT (fun u => ∑ s, x s * (actZ X (e3Z s) (tri u).1 (tri u).2.1 (tri u).2.2 : ℚ)) := by
  rw [← toT_ev (actQ_alt _ (toT_mem x))]
  congr 1
  funext u
  rw [ev_actZ X (toT_mem x) u]
  simp only [ev_toT]

lemma act_RG (i : Fin 6) (x : Fin 35 → ℚ) :
    actQ (q (cX (gsel i))) (toT x) = toT (fun u => ∑ s, x s * (RG i s u : ℚ)) := by
  rw [act_toTZ]
  simp only [RG_eq]

/-! ### The basis of strings -/

/-- **The basis `v₀, …, v₃₄` of `⋀³V₇`** (the strings `l = 6, 4, 3, 2, 0`). -/
def vA (k : Fin 35) : T3 := toT fun s => (VA k s : ℚ)

lemma toT_combA (c : Fin 35 → ℚ) : ∑ j, c j • vA j = toT (fun u => ∑ j, c j * VA j u) := by
  simp only [vA, ← map_smul, ← map_sum]
  rw [show (∑ j, c j • fun s => (VA j s : ℚ)) = fun u => ∑ j, c j * VA j u from
    funext fun u => by simp [Finset.sum_apply]]

/-- `H = L₊·L₋· + L_z·L_z·`. -/
def HA : T3 →ₗ[ℚ] T3 :=
  actL (q (cX (gsel 0))) ∘ₗ actL (q (cX (gsel 1))) + actL (q (cX (gsel 2))) ∘ₗ actL (q (cX (gsel 2)))

lemma HA_apply (T : T3) : HA T = actQ (q (cX (gsel 0))) (actQ (q (cX (gsel 1))) T) +
    actQ (q (cX (gsel 2))) (actQ (q (cX (gsel 2))) T) := rfl

/-- **`H v_k = hv_k v_k`.** -/
theorem HA_vA (k : Fin 35) : HA (vA k) = (hvA k : ℚ) • vA k := by
  rw [HA_apply, vA, act_RG, act_RG, act_RG, act_RG, ← map_add, ← map_smul]
  congr 1
  funext u
  have hm : ∀ u, ∑ s, (VA k s : ℚ) * (RG 1 s u : ℚ) = VAM k u := fun u => by exact_mod_cast VA_m k u
  have hz' : ∀ u, ∑ s, (VA k s : ℚ) * (RG 2 s u : ℚ) = hzA k * VA k u := fun u => by exact_mod_cast VA_z k u
  have hh : ∑ s, (VAM k s : ℚ) * (RG 0 s u : ℚ) + hzA k * hzA k * VA k u = hvA k * VA k u := by
    exact_mod_cast VA_h k u
  simp only [hm, hz', Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  rw [← hh]
  ring

lemma hvA_inj' : Function.Injective fun k => (hvA k : ℚ) :=
  fun a b e => hvA_inj a b (Int.cast_injective (α := ℚ) e)

/-- **The `v_k` are independent.** -/
theorem vA_li : LinearIndependent ℚ vA := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  by_contra hi
  have h0 := comp_mem (N := 34) hvA_inj' HA_vA (W := ⊥) (fun x hx => by
    rw [mem_bot] at hx ⊢
    rw [hx, map_zero]) g (by rw [hg]; exact zero_mem _) hi
  rw [mem_bot] at h0
  have := congrArg (fun T => ev T (nzA i)) h0
  have e0 : ev (0 : T3) (nzA i) = 0 := rfl
  simp only [vA, ev_toT, e0] at this
  exact VA_nz i (by exact_mod_cast this)

lemma vA_mem (k : Fin 35) : vA k ∈ alt3 := toT_mem _

/-- **The `v_k` span `⋀³V₇`.** -/
theorem span_vA : span ℚ (Set.range vA) = alt3 :=
  Submodule.eq_of_le_of_finrank_eq (span_le.mpr (Set.range_subset_iff.mpr vA_mem))
    (by rw [finrank_span_eq_card vA_li, Fintype.card_fin, finrank_alt3])

/-! ### The edges -/

lemma dnA_vA (k : Fin 35) : actQ (q (cX (gsel (bdnA k)))) (vA k) = ∑ j, ((AdA k j : ℚ) / ddA k) • vA j := by
  rw [toT_combA, vA, act_RG]
  congr 1
  funext u
  have h : (ddA k : ℚ) * ∑ s, (VA k s : ℚ) * (RG (bdnA k) s u : ℚ) = ∑ j, (AdA k j : ℚ) * VA j u := by
    exact_mod_cast dnA_eq k u
  have hd : (ddA k : ℚ) ≠ 0 := by exact_mod_cast (dnA_ne k).2
  have h' : ∑ s, (VA k s : ℚ) * (RG (bdnA k) s u : ℚ) = (∑ j, (AdA k j : ℚ) * VA j u) / ddA k := by
    rw [← h]
    field_simp
  rw [h', div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma upA_vA (k : Fin 35) :
    actQ (q (cX (gsel (bupA k)))) (vA (pupA k)) = ∑ j, ((AuA k j : ℚ) / duA k) • vA j := by
  rw [toT_combA, vA, act_RG]
  congr 1
  funext u
  have h : (duA k : ℚ) * ∑ s, (VA (pupA k) s : ℚ) * (RG (bupA k) s u : ℚ) = ∑ j, (AuA k j : ℚ) * VA j u := by
    exact_mod_cast upA_eq k u
  have hd : (duA k : ℚ) ≠ 0 := by exact_mod_cast (upA_ne k).2
  have h' : ∑ s, (VA (pupA k) s : ℚ) * (RG (bupA k) s u : ℚ) = (∑ j, (AuA k j : ℚ) * VA j u) / duA k := by
    rw [← h]
    field_simp
  rw [h', div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

section Stable

variable {W : Submodule ℚ T3} (hs : ∀ X ∈ soB, ∀ T ∈ W, actQ X T ∈ W)
include hs

lemma HA_stable : ∀ x ∈ W, HA x ∈ W := fun x hx => by
  rw [HA_apply]
  exact W.add_mem (hs _ (cX_mem _) _ (hs _ (cX_mem _) _ hx)) (hs _ (cX_mem _) _ (hs _ (cX_mem _) _ hx))

lemma stepA {a : Fin 35} {c : Fin 35 → ℚ} (i : Fin 6) (he : actQ (q (cX (gsel i))) (vA a) = ∑ j, c j • vA j)
    (ha : vA a ∈ W) {t : Fin 35} (ht : c t ≠ 0) : vA t ∈ W :=
  comp_mem (N := 34) hvA_inj' HA_vA (HA_stable hs) c (he ▸ hs _ (cX_mem _) _ ha) ht

lemma reachA_zero : ∀ k, vA k ∈ W → vA 0 ∈ W := by
  suffices h : ∀ n, ∀ k : Fin 35, k.val = n → vA k ∈ W → vA 0 ∈ W from fun k => h _ k rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k hk hm
    by_cases h0 : k = 0
    · rwa [h0] at hm
    exact ih _ (hk ▸ dnA_lt k h0) (pdnA k) rfl (stepA hs (bdnA k) (dnA_vA k) hm
      (div_ne_zero (by exact_mod_cast (dnA_ne k).1) (by exact_mod_cast (dnA_ne k).2)))

lemma reachA_all (h0 : vA 0 ∈ W) : ∀ k, vA k ∈ W := by
  suffices h : ∀ n, ∀ k : Fin 35, k.val = n → vA k ∈ W from fun k => h _ k rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k hk
    by_cases hk0 : k = 0
    · rwa [hk0]
    exact stepA hs (bupA k) (upA_vA k) (ih _ (hk ▸ upA_lt k hk0) (pupA k) rfl)
      (div_ne_zero (by exact_mod_cast (upA_ne k).1) (by exact_mod_cast (upA_ne k).2))

end Stable

/-- **`⋀³V₇` is irreducible under `so(7, B)`** (Racah's `W = (111)`). -/
theorem alt3_irr {W : Submodule ℚ T3} (hW : W ≤ alt3) (hs : ∀ X ∈ soB, ∀ T ∈ W, actQ X T ∈ W) :
    W = ⊥ ∨ W = alt3 := by
  by_cases hne : W = ⊥
  · exact Or.inl hne
  right
  obtain ⟨k, hk⟩ := exists_mem_of_ne (N := 34) hvA_inj' HA_vA (span_vA ▸ hW) (HA_stable hs) hne
  have hall := reachA_all hs (reachA_zero hs k hk)
  refine le_antisymm hW ?_
  rw [← span_vA, span_le]
  rintro _ ⟨j, rfl⟩
  exact hall j

/-! ### The Casimir on `⋀³V₇` -/

lemma vA0_eq : vA 0 = tq t27 := by
  funext i j k
  simp only [vA, toT_apply, VA0, tq, t27]
  simp [e3Q, tri]

lemma casT_vA0 : casT (vA 0) = (6 : ℚ) • vA 0 := by
  rw [vA0_eq]
  funext i j k
  rw [casT_tq, cas35S]
  simp only [Pi.smul_apply, smul_eq_mul, tq]
  push_cast
  ring

lemma casT_alt3_mem {T : T3} (hT : T ∈ alt3) : casT T ∈ alt3 := by
  rw [casT_apply]
  exact alt3.sum_mem fun b _ => alt3.smul_mem _ (actQ_alt _ (actQ_alt _ hT))

lemma HA_casT {T : T3} : HA (casT T) = casT (HA T) := by
  rw [HA_apply, HA_apply, ← casT_comm (cX_mem _), ← casT_comm (cX_mem _), ← casT_comm (cX_mem _),
    ← casT_comm (cX_mem _), map_add]

/-- **`C = 6` on `⋀³V₇`.** -/
theorem casT_alt3 : ∀ T ∈ alt3, casT T = (6 : ℚ) • T := by
  have hH : HA (casT (vA 0)) = (hvA 0 : ℚ) • casT (vA 0) := by
    rw [HA_casT, HA_vA, map_smul]
  obtain ⟨c, hc⟩ := eig_line hvA_inj' HA_vA vA_li (by rw [span_vA]; exact casT_alt3_mem (vA_mem 0)) 0 hH
  have hc6 : c = 6 := scalar_eq (vA_li.ne_zero 0) (hc.symm.trans casT_vA0)
  intro T hT
  refine sub_eq_zero.mp ?_
  have := eq_zero_of_irr (fun X => X ∈ soB) actL actL (W := alt3) (fun U hU hs => alt3_irr hU hs)
    (fun X _ T hT => actQ_alt X hT) (h := casT - (6 : ℚ) • LinearMap.id)
    (fun X hX T _ => by
      have e : ∀ Y : T3, actL X Y = actQ X Y := fun _ => rfl
      rw [LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply,
        LinearMap.id_apply, LinearMap.id_apply, map_sub, map_smul, e, e, casT_comm hX T])
    (vA_mem 0) (vA_li.ne_zero 0) (by simp [hc, hc6]) T hT
  simpa using this

/-- **The `so(7, B)` Casimir on Racah's `W`**: `⋀³V₇` is irreducible, and `C = 0, 3, 5, 6, 7, 12` on
`(000) = B`, `(100) = V₇`, `(110) = so(7, B) ≅ ⋀²V₇`, `(111) = ⋀³V₇`, `(200) = Sym²₀V₇`, `(300) = Sym³₀V₇`,
six distinct values (`5 G(W)`). -/
theorem so7_casimir_W :
    (∀ W : Submodule ℚ T3, W ≤ alt3 → (∀ X ∈ soB, ∀ T ∈ W, actQ X T ∈ W) → W = ⊥ ∨ W = alt3) ∧
    casM (q Bf) = 0 ∧
    ∑ b, ((wc21 b : ℚ) / 168) • (q (cX b) * q (cX (pc21 b))) = (3 : ℚ) • (1 : M7) ∧
    (∀ X ∈ soB, ∑ b, ((wc21 b : ℚ) / 168) • adg (q (cX b)) (adg (q (cX (pc21 b))) X) = (5 : ℚ) • X) ∧
    (∀ T ∈ alt3, casT T = (6 : ℚ) • T) ∧
    (∀ S ∈ W27s, casM S = (7 : ℚ) • S) ∧ (∀ T ∈ W77, casT T = (12 : ℚ) • T) ∧
    [(0 : ℚ), 3, 5, 6, 7, 12].Nodup :=
  ⟨fun _ hW hs => alt3_irr hW hs, casM_B, casS_V7, fun _ hX => casS_soB hX, casT_alt3, casM_W27s, casT_W77,
    by norm_num⟩

end G2Phi
