import LeanFS.LinForms
import LeanFS.NinePath

/-!
# Recoupling of a linear molecule in closed form (stage 167, I)

The channels of `sysLin` in weights: `E_m` has the basis `f_m = e0`, `f_(-m) = e1` (`m = k + 1`, `mw`), `0⁺` and `0⁻`
the weight `0` (`Wt`, `fv`, `co`, `expand`, `expand₂`).

* `cB`, `bMap_co`, `bMap_fv` : **the couplings in weights**: `b(f_μ) = Σ_(α + β = μ) cB(α, β) f_α ⊗ f_β`, the
  coefficients `1`, `±1`, `±i`, `(-1)^m` from `bMap`.
* `cA`, `nrm`, `aMap`, `tab_orth`, **`coup_a`** : **the dual maps in closed form**: `a(f_α ⊗ f_β) = cA(α, β) f_(α+β)`
  with `cA = ν conj cB` (`ν = 1/2` for `E_m ⊗ E_m → 0±`, else `1`); the tables are orthogonal, so `aMap` is `coup.a`.
* **`recL_lin`** : **the 6-Γ** (`IsRecL`) satisfies `κ cA_(e z₀ z)(ε, μ) = Σ_(β + γ = μ) cB_(x y z₀)(β, γ)
  cA_(e x x')(ε, β) cA_(x' y z)(ε + β, γ)` for all weights; `recW_lin` (`IsRecW`) and `swap_lin` (`IsSwap`) likewise.
  With `nine_sum` these give the 9-Γ of a linear molecule.

`check_linear_six.py`: the tables against the matrices of `bMap` and its inverse, and the three formulas against a
direct computation (1,078 + 1,078 + 79 cases); the 6-Γ are `0, ±1/2, ±1`, and `0` exactly when no path of weights
connects the two couplings.
-/

open ComplexConjugate TensorProduct

namespace LinMol

open Corep

/-! ### Weights -/

/-- `m = k + 1`, the weight of the channel `E_m` (`.e k`). -/
def mw (k : ℕ) : ℤ := (k : ℤ) + 1

lemma mw_ne (k : ℕ) : mw k ≠ -mw k := by unfold mw; omega

lemma mw_ne' (k : ℕ) : -mw k ≠ mw k := (mw_ne k).symm

lemma mw_sum (k k' : ℕ) : mw (k + k' + 1) = mw k + mw k' := by unfold mw; push_cast; ring

lemma mw_dif (j k : ℕ) : mw (j + k + 1) = mw j + mw k := mw_sum j k

lemma mw_dbl (k : ℕ) : mw k + mw k ≠ 0 ∧ -mw k + -mw k ≠ 0 := by unfold mw; omega
/-- The weights of a channel: `{m, -m}` for `E_m`, `{0}` for `0⁺`, `0⁻`. -/
def Wt : Ch → Finset ℤ
  | .zp => {0}
  | .zm => {0}
  | .e k => {mw k, -mw k}

/-- The basis vector of weight `ν` (`0` if `ν` is not a weight). -/
noncomputable def fv : (z : Ch) → ℤ → X z
  | .zp, ν => if ν = 0 then (1 : ℂ) else 0
  | .zm, ν => if ν = 0 then (1 : ℂ) else 0
  | .e k, ν => if ν = mw k then ![1, 0] else if ν = -mw k then ![0, 1] else 0

/-- The coordinate of weight `ν`. -/
noncomputable def co : (z : Ch) → ℤ → (X z →ₗ[ℂ] ℂ)
  | .zp, ν => if ν = 0 then LinearMap.id else 0
  | .zm, ν => if ν = 0 then LinearMap.id else 0
  | .e k, ν => if ν = mw k then LinearMap.proj 0 else if ν = -mw k then LinearMap.proj 1 else 0

lemma co_fv (z : Ch) (ν ν' : ℤ) : co z ν (fv z ν') = if ν = ν' ∧ ν ∈ Wt z then 1 else 0 := by
  rcases z with _ | _ | k <;> simp only [co, fv, Wt, Finset.mem_singleton, Finset.mem_insert]
  · split_ifs <;> simp_all
    omega
  · split_ifs <;> simp_all
    omega
  · have := mw_ne k
    split_ifs <;> simp_all
    omega

lemma expand (z : Ch) (v : X z) : ∑ ν ∈ Wt z, co z ν v • fv z ν = v := by
  rcases z with _ | _ | k
  · simp [Wt, co, fv]
  · simp [Wt, co, fv]
  · rw [Wt, Finset.sum_pair (mw_ne k)]
    have := mw_ne k
    ext i
    fin_cases i <;> simp [co, fv, Ne.symm this]

/-! ### The coefficients of the couplings -/

/-- **The coefficients of `bMap x y z`**: `b(f_μ) = Σ_{α + β = μ} cB(α, β) f_α ⊗ f_β`. -/
noncomputable def cB : Ch → Ch → Ch → ℤ → ℤ → ℂ
  | .zp, .zp, .zp, α, β => if α = 0 ∧ β = 0 then 1 else 0
  | .zp, .zm, .zm, α, β => if α = 0 ∧ β = 0 then 1 else 0
  | .zp, .e k, .e j, α, β => if j = k ∧ α = 0 ∧ (β = mw k ∨ β = -mw k) then 1 else 0
  | .zm, .zp, .zm, α, β => if α = 0 ∧ β = 0 then 1 else 0
  | .zm, .zm, .zp, α, β => if α = 0 ∧ β = 0 then 1 else 0
  | .zm, .e k, .e j, α, β =>
    if j = k ∧ α = 0 then (if β = mw k then Complex.I else if β = -mw k then -Complex.I else 0) else 0
  | .e k, .zp, .e j, α, β => if j = k ∧ β = 0 ∧ (α = mw k ∨ α = -mw k) then 1 else 0
  | .e k, .zm, .e j, α, β =>
    if j = k ∧ β = 0 then (if α = mw k then -Complex.I else if α = -mw k then Complex.I else 0) else 0
  | .e k, .e k', .e j, α, β =>
    if j = k + k' + 1 then (if (α = mw k ∧ β = mw k') ∨ (α = -mw k ∧ β = -mw k') then 1 else 0)
    else if j + k' + 1 = k then
      (if α = mw k ∧ β = -mw k' then 1 else if α = -mw k ∧ β = mw k' then (-1) ^ (k' + 1) else 0)
    else if j + k + 1 = k' then
      (if α = -mw k ∧ β = mw k' then (-1) ^ (k + 1) else if α = mw k ∧ β = -mw k' then 1 else 0)
    else 0
  | .e k, .e k', .zp, α, β =>
    if k = k' then (if α = mw k ∧ β = -mw k then 1 else if α = -mw k ∧ β = mw k then (-1) ^ (k + 1) else 0)
    else 0
  | .e k, .e k', .zm, α, β =>
    if k = k' then (if α = mw k ∧ β = -mw k then Complex.I
      else if α = -mw k ∧ β = mw k then -Complex.I * (-1) ^ (k + 1) else 0) else 0
  | _, _, _, _, _ => 0

/-- The norm `ν`: `1/2` for `E_m ⊗ E_m → 0±`, else `1`. -/
noncomputable def nrm : Ch → Ch → Ch → ℂ
  | .e _, .e _, .zp => 1 / 2
  | .e _, .e _, .zm => 1 / 2
  | _, _, _ => 1

/-- **The coefficients of the dual map**: `a(f_α ⊗ f_β) = cA(α, β) f_(α+β)`, `cA = ν conj cB`. -/
noncomputable def cA (x y z : Ch) (α β : ℤ) : ℂ :=
  if α ∈ Wt x ∧ β ∈ Wt y then nrm x y z * conj (cB x y z α β) else 0

/-- **The dual map**, from the coefficients. -/
noncomputable def aMap (x y z : Ch) : X x ⊗[ℂ] X y →ₗ[ℂ] X z :=
  TensorProduct.lift (LinearMap.mk₂ ℂ
    (fun u w => ∑ α ∈ Wt x, ∑ β ∈ Wt y, (cA x y z α β * co x α u * co y β w) • fv z (α + β))
    (fun u u' w => by simp only [map_add, mul_add, add_mul, add_smul, Finset.sum_add_distrib])
    (fun c u w => by simp only [map_smul, smul_eq_mul, Finset.smul_sum, smul_smul]; congr 1; ext; congr 1; ext; ring_nf)
    (fun u w w' => by simp only [map_add, mul_add, add_smul, Finset.sum_add_distrib])
    (fun c u w => by
      simp only [map_smul, smul_eq_mul, Finset.smul_sum, smul_smul]; congr 1; ext; congr 1; ext; ring_nf))

lemma aMap_fv (x y z : Ch) (α β : ℤ) : aMap x y z (fv x α ⊗ₜ fv y β) = cA x y z α β • fv z (α + β) := by
  simp only [aMap, TensorProduct.lift.tmul, LinearMap.mk₂_apply, co_fv]
  by_cases h : α ∈ Wt x ∧ β ∈ Wt y
  · rw [Finset.sum_eq_single α (fun a _ ha => by simp [ha]) (fun ha => absurd h.1 ha),
      Finset.sum_eq_single β (fun b _ hb => by simp [hb]) (fun hb => absurd h.2 hb)]
    simp [h.1, h.2]
  · have h0 : cA x y z α β = 0 := by simp [cA, h]
    rw [h0, zero_smul]
    refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
    by_cases e : a = α ∧ b = β
    · obtain ⟨rfl, rfl⟩ := e
      simp [h0]
    · rcases not_and_or.mp e with e | e <;> simp [e]

lemma mem_Wt {z : Ch} {ν : ℤ} (h : ν ∈ Wt z) :
    match z with | .e k => ν = mw k ∨ ν = -mw k | _ => ν = 0 := by
  rcases z with _ | _ | k <;> simpa [Wt] using h

/-- A tensor in coordinates. -/
lemma expand₂ (x y : Ch) (t : X x ⊗[ℂ] X y) :
    ∑ α ∈ Wt x, ∑ β ∈ Wt y, ev₂ (co x α) (co y β) t • (fv x α ⊗ₜ fv y β) = t := by
  induction t using TensorProduct.inductionOn with
  | tmul u w =>
    conv_rhs => rw [← expand x u, ← expand y w]
    simp only [ev₂_tmul, TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul_smul]
    rw [Finset.sum_comm]
  | add t t' ht ht' => simp only [map_add, add_smul, Finset.sum_add_distrib, ht, ht']

/-- Finishing the computations with weights. -/
syntax "lin_fin" : tactic
macro_rules
  | `(tactic| lin_fin) => `(tactic| ((try split_ifs) <;>
      first
        | omega
        | (exfalso; omega)
        | (rw [← mul_pow]; norm_num)
        | (push_cast; rw [← mul_pow]; norm_num)
        | (simp; done)
        | (simp; rw [← mul_pow]; norm_num)
        | rfl
        | (intros; exfalso; omega)))

/-- **The coefficients of `bMap`**. -/
theorem bMap_co {x y z : Ch} (h : z ∈ chans x y) {μ α β : ℤ} (hμ : μ ∈ Wt z) (hα : α ∈ Wt x) (hβ : β ∈ Wt y) :
    ev₂ (co x α) (co y β) (bMap x y z (fv z μ)) = if α + β = μ then cB x y z α β else 0 := by
  have hk := mw_ne
  rcases x with _ | _ | k <;> rcases y with _ | _ | k' <;> rcases z with _ | _ | j <;>
    try (exfalso; simp [chans] at h; done)
  all_goals
    have hμ' := mem_Wt hμ; have hα' := mem_Wt hα; have hβ' := mem_Wt hβ
    simp only at hμ' hα' hβ'
  · subst hμ' hα' hβ'; simp [bMap, cB, fv, co, ev₂_tmul]
  · subst hμ' hα' hβ'; simp [bMap, cB, fv, co, ev₂_tmul]
  · obtain rfl : j = k' := by simpa [chans] using h
    subst hα'
    rcases hμ' with rfl | rfl <;> rcases hβ' with rfl | rfl <;> simp [bMap, cB, fv, co, ev₂_tmul, mw_ne, mw_ne']
  · subst hμ' hα' hβ'; simp [bMap, cB, fv, co, ev₂_tmul]
  · subst hμ' hα' hβ'; simp [bMap, cB, fv, co, ev₂_tmul, bMM]
  · obtain rfl : j = k' := by simpa [chans] using h
    subst hα'
    rcases hμ' with rfl | rfl <;> rcases hβ' with rfl | rfl <;>
      simp [bMap, cB, fv, co, ev₂_tmul, mw_ne, mw_ne', bMS, vecMap_apply]
  · obtain rfl : j = k := by simpa [chans] using h
    subst hβ'
    rcases hμ' with rfl | rfl <;> rcases hα' with rfl | rfl <;> simp [bMap, cB, fv, co, ev₂_tmul, mw_ne, mw_ne']
  · obtain rfl : j = k := by simpa [chans] using h
    subst hβ'
    rcases hμ' with rfl | rfl <;> rcases hα' with rfl | rfl <;>
      simp [bMap, cB, fv, co, ev₂_tmul, mw_ne, mw_ne', bMS, vecMap_apply]
  · obtain rfl : k' = k := by by_contra hkk; simp [chans, Ne.symm hkk] at h
    subst hμ'
    have := mw_dbl k'
    rcases hα' with rfl | rfl <;> rcases hβ' with rfl | rfl <;>
      simp [bMap, cB, fv, co, ev₂_tmul, mw_ne, mw_ne', bP, sP, this.1, this.2]
  · obtain rfl : k' = k := by by_contra hkk; simp [chans, Ne.symm hkk] at h
    subst hμ'
    have := mw_dbl k'
    rcases hα' with rfl | rfl <;> rcases hβ' with rfl | rfl <;>
      simp [bMap, cB, fv, co, ev₂_tmul, mw_ne, mw_ne', bM, sM, this.1, this.2]
  · have hj : j = k + k' + 1 ∨ (k ≠ k' ∧ j = k - k' + (k' - k) - 1) := by
      by_cases hkk : k = k'
      · subst hkk
        exact Or.inl (by simpa [chans] using h)
      · have := h
        simp only [chans, hkk, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton, Ch.e.injEq] at this
        exact this.imp id fun q => ⟨hkk, q⟩
    have hp : ∀ k : ℕ, 0 < mw k := fun k => by unfold mw; omega
    rcases hj with rfl | ⟨hkk, hj⟩
    · rw [mw_sum] at hμ'
      have := hp k; have := hp k'
      rcases hμ' with rfl | rfl <;> rcases hα' with rfl | rfl <;> rcases hβ' with rfl | rfl <;>
        simp [bMap, cB, fv, co, ev₂_tmul, mw_ne, mw_ne', bSum, vecMap_apply, mw_sum] <;>
        lin_fin
    · rcases Nat.lt_or_gt_of_ne hkk with hlt | hgt
      · obtain rfl : k' = j + k + 1 := by omega
        rw [mw_dif] at hβ'
        have := hp k; have := hp j
        have e1 : ¬ j = k + (j + k + 1) + 1 := by omega
        have e2 : ¬ j + (j + k + 1) + 1 = k := by omega
        rcases hμ' with rfl | rfl <;> rcases hα' with rfl | rfl <;> rcases hβ' with rfl | rfl <;>
          simp [bMap, cB, fv, co, ev₂_tmul, mw_ne, mw_ne', bGt, vecMap_apply, mw_dif, e1, e2] <;>
          lin_fin
      · obtain rfl : k = j + k' + 1 := by omega
        rw [mw_dif] at hα'
        have := hp k'; have := hp j
        have e1 : ¬ j = j + k' + 1 + k' + 1 := by omega
        rcases hμ' with rfl | rfl <;> rcases hα' with rfl | rfl <;> rcases hβ' with rfl | rfl <;>
          simp [bMap, cB, fv, co, ev₂_tmul, mw_ne, mw_ne', bGt, vecMap_apply, mw_dif, e1] <;>
          lin_fin

/-- **The tables are orthogonal**: `Σ_(α + β = μ) cB_(z')(α, β) cA_z(α, β) = δ_(z z')`. -/
theorem tab_orth {x y z z' : Ch} (hz : z ∈ chans x y) (hz' : z' ∈ chans x y) {μ : ℤ} (hμ : μ ∈ Wt z') :
    ∑ α ∈ Wt x, ∑ β ∈ Wt y, (if α + β = μ then cB x y z' α β else 0) * cA x y z α β =
      if z = z' then 1 else 0 := by
  have hp : ∀ k : ℕ, 0 < mw k := fun k => by unfold mw; omega
  have hμ' := mem_Wt hμ
  rcases x with _ | _ | k <;> rcases y with _ | _ | k'
  any_goals
    simp only [chans, Finset.mem_singleton] at hz hz'
    subst hz hz'
    rcases hμ' with rfl | rfl <;> simp [Wt, mw_ne, mw_ne', cA, cB, nrm]
  by_cases hkk : k = k'
  · subst hkk
    simp only [chans, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hz hz'
    have := hp k
    rcases hz with rfl | rfl | rfl <;> rcases hz' with rfl | rfl | rfl <;> simp only at hμ' <;>
      rcases hμ' with rfl | rfl <;> (try rw [mw_sum] at *) <;>
      simp [Wt, mw_ne, mw_ne', cA, cB, nrm] <;>
      first | omega | (rcases neg_one_pow_eq_or ℂ (k + 1) with h | h <;> rw [h] <;> ring_nf <;> norm_num [Complex.I_sq])
  · simp only [chans, hkk, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hz hz'
    have h2 := hp k; have h3 := hp k'
    have hs : mw (k + k' + 1) = mw k + mw k' := mw_sum k k'
    set j := k - k' + (k' - k) - 1 with hj
    have hjd : mw j = mw k - mw k' ∨ mw j = mw k' - mw k := by
      unfold mw; rcases Nat.lt_or_gt_of_ne hkk with h | h <;> [right; left] <;> push_cast [hj] <;> omega
    have h4 := hp j
    have e0 : ¬ k + k' + 1 = j := by omega
    have c1 : ¬ j = k + k' + 1 := by omega
    have c2 : (j + k' + 1 = k) ↔ k' < k := by omega
    have c3 : (j + k + 1 = k') ↔ k < k' := by omega
    rcases hz with rfl | rfl <;> rcases hz' with rfl | rfl <;> simp only at hμ' <;>
      rcases hμ' with rfl | rfl <;>
      simp [Wt, mw_ne, mw_ne', cA, cB, nrm, c1, c2, c3, e0] <;>
      split_ifs <;> first | (exfalso; omega) |
        (rcases neg_one_pow_eq_or ℂ (k + 1) with h | h <;> rcases neg_one_pow_eq_or ℂ (k' + 1) with h' | h' <;>
          simp [h, h'])

lemma aMap_bfv (x y z : Ch) {z' : Ch} (hz : z' ∈ chans x y) {μ : ℤ} (hμ : μ ∈ Wt z') :
    aMap x y z (bMap x y z' (fv z' μ)) =
      (∑ α ∈ Wt x, ∑ β ∈ Wt y, (if α + β = μ then cB x y z' α β else 0) * cA x y z α β) • fv z μ := by
  conv_lhs => rw [← expand₂ x y (bMap x y z' (fv z' μ))]
  simp only [map_sum, map_smul, aMap_fv, smul_smul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun α hα => Finset.sum_congr rfl fun β hβ => ?_
  rw [bMap_co hz hμ hα hβ]
  split_ifs with h
  · rw [h]
  · simp

lemma aMap_b_self {x y z : Ch} (hz : z ∈ chans x y) (w : X z) : aMap x y z (bMap x y z w) = w := by
  conv_lhs => rw [← expand z w]
  conv_rhs => rw [← expand z w]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  rw [aMap_bfv x y z hz hμ, tab_orth hz hz hμ]
  simp

lemma aMap_b_ne {x y z z' : Ch} (hz : z ∈ chans x y) (hz' : z' ∈ chans x y) (hne : z ≠ z') (w : X z') :
    aMap x y z (bMap x y z' w) = 0 := by
  conv_lhs => rw [← expand z' w]
  simp only [map_sum, map_smul]
  exact Finset.sum_eq_zero fun μ hμ => by rw [aMap_bfv x y z hz' hμ, tab_orth hz hz' hμ]; simp [hne]

/-- **The dual maps of the couplings in closed form**: `a(f_α ⊗ f_β) = cA(α, β) f_(α+β)`. -/
theorem coup_a (x y z : Ch) (p : L x y z) : (coup x y).a z p = aMap x y z := by
  have hz : z ∈ chans x y := p.2 ▸ p.1.2
  refine LinearMap.ext fun t => ?_
  conv_rhs => rw [← (coup x y).complete t]
  rw [map_sum, Finset.sum_eq_single ⟨z, p⟩]
  · rw [coup_b, aMap_b_self hz]
  · rintro ⟨z', q⟩ _ hi
    have hz' : z' ∈ chans x y := q.2 ▸ q.1.2
    have hne : z ≠ z' := fun e => hi (by subst e; rw [show q = p from Subtype.ext (Subtype.ext (q.2.trans p.2.symm))])
    rw [coup_b, aMap_b_ne hz hz' hne]
  · simp

lemma bMap_fv {x y z : Ch} (hz : z ∈ chans x y) {μ : ℤ} (hμ : μ ∈ Wt z) :
    bMap x y z (fv z μ) = ∑ α ∈ Wt x, ∑ β ∈ Wt y, (if α + β = μ then cB x y z α β else 0) • (fv x α ⊗ₜ fv y β) := by
  conv_lhs => rw [← expand₂ x y (bMap x y z (fv z μ))]
  exact Finset.sum_congr rfl fun α hα => Finset.sum_congr rfl fun β hβ => by rw [bMap_co hz hμ hα hβ]

lemma sysLin_coup (x y : Ch) : sysLin.coup x y = coup x y := rfl

/-- **The 6-Γ of a linear molecule** (`IsRecL`: `e, x → x'`, then `x', y → z`, against `x, y → z₀`, then
`e, z₀ → z`): for weights `ε` of `e`, `μ` of `z₀` with `ε + μ` a weight of `z`,
`κ cA(ε, μ) = Σ_(β + γ = μ) cB_(x y z₀)(β, γ) cA_(e x x')(ε, β) cA_(x' y z)(ε + β, γ)`. -/
theorem recL_lin {e x y x' z₀ z : Ch} {p₁ : L e x x'} {q : L x' y z} {p₀ : L x y z₀} {p : L e z₀ z} {κ : ℝ}
    (h : sysLin.IsRecL p₁ q p₀ p κ) (ε : ℤ) {μ : ℤ} (hμ : μ ∈ Wt z₀) (hν : ε + μ ∈ Wt z) :
    (κ : ℂ) * cA e z₀ z ε μ = ∑ β ∈ Wt x, ∑ γ ∈ Wt y,
      (if β + γ = μ then cB x y z₀ β γ else 0) * cA e x x' ε β * cA x' y z (ε + β) γ := by
  have hz₀ : z₀ ∈ chans x y := p₀.2 ▸ p₀.1.2
  have e1 := congrArg (co z (ε + μ)) (h (fv e ε) (fv z₀ μ))
  rw [sysLin_coup, sysLin_coup, sysLin_coup, sysLin_coup, coup_a, coup_a, coup_a, coup_b, bMap_fv hz₀ hμ] at e1
  simp only [map_sum, map_smul, LinearMap.rTensor_tmul, LinearMap.comp_apply, TensorProduct.mk_apply, aMap_fv,
    ← TensorProduct.smul_tmul', co_fv, smul_eq_mul, hν, and_true, ↓reduceIte, mul_one] at e1
  rw [← e1]
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun γ _ => ?_
  by_cases hb : β + γ = μ
  · subst hb
    simp [add_assoc]
    ring
  · simp [hb]

/-- **The recoupling `IsRecW`** (`e₁, e₂ → π` against `e₂, z₀ → z₁`, then `e₁, z₁ → z`): for weights `ρ` of `π`, `μ` of
`z₀` with `ρ + μ` a weight of `z`, `w cA_(π z₀ z)(ρ, μ) = Σ_(α + β = ρ) cB_(e₁ e₂ π)(α, β) cA_(e₂ z₀ z₁)(β, μ)
cA_(e₁ z₁ z)(α, β + μ)`. -/
theorem recW_lin {e₁ e₂ π z₀ z₁ z : Ch} {l : L e₁ e₂ π} {p' : L e₂ z₀ z₁} {p : L e₁ z₁ z} {q : L π z₀ z} {w : ℝ}
    (h : sysLin.IsRecW l p' p q w) {ρ : ℤ} (hρ : ρ ∈ Wt π) (μ : ℤ) (hν : ρ + μ ∈ Wt z) :
    (w : ℂ) * cA π z₀ z ρ μ = ∑ α ∈ Wt e₁, ∑ β ∈ Wt e₂,
      (if α + β = ρ then cB e₁ e₂ π α β else 0) * cA e₂ z₀ z₁ β μ * cA e₁ z₁ z α (β + μ) := by
  have hπ : π ∈ chans e₁ e₂ := l.2 ▸ l.1.2
  have e1 := congrArg (co z (ρ + μ)) (h (fv π ρ) (fv z₀ μ))
  rw [sysLin_coup, sysLin_coup, sysLin_coup, sysLin_coup, coup_a, coup_a, coup_a, coup_b, bMap_fv hπ hρ] at e1
  simp only [TensorProduct.sum_tmul, ← TensorProduct.smul_tmul', map_sum, map_smul, TensorProduct.assoc_tmul,
    LinearMap.lTensor_tmul, aMap_fv, TensorProduct.tmul_smul, co_fv, smul_eq_mul, hν, and_true,
    ↓reduceIte, mul_one] at e1
  rw [← e1]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  by_cases hb : α + β = ρ
  · subst hb
    simp [add_assoc]
    ring
  · simp [hb]

/-- **The exchange of the factors** (`IsSwap`): for a weight `μ` of `z`,
`s = Σ_(α + β = μ) cB_(x y z)(α, β) cA_(y x z)(β, α)`. -/
theorem swap_lin {x y z : Ch} {p : L x y z} {q : L y x z} {s : ℝ} (h : sysLin.IsSwap p q s) {μ : ℤ}
    (hμ : μ ∈ Wt z) :
    (s : ℂ) = ∑ α ∈ Wt x, ∑ β ∈ Wt y, (if α + β = μ then cB x y z α β else 0) * cA y x z β α := by
  have hz : z ∈ chans x y := p.2 ▸ p.1.2
  have e1 := congrArg (co z μ) (h (fv z μ))
  rw [sysLin_coup, sysLin_coup, coup_a, coup_b, bMap_fv hz hμ] at e1
  simp only [map_sum, map_smul, TensorProduct.comm_tmul, aMap_fv, co_fv, smul_eq_mul, hμ, and_true,
    ↓reduceIte, mul_one] at e1
  rw [← e1]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  by_cases hb : α + β = μ
  · subst hb
    simp [add_comm]
  · simp [hb]

end LinMol
