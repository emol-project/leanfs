import LeanFS.So210A
import LeanFS.So210E
import LeanFS.So210F
import LeanFS.So210G
import LeanFS.So210R
import LeanFS.HwIrr
import LeanFS.SoIrr35

/-!
# Racah's `W = (210)` is an irreducible `so(7)`-module, `C = 9` (stage 248, step C4c-13)

The `f³` doublets other than `²F` (`²P, ²D, ²D, ²F, ²G, ²G, ²H, ²H, ²I, ²K, ²L`) carry Racah's `W = (210)`, of
dimension 105. It sits in `V₇ ⊗ ⋀²V₇`: `W210` is spanned by the 105 tensors `w210 k` of `So210Data`, each
antisymmetric in the last two slots, with cyclic sum `0` and `B`-trace `0` (`W210_cond`).

* **`W210_stable`**: `W210` is stable under `so(7, B)` (the six simple generators `sE`, `sF` map the basis into
  `W210`, and they bracket up to all of `so(7, B)`).
* **`W210_irr`**: it is irreducible, by `HwIrr.hw_irr` (the weights have multiplicities up to 5, so the
  simple-eigenvalue method of the earlier stages does not apply): the raising operators lead into the line of the
  top `w₀ = e₀ ⊗ e₀ ∧ e₁` (`ker_of_rows`), the lowering operators lead back to every `w_k`.
* **`finrank_W210`**: `dim W210 = 105`; **`casT_W210`**: the `so(7)` Casimir is `9 = 5 G(210)` on it (Schur).

The branching `(210) → (11) + (20) + (21)` to `G₂` (`14 + 27 + 64`) is checked numerically in `check_irr105.py`.
-/

namespace G2Phi

open Submodule Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Integer tensors antisymmetric in the last two slots -/

lemma wZ_anti (k : Fin 105) (a b c : Fin 7) : wZ k a c b = -wZ k a b c := by
  unfold wZ
  by_cases h1 : b < c
  · have h2 : ¬ c < b := lt_asymm h1
    simp [h1, h2]
  · by_cases h2 : c < b
    · simp [h1, h2]
    · have : b = c := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
      subst this
      simp

lemma actZ_anti (X : Matrix (Fin 7) (Fin 7) ℤ) {T : Fin 7 → Fin 7 → Fin 7 → ℤ}
    (hT : ∀ a b c, T a c b = -T a b c) (a b c : Fin 7) : actZ X T a c b = -actZ X T a b c := by
  simp only [actZ, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hT l c b, hT a c l, hT a l b]
  ring

lemma eqZ_of_lt {T U : Fin 7 → Fin 7 → Fin 7 → ℤ} (hT : ∀ a b c, T a c b = -T a b c)
    (hU : ∀ a b c, U a c b = -U a b c) (h : ∀ a b c, b < c → T a b c = U a b c) (a b c : Fin 7) :
    T a b c = U a b c := by
  rcases lt_trichotomy b c with hbc | rfl | hbc
  · exact h a b c hbc
  · have h1 := hT a b b
    have h2 := hU a b b
    omega
  · rw [← neg_neg (T a b c), ← hT, h a c b hbc, hU, neg_neg]

/-! ### The basis -/

/-- **The basis `w₀, …, w₁₀₄` of `(210)`.** -/
def w210 (k : Fin 105) : T3 := tq (wZ k)

/-- **Racah's `W = (210)`** in `V₇ ⊗ ⋀²V₇`. -/
def W210 : Submodule ℚ T3 := span ℚ (Set.range w210)

lemma wT_mem (k : Fin 105) : w210 k ∈ W210 := subset_span ⟨k, rfl⟩

/-- From an integer identity on the coordinates `b < c` to the image of a basis vector. -/
lemma img_of_int (X : Matrix (Fin 7) (Fin 7) ℤ) (t : Fin 105) (d : ℤ) (hd : d ≠ 0) (cf : Fin 5 → ℤ)
    (ix : Fin 5 → Fin 105)
    (h : ∀ a b c : Fin 7, b < c → d * actZ X (wZ t) a b c = ∑ m, cf m * wZ (ix m) a b c) :
    actQ (q X) (w210 t) = ∑ m, ((cf m : ℚ) / d) • w210 (ix m) := by
  have hall := eqZ_of_lt (T := fun a b c => d * actZ X (wZ t) a b c)
    (U := fun a b c => ∑ m, cf m * wZ (ix m) a b c)
    (fun a b c => by rw [actZ_anti X (wZ_anti t) a b c]; ring)
    (fun a b c => by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun m _ => by rw [wZ_anti (ix m) a b c]; ring) h
  rw [w210, act_tq]
  funext a b c
  have e := congrArg (fun z : ℤ => (z : ℚ)) (hall a b c)
  simp only [Int.cast_mul, Int.cast_sum] at e
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  simp only [tq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w210]
  rw [show (actZ X (wZ t) a b c : ℚ) = (∑ m, (cf m : ℚ) * wZ (ix m) a b c) / d by rw [← e]; field_simp,
    div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_congr rfl fun m _ => by ring

lemma E_wT (j : Fin 3) (t : Fin 105) :
    actQ (q (sE j)) (w210 t) = ∑ m, ((ecf j t m : ℚ) / edd j t) • w210 (eix j t m) :=
  img_of_int _ t _ (dd_ne.1 j t) _ _ (E_int j t)

lemma F_wT (j : Fin 3) (t : Fin 105) :
    actQ (q (sF j)) (w210 t) = ∑ m, ((fcf j t m : ℚ) / fdd j t) • w210 (fix j t m) :=
  img_of_int _ t _ (dd_ne.2.1 j t) _ _ (F_int j t)

lemma G_wT (k : Fin 105) (hk : k ≠ 0) :
    (gdd k : ℚ) • w210 k = ∑ m, (gcf k m : ℚ) • actQ (q (sF (ggen k m))) (w210 (gix k m)) := by
  have hall := eqZ_of_lt (T := fun a b c => gdd k * wZ k a b c)
    (U := fun a b c => ∑ m, gcf k m * actZ (sF (ggen k m)) (wZ (gix k m)) a b c)
    (fun a b c => by rw [wZ_anti k a b c]; ring)
    (fun a b c => by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun m _ => by rw [actZ_anti _ (wZ_anti _) a b c]; ring) (G_int k hk)
  funext a b c
  have e := congrArg (fun z : ℤ => (z : ℚ)) (hall a b c)
  simp only [Int.cast_mul, Int.cast_sum] at e
  simp only [w210, act_tq, tq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact e

/-! ### Stability -/

/-- The matrices that keep `W210`. -/
def stab210 : Submodule ℚ M7 where
  carrier := {X | ∀ T ∈ W210, actQ X T ∈ W210}
  add_mem' {X Y} hX hY T hT := by
    rw [actQ_add_left]
    exact W210.add_mem (hX T hT) (hY T hT)
  zero_mem' T _ := by
    rw [show actQ 0 T = 0 from funext fun i => funext fun j => funext fun k => by simp [actQ]]
    exact W210.zero_mem
  smul_mem' c X hX T hT := by
    rw [actQ_smul_left]
    exact W210.smul_mem c (hX T hT)

lemma mem_stab210 {X : M7} (h : ∀ k, actQ X (w210 k) ∈ W210) : X ∈ stab210 := by
  intro T hT
  have hle : W210 ≤ W210.comap (actL X) := span_le.mpr (Set.range_subset_iff.mpr h)
  exact hle hT

lemma stab210_br {X Y : M7} (hX : X ∈ stab210) (hY : Y ∈ stab210) : X * Y - Y * X ∈ stab210 := by
  intro T hT
  rw [show actQ (X * Y - Y * X) T = actQ Y (actQ X T) - actQ X (actQ Y T) from
    funext fun i => funext fun j => funext fun k => actQ_bracket X Y T i j k]
  exact W210.sub_mem (hY _ (hX T hT)) (hX _ (hY T hT))

lemma comb_mem (c : Fin 5 → ℚ) (ix : Fin 5 → Fin 105) : ∑ m, c m • w210 (ix m) ∈ W210 :=
  W210.sum_mem fun _ _ => W210.smul_mem _ (wT_mem _)

lemma sE_stab (j : Fin 3) : q (sE j) ∈ stab210 := mem_stab210 fun t => by rw [E_wT]; exact comb_mem _ _

lemma sF_stab (j : Fin 3) : q (sF j) ∈ stab210 := mem_stab210 fun t => by rw [F_wT]; exact comb_mem _ _

lemma q_zsmul (n : ℤ) (X : Matrix (Fin 7) (Fin 7) ℤ) : q (n • X) = (n : ℚ) • q X := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, eq_intCast, Int.cast_mul]

lemma q_br (A B : Matrix (Fin 7) (Fin 7) ℤ) : q (A * B - B * A) = q A * q B - q B * q A := by
  show (Int.castRingHom ℚ).mapMatrix (A * B - B * A) = _
  rw [map_sub, map_mul, map_mul]

lemma q_sum21 (f : Fin 21 → Matrix (Fin 7) (Fin 7) ℤ) : q (∑ b, f b) = ∑ b, q (f b) :=
  map_sum (Int.castRingHom ℚ).mapMatrix f _

lemma gB_stab : ∀ b, q (gb21 b) ∈ stab210 := by
  suffices h : ∀ n, ∀ b : Fin 21, b.val = n → q (gb21 b) ∈ stab210 from fun b => h _ b rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro b hb
    obtain ⟨e0, e1, e2, e3, e4, e5⟩ := gB_EF
    by_cases h6 : 6 ≤ b.val
    · obtain ⟨ha, hb', hc, he⟩ := gB_br b h6
      have hbr := stab210_br (ih _ (by rw [← hb]; exact ha) _ rfl) (ih _ (by rw [← hb]; exact hb') _ rfl)
      have he' := congrArg q he
      rw [q_zsmul, q_br] at he'
      rw [← he'] at hbr
      have hc' : (gxc b : ℚ) ≠ 0 := by exact_mod_cast hc
      have : q (gb21 b) = (gxc b : ℚ)⁻¹ • ((gxc b : ℚ) • q (gb21 b)) := by
        rw [smul_smul, inv_mul_cancel₀ hc', one_smul]
      rw [this]
      exact stab210.smul_mem _ hbr
    · have : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [e0]; exact sE_stab 0
      · rw [e1]; exact sE_stab 1
      · rw [e2]; exact sE_stab 2
      · rw [e3]; exact sF_stab 0
      · rw [e4]; exact sF_stab 1
      · rw [e5]; exact sF_stab 2

lemma cX_stab (c : Fin 21) : q (cX c) ∈ stab210 := by
  obtain ⟨hd, he⟩ := cX_gB c
  have he' := congrArg q he
  rw [q_zsmul, q_sum21] at he'
  have hsum : (cxd c : ℚ) • q (cX c) ∈ stab210 := by
    rw [he']
    exact stab210.sum_mem fun b _ => by rw [q_zsmul]; exact stab210.smul_mem _ (gB_stab b)
  have hd' : (cxd c : ℚ) ≠ 0 := by exact_mod_cast hd
  have : q (cX c) = (cxd c : ℚ)⁻¹ • ((cxd c : ℚ) • q (cX c)) := by rw [smul_smul, inv_mul_cancel₀ hd', one_smul]
  rw [this]
  exact stab210.smul_mem _ hsum

/-- **`W210` is stable under `so(7, B)`.** -/
theorem W210_stable {X : M7} (hX : X ∈ soB) {T : T3} (hT : T ∈ W210) : actQ X T ∈ W210 := by
  have hle : span ℚ (Set.range fun b => q (cX b)) ≤ stab210 := span_le.mpr (Set.range_subset_iff.mpr cX_stab)
  exact hle (mem_span_cX hX) T hT

/-! ### Irreducibility -/

/-- The value of a tensor at `(a, b, c)`. -/
def evAt (a b c : Fin 7) : T3 →ₗ[ℚ] ℚ where
  toFun T := T a b c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma evAt_apply (a b c : Fin 7) (T : T3) : evAt a b c T = T a b c := rfl

lemma rows_wT (k : Fin 105) (hk : k ≠ 0) (t : Fin 105) :
    evAt (rpa k) (rpb k) (rpc k) (actL (q (sE (rgen k))) (w210 t)) = if k = t then (rdiag k : ℚ) else 0 := by
  rw [evAt_apply, actL_apply, w210, act_tq]
  simp only [tq, rows_eq k t hk]
  split_ifs <;> simp

lemma hker210 {u : T3} (hu : u ∈ span ℚ (Set.range w210)) (hE : ∀ j, actL (q (sE j)) u = 0) :
    ∃ c : ℚ, u = c • w210 0 :=
  ker_of_rows w210 (fun j => actL (q (sE j))) (fun k => evAt (rpa k) (rpb k) (rpc k)) rgen (fun k => (rdiag k : ℚ))
    rows_wT (fun k hk => by exact_mod_cast dd_ne.2.2.2 k hk) hu hE

lemma wT0_ne : w210 0 ≠ 0 := fun h => by
  have := congrFun (congrFun (congrFun h 0) 0) 1
  simp only [w210, tq, wZ_top] at this
  exact one_ne_zero (by exact_mod_cast this)

/-- **The 105 basis tensors are independent.** -/
theorem wT_li : LinearIndependent ℚ w210 :=
  li_of_rows w210 (fun j => actL (q (sE j))) (fun k => evAt (rpa k) (rpb k) (rpc k)) rgen (fun k => (rdiag k : ℚ))
    rows_wT (fun k hk => by exact_mod_cast dd_ne.2.2.2 k hk) wT0_ne

/-- **`dim W210 = 105`.** -/
theorem finrank_W210 : Module.finrank ℚ W210 = 105 := by
  rw [W210, finrank_span_eq_card wT_li, Fintype.card_fin]

lemma hE210 (j : Fin 3) (t : Fin 105) :
    actL (q (sE j)) (w210 t) ∈ span ℚ (w210 '' {s | ht105 t < ht105 s}) := by
  rw [actL_apply, E_wT]
  refine sum_mem fun m _ => ?_
  by_cases h0 : ecf j t m = 0
  · rw [h0, Int.cast_zero, zero_div, zero_smul]
    exact zero_mem _
  · exact smul_mem _ _ (subset_span ⟨_, E_up j t m h0, rfl⟩)

lemma hgen210 (k : Fin 105) (hk : k ≠ 0) :
    w210 k ∈ span ℚ ((fun p : Fin 3 × Fin 105 => actL (q (sF p.1)) (w210 p.2)) '' {p | p.2 < k}) := by
  have hd : (gdd k : ℚ) ≠ 0 := by exact_mod_cast dd_ne.2.2.1 k
  have : w210 k = (gdd k : ℚ)⁻¹ • ((gdd k : ℚ) • w210 k) := by rw [smul_smul, inv_mul_cancel₀ hd, one_smul]
  rw [this, G_wT k hk]
  refine smul_mem _ _ (sum_mem fun m _ => ?_)
  by_cases h0 : gcf k m = 0
  · rw [h0, Int.cast_zero, zero_smul]
    exact zero_mem _
  · exact smul_mem _ _ (subset_span ⟨(ggen k m, gix k m), gen_lt k m h0, rfl⟩)

/-- **`W = (210)` is irreducible under `so(7, B)`.** -/
theorem W210_irr {S : Submodule ℚ T3} (hS : S ≤ W210) (hs : ∀ X ∈ soB, ∀ T ∈ S, actQ X T ∈ S) :
    S = ⊥ ∨ S = W210 := by
  by_cases hne : S = ⊥
  · exact Or.inl hne
  exact Or.inr (hw_irr (n := 104) w210 ht105 (fun j => actL (q (sE j))) (fun j => actL (q (sF j))) hE210
    (fun u hu hE => hker210 hu hE) hgen210 hS (fun j x hx => hs _ (q_soB _ (sE_so j)) x hx)
    (fun j x hx => hs _ (q_soB _ (sF_so j)) x hx) hne)

/-! ### The conditions and the Casimir -/

/-- The tensors of `V₇ ⊗ ⋀²V₇` with cyclic sum `0` and `B`-trace `0`. -/
def cond210 : Submodule ℚ T3 where
  carrier := {T | (∀ a b c, T a c b = -T a b c) ∧ (∀ a b c, T a b c + T b c a + T c a b = 0) ∧
    ∀ c, ∑ a, ∑ b, (Bf a b : ℚ) * T a b c = 0}
  add_mem' {S T} hS hT := ⟨fun a b c => by
      show S a c b + T a c b = -(S a b c + T a b c)
      rw [hS.1, hT.1]; ring,
    fun a b c => by simp only [Pi.add_apply]; linarith [hS.2.1 a b c, hT.2.1 a b c],
    fun c => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hS.2.2, hT.2.2, add_zero]⟩
  zero_mem' := ⟨fun _ _ _ => by simp, fun _ _ _ => by simp, fun _ => by simp⟩
  smul_mem' r T hT := ⟨fun a b c => by
      show r * T a c b = -(r * T a b c)
      rw [hT.1]; ring,
    fun a b c => by simp only [Pi.smul_apply, smul_eq_mul]; linear_combination r * hT.2.1 a b c,
    fun c => by
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← mul_zero r, ← hT.2.2 c, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring⟩

/-- **`W210` lies in `V₇ ⊗ ⋀²V₇`, with cyclic sum `0` and `B`-trace `0`.** -/
theorem W210_cond : W210 ≤ cond210 := by
  refine span_le.mpr (Set.range_subset_iff.mpr fun k => ⟨fun a b c => ?_, fun a b c => ?_, fun c => ?_⟩)
  · show (wZ k a c b : ℚ) = -(wZ k a b c : ℚ)
    rw [wZ_anti k a b c, Int.cast_neg]
  · have := (cond_wZ k).1 a b c
    simp only [w210, tq]
    exact_mod_cast this
  · have := (cond_wZ k).2 c
    simp only [w210, tq]
    exact_mod_cast this

lemma casT_wT0 : casT (w210 0) = (9 : ℚ) • w210 0 := by
  funext a b c
  rw [w210, casT_tq, cas_top]
  simp only [Pi.smul_apply, smul_eq_mul, tq]
  push_cast
  ring

lemma casT_W210_mem {T : T3} (hT : T ∈ W210) : casT T ∈ W210 := by
  rw [casT_apply]
  exact W210.sum_mem fun b _ => W210.smul_mem _ (W210_stable (cX_mem _) (W210_stable (cX_mem _) hT))

/-- **`C = 9` on `(210)`** (`9 = 5 G(210)`). -/
theorem casT_W210 : ∀ T ∈ W210, casT T = (9 : ℚ) • T := by
  intro T hT
  refine sub_eq_zero.mp ?_
  have := eq_zero_of_irr (fun X => X ∈ soB) actL actL (W := W210) (fun U hU hs => W210_irr hU hs)
    (fun X hX T hT => W210_stable hX hT) (h := casT - (9 : ℚ) • LinearMap.id)
    (fun X hX T _ => by
      have e : ∀ Y : T3, actL X Y = actQ X Y := fun _ => rfl
      rw [LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply,
        LinearMap.id_apply, LinearMap.id_apply, map_sub, map_smul, e, e, casT_comm hX T])
    (wT_mem 0) wT0_ne (by simp [casT_wT0]) T hT
  simpa using this

/-- **Racah's `W = (210)`**: a 105-dimensional `so(7, B)`-stable subspace of `V₇ ⊗ ⋀²V₇` (cyclic sum and
`B`-trace `0`), irreducible, with Casimir `9`; with `so7_casimir_W` the seven values `0, 3, 5, 6, 7, 9, 12` on
`(000), (100), (110), (111), (200), (210), (300)` are distinct, and the `W` of `f²` and `f³` are all built. -/
theorem so7_W210 :
    W210 ≤ cond210 ∧ Module.finrank ℚ W210 = 105 ∧ (∀ X ∈ soB, ∀ T ∈ W210, actQ X T ∈ W210) ∧
    (∀ S : Submodule ℚ T3, S ≤ W210 → (∀ X ∈ soB, ∀ T ∈ S, actQ X T ∈ S) → S = ⊥ ∨ S = W210) ∧
    (∀ T ∈ W210, casT T = (9 : ℚ) • T) ∧ [(0 : ℚ), 3, 5, 6, 7, 9, 12].Nodup :=
  ⟨W210_cond, finrank_W210, fun _ hX _ hT => W210_stable hX hT, fun _ hS hs => W210_irr hS hs, casT_W210,
    by norm_num⟩

end G2Phi
