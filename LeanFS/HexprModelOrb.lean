import LeanFS.HexprModel

/-!
# The operators of one orbital on the basis, and the couplings (stage H5)

* `St`, `FB1` : the four states of one orbital (empty, `α`, `β`, both) as a basis of its exterior powers.
* `rep_C`, `rep_Ab`, `rep_At`, `rep_I` : creation, annihilation and the identity on these states.
* `cgK`, `isCg_coup` : **the unitary couplings in the bases `v_q` are Racah's coefficients over `√normK`**
  (`emb_racah`), as numbers `Q4`.
-/

open TensorProduct exteriorPower Corep

namespace Hexpr

open Su2Corep Su2Coupling RacahGeneral

/-- The states of one orbital: empty, `α`, `β`, both. -/
inductive St
  | e | u | d | f
deriving DecidableEq

instance : Fintype St :=
  ⟨⟨(([St.e, St.u, St.d, St.f] : List St) : Multiset St), by decide⟩, fun s => by cases s <;> decide⟩

def cnt1 : St → ℕ
  | .e => 0
  | .u => 1
  | .d => 1
  | .f => 2

noncomputable def vec1 : ∀ s, ⋀[ℂ]^(cnt1 s) (V 1)
  | .e => vac
  | .u => s1 (mono 1 0)
  | .d => s1 (mono 1 1)
  | .f => e12

lemma vk1 (q : Fin 2) : vk 1 q = mono 1 q := by
  fin_cases q <;> simp [vk]

lemma vk0 : vk 0 0 = mono 0 0 := by simp [vk]

/-- **The basis of one orbital.** -/
noncomputable def FB1 : FB (V 1) where
  S := St
  ft := inferInstance
  de := inferInstance
  cnt := cnt1
  vec := vec1
  ext := fun {W} _ _ l f g h => by
    match l with
    | 0 =>
      refine LinearMap.ext fun w => ?_
      obtain ⟨u, rfl⟩ := (e0.trans (zeroEquiv ℂ (V 1)).symm).surjective w
      have hu : (e0.trans (zeroEquiv ℂ (V 1)).symm) u = e0 u • vac := by
        change b0 u = _
        conv_lhs => rw [v0_eq u, map_smul, b0_mono]
      rw [hu, map_smul, map_smul]
      exact congrArg _ (h St.e rfl)
    | 1 =>
      have hb : f ∘ₗ b1 = g ∘ₗ b1 := vk_ext _ _ fun q => by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, vk1, b1_val]
        fin_cases q
        · exact h St.u rfl
        · exact h St.d rfl
      refine LinearMap.ext fun w => ?_
      obtain ⟨v, rfl⟩ := (oneEquiv ℂ (V 1)).symm.surjective w
      exact LinearMap.congr_fun hb v
    | 2 =>
      refine LinearMap.ext fun w => ?_
      obtain ⟨u, rfl⟩ := b2_bij.2 w
      rw [v0_eq u, map_smul, map_smul, map_smul, b2_e]
      exact congrArg _ (h St.f rfl)
    | k + 3 => exact LinearMap.ext fun w => by rw [wedge_zero k w, map_zero, map_zero]

lemma va_e : FB1.vecAt 0 St.e = vac := FB.vecAt_self FB1 St.e
lemma va_u : FB1.vecAt 1 St.u = s1 (mono 1 0) := FB.vecAt_self FB1 St.u
lemma va_d : FB1.vecAt 1 St.d = s1 (mono 1 1) := FB.vecAt_self FB1 St.d
lemma va_f : FB1.vecAt 2 St.f = e12 := FB.vecAt_self FB1 St.f

/-! ### Creation, annihilation, the identity -/

/-- Creation: `q = 0` is `α`, `q = 1` is `β`. -/
def mC (q : Fin 2) : St → List (St × Q4)
  | .e => if q = 0 then [(.u, Q4.ofQ 1)] else [(.d, Q4.ofQ 1)]
  | .u => if q = 0 then [] else [(.f, Q4.ofQ (-1))]
  | .d => if q = 0 then [(.f, Q4.ofQ 1)] else []
  | .f => []

lemma two_same (v : V 1) : ιMulti ℂ 2 ![v, v] = 0 :=
  (ιMulti ℂ 2).map_eq_zero_of_eq ![v, v] (i := 0) (j := 1) rfl (by decide)

lemma two_swap : ιMulti ℂ 2 ![mono 1 1, mono 1 0] = -e12 := by
  have h := (ιMulti ℂ 2 (M := V 1)).map_swap ![mono 1 0, mono 1 1] (i := 0) (j := 1) (by decide)
  rw [e12, ← h]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem rep_C : Rep FB1 Cb mC := by
  refine rep_of_shift 1 sCb ?_ ?_
  · intro q s p hp
    rcases q with ⟨_ | _ | q, hq⟩
    · cases s <;> first | exact absurd hp List.not_mem_nil | (obtain rfl := List.mem_singleton.mp hp; rfl)
    · cases s <;> first | exact absurd hp List.not_mem_nil | (obtain rfl := List.mem_singleton.mp hp; rfl)
    · omega
  · intro q s l' hl
    obtain rfl : l' = cnt1 s + 1 := by
      have : (l' : ℤ) = cnt1 s + 1 := hl
      omega
    rcases q with ⟨_ | _ | q, hq⟩
    · cases s
      · change Cb 0 1 (vk 1 0 ⊗ₜ vac) = FB1.sem 1 [(St.u, Q4.ofQ 1)]
        rw [vk1, c0, FB.sem_cons, FB.sem_nil, va_u]
        simp
      · change Cb 1 2 (vk 1 0 ⊗ₜ s1 (mono 1 0)) = FB1.sem 2 []
        rw [vk1, c1, two_same, FB.sem_nil]
      · change Cb 1 2 (vk 1 0 ⊗ₜ s1 (mono 1 1)) = FB1.sem 2 [(St.f, Q4.ofQ 1)]
        rw [vk1, c1, FB.sem_cons, FB.sem_nil, va_f]
        simp [e12]
      · change Cb 2 3 (vk 1 0 ⊗ₜ e12) = FB1.sem 3 []
        rw [wedge_zero 0 (Cb 2 3 _), FB.sem_nil]
    · cases s
      · change Cb 0 1 (vk 1 1 ⊗ₜ vac) = FB1.sem 1 [(St.d, Q4.ofQ 1)]
        rw [vk1, c0, FB.sem_cons, FB.sem_nil, va_d]
        simp
      · change Cb 1 2 (vk 1 1 ⊗ₜ s1 (mono 1 0)) = FB1.sem 2 [(St.f, Q4.ofQ (-1))]
        rw [vk1, c1, two_swap, FB.sem_cons, FB.sem_nil, va_f, Q4.eval_ofQ, add_zero]
        push_cast
        module
      · change Cb 1 2 (vk 1 1 ⊗ₜ s1 (mono 1 1)) = FB1.sem 2 []
        rw [vk1, c1, two_same, FB.sem_nil]
      · change Cb 2 3 (vk 1 1 ⊗ₜ e12) = FB1.sem 3 []
        rw [wedge_zero 0 (Cb 2 3 _), FB.sem_nil]
    · omega

lemma blv11 : bl 1 (mono 1 1) (mono 1 1) = 0 := by rw [bil_mono]; norm_num

/-- Annihilation by the form `bl` (Lean's `Ab`; hexpr's `ã` is `2 Ab`). -/
def mAb (q : Fin 2) : St → List (St × Q4)
  | .e => []
  | .u => if q = 0 then [] else [(.e, Q4.ofQ (-1 / 2))]
  | .d => if q = 0 then [(.e, Q4.ofQ (1 / 2))] else []
  | .f => if q = 0 then [(.u, Q4.ofQ (-1 / 2))] else [(.d, Q4.ofQ (-1 / 2))]

theorem rep_Ab : Rep FB1 Ab mAb := by
  refine rep_of_shift (-1) sAb ?_ ?_
  · intro q s p hp
    rcases q with ⟨_ | _ | q, hq⟩
    · cases s <;> first | exact absurd hp List.not_mem_nil | (obtain rfl := List.mem_singleton.mp hp; rfl)
    · cases s <;> first | exact absurd hp List.not_mem_nil | (obtain rfl := List.mem_singleton.mp hp; rfl)
    · omega
  · intro q s l' hl
    have hl' : (l' : ℤ) = cnt1 s + -1 := hl
    rcases q with ⟨_ | _ | q, hq⟩
    · cases s
      · simp [cnt1] at hl'
      · obtain rfl : l' = 0 := by simp [cnt1] at hl'; omega
        change Ab 1 0 (vk 1 0 ⊗ₜ s1 (mono 1 0)) = FB1.sem 0 []
        rw [vk1, a0, blv00, zero_smul, FB.sem_nil]
      · obtain rfl : l' = 0 := by simp [cnt1] at hl'; omega
        change Ab 1 0 (vk 1 0 ⊗ₜ s1 (mono 1 1)) = FB1.sem 0 [(St.e, Q4.ofQ (1 / 2))]
        rw [vk1, a0, blv01, FB.sem_cons, FB.sem_nil, va_e]
        simp
      · obtain rfl : l' = 1 := by simp [cnt1] at hl'; omega
        change Ab 2 1 (vk 1 0 ⊗ₜ ιMulti ℂ 2 ![mono 1 0, mono 1 1]) = FB1.sem 1 [(St.u, Q4.ofQ (-1 / 2))]
        rw [vk1, a1, blv00, blv01, FB.sem_cons, FB.sem_nil, va_u]
        simp
        module
    · cases s
      · simp [cnt1] at hl'
      · obtain rfl : l' = 0 := by simp [cnt1] at hl'; omega
        change Ab 1 0 (vk 1 1 ⊗ₜ s1 (mono 1 0)) = FB1.sem 0 [(St.e, Q4.ofQ (-1 / 2))]
        rw [vk1, a0, blv10, FB.sem_cons, FB.sem_nil, va_e]
        simp
      · obtain rfl : l' = 0 := by simp [cnt1] at hl'; omega
        change Ab 1 0 (vk 1 1 ⊗ₜ s1 (mono 1 1)) = FB1.sem 0 []
        rw [vk1, a0, blv11, zero_smul, FB.sem_nil]
      · obtain rfl : l' = 1 := by simp [cnt1] at hl'; omega
        change Ab 2 1 (vk 1 1 ⊗ₜ ιMulti ℂ 2 ![mono 1 0, mono 1 1]) = FB1.sem 1 [(St.d, Q4.ofQ (-1 / 2))]
        rw [vk1, a1, blv10, blv11, FB.sem_cons, FB.sem_nil, va_d]
        simp
    · omega

/-- hexpr's `ã`. -/
theorem rep_At : Rep FB1 At (fun q s => scaleL (Q4.ofQ 2) (mAb q s)) :=
  rep_smul rep_Ab (Q4.ofQ 2) (by simp)

theorem rep_I : Rep FB1 Iop (fun _ s => [(s, Q4.ofQ 1)]) := fun q s l' => by
  obtain rfl : q = 0 := Fin.fin_one_eq_zero q
  change idBlk (V 1) (FB1.cnt s) l' (e0 (vk 0 0) ⊗ₜ FB1.vec s) = _
  rw [vk0, e0_mono]
  exact idBlk_vec FB1 s l'

/-! ### The couplings -/

/-- **The unitary coupling in the bases `v_q`**: Racah's coefficient over `√normK`. -/
def cgK (a b p q : ℕ) (q1 : Fin (a + 1)) (q2 : Fin (b + 1)) : Q4 :=
  (Q4.ofQ (racahV a b p q (q1, q2) / normK a b p)).mul (Q4.sq (normK a b p))

lemma cg_scalar (a b p q : ℕ) (x : Idx a b) (hs : Q4.IsSq (Q4.sq (normK a b p)) (normK a b p)) :
    (mu a b p)⁻¹ * ((kf a b p : ℝ) * (racahV a b p q x : ℝ)) = (cgK a b p q x.1 x.2).eval := by
  have hk : (kf a b p : ℝ) ≠ 0 := by exact_mod_cast (kf_pos a b p).ne'
  have hn : (0 : ℝ) < normK a b p := by exact_mod_cast normK_pos a b p
  have hsq : √(normK a b p : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn).ne'
  rw [cgK, Q4.eval_mul, Q4.eval_ofQ, Q4.eval_sq hs, mu]
  push_cast
  rw [mul_inv, div_mul_eq_mul_div, eq_div_iff hn.ne']
  field_simp
  rw [Real.sq_sqrt hn.le]
  ring

theorem isCg_coup {a b θ : ℕ} (p : Lab a b θ) (hs : Q4.IsSq (Q4.sq (normK a b p.1)) (normK a b p.1)) :
    IsCg ((sysU.coup a b).b θ p) (fun q q1 q2 => cgK a b p.1 q q1 q2) := by
  obtain ⟨p, rfl⟩ := p
  intro q
  have hp := p.2
  have h : (coup a b).b (chan a b p) ⟨p, rfl⟩ (vk (chan a b p) q) = _ :=
    emb_racah (n₁ := a) (n₂ := b) (p := p) (by omega) (by omega) q
  rw [sysSU2.scale_b, LinearMap.smul_apply]
  refine (congrArg _ h).trans ?_
  rw [Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun q1 _ => ?_
  rw [Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun q2 _ => ?_
  rw [smul_smul, smul_smul, ← cg_scalar a b p q (q1, q2) hs]
  congr 1
  rw [kf]
  push_cast
  ring

end Hexpr
