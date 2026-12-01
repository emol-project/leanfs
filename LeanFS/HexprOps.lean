import LeanFS.OpSpan
import LeanFS.HexprOrb
import LeanFS.OrbAnn
import LeanFS.Nu
import LeanFS.SixJSum

/-!
# The operators of one orbital (stage E2 in the exterior algebra)

One orbital of hexpr is `⋀ᵏ (V 1)`, `k = 0, 1, 2` (dimensions `1, 2, 1`), with the conventions `DOrb`. Its operators
`⋀ᵏ → ⋀ᵏ'` are the 9 frames `(k, k')`, `16 = 4²` dimensions in all.
* `orb_span` : **every operator of a frame is in the span of the components of tensor operators** (`op_span`).
* `orb_top_unique`, `orb_top_zero` : in a frame, the tensor operators of a channel `z` are the real multiples of one
  (the coupling `z ⊗ ch k → ch k'`), or zero without a coupling.
* `orb_count` : **the channels of the frames, each counted with its `z + 1` components, give `16`**: the frames
  `(0,0), (1,1), (2,2)` and `(0,2), (2,0)` have the channel `0`, the frame `(1,1)` also `1`, and `(0,1), (1,2), (1,0),
  (2,1)` the channel `1/2`. So the 16 components of hexpr's ten one-orbital operators (`1+2+2+1+1+1+3+2+2+1`) span all
  operators once each of them is nonzero in its frame and they are triangular across the frames.
* `cTOp`, `aTOp` : creation `a†` and annihilation `ã` (the contraction with the invariant form `bl`) as tensor
  operators of rank `1/2`; `cTOp_ne`, `aTOp_ne` : nonzero on their frames; `half_create`, `half_ann` : **in the frames
  `(0,1), (1,2)` every tensor operator of rank `1/2` is a multiple of `a†`, in `(1,0), (2,1)` of `ã`**.
-/

open TensorProduct exteriorPower Corep Su2Corep

namespace Hexpr

open Su2Coupling RacahGeneral

/-- The corepresentation on ⋀ᵏ (V 1). -/
noncomputable abbrev ext1 (k : ℕ) : Cor anti (⋀[ℂ]^k (V 1)) := extCor grading (spin 1) k

/-- **Every operator of one orbital is in the span of the components of tensor operators.** -/
theorem orb_span (k k' : ℕ) (f : ⋀[ℂ]^k (V 1) →ₗ[ℂ] ⋀[ℂ]^k' (V 1)) :
    f ∈ Submodule.span ℂ (comps spin (ext1 k) (ext1 k')) :=
  op_span sysSU2 (β := sysSU2.bil (co 0)) (fun x => sysSU2.bil_nondeg unit_SU2 x)
    (fun x => sysSU2.bil_inv unit_SU2 x) (DOrb k) (DOrb k') f

lemma cnt_one {k : ℕ} (hk : k ≤ 2) : cnt k = 1 := by interval_cases k <;> rfl

lemma cnt_pos {k : ℕ} (hk : k ≤ 2) : 0 < cnt k := by rw [cnt_one hk]; exact Nat.one_pos

/-- `⋀ᵏ` has one label, `k ≤ 2`. -/
lemma orb_label {k : ℕ} (hk : k ≤ 2) (i : Σ x, ROrb k x) : i = ⟨chOrb k, r0 k (cnt_pos hk)⟩ := by
  obtain ⟨x, ⟨j, hx⟩⟩ := i
  subst hx
  have : Subsingleton (Fin (cnt k)) := by rw [cnt_one hk]; infer_instance
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext (Subsingleton.elim _ _)))

/-- **In a frame, the tensor operators of a channel are the real multiples of one.** -/
theorem orb_top_unique {k k' z : ℕ} (hk : k ≤ 2) (hk' : k' ≤ 2) (p : Lab z (chOrb k) (chOrb k'))
    (T : TOp spin z (ext1 k) (ext1 k')) : ∃ c : ℝ, T.1 = (c : ℂ) • ((DOrb k').b _ (r0 k' (cnt_pos hk')) ∘ₗ
      (coup z (chOrb k)).a _ p ∘ₗ ((DOrb k).a _ (r0 k (cnt_pos hk))).lTensor (V z)) :=
  top_unique sysSU2 (DOrb k) (DOrb k') _ _ (orb_label hk) (orb_label hk') p T

theorem orb_top_zero {k k' z : ℕ} (hk : k ≤ 2) (hk' : k' ≤ 2) (hL : IsEmpty (Lab z (chOrb k) (chOrb k')))
    (T : TOp spin z (ext1 k) (ext1 k')) : T.1 = 0 :=
  top_zero sysSU2 (DOrb k) (DOrb k') _ _ (orb_label hk) (orb_label hk') hL T

lemma chOrb_le (k : ℕ) : chOrb k ≤ 1 := by
  unfold chOrb; split <;> omega

/-- No channel above `1` (spin `1`) between the states of one orbital. -/
lemma lab_empty {z x y : ℕ} (hz : 2 < z) (hx : x ≤ 1) (hy : y ≤ 1) : IsEmpty (Lab z x y) :=
  ⟨fun p => by have := lab_le p; omega⟩

/-- **The count**: the channels of the nine frames, with their `z + 1` components, give `16 = 4²`. -/
theorem orb_count : ∑ k : Fin 3, ∑ k' : Fin 3, ∑ z : Fin 3,
    Fintype.card (Lab z (chOrb k) (chOrb k')) * ((z : ℕ) + 1) = 16 := by decide

/-! ### Creation and annihilation as tensor operators of rank `1/2` -/

/-- `a†`: creation, `V 1 ⊗ ⋀ᵏ → ⋀ᵏ⁺¹`. -/
noncomputable def cTOp (k : ℕ) : TOp spin 1 (ext1 k) (ext1 (k + 1)) := ⟨create (V 1) k, comm_create k⟩

/-- `ã`: the contraction with the invariant form, `V 1 ⊗ ⋀ᵏ⁺¹ → ⋀ᵏ`. -/
noncomputable def aTOp (k : ℕ) : TOp spin 1 (ext1 (k + 1)) (ext1 k) :=
  ⟨conT (bl 1) k, comm_conT (hg := grading) (bl 1) (sysSU2.bil_inv unit_SU2 1) k⟩

lemma one_ne (v : V 1) (hv : v ≠ 0) : ιMulti ℂ 1 ![v] ≠ 0 := fun h => hv (by
  have := congrArg (oneEquiv ℂ (V 1)) h
  rwa [oneEquiv_ιMulti, map_zero] at this)

lemma mono_ne (i : Fin 2) : mono 1 i ≠ 0 := (mono_li₁ 1).ne_zero i

lemma zero_ne : ιMulti ℂ 0 (![] : Fin 0 → V 1) ≠ 0 := fun h => by
  have := congrArg (zeroEquiv ℂ (V 1)) h
  rw [zeroEquiv_ιMulti, map_zero] at this
  exact one_ne_zero this

lemma e12_ne : e12 ≠ 0 := fun h => by
  have := θ0_e12
  rw [h, map_zero] at this
  exact zero_ne_one this

/-- `a†` is nonzero on the frames `(0,1)` and `(1,2)`. -/
theorem cTOp_ne {k : ℕ} (hk : k ≤ 1) : (cTOp k).1 ≠ 0 := by
  interval_cases k
  · intro h
    have e := LinearMap.congr_fun h (mono 1 0 ⊗ₜ ιMulti ℂ 0 ![])
    rw [LinearMap.zero_apply] at e
    change create (V 1) 0 _ = 0 at e
    rw [create_det] at e
    exact one_ne (mono 1 0) (mono_ne 0) (by rw [← e])
  · intro h
    have e := LinearMap.congr_fun h (mono 1 0 ⊗ₜ ιMulti ℂ 1 ![mono 1 1])
    rw [LinearMap.zero_apply] at e
    change create (V 1) 1 _ = 0 at e
    rw [create_det] at e
    exact e12_ne (by rw [e12, ← e])

lemma bl01 : bl 1 (mono 1 0) (mono 1 1) ≠ 0 := by
  rw [bil_mono]; norm_num [Nat.factorial]

lemma bl10 : bl 1 (mono 1 1) (mono 1 0) ≠ 0 := by
  rw [bil_mono]; norm_num [Nat.factorial]

lemma bl11 : bl 1 (mono 1 1) (mono 1 1) = 0 := by
  rw [bil_mono]; norm_num

/-- `ã` is nonzero on the frames `(1,0)` and `(2,1)`. -/
theorem aTOp_ne {k : ℕ} (hk : k ≤ 1) : (aTOp k).1 ≠ 0 := by
  interval_cases k
  · intro h
    have e := LinearMap.congr_fun h (mono 1 0 ⊗ₜ ιMulti ℂ 1 ![mono 1 1])
    rw [LinearMap.zero_apply] at e
    change conT (bl 1) 0 _ = 0 at e
    rw [conT_tmul, con_det, Fin.sum_univ_one] at e
    simp only [Fin.val_zero, pow_zero, one_mul, Matrix.cons_val_zero] at e
    have := smul_eq_zero.mp e
    rcases this with h1 | h1
    · exact bl01 h1
    · exact zero_ne (by rw [← h1]; congr 1)
  · intro h
    have e := LinearMap.congr_fun h (mono 1 1 ⊗ₜ e12)
    rw [LinearMap.zero_apply] at e
    change conT (bl 1) 1 _ = 0 at e
    rw [conT_tmul, e12, con_det, Fin.sum_univ_two] at e
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      bl11, mul_zero, zero_smul, add_zero] at e
    have := smul_eq_zero.mp e
    rcases this with h1 | h1
    · exact bl10 h1
    · exact one_ne (mono 1 1) (mono_ne 1) (by rw [← h1]; congr 1)

/-- **In the frames `(0,1)`, `(1,2)` every tensor operator of rank `1/2` is a multiple of `a†`.** -/
theorem half_create {k : ℕ} (hk : k ≤ 1) (p : Lab 1 (chOrb k) (chOrb (k + 1)))
    (T : TOp spin 1 (ext1 k) (ext1 (k + 1))) : ∃ d : ℂ, T.1 = d • (cTOp k).1 :=
  top_mult sysSU2 (DOrb k) (DOrb (k + 1)) _ _ (orb_label (by omega)) (orb_label (by omega)) p T (cTOp k) (cTOp_ne hk)

/-- **In the frames `(1,0)`, `(2,1)` every tensor operator of rank `1/2` is a multiple of `ã`.** -/
theorem half_ann {k : ℕ} (hk : k ≤ 1) (p : Lab 1 (chOrb (k + 1)) (chOrb k))
    (T : TOp spin 1 (ext1 (k + 1)) (ext1 k)) : ∃ d : ℂ, T.1 = d • (aTOp k).1 :=
  top_mult sysSU2 (DOrb (k + 1)) (DOrb k) _ _ (orb_label (by omega)) (orb_label (by omega)) p T (aTOp k) (aTOp_ne hk)

end Hexpr
