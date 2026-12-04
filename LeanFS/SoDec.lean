import LeanFS.G2Dec

/-!
# `so(7, B) = l = 1 ⊕ l = 3 ⊕ l = 5` (stage 232, step C4a of `notes/PLAN_fshell_20261203.md`)

In the basis of `G2Phi` the invariant symmetric form is `B = antidiag(1, -1, …, 1)` and `so(B)` is Racah's
`so(7) = span(V¹, V³, V⁵)`:

* **`soB_coord_zero`**, **`finrank_soB`**: an element of `so(B)` is fixed by its 21 entries `X_ij`, `i + j < 6`
  (`fs`), and `dim so(7, B) = 21`.
* `Zv k` (`k = 0, …, 6`): an integer highest-weight vector `Z₀` of weight `3` in `so(B)` and its lowerings, with
  the `sl₂` relations (`Z_top`, `Z_bot`, `Z_low`, `Z_z`, `Z_up`) and doubled Casimir `24 = 2·3·4` (`cas_Z`).
* **`soB_eq_sup`**, **`disjoint_g2_V3`**: `so(B) = g₂ ⊕ V₃`, `V₃ = span(Z_k)` of dimension `7` (`finrank_V3`); with
  `G2Dec`, `so(B) = V₁ ⊕ V₃ ⊕ V₅`.
* **`mem_V3_iff`**: `V₃` is the Casimir eigenspace `l(l + 1) = 12` in `so(B)`; `ad_V3`: it is stable under `ad L`.

The integer facts are `decide +kernel`; numbers from `checks/check_g2dec.py --lean`.
-/

namespace G2Phi

open Matrix

/-! ### Integer data -/

/-- **The `l = 3` part of `so(B)`**: `Z₀` and `Z_{k+1} = [L₋, Z_k]`. -/
def Zv : Fin 7 → Matrix (Fin 7) (Fin 7) ℤ := ![
  !![0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 2, 0, 0; 0, 0, 0, 0, 0, 2, 0; 0, 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0],
  !![0, 0, (-1), 0, 0, 0, 0; 0, 0, 0, (-1), 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0],
  !![0, 1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, (-1), 0, 0, 0; 0, 0, 0, 0, (-1), 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 0, 0, 0],
  !![(-1), 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, (-1), 0, 0; 0, 0, 0, 0, 0, (-1), 0; 0, 0, 0, 0, 0, 0, 1],
  !![0, 0, 0, 0, 0, 0, 0; (-2), 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, (-2), 0],
  !![0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; (-2), 0, 0, 0, 0, 0, 0; 0, (-1), 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 2, 0, 0],
  !![0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; (-1), 0, 0, 0, 0, 0, 0; 0, (-1), 0, 0, 0, 0, 0; 0, 0, (-1), 0, 0, 0, 0; 0, 0, 0, (-1), 0, 0, 0]]

/-- The 21 entries `X_ij`, `i + j < 6`. -/
def fs : Fin 21 → Fin 7 × Fin 7 := ![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 2), (4, 0), (4, 1), (5, 0)]

/-- The coordinates of `L±`, `L_z`, `Y_k`, `Z_k` at the entries `fs`, inverted up to the factor `84`. -/
def NsF : Matrix (Fin 21) (Fin 21) ℤ := !![0, 0, 18, 0, 0, 0, 0, 0, (-2), 0, 0, 0, 0, 0, 0, 0, 0, (-28), 0, 0, 0;
  3, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 56, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, (-28), 0, 0, 0, 0, 0, 0, 0, 0, (-56), 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 56, 0, 0, 0, 0, 0, 0, 0, 0, 28, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, (-84), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 84, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 18, 0, 0, 0, 0, 0, 0, 0, (-2), 0, 0, 0, 0, 0, 0, 0, 0, (-28), 0, 0;
  0, 0, 12, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 28, 0, 0, 0;
  3, 0, 0, 0, 0, 0, 0, (-18), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 28, 0, 0, 0, 0, 0, 0, 0, 0, (-28), 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, (-28), 0, 0, 0, 0, 0, 0, 0, 0, 28, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-2), 0, 0, 0, 0, 0, 0, 0, 0, (-28), 0;
  0, 30, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 6, 0, 0, 0, 0, 0, (-10), 0, 0, 0, 0, 0, 0, 0, 0, 28, 0, 0, 0;
  3, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, (-28), 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-2), 0, 0, 0, 0, 0, 0, 0, 0, (-28);
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, (-28), 0;
  0, 36, 0, 0, 0, 0, 0, 0, 0, (-4), 0, 0, 0, 0, 0, 0, 0, 0, 28, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-2), 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, (-56);
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-2), 0, 0, 0, 0, 0, 0, 0]

theorem Z_so : ∀ k, (Zv k)ᵀ * Bf + Bf * Zv k = 0 := by decide +kernel

theorem Z_top : adZ Lp (Zv 0) = 0 := by decide +kernel

theorem Z_bot : adZ Lm (Zv 6) = 0 := by decide +kernel

theorem Z_low : ∀ k : Fin 6, adZ Lm (Zv k.castSucc) = Zv k.succ := by decide +kernel

theorem Z_z : ∀ k : Fin 7, adZ Lz (Zv k) = (3 - (k : ℤ)) • Zv k := by decide +kernel

theorem Z_up : ∀ k : Fin 6, adZ Lp (Zv k.succ) = (((k : ℤ) + 1) * (6 - k)) • Zv k.castSucc := by decide +kernel

/-- **The Casimir on the `l = 3` part**: `2 · 3 · 4 = 24`. -/
theorem cas_Z : ∀ k, casZ (Zv k) = 24 • Zv k := by decide +kernel

/-- The 21 integer matrices `L₊, L₋, L_z, Y₀, …, Y₁₀, Z₀, …, Z₆`. -/
def cZ : (Fin 3 ⊕ Fin 11) ⊕ Fin 7 → Matrix (Fin 7) (Fin 7) ℤ := Sum.elim bZ Zv

/-- The position of a label in `0, …, 20`. -/
def cidx (s : (Fin 3 ⊕ Fin 11) ⊕ Fin 7) : Fin 21 := finSumFinEquiv (Sum.map finSumFinEquiv id s)

theorem cZ_inv : ∀ s s', ∑ t, cZ s (fs t).1 (fs t).2 * NsF t (cidx s') = if s = s' then 84 else 0 := by
  decide +kernel

/-! ### Over `ℚ` -/

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The 21 matrices over `ℚ`. -/
abbrev cQ (s : (Fin 3 ⊕ Fin 11) ⊕ Fin 7) : M7 := q (cZ s)

/-- **The 21 matrices are linearly independent.** -/
theorem cQ_li : LinearIndependent ℚ cQ := by
  rw [Fintype.linearIndependent_iff]
  intro g hg s'
  have he : ∀ t, ∑ s, g s * (cZ s (fs t).1 (fs t).2 : ℚ) = 0 := fun t => by
    have := congrFun (congrFun hg (fs t).1) (fs t).2
    simpa [Matrix.sum_apply, cQ, q, RingHom.mapMatrix_apply, Matrix.map_apply] using this
  have h84 : g s' * 84 = ∑ t, (∑ s, g s * (cZ s (fs t).1 (fs t).2 : ℚ)) * (NsF t (cidx s') : ℚ) := by
    simp only [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    have hs : ∀ s, ∑ t, (cZ s (fs t).1 (fs t).2 : ℚ) * (NsF t (cidx s') : ℚ) =
        if s = s' then 84 else 0 := fun s => by
      have := congrArg (Int.cast : ℤ → ℚ) (cZ_inv s s')
      push_cast at this
      rw [this]
    simp only [hs, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [he, zero_mul, Finset.sum_const_zero] at h84
  linarith

/-- `V₃ = span(Z₀, …, Z₆)`. -/
def V3 : Submodule ℚ M7 := Submodule.span ℚ (Set.range (cQ ∘ Sum.inr))

lemma q_soB (X : Matrix (Fin 7) (Fin 7) ℤ) (h : Xᵀ * Bf + Bf * X = 0) : q X ∈ soB := by
  show (q X)ᵀ * q Bf + q Bf * q X = 0
  have h' := congrArg (Int.castRingHom ℚ).mapMatrix h
  rwa [map_add, map_mul, map_mul, map_zero, RingHom.mapMatrix_apply (Int.castRingHom ℚ) Xᵀ,
    Matrix.transpose_map, ← RingHom.mapMatrix_apply] at h'

lemma cQ_mem (s : (Fin 3 ⊕ Fin 11) ⊕ Fin 7) : cQ s ∈ soB := by
  rcases s with s | k
  · exact g2_le_soB (bQ_mem s)
  · exact q_soB _ (Z_so k)

set_option maxHeartbeats 1000000 in
/-- **An element of `so(B)` with zero entries at `i + j < 6` vanishes.** -/
theorem soB_coord_zero {X : M7} (hX : X ∈ soB) (hz : ∀ t, X (fs t).1 (fs t).2 = 0) : X = 0 := by
  have h : Xᵀ * q Bf + q Bf * X = 0 := hX
  have e : ∀ i j, (Xᵀ * q Bf + q Bf * X) i j = 0 := fun i j => by rw [h]; rfl
  have x00 : X 0 0 = 0 := hz 0
  have x01 : X 0 1 = 0 := hz 1
  have x02 : X 0 2 = 0 := hz 2
  have x03 : X 0 3 = 0 := hz 3
  have x04 : X 0 4 = 0 := hz 4
  have x05 : X 0 5 = 0 := hz 5
  have x10 : X 1 0 = 0 := hz 6
  have x11 : X 1 1 = 0 := hz 7
  have x12 : X 1 2 = 0 := hz 8
  have x13 : X 1 3 = 0 := hz 9
  have x14 : X 1 4 = 0 := hz 10
  have x20 : X 2 0 = 0 := hz 11
  have x21 : X 2 1 = 0 := hz 12
  have x22 : X 2 2 = 0 := hz 13
  have x23 : X 2 3 = 0 := hz 14
  have x30 : X 3 0 = 0 := hz 15
  have x31 : X 3 1 = 0 := hz 16
  have x32 : X 3 2 = 0 := hz 17
  have x40 : X 4 0 = 0 := hz 18
  have x41 : X 4 1 = 0 := hz 19
  have x50 : X 5 0 = 0 := hz 20
  have x06 : X 0 6 = 0 := by
    have := e 6 6
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this
    norm_num [q, Bf] at this
    linarith
  have x15 : X 1 5 = 0 := by
    have := e 5 5
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this
    norm_num [q, Bf] at this
    linarith
  have x16 : X 1 6 = 0 := by
    have := e 5 6
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this
    norm_num [q, Bf] at this
    linarith
  have x24 : X 2 4 = 0 := by
    have := e 4 4
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this
    norm_num [q, Bf] at this
    linarith
  have x25 : X 2 5 = 0 := by
    have := e 4 5
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this
    norm_num [q, Bf] at this
    linarith
  have x26 : X 2 6 = 0 := by
    have := e 4 6
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this
    norm_num [q, Bf] at this
    linarith
  have x33 : X 3 3 = 0 := by
    have := e 3 3
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this
    norm_num [q, Bf] at this
    linarith
  have x34 : X 3 4 = 0 := by
    have := e 3 4
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this
    norm_num [q, Bf] at this
    linarith
  have x35 : X 3 5 = 0 := by
    have := e 3 5
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this
    norm_num [q, Bf] at this
    linarith
  have x36 : X 3 6 = 0 := by
    have := e 3 6
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this
    norm_num [q, Bf] at this
    linarith
  have x42 : X 4 2 = 0 := by
    have := e 2 2
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this
    norm_num [q, Bf] at this
    linarith
  have x43 : X 4 3 = 0 := by
    have := e 2 3
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this
    norm_num [q, Bf] at this
    linarith
  have x44 : X 4 4 = 0 := by
    have := e 2 4
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this
    norm_num [q, Bf] at this
    linarith
  have x45 : X 4 5 = 0 := by
    have := e 2 5
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this
    norm_num [q, Bf] at this
    linarith
  have x46 : X 4 6 = 0 := by
    have := e 2 6
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this
    norm_num [q, Bf] at this
    linarith
  have x51 : X 5 1 = 0 := by
    have := e 1 1
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this
    norm_num [q, Bf] at this
    linarith
  have x52 : X 5 2 = 0 := by
    have := e 1 2
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this
    norm_num [q, Bf] at this
    linarith
  have x53 : X 5 3 = 0 := by
    have := e 1 3
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this
    norm_num [q, Bf] at this
    linarith
  have x54 : X 5 4 = 0 := by
    have := e 1 4
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this
    norm_num [q, Bf] at this
    linarith
  have x55 : X 5 5 = 0 := by
    have := e 1 5
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this
    norm_num [q, Bf] at this
    linarith
  have x56 : X 5 6 = 0 := by
    have := e 1 6
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this
    norm_num [q, Bf] at this
    linarith
  have x60 : X 6 0 = 0 := by
    have := e 0 0
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this
    norm_num [q, Bf] at this
    linarith
  have x61 : X 6 1 = 0 := by
    have := e 0 1
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this
    norm_num [q, Bf] at this
    linarith
  have x62 : X 6 2 = 0 := by
    have := e 0 2
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this
    norm_num [q, Bf] at this
    linarith
  have x63 : X 6 3 = 0 := by
    have := e 0 3
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this
    norm_num [q, Bf] at this
    linarith
  have x64 : X 6 4 = 0 := by
    have := e 0 4
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this
    norm_num [q, Bf] at this
    linarith
  have x65 : X 6 5 = 0 := by
    have := e 0 5
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this
    norm_num [q, Bf] at this
    linarith
  have x66 : X 6 6 = 0 := by
    have := e 0 6
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this
    norm_num [q, Bf] at this
    linarith
  ext i j
  simp only [Matrix.zero_apply]
  fin_cases i <;> fin_cases j <;> assumption

/-- The coordinates on `so(B)`. -/
def coordS : soB →ₗ[ℚ] (Fin 21 → ℚ) where
  toFun X t := (X : M7) (fs t).1 (fs t).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma coordS_injective : Function.Injective coordS := by
  intro X Y hXY
  have hm : (X : M7) - Y ∈ soB := soB.sub_mem X.2 Y.2
  refine Subtype.ext (sub_eq_zero.mp (soB_coord_zero hm fun t => ?_))
  have : (X : M7) (fs t).1 (fs t).2 = (Y : M7) (fs t).1 (fs t).2 := congrFun hXY t
  rw [Matrix.sub_apply, this, sub_self]

lemma span_cQ_le : Submodule.span ℚ (Set.range cQ) ≤ soB.toSubmodule :=
  Submodule.span_le.mpr (by rintro _ ⟨s, rfl⟩; exact cQ_mem s)

/-- **The 21 matrices span `so(B)`.** -/
theorem span_cQ : Submodule.span ℚ (Set.range cQ) = soB.toSubmodule := by
  refine Submodule.eq_of_le_of_finrank_le span_cQ_le ?_
  rw [finrank_span_eq_card cQ_li]
  have h2 : Module.finrank ℚ soB ≤ 21 := by
    have := LinearMap.finrank_le_finrank_of_injective coordS_injective
    simpa using this
  simp only [Fintype.card_sum, Fintype.card_fin]
  exact h2

/-- **`dim so(7, B) = 21`.** -/
theorem finrank_soB : Module.finrank ℚ soB = 21 := by
  have : Module.finrank ℚ soB.toSubmodule = 21 := by
    rw [← span_cQ, finrank_span_eq_card cQ_li]
    simp
  exact this

/-- **`so(B) = g₂ + V₃`.** -/
theorem soB_eq_sup : soB.toSubmodule = g2.toSubmodule ⊔ V3 := by
  rw [← span_cQ, ← span_bQ, V3, ← Submodule.span_union, ← Set.Sum.elim_range]
  congr 2
  ext s
  rcases s with s | s <;> rfl

/-- **`g₂ ∩ V₃ = 0`.** -/
theorem disjoint_g2_V3 : Disjoint g2.toSubmodule V3 := by
  have := (linearIndependent_sum.mp cQ_li).2.2
  rwa [← span_bQ]

theorem finrank_V3 : Module.finrank ℚ V3 = 7 := by
  rw [V3, finrank_span_eq_card (linearIndependent_sum.mp cQ_li).2.1]
  simp

/-- **`so(B) = V₁ ⊕ V₃ ⊕ V₅`.** -/
theorem soB_eq_sup3 : soB.toSubmodule = V1 ⊔ V3 ⊔ V5 := by
  rw [soB_eq_sup, g2_eq_sup, sup_right_comm]

lemma casQ_V3 {X : M7} (hX : X ∈ V3) : casQ X = (24 : ℚ) • X := by
  have : V3 ≤ LinearMap.ker (casQ - (24 : ℚ) • LinearMap.id) := Submodule.span_le.mpr (by
    rintro _ ⟨k, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      Function.comp_apply, cQ, cZ, Sum.elim_inr, casQ_q, cas_Z, map_nsmul]
    rw [ofNat_smul_eq_nsmul (R := ℚ), sub_self])
  have h := this hX
  simpa [sub_eq_zero] using h

/-- **`V₃` is the Casimir eigenspace `l(l + 1) = 12` in `so(B)`** (doubled: `24`). -/
theorem mem_V3_iff {X : M7} : X ∈ V3 ↔ X ∈ soB ∧ casQ X = (24 : ℚ) • X := by
  constructor
  · intro hX
    exact ⟨(soB_eq_sup ▸ Submodule.mem_sup_right hX : X ∈ soB.toSubmodule), casQ_V3 hX⟩
  · rintro ⟨hs, hc⟩
    have hs' : X ∈ (V1 ⊔ V5) ⊔ V3 := by rw [← g2_eq_sup, ← soB_eq_sup]; exact hs
    obtain ⟨y, hy, c, hc3, rfl⟩ := Submodule.mem_sup.mp hs'
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
    rw [map_add, map_add, casQ_V1 ha, casQ_V5 hb, casQ_V3 hc3] at hc
    -- 4a + 60b + 24c = 24(a + b + c) gives 20a = 36b in V₁ ∩ V₅
    have hab : (20 : ℚ) • a = (36 : ℚ) • b := by
      have h1 : (4 : ℚ) • a + (60 : ℚ) • b = (24 : ℚ) • a + (24 : ℚ) • b := by
        rw [smul_add, smul_add] at hc
        exact add_right_cancel hc
      have : (20 : ℚ) • a = (24 : ℚ) • a - (4 : ℚ) • a := by rw [← sub_smul]; norm_num
      rw [this, show (36 : ℚ) • b = (60 : ℚ) • b - (24 : ℚ) • b by rw [← sub_smul]; norm_num]
      rw [sub_eq_sub_iff_add_eq_add, add_comm ((60 : ℚ) • b), ← h1]
    have hm1 : (20 : ℚ) • a ∈ V1 := V1.smul_mem _ ha
    have hm5 : (20 : ℚ) • a ∈ V5 := hab ▸ V5.smul_mem _ hb
    have h0 : (20 : ℚ) • a = 0 := (Submodule.disjoint_def.mp disjoint_V1_V5) _ hm1 hm5
    have ha0 : a = 0 := (smul_eq_zero.mp h0).resolve_left (by norm_num)
    have hb0 : b = 0 := by
      rw [ha0, smul_zero] at hab
      exact (smul_eq_zero.mp hab.symm).resolve_left (by norm_num)
    rw [ha0, hb0, zero_add, zero_add]
    exact hc3

lemma Zq_mem (k : Fin 7) : q (Zv k) ∈ V3 := Submodule.subset_span ⟨k, rfl⟩

/-- **`V₃` is stable under `ad L₊`, `ad L₋`, `ad L_z`.** -/
theorem ad_V3 {X : M7} (hX : X ∈ V3) :
    adQ (q Lp) X ∈ V3 ∧ adQ (q Lm) X ∈ V3 ∧ adQ (q Lz) X ∈ V3 := by
  have key : ∀ A : Matrix (Fin 7) (Fin 7) ℤ, (∀ k, q (adZ A (Zv k)) ∈ V3) → adQ (q A) X ∈ V3 := by
    intro A hA
    have : V3 ≤ V3.comap (adQ (q A)) := Submodule.span_le.mpr (by
      rintro _ ⟨k, rfl⟩
      show adQ (q A) (q (Zv k)) ∈ V3
      rw [adQ, brQ_apply, ← q_adZ]
      exact hA k)
    exact this hX
  refine ⟨key Lp fun k => ?_, key Lm fun k => ?_, key Lz fun k => ?_⟩
  · refine Fin.cases ?_ (fun j => ?_) k
    · rw [Z_top]; simp
    · rw [Z_up, q_smul]; exact V3.smul_mem _ (Zq_mem _)
  · refine Fin.lastCases ?_ (fun j => ?_) k
    · rw [show Fin.last 6 = 6 from rfl, Z_bot]; simp
    · rw [Z_low]; exact Zq_mem _
  · rw [Z_z, q_smul]; exact V3.smul_mem _ (Zq_mem _)

end G2Phi
