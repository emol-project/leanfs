import LeanFS.G2Dec

/-!
# `B` is the only `SO(3)`-invariant bilinear form on the `f` orbitals (stage 235)

In the basis of `G2Phi`, a bilinear form `S` (a matrix, not assumed symmetric) with `XᵀS + SX = 0` for `X = L_z`,
`L₋` is `S₀₆ B` (**`inv2_eq_B`**): `L_z` gives `(6 - i - j) S_ij = 0`, so only the antidiagonal survives, and `L₋`
gives `S_{a, 6-a} + S_{a-1, 7-a} = 0`, the alternating signs of `B = antidiag(1, -1, …, 1)`. So the form kept by
`so(7, B)` (and by `g₂ ⊂ so(B)`) is fixed by the `l = 3` `so(3)` alone (**`soB_eq_inv`**: a form invariant under
`so(B)` is a multiple of `B`).
-/

namespace G2Phi

open Matrix

set_option maxHeartbeats 1000000 in
/-- **The invariant bilinear forms are the line of `B`.** -/
theorem inv2_eq_B {S : M7} (hz : (q Lz)ᵀ * S + S * q Lz = 0) (hm : (q Lm)ᵀ * S + S * q Lm = 0) :
    S = S 0 6 • q Bf := by
  have ez : ∀ i j, ((q Lz)ᵀ * S + S * q Lz) i j = 0 := fun i j => by rw [hz]; rfl
  have em : ∀ i j, ((q Lm)ᵀ * S + S * q Lm) i j = 0 := fun i j => by rw [hm]; rfl
  have s00 : S 0 0 = 0 := by
    have := ez 0 0; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this; norm_num [q, Lz] at this; linarith
  have s01 : S 0 1 = 0 := by
    have := ez 0 1; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this; norm_num [q, Lz] at this; linarith
  have s02 : S 0 2 = 0 := by
    have := ez 0 2; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this; norm_num [q, Lz] at this; linarith
  have s03 : S 0 3 = 0 := by
    have := ez 0 3; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this; norm_num [q, Lz] at this; linarith
  have s04 : S 0 4 = 0 := by
    have := ez 0 4; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this; norm_num [q, Lz] at this; linarith
  have s05 : S 0 5 = 0 := by
    have := ez 0 5; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this; norm_num [q, Lz] at this; linarith
  have s10 : S 1 0 = 0 := by
    have := ez 1 0; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this; norm_num [q, Lz] at this; linarith
  have s11 : S 1 1 = 0 := by
    have := ez 1 1; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this; norm_num [q, Lz] at this; linarith
  have s12 : S 1 2 = 0 := by
    have := ez 1 2; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this; norm_num [q, Lz] at this; linarith
  have s13 : S 1 3 = 0 := by
    have := ez 1 3; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this; norm_num [q, Lz] at this; linarith
  have s14 : S 1 4 = 0 := by
    have := ez 1 4; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this; norm_num [q, Lz] at this; linarith
  have s16 : S 1 6 = 0 := by
    have := ez 1 6; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this; norm_num [q, Lz] at this; linarith
  have s20 : S 2 0 = 0 := by
    have := ez 2 0; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this; norm_num [q, Lz] at this; linarith
  have s21 : S 2 1 = 0 := by
    have := ez 2 1; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this; norm_num [q, Lz] at this; linarith
  have s22 : S 2 2 = 0 := by
    have := ez 2 2; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this; norm_num [q, Lz] at this; linarith
  have s23 : S 2 3 = 0 := by
    have := ez 2 3; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this; norm_num [q, Lz] at this; linarith
  have s25 : S 2 5 = 0 := by
    have := ez 2 5; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this; norm_num [q, Lz] at this; linarith
  have s26 : S 2 6 = 0 := by
    have := ez 2 6; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this; norm_num [q, Lz] at this; linarith
  have s30 : S 3 0 = 0 := by
    have := ez 3 0; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this; norm_num [q, Lz] at this; linarith
  have s31 : S 3 1 = 0 := by
    have := ez 3 1; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this; norm_num [q, Lz] at this; linarith
  have s32 : S 3 2 = 0 := by
    have := ez 3 2; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this; norm_num [q, Lz] at this; linarith
  have s34 : S 3 4 = 0 := by
    have := ez 3 4; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this; norm_num [q, Lz] at this; linarith
  have s35 : S 3 5 = 0 := by
    have := ez 3 5; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this; norm_num [q, Lz] at this; linarith
  have s36 : S 3 6 = 0 := by
    have := ez 3 6; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this; norm_num [q, Lz] at this; linarith
  have s40 : S 4 0 = 0 := by
    have := ez 4 0; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this; norm_num [q, Lz] at this; linarith
  have s41 : S 4 1 = 0 := by
    have := ez 4 1; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this; norm_num [q, Lz] at this; linarith
  have s43 : S 4 3 = 0 := by
    have := ez 4 3; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this; norm_num [q, Lz] at this; linarith
  have s44 : S 4 4 = 0 := by
    have := ez 4 4; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this; norm_num [q, Lz] at this; linarith
  have s45 : S 4 5 = 0 := by
    have := ez 4 5; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this; norm_num [q, Lz] at this; linarith
  have s46 : S 4 6 = 0 := by
    have := ez 4 6; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this; norm_num [q, Lz] at this; linarith
  have s50 : S 5 0 = 0 := by
    have := ez 5 0; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this; norm_num [q, Lz] at this; linarith
  have s52 : S 5 2 = 0 := by
    have := ez 5 2; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this; norm_num [q, Lz] at this; linarith
  have s53 : S 5 3 = 0 := by
    have := ez 5 3; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this; norm_num [q, Lz] at this; linarith
  have s54 : S 5 4 = 0 := by
    have := ez 5 4; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this; norm_num [q, Lz] at this; linarith
  have s55 : S 5 5 = 0 := by
    have := ez 5 5; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this; norm_num [q, Lz] at this; linarith
  have s56 : S 5 6 = 0 := by
    have := ez 5 6; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this; norm_num [q, Lz] at this; linarith
  have s61 : S 6 1 = 0 := by
    have := ez 6 1; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this; norm_num [q, Lz] at this; linarith
  have s62 : S 6 2 = 0 := by
    have := ez 6 2; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this; norm_num [q, Lz] at this; linarith
  have s63 : S 6 3 = 0 := by
    have := ez 6 3; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this; norm_num [q, Lz] at this; linarith
  have s64 : S 6 4 = 0 := by
    have := ez 6 4; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this; norm_num [q, Lz] at this; linarith
  have s65 : S 6 5 = 0 := by
    have := ez 6 5; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this; norm_num [q, Lz] at this; linarith
  have s66 : S 6 6 = 0 := by
    have := ez 6 6; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this; norm_num [q, Lz] at this; linarith
  have s15 : S 1 5 = -1 * S 0 6 := by
    have := em 0 5; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this; norm_num [q, Lm] at this; linarith
  have s24 : S 2 4 = 1 * S 0 6 := by
    have := em 1 4; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this; norm_num [q, Lm] at this; linarith
  have s33 : S 3 3 = -1 * S 0 6 := by
    have := em 2 3; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this; norm_num [q, Lm] at this; linarith
  have s42 : S 4 2 = 1 * S 0 6 := by
    have := em 3 2; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this; norm_num [q, Lm] at this; linarith
  have s51 : S 5 1 = -1 * S 0 6 := by
    have := em 4 1; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this; norm_num [q, Lm] at this; linarith
  have s60 : S 6 0 = 1 * S 0 6 := by
    have := em 5 0; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven] at this; norm_num [q, Lm] at this; linarith
  ext i j
  fin_cases i <;> fin_cases j <;> simp [q, Bf] <;> linarith

/-- **`so(B)` is fixed by `so(3)`**: the forms `S` with `XᵀS + SX = 0` for all `X ∈ so(B)` are multiples of `B`. -/
theorem soB_eq_inv {S : M7} (hS : ∀ X ∈ soB, Xᵀ * S + S * X = 0) : S = S 0 6 • q Bf := by
  have hLz : q Lz ∈ soB := g2_le_soB (bQ_mem (Sum.inl 2))
  have hLm : q Lm ∈ soB := g2_le_soB (bQ_mem (Sum.inl 1))
  exact inv2_eq_B (hS _ hLz) (hS _ hLm)

end G2Phi
