import LeanFS.RacahGauge
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-!
# The tetrahedral group A₄: `3 ⊗ 3` contains `3` twice

The vector representation `T` of A₄: generators `diag (1, -1, -1)` and the cyclic shift.
Couplings `T ⊗ T → T` form a two-dimensional space. Two natural bases: the "oriented" one
`c 0, c 1` and the symmetric/antisymmetric one `c 0 ± c 1`. They differ by a matrix that is
not diagonal, so no choice of signs relates the two conventions.
Entries of the 6j are in `ℚ(ω)`, `ω² + ω + 1 = 0`.
-/

open Matrix Kronecker

namespace ExampleA4

/-- `ℚ(ω)`, with `ω² = -1 - ω`; equality is decidable. -/
abbrev Kω := QuadraticAlgebra ℚ (-1) (-1)
def ω : Kω := ⟨0, 1⟩
theorem ω_rel : ω * ω + ω + 1 = 0 := by decide +kernel

/-- Signs of `diag (1, -1, -1)`. -/
def sg : Fin 3 → ℚ := ![1, -1, -1]

/-- A tensor `T ⊗ T → T` (output `o`, inputs `v w`) commutes with both generators. -/
def Equivariant (t : Fin 3 → Fin 3 → Fin 3 → ℚ) : Prop :=
  (∀ o v w, sg v * sg w * t o v w = sg o * t o v w) ∧
  (∀ o v w, t (o + 1) (v + 1) (w + 1) = t o v w)

/-- `c 0 = v_{o+1} w_{o+2}`, `c 1 = v_{o+2} w_{o+1}`. -/
def c (s : Fin 2) (o v w : Fin 3) : ℚ :=
  if s = 0 then (if v = o + 1 ∧ w = o + 2 then 1 else 0)
  else (if v = o + 2 ∧ w = o + 1 then 1 else 0)

theorem c_equivariant (s : Fin 2) : Equivariant (c s) := by
  revert s; unfold Equivariant; decide +kernel

/-- Every coupling `T ⊗ T → T` is a combination of `c 0` and `c 1`: multiplicity two. -/
theorem c_complete (t : Fin 3 → Fin 3 → Fin 3 → ℚ) (ht : Equivariant t) (o v w : Fin 3) :
    t o v w = t 0 1 2 * c 0 o v w + t 0 2 1 * c 1 o v w := by
  obtain ⟨h1, h2⟩ := ht
  have a (o v w : Fin 3) := h1 o v w
  have b0 (v w : Fin 3) := h2 0 v w
  have b1 (v w : Fin 3) := h2 1 v w
  have key : ∀ v w : Fin 3, t 0 v w = t 0 1 2 * c 0 0 v w + t 0 2 1 * c 1 0 v w := by
    intro v w
    have e := a 0 v w
    have e1 := a 1 (v + 1) (w + 1)
    have e2 := a 2 (v + 1 + 1) (w + 1 + 1)
    have f1 := b0 v w
    have f2 := b1 (v + 1) (w + 1)
    fin_cases v <;> fin_cases w <;> simp [sg, c] at * <;> linarith
  have shift : ∀ s o v w, c s (o + 1) (v + 1) (w + 1) = c s o v w := by decide +kernel
  fin_cases o
  · exact key v w
  · have := h2 0 (v + 2) (w + 2)
    have e3 : ∀ x : Fin 3, x + 2 + 1 = x := by decide
    have s0 := shift 0 0 (v + 2) (w + 2)
    have s1 := shift 1 0 (v + 2) (w + 2)
    rw [e3, e3] at this s0 s1
    show t (0 + 1) v w = t 0 1 2 * c 0 (0 + 1) v w + t 0 2 1 * c 1 (0 + 1) v w
    rw [this, s0, s1]
    exact key _ _
  · have := h2 1 (v + 2) (w + 2)
    have t2 := h2 0 (v + 1) (w + 1)
    have e3 : ∀ x : Fin 3, x + 2 + 1 = x := by decide
    have e4 : ∀ x : Fin 3, x + 1 + 1 = x + 2 := by decide
    have s0 := shift 0 1 (v + 2) (w + 2)
    have s1 := shift 1 1 (v + 2) (w + 2)
    have r0 := shift 0 0 (v + 1) (w + 1)
    have r1 := shift 1 0 (v + 1) (w + 1)
    rw [e3, e3] at this s0 s1
    rw [e4, e4] at t2 r0 r1
    show t (1 + 1) v w = t 0 1 2 * c 0 (1 + 1) v w + t 0 2 1 * c 1 (1 + 1) v w
    rw [this, s0, s1]
    show t (0 + 1) (v + 2) (w + 2) = t 0 1 2 * c 0 (0 + 1) (v + 2) (w + 2)
      + t 0 2 1 * c 1 (0 + 1) (v + 2) (w + 2)
    rw [t2, r0, r1]
    exact key _ _

/-! ## Permutation of the two arguments -/

/-- Derome–Sharp permutation matrix in the oriented basis: exchange of the two labels. -/
def M : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 1, 0]

theorem swap_c : ∀ s o v w, c s o w v = ∑ s', M s s' * c s' o v w := by decide +kernel

/-- No gauge that is diagonal (one factor for each label) makes `M` diagonal. -/
theorem no_sign_gauge (d : Fin 2 → ℚ) (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d * M * Matrix.diagonal fun i => (d i)⁻¹) 0 1 ≠ 0 := by
  simp [M, Matrix.diagonal_mul, Matrix.mul_diagonal, hd]

/-- The symmetric/antisymmetric basis and its inverse. -/
def P : Matrix (Fin 2) (Fin 2) ℚ := !![1, 1; 1, -1]
def P' : Matrix (Fin 2) (Fin 2) ℚ := !![1/2, 1/2; 1/2, -1/2]

theorem P'_mul_P : P' * P = 1 := by decide +kernel

/-- A matrix gauge does it: the permutation becomes `+1, -1`. -/
theorem matrix_gauge_diagonalizes : P * M * P' = Matrix.diagonal ![1, -1] := by decide +kernel

/-! ## 6j of four `T` -/

/-- `1`, `1'`, `1''` (powers of `ω`): coupling `T ⊗ T → 1_k`. -/
def sing (k v w : Fin 3) : Kω := if v = w then ω ^ ((k : ℕ) * v) else 0
/-- `1_k ⊗ T → T` and `T ⊗ 1_k → T`. -/
def act (k o u : Fin 3) : Kω := if o = u then ω ^ (2 * (k : ℕ) * o) else 0
/-- `c` with entries in `ℚ(ω)`. -/
def cω (s : Fin 2) (o v w : Fin 3) : Kω := algebraMap ℚ Kω (c s o v w)

/-- Labels: the channels `1_k` (no multiplicity) and `T` with two multiplicity labels. -/
abbrev Lab := Fin 3 ⊕ (Fin 2 × Fin 2)

abbrev Tens := Fin 3 → Fin 3 → Fin 3 → Fin 3 → Kω

def left : Lab → Tens
  | .inl k => fun v w u o => sing k v w * act k o u
  | .inr (r, s) => fun v w u o => ∑ x, cω r x v w * cω s o x u

def right : Lab → Tens
  | .inl k => fun v w u o => sing k w u * act k o v
  | .inr (r, s) => fun v w u o => ∑ x, cω r x w u * cω s o v x

/-- Three times the 6j matrix. -/
def F3 : Lab → Lab → Kω
  | .inl _, .inl _ => 1
  | .inl k, .inr (r, s) =>
      if r = s then 0 else 3 * ω ^ ((if r = 0 then 2 else 1) * (k : ℕ))
  | .inr (r, s), .inl k =>
      if r = s then 0 else ω ^ ((if r = 0 then 2 else 1) * (k : ℕ))
  | .inr (r, s), .inr (r', s') => if r = s ∧ r' = s' ∧ r ≠ r' then 3 else 0

/-- The 6j matrix. -/
def F6 : Matrix Lab Lab Kω := fun i j => algebraMap ℚ Kω (1 / 3) * F3 i j

theorem a4_recoup_entry : ∀ i v w u o, left i v w u o = ∑ j, F6 i j * right j v w u o := by
  decide +kernel

theorem a4_recoup : RacahGauge.IsRecoup left right F6 := by
  funext i v w u o
  rw [a4_recoup_entry i v w u o]
  simp [RacahGauge.gauge, Finset.sum_apply]

/-- `sing` and `act` are intertwiners: `diag (1,-1,-1)` acts by 1 on `1_k`, the shift by a
power of `ω`, and the powers for `sing` and `act` cancel. -/
theorem sing_act_equivariant : ∀ k v w : Fin 3,
    (sg v * sg w : ℚ) • sing k v w = sing k v w ∧
    sing k (v + 1) (w + 1) = ω ^ (k : ℕ) * sing k v w ∧
    (sg v * sg w : ℚ) • act k v w = act k v w ∧
    ω ^ (k : ℕ) * act k (v + 1) (w + 1) = act k v w := by
  decide +kernel

/-- Dual family of `right`. -/
def dual : Lab → Tens
  | .inl k => fun v w u o =>
      algebraMap ℚ Kω (1 / 9) * (if w = u then ω ^ (2 * (k : ℕ) * w) else 0) *
        (if o = v then ω ^ ((k : ℕ) * o) else 0)
  | .inr (r, s) => fun v w u o => algebraMap ℚ Kω (1 / 3) * ∑ x, cω r x w u * cω s o v x

theorem dual_right : ∀ i j,
    ∑ v, ∑ w, ∑ u, ∑ o, dual i v w u o * right j v w u o = if i = j then 1 else 0 := by
  decide +kernel

/-- The 6j matrix is the only one for these couplings. -/
theorem a4_unique (F' : Matrix Lab Lab Kω) (h : RacahGauge.IsRecoup left right F') :
    F' = F6 := by
  have key : ∀ F : Matrix Lab Lab Kω, RacahGauge.IsRecoup left right F → ∀ i k,
      F i k = ∑ v, ∑ w, ∑ u, ∑ o, dual k v w u o * left i v w u o := by
    intro F hF i k
    have e (v w u o : Fin 3) : left i v w u o = ∑ j, F i j * right j v w u o := by
      have := congrFun (congrFun (congrFun (congrFun (congrFun hF i) v) w) u) o
      simpa only [RacahGauge.gauge, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
    have step : ∑ v, ∑ w, ∑ u, ∑ o, dual k v w u o * left i v w u o
        = ∑ j, F i j * ∑ v, ∑ w, ∑ u, ∑ o, dual k v w u o * right j v w u o := by
      simp only [e, Finset.mul_sum]
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun j _ => by ring
    rw [step]
    simp only [dual_right, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
  ext1 i k
  rw [key F' h, key F6 a4_recoup]

/-- The `T`–`T` block: labels are pairs of multiplicity labels. -/
def blockTT : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ := fun a b =>
  if a.1 = a.2 ∧ b.1 = b.2 ∧ a.1 ≠ b.1 then 1 else 0

theorem blockTT_eq : ∀ a b, F6 (.inr a) (.inr b) = algebraMap ℚ Kω (blockTT a b) := by
  decide +kernel

/-- A 6j that is zero in one convention and `1/2` in another: no phases can do this. -/
theorem sixj_not_phase : blockTT (0, 0) (0, 0) = 0 ∧
    ((P ⊗ₖ P) * blockTT * (P' ⊗ₖ P')) (0, 0) (0, 0) = 1 / 2 := by
  decide +kernel

/-- Phases keep a zero a zero. -/
theorem phase_keeps_zero (a b : Fin 2 × Fin 2 → ℚ) (i j) (h : blockTT i j = 0) :
    (Matrix.diagonal a * blockTT * Matrix.diagonal b) i j = 0 := by
  simp [Matrix.diagonal_mul, Matrix.mul_diagonal, h]

end ExampleA4
