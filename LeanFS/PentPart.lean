import LeanFS.PentMat

/-!
# The pentagon of a table that lists only part of the 6-Γ blocks

`PentMat.pentagon` asks that every block of the table recouples (`IsSix`). The tables of the linear groups are cut off
(`Λ ≤ 4`, `Ω ≤ 7/2` for the 6-Γ), so some blocks are missing. The proof uses only the blocks that occur in the
equation, and this is stated here.

* `SixAt B s G a b c d` : the block `(a b c d)` recouples.
* **`pentagonAt`** : the pentagon equation for `a b c d e` and the trees `((ab)_x c)_y d`, `a(b(cd)_h)_g`, from the
  blocks `(a b c y)`, `(x c d e)`, and `(a f d e)`, `(b c d g')`, `(a b h' e)` for the labels `f`, `g'`, `h'` that occur
  in the trees.
-/

open Matrix
open scoped Kronecker

namespace PentMat

variable {K : Type*} [CommRing K] {C : Type*} [Fintype C]
variable {V : C → Type*} [∀ x, Fintype (V x)] [∀ x, DecidableEq (V x)]
variable {M : C → C → C → Type*} [∀ x y z, Fintype (M x y z)]
variable (B : ∀ x y z, M x y z → Matrix (V x × V y) (V z) K)

/-- The block `(a b c d)` recouples: `s L i = ∑ j, G i j • R j`. -/
def SixAt (s : K) (G : ∀ a b c d : C, Matrix (Lx M a b c d) (Rx M a b c d) K) (a b c d : C) : Prop :=
  ∀ i : Lx M a b c d, s • ltr B a b c d i = ∑ j, G a b c d i j • rtr' B a b c d j

variable (a b c d e : C)
variable {s : K} {G : ∀ a b c d : C, Matrix (Lx M a b c d) (Rx M a b c d) K}

/-- `move12` from one block. -/
theorem move12At (x : C) (r : M a b x) (y : C) (i : M x c y) (q : M y d e)
    (hG : SixAt B s G a b c y) :
    s • T1 B a b c d e x r y i q = ∑ j : Rx M a b c y, G a b c y ⟨x, r, i⟩ j • T2 B a b c d e y j.1 j.2.1 j.2.2 q := by
  simp only [T1, T2]
  rw [← Matrix.smul_mul, ← smul_kronecker, hG, sum_kron, Matrix.sum_mul]
  simp only [Matrix.smul_mul, Prod.mk.eta, Sigma.eta]

/-- `move23` from one block. -/
theorem move23At (y f : C) (rf : M b c f) (ry : M a f y) (q : M y d e)
    (hG : SixAt B s G a f d e) :
    s • T2 B a b c d e y f rf ry q = ∑ j : Rx M a f d e, G a f d e ⟨y, ry, q⟩ j • T3 B a b c d e f rf j.1 j.2.1 j.2.2 := by
  rw [T2_eq, ← Matrix.mul_smul, hG, Matrix.mul_sum]
  simp only [Matrix.mul_smul, W_rtr']

/-- `move34` from one block. -/
theorem move34At (f : C) (rf : M b c f) (g : C) (rg : M f d g) (q : M a g e)
    (hG : SixAt B s G b c d g) :
    s • T3 B a b c d e f rf g rg q = ∑ j : Rx M b c d g, G b c d g ⟨f, rf, rg⟩ j • T4 B a b c d e j.1 g j.2.1 j.2.2 q := by
  rw [T3, ← sub_smul', ← Matrix.smul_mul, ← kronecker_smul, hG, kron_sum, Matrix.sum_mul, sub_sum]
  simp only [Matrix.smul_mul, sub_smul', T3_rtr']

/-- `move15` from one block. -/
theorem move15At (x : C) (r : M a b x) (y : C) (i : M x c y) (q : M y d e)
    (hG : SixAt B s G x c d e) :
    s • T1 B a b c d e x r y i q = ∑ j : Rx M x c d e, G x c d e ⟨y, i, q⟩ j • T5 B a b c d e x j.1 r j.2.1 j.2.2 := by
  rw [T1_eq, ← Matrix.mul_smul, hG, Matrix.mul_sum]
  simp only [Matrix.mul_smul, U_rtr']

/-- `move54` from one block. -/
theorem move54At (x h : C) (r : M a b x) (r1 : M c d h) (q : M x h e)
    (hG : SixAt B s G a b h e) :
    s • T5 B a b c d e x h r r1 q = ∑ j : Rx M a b h e, G a b h e ⟨x, r, q⟩ j • T4 B a b c d e h j.1 r1 j.2.1 j.2.2 := by
  rw [T5_eq, ← sub_smul', ← Matrix.mul_smul, hG, Matrix.mul_sum, sub_sum]
  simp only [Matrix.mul_smul, sub_smul', W5_rtr']

/-! ## The pentagon -/

variable (Bd : ∀ x y z, M x y z → Matrix (V z) (V x × V y) K)
variable [DecidableEq C] [∀ x y z, DecidableEq (M x y z)]

/-- **The pentagon equation from the blocks that occur in it.** -/
theorem pentagonAt
    (hself : ∀ x y z (r r' : M x y z), Bd x y z r * B x y z r' = if r = r' then s ^ 2 • (1 : Matrix (V z) (V z) K) else 0)
    (hne : ∀ x y z z' (r : M x y z) (r' : M x y z'), z ≠ z' → Bd x y z r * B x y z' r' = 0)
    (hK : ∀ t : K, s ^ 6 * t = 0 → t = 0) (v : V e)
    (x : C) (r : M a b x) (y : C) (i : M x c y) (q : M y d e)
    (h : C) (r1 : M c d h) (g : C) (r2 : M b h g) (q2 : M a g e)
    (h1 : SixAt B s G a b c y) (h2 : ∀ f, M b c f → M a f y → SixAt B s G a f d e)
    (h3 : ∀ f g', M b c f → M f d g' → M a g' e → SixAt B s G b c d g') (h4 : SixAt B s G x c d e)
    (h5 : ∀ h', M c d h' → M x h' e → SixAt B s G a b h' e) :
    s * ∑ q1 : M x h e, G x c d e ⟨y, i, q⟩ ⟨h, r1, q1⟩ * G a b h e ⟨x, r, q1⟩ ⟨g, r2, q2⟩ =
      ∑ f : C, ∑ rf : M b c f, ∑ ry : M a f y, ∑ rg : M f d g,
        G a b c y ⟨x, r, i⟩ ⟨f, rf, ry⟩ * G a f d e ⟨y, ry, q⟩ ⟨g, rg, q2⟩ * G b c d g ⟨f, rf, rg⟩ ⟨h, r1, r2⟩ := by
  -- the coefficient of the tree k = (h, g, r1, r2, q2)
  set P := T4d a b c d e Bd h g r1 r2 q2 with hP
  have φT4 : ∀ (h' g' : C) (r1' : M c d h') (r2' : M b h' g') (q' : M a g' e),
      cf P v (T4 B a b c d e h' g' r1' r2' q') =
        if (⟨h, g, r1, r2, q2⟩ : I4 M b c d a e) = ⟨h', g', r1', r2', q'⟩ then s ^ 6 else 0 := by
    intro h' g' r1' r2' q'
    rw [cf_eq, hP, orth4 B a b c d e Bd hself hne]
    split_ifs <;> simp
  -- the path through (ab)(cd)
  have hA : cf P v (s • s • T1 B a b c d e x r y i q) =
      s ^ 6 * ∑ q1 : M x h e, G x c d e ⟨y, i, q⟩ ⟨h, r1, q1⟩ * G a b h e ⟨x, r, q1⟩ ⟨g, r2, q2⟩ := by
    rw [move15At B a b c d e x r y i q h4, smul_sum_smul, cf_sum]
    have m5 := fun j : Rx M x c d e => move54At B a b c d e x j.1 r j.2.1 j.2.2 (h5 j.1 j.2.1 j.2.2)
    simp only [m5]
    simp only [cf_sum, φT4]
    rw [Fintype.sum_sigma, Fintype.sum_eq_single h]
    swap
    · intro h' hh
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [Finset.sum_eq_zero, mul_zero]
      intro j _
      rw [ite_eq_right (by intro he; cases he; exact hh rfl), mul_zero]
    rw [Fintype.sum_prod_type, Fintype.sum_eq_single r1]
    swap
    · intro r1' hr
      refine Finset.sum_eq_zero fun q1 _ => ?_
      rw [Finset.sum_eq_zero, mul_zero]
      intro j _
      rw [ite_eq_right (by intro he; cases he; exact hr rfl), mul_zero]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q1 _ => ?_
    rw [Fintype.sum_sigma, Fintype.sum_eq_single g]
    swap
    · intro g' hg
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [ite_eq_right (by intro he; cases he; exact hg rfl), mul_zero]
    rw [Fintype.sum_prod_type, Fintype.sum_eq_single r2]
    swap
    · intro r2' hr
      refine Finset.sum_eq_zero fun q' _ => ?_
      rw [ite_eq_right (by intro he; cases he; exact hr rfl), mul_zero]
    rw [Fintype.sum_eq_single q2]
    swap
    · intro q' hq
      rw [ite_eq_right (by intro he; cases he; exact hq rfl), mul_zero]
    rw [ite_eq_left rfl]
    dsimp only
    ring
  -- the path through (a(bc))d and a((bc)d)
  have hB : cf P v (s • s • s • T1 B a b c d e x r y i q) =
      s ^ 6 * ∑ f : C, ∑ rf : M b c f, ∑ ry : M a f y, ∑ rg : M f d g,
        G a b c y ⟨x, r, i⟩ ⟨f, rf, ry⟩ * G a f d e ⟨y, ry, q⟩ ⟨g, rg, q2⟩ * G b c d g ⟨f, rf, rg⟩ ⟨h, r1, r2⟩ := by
    rw [move12At B a b c d e x r y i q h1, smul_sum_smul, smul_sum_smul, cf_sum]
    have m2 := fun j : Rx M a b c y => move23At B a b c d e y j.1 j.2.1 j.2.2 q (h2 j.1 j.2.1 j.2.2)
    simp only [m2]
    simp only [smul_sum_smul]
    have m3 := fun (j : Rx M a b c y) (l : Rx M a j.1 d e) =>
      move34At B a b c d e j.1 j.2.1 l.1 l.2.1 l.2.2 (h3 j.1 l.1 j.2.1 l.2.1 l.2.2)
    simp only [m3]
    simp only [cf_sum, φT4]
    rw [Fintype.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun rf _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ry _ => ?_
    rw [Fintype.sum_sigma, Fintype.sum_eq_single g]
    swap
    · intro g' hg
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [Finset.sum_eq_zero, mul_zero]
      intro j _
      rw [ite_eq_right (by intro he; cases he; exact hg rfl), mul_zero]
    rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun rg _ => ?_
    rw [Fintype.sum_eq_single q2]
    swap
    · intro q' hq
      rw [Finset.sum_eq_zero, mul_zero]
      intro j _
      rw [ite_eq_right (by intro he; cases he; exact hq rfl), mul_zero]
    rw [Fintype.sum_sigma, Fintype.sum_eq_single h]
    swap
    · intro h' hh
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [ite_eq_right (by intro he; cases he; exact hh rfl), mul_zero]
    rw [Fintype.sum_prod_type, Fintype.sum_eq_single r1]
    swap
    · intro r1' hr
      refine Finset.sum_eq_zero fun r2' _ => ?_
      rw [ite_eq_right (by intro he; cases he; exact hr rfl), mul_zero]
    rw [Fintype.sum_eq_single r2]
    swap
    · intro r2' hr
      rw [ite_eq_right (by intro he; cases he; exact hr rfl), mul_zero]
    rw [ite_eq_left rfl]
    dsimp only
    ring
  have hAB : cf P v (s • s • s • T1 B a b c d e x r y i q) = s * cf P v (s • s • T1 B a b c d e x r y i q) :=
    cf_smul P v s _
  rw [hA, hB] at hAB
  exact sub_eq_zero.mp (hK _ (by linear_combination -hAB))

end PentMat
