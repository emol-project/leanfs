import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic

/-!
# The pentagon of a table of couplings, from its recouplings (stage B4, part P1)

A coupling table gives, for labels `x y z` of irreps, couplings `B x y z r : X_z → X_x ⊗ X_y` (matrices with rows
`V x × V y`), one for each multiplicity label `r : M x y z`, and partners `Bd x y z r` (for a unitary table the
conjugate transposes). Its 6-Γ blocks `G a b c d` recouple the left trees `(ab)c → d` into the right trees
`a(bc) → d` (`IsSix`: `s L i = ∑ j G i j • R j`, with a scale `s`). This is all a table certificate checks
(`TabCertQ.SixZ`); no group acts here.

**`pentagon`**: if the partners are orthogonal to the couplings,
`Bd x y z r * B x y z' r' = δ s² 1` (`hself`, `hne`), then the blocks satisfy the pentagon equation
`s ∑ G^{xcd e} G^{abh e} = ∑ G^{abc y} G^{afd e} G^{bcd g}`
for every five labels `a b c d e` and all intermediate labels and multiplicities. The proof composes the five
moves between the trees of four irreps (`move12`, `move23`, `move34`, `move15`, `move54`: each is a 6-Γ block
put inside a larger tree by Kronecker products), and compares the coefficients of the trees `a(b(cd))`, which
are linearly independent by their partners (`orth4`). Nothing depends on the ring `K` beyond a cancellation.
-/

open Matrix
open scoped Kronecker

namespace PentMat

variable {K : Type*} [CommRing K] {C : Type*} [Fintype C]
variable {V : C → Type*} [∀ x, Fintype (V x)] [∀ x, DecidableEq (V x)]
variable {M : C → C → C → Type*} [∀ x y z, Fintype (M x y z)]

/-! ## Kronecker products and reindexing -/

section Kron

variable {l m n o p q : Type*}

theorem sum_kron {ι : Type*} [Fintype ι] (f : ι → K) (X : ι → Matrix l m K) (Y : Matrix n o K) :
    (∑ j, f j • X j) ⊗ₖ Y = ∑ j, f j • (X j ⊗ₖ Y) := by
  ext ⟨i, i'⟩ ⟨k, k'⟩
  simp [kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul, mul_assoc]

theorem kron_sum {ι : Type*} [Fintype ι] (f : ι → K) (Y : Matrix n o K) (X : ι → Matrix l m K) :
    Y ⊗ₖ (∑ j, f j • X j) = ∑ j, f j • (Y ⊗ₖ X j) := by
  ext ⟨i, i'⟩ ⟨k, k'⟩
  simp [kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum, mul_left_comm]

theorem sub_sum {ι : Type*} [Fintype ι] (X : ι → Matrix l m K) (e : o → l) :
    (∑ j, X j).submatrix e id = ∑ j, (X j).submatrix e id := by
  ext i k
  simp [Matrix.sum_apply]

theorem sub_smul' (t : K) (X : Matrix l m K) (e : o → l) : (t • X).submatrix e id = t • X.submatrix e id :=
  rfl

theorem sub_kron (X : Matrix l m K) (e : o → l) (Y : Matrix n p K) :
    X.submatrix e id ⊗ₖ Y = (X ⊗ₖ Y).submatrix (Prod.map e id) id := by
  ext ⟨i, i'⟩ ⟨k, k'⟩
  rfl

theorem kron_sub (Y : Matrix n p K) (X : Matrix l m K) (e : o → l) :
    Y ⊗ₖ X.submatrix e id = (Y ⊗ₖ X).submatrix (Prod.map id e) id := by
  ext ⟨i, i'⟩ ⟨k, k'⟩
  rfl

theorem sub_mul' [Fintype m] (X : Matrix l m K) (Y : Matrix m n K) (e : o → l) :
    (X * Y).submatrix e id = X.submatrix e id * Y := by
  ext i k
  simp [Matrix.mul_apply]

theorem kron_assoc' {r t : Type*} (A : Matrix l m K) (B : Matrix n o K) (D : Matrix r t K) :
    (A ⊗ₖ B) ⊗ₖ D = (A ⊗ₖ (B ⊗ₖ D)).submatrix (Equiv.prodAssoc l n r) (Equiv.prodAssoc m o t) := by
  ext ⟨⟨i, j⟩, k⟩ ⟨⟨i', j'⟩, k'⟩
  simp [kroneckerMap_apply, mul_assoc]

theorem mul_kron_one [Fintype m] [Fintype p] [DecidableEq p] (P : Matrix l m K) (Q : Matrix m n K) :
    (P * Q) ⊗ₖ (1 : Matrix p p K) = (P ⊗ₖ (1 : Matrix p p K)) * (Q ⊗ₖ (1 : Matrix p p K)) := by
  rw [← mul_kronecker_mul, Matrix.one_mul]

theorem one_kron_mul [Fintype m] [Fintype p] [DecidableEq p] (P : Matrix l m K) (Q : Matrix m n K) :
    (1 : Matrix p p K) ⊗ₖ (P * Q) = ((1 : Matrix p p K) ⊗ₖ P) * ((1 : Matrix p p K) ⊗ₖ Q) := by
  rw [← mul_kronecker_mul, Matrix.one_mul]

theorem one_kron_smul_one [DecidableEq p] [DecidableEq q] (c : K) :
    (1 : Matrix p p K) ⊗ₖ (c • (1 : Matrix q q K)) = c • (1 : Matrix (p × q) (p × q) K) := by
  rw [kronecker_smul, one_kronecker_one]

/-- The coefficient functional `X ↦ (P X) v v`. -/
def cf {n Q : Type*} [Fintype Q] (P : Matrix n Q K) (v : n) (X : Matrix Q n K) : K := ∑ j, P v j * X j v

theorem cf_eq {n Q : Type*} [Fintype Q] (P : Matrix n Q K) (v : n) (X : Matrix Q n K) : cf P v X = (P * X) v v :=
  rfl

theorem cf_sum {n Q ι : Type*} [Fintype Q] [Fintype ι] (P : Matrix n Q K) (v : n) (u : ι → K)
    (X : ι → Matrix Q n K) : cf P v (∑ j, u j • X j) = ∑ j, u j * cf P v (X j) := by
  simp only [cf, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem cf_smul {n Q : Type*} [Fintype Q] (P : Matrix n Q K) (v : n) (t : K) (X : Matrix Q n K) :
    cf P v (t • X) = t * cf P v X := by
  simp only [cf, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem smul_sum_smul {ι : Type*} [Fintype ι] (t : K) (u : ι → K) (X : ι → Matrix l m K) :
    t • ∑ j, u j • X j = ∑ j, u j • t • X j := by
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => smul_comm t (u j) (X j)

end Kron

/-! ## Trees of three irreps and the 6-Γ -/

variable (B : ∀ x y z, M x y z → Matrix (V x × V y) (V z) K)

/-- Labels of the left trees `(ab)c → d`: the intermediate `e` and the multiplicities of `a ⊗ b → e`,
`e ⊗ c → d`. -/
abbrev Lx (M : C → C → C → Type*) (a b c d : C) := Σ e, M a b e × M e c d

/-- Labels of the right trees `a(bc) → d`: the intermediate `f` and the multiplicities of `b ⊗ c → f`,
`a ⊗ f → d`. -/
abbrev Rx (M : C → C → C → Type*) (a b c d : C) := Σ f, M b c f × M a f d

/-- The left tree `(B_ab ⊗ 1) B_ec`. -/
def ltr (a b c d : C) (i : Lx M a b c d) : Matrix ((V a × V b) × V c) (V d) K :=
  (B a b i.1 i.2.1 ⊗ₖ (1 : Matrix (V c) (V c) K)) * B i.1 c d i.2.2

/-- The right tree `(1 ⊗ B_bc) B_af`. -/
def rtr (a b c d : C) (j : Rx M a b c d) : Matrix (V a × (V b × V c)) (V d) K :=
  ((1 : Matrix (V a) (V a) K) ⊗ₖ B b c j.1 j.2.1) * B a j.1 d j.2.2

/-- The right tree with the rows of the left ones. -/
def rtr' (a b c d : C) (j : Rx M a b c d) : Matrix ((V a × V b) × V c) (V d) K :=
  (rtr B a b c d j).submatrix (Equiv.prodAssoc (V a) (V b) (V c)) id

/-- The blocks `G` recouple: `s L i = ∑ j, G i j • R j` for every block. -/
def IsSix (s : K) (G : ∀ a b c d : C, Matrix (Lx M a b c d) (Rx M a b c d) K) : Prop :=
  ∀ a b c d (i : Lx M a b c d), s • ltr B a b c d i = ∑ j, G a b c d i j • rtr' B a b c d j

/-! ## Trees of four irreps -/

section Four

variable (a b c d e : C)

/-- `((a b) c) d ≃ a ((b c) d)`. -/
def σ3 : ((V a × V b) × V c) × V d ≃ V a × ((V b × V c) × V d) :=
  ((Equiv.prodAssoc (V a) (V b) (V c)).prodCongr (Equiv.refl (V d))).trans
    (Equiv.prodAssoc (V a) (V b × V c) (V d))

/-- `((a b) c) d ≃ (a b) (c d)`. -/
def σ5 : ((V a × V b) × V c) × V d ≃ (V a × V b) × (V c × V d) :=
  Equiv.prodAssoc (V a × V b) (V c) (V d)

/-- `((a b) c) d ≃ a (b (c d))`. -/
def σ4 : ((V a × V b) × V c) × V d ≃ V a × (V b × (V c × V d)) :=
  (σ5 a b c d).trans (Equiv.prodAssoc (V a) (V b) (V c × V d))

/-- The tree `((a b)_x c)_y d → e`. -/
def T1 (x : C) (r : M a b x) (y : C) (i : M x c y) (q : M y d e) :
    Matrix (((V a × V b) × V c) × V d) (V e) K :=
  (ltr B a b c y ⟨x, r, i⟩ ⊗ₖ (1 : Matrix (V d) (V d) K)) * B y d e q

/-- The tree `(a (b c)_f)_y d → e`. -/
def T2 (y f : C) (rf : M b c f) (ry : M a f y) (q : M y d e) : Matrix (((V a × V b) × V c) × V d) (V e) K :=
  (rtr' B a b c y ⟨f, rf, ry⟩ ⊗ₖ (1 : Matrix (V d) (V d) K)) * B y d e q

/-- The tree `a ((b c)_f d)_g → e`. -/
def T3 (f : C) (rf : M b c f) (g : C) (rg : M f d g) (q : M a g e) :
    Matrix (((V a × V b) × V c) × V d) (V e) K :=
  (((1 : Matrix (V a) (V a) K) ⊗ₖ ltr B b c d g ⟨f, rf, rg⟩) * B a g e q).submatrix (σ3 a b c d) id

/-- The tree `a (b (c d)_h)_g → e`. -/
def T4 (h g : C) (r1 : M c d h) (r2 : M b h g) (q : M a g e) : Matrix (((V a × V b) × V c) × V d) (V e) K :=
  (((1 : Matrix (V a) (V a) K) ⊗ₖ rtr B b c d g ⟨h, r1, r2⟩) * B a g e q).submatrix (σ4 a b c d) id

/-- The tree `(a b)_x (c d)_h → e`. -/
def T5 (x h : C) (r : M a b x) (r1 : M c d h) (q : M x h e) : Matrix (((V a × V b) × V c) × V d) (V e) K :=
  ((B a b x r ⊗ₖ B c d h r1) * B x h e q).submatrix (σ5 a b c d) id

variable {s : K} {G : ∀ a b c d : C, Matrix (Lx M a b c d) (Rx M a b c d) K}

/-- `((a b) c) d → (a (b c)) d`: the block `(a b c y)` inside. -/
theorem move12 (hG : IsSix B s G) (x : C) (r : M a b x) (y : C) (i : M x c y) (q : M y d e) :
    s • T1 B a b c d e x r y i q = ∑ j : Rx M a b c y, G a b c y ⟨x, r, i⟩ j • T2 B a b c d e y j.1 j.2.1 j.2.2 q := by
  simp only [T1, T2]
  rw [← Matrix.smul_mul, ← smul_kronecker, hG, sum_kron, Matrix.sum_mul]
  simp only [Matrix.smul_mul, Prod.mk.eta, Sigma.eta]

omit [Fintype C] [∀ x y z, Fintype (M x y z)] in
theorem T2_eq (y f : C) (rf : M b c f) (ry : M a f y) (q : M y d e) :
    T2 B a b c d e y f rf ry q =
      ((((1 : Matrix (V a) (V a) K) ⊗ₖ B b c f rf) ⊗ₖ (1 : Matrix (V d) (V d) K)).submatrix
        (Prod.map (Equiv.prodAssoc (V a) (V b) (V c)) id) id) * ltr B a f d e ⟨y, ry, q⟩ := by
  simp only [T2, rtr', rtr, ltr, sub_kron, mul_kron_one, sub_mul', Matrix.mul_assoc]

omit [Fintype C] [∀ x y z, Fintype (M x y z)] in
theorem W_rtr' (f : C) (rf : M b c f) (j : Rx M a f d e) :
    ((((1 : Matrix (V a) (V a) K) ⊗ₖ B b c f rf) ⊗ₖ (1 : Matrix (V d) (V d) K)).submatrix
        (Prod.map (Equiv.prodAssoc (V a) (V b) (V c)) id) id) * rtr' B a f d e j =
      T3 B a b c d e f rf j.1 j.2.1 j.2.2 := by
  rw [kron_assoc', Matrix.submatrix_submatrix, Function.comp_id, rtr', Matrix.submatrix_mul_equiv, rtr,
    ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, T3, ltr]
  rfl

/-- `(a (b c)) d → a ((b c) d)`: the block `(a f d e)` outside. -/
theorem move23 (hG : IsSix B s G) (y f : C) (rf : M b c f) (ry : M a f y) (q : M y d e) :
    s • T2 B a b c d e y f rf ry q = ∑ j : Rx M a f d e, G a f d e ⟨y, ry, q⟩ j • T3 B a b c d e f rf j.1 j.2.1 j.2.2 := by
  rw [T2_eq, ← Matrix.mul_smul, hG, Matrix.mul_sum]
  simp only [Matrix.mul_smul, W_rtr']

omit [Fintype C] [∀ x y z, Fintype (M x y z)] in
theorem T3_rtr' (g : C) (q : M a g e) (j : Rx M b c d g) :
    (((1 : Matrix (V a) (V a) K) ⊗ₖ rtr' B b c d g j) * B a g e q).submatrix (σ3 a b c d) id =
      T4 B a b c d e j.1 g j.2.1 j.2.2 q := by
  rw [rtr', kron_sub, ← sub_mul', Matrix.submatrix_submatrix, T4]
  rfl

/-- `a ((b c) d) → a (b (c d))`: the block `(b c d g)` inside. -/
theorem move34 (hG : IsSix B s G) (f : C) (rf : M b c f) (g : C) (rg : M f d g) (q : M a g e) :
    s • T3 B a b c d e f rf g rg q = ∑ j : Rx M b c d g, G b c d g ⟨f, rf, rg⟩ j • T4 B a b c d e j.1 g j.2.1 j.2.2 q := by
  rw [T3, ← sub_smul', ← Matrix.smul_mul, ← kronecker_smul, hG, kron_sum, Matrix.sum_mul, sub_sum]
  simp only [Matrix.smul_mul, sub_smul', T3_rtr']

omit [Fintype C] [∀ x y z, Fintype (M x y z)] in
theorem T1_eq (x : C) (r : M a b x) (y : C) (i : M x c y) (q : M y d e) :
    T1 B a b c d e x r y i q =
      ((B a b x r ⊗ₖ (1 : Matrix (V c) (V c) K)) ⊗ₖ (1 : Matrix (V d) (V d) K)) * ltr B x c d e ⟨y, i, q⟩ := by
  simp only [T1, ltr, mul_kron_one, Matrix.mul_assoc]

omit [Fintype C] [∀ x y z, Fintype (M x y z)] in
theorem U_rtr' (x : C) (r : M a b x) (j : Rx M x c d e) :
    ((B a b x r ⊗ₖ (1 : Matrix (V c) (V c) K)) ⊗ₖ (1 : Matrix (V d) (V d) K)) * rtr' B x c d e j =
      T5 B a b c d e x j.1 r j.2.1 j.2.2 := by
  rw [kron_assoc', one_kronecker_one, rtr', Matrix.submatrix_mul_equiv, rtr, ← Matrix.mul_assoc,
    ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, T5]
  rfl

/-- `((a b) c) d → (a b) (c d)`: the block `(x c d e)` outside. -/
theorem move15 (hG : IsSix B s G) (x : C) (r : M a b x) (y : C) (i : M x c y) (q : M y d e) :
    s • T1 B a b c d e x r y i q = ∑ j : Rx M x c d e, G x c d e ⟨y, i, q⟩ j • T5 B a b c d e x j.1 r j.2.1 j.2.2 := by
  rw [T1_eq, ← Matrix.mul_smul, hG, Matrix.mul_sum]
  simp only [Matrix.mul_smul, U_rtr']

omit [Fintype C] [∀ x y z, Fintype (M x y z)] in
theorem T5_eq (x h : C) (r : M a b x) (r1 : M c d h) (q : M x h e) :
    T5 B a b c d e x h r r1 q =
      (((1 : Matrix (V a × V b) (V a × V b) K) ⊗ₖ B c d h r1) * ltr B a b h e ⟨x, r, q⟩).submatrix
        (σ5 a b c d) id := by
  rw [T5, ltr, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

omit [Fintype C] [∀ x y z, Fintype (M x y z)] in
theorem W5_rtr' (h : C) (r1 : M c d h) (j : Rx M a b h e) :
    (((1 : Matrix (V a × V b) (V a × V b) K) ⊗ₖ B c d h r1) * rtr' B a b h e j).submatrix (σ5 a b c d) id =
      T4 B a b c d e h j.1 r1 j.2.1 j.2.2 := by
  have h1 : (1 : Matrix (V a × V b) (V a × V b) K) = (1 : Matrix (V a) (V a) K) ⊗ₖ (1 : Matrix (V b) (V b) K) :=
    one_kronecker_one.symm
  rw [h1, kron_assoc', rtr', Matrix.submatrix_mul_equiv, rtr, ← Matrix.mul_assoc, ← mul_kronecker_mul,
    Matrix.one_mul, Matrix.submatrix_submatrix, T4]
  rfl

/-- `(a b) (c d) → a (b (c d))`: the block `(a b h e)` outside. -/
theorem move54 (hG : IsSix B s G) (x h : C) (r : M a b x) (r1 : M c d h) (q : M x h e) :
    s • T5 B a b c d e x h r r1 q = ∑ j : Rx M a b h e, G a b h e ⟨x, r, q⟩ j • T4 B a b c d e h j.1 r1 j.2.1 j.2.2 := by
  rw [T5_eq, ← sub_smul', ← Matrix.mul_smul, hG, Matrix.mul_sum, sub_sum]
  simp only [Matrix.mul_smul, sub_smul', W5_rtr']

/-! ## The trees `a (b (c d))` are independent -/

variable (Bd : ∀ x y z, M x y z → Matrix (V z) (V x × V y) K)

/-- The partner of `T4`. -/
def T4d (h g : C) (r1 : M c d h) (r2 : M b h g) (q : M a g e) : Matrix (V e) (((V a × V b) × V c) × V d) K :=
  (Bd a g e q * ((1 : Matrix (V a) (V a) K) ⊗ₖ (Bd b h g r2 * ((1 : Matrix (V b) (V b) K) ⊗ₖ Bd c d h r1)))).submatrix
    id (σ4 a b c d)

omit [Fintype C] [∀ x y z, Fintype (M x y z)] in
theorem T4d_mul_T4 (h g : C) (r1 : M c d h) (r2 : M b h g) (q : M a g e)
    (h' g' : C) (r1' : M c d h') (r2' : M b h' g') (q' : M a g' e) :
    T4d a b c d e Bd h g r1 r2 q * T4 B a b c d e h' g' r1' r2' q' =
      Bd a g e q * (((1 : Matrix (V a) (V a) K) ⊗ₖ (Bd b h g r2 *
        (((1 : Matrix (V b) (V b) K) ⊗ₖ (Bd c d h r1 * B c d h' r1')) * B b h' g' r2'))) * B a g' e q') := by
  simp only [T4d, T4, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, rtr, one_kron_mul, Matrix.mul_assoc]

variable [DecidableEq C] [∀ x y z, DecidableEq (M x y z)]

/-- The labels of the trees `a (b (c d)_h)_g → e`. -/
abbrev I4 (M : C → C → C → Type*) (b c d a e : C) := Σ h, Σ g, M c d h × M b h g × M a g e

omit [Fintype C] [∀ x y z, Fintype (M x y z)] in
/-- **The trees `a (b (c d))` are orthogonal to the partners**: `T4d k * T4 l = δ_kl s⁶ 1`. -/
theorem orth4 {s : K}
    (hself : ∀ x y z (r r' : M x y z), Bd x y z r * B x y z r' = if r = r' then s ^ 2 • (1 : Matrix (V z) (V z) K) else 0)
    (hne : ∀ x y z z' (r : M x y z) (r' : M x y z'), z ≠ z' → Bd x y z r * B x y z' r' = 0)
    (h g : C) (r1 : M c d h) (r2 : M b h g) (q : M a g e)
    (h' g' : C) (r1' : M c d h') (r2' : M b h' g') (q' : M a g' e) :
    T4d a b c d e Bd h g r1 r2 q * T4 B a b c d e h' g' r1' r2' q' =
      if (⟨h, g, r1, r2, q⟩ : I4 M b c d a e) = ⟨h', g', r1', r2', q'⟩ then s ^ 6 • (1 : Matrix (V e) (V e) K)
      else 0 := by
  rw [T4d_mul_T4]
  by_cases hh : h = h'
  swap
  · rw [hne _ _ _ _ _ _ hh, ite_eq_right (fun he => hh (congrArg Sigma.fst he))]
    simp
  subst hh
  by_cases h1 : r1 = r1'
  swap
  · rw [hself, ite_eq_right h1, ite_eq_right (by intro he; cases he; exact h1 rfl)]
    simp
  subst h1
  rw [hself, ite_eq_left rfl, one_kron_smul_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
  by_cases hg : g = g'
  swap
  · rw [hne _ _ _ _ _ _ hg, ite_eq_right (by intro he; cases he; exact hg rfl)]
    simp
  subst hg
  by_cases h2 : r2 = r2'
  swap
  · rw [hself, ite_eq_right h2, ite_eq_right (by intro he; cases he; exact h2 rfl)]
    simp
  subst h2
  rw [hself, ite_eq_left rfl, smul_smul, one_kron_smul_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, hself]
  by_cases hq : q = q'
  · subst hq
    rw [ite_eq_left rfl, ite_eq_left rfl, smul_smul]
    congr 1
    ring
  · rw [ite_eq_right hq, ite_eq_right (by intro he; cases he; exact hq rfl)]
    simp

/-! ## The pentagon -/

/-- **The pentagon equation of the table**, from the recouplings of its blocks and the orthogonality of the
couplings: for the trees `((ab)_x c)_y d` and `a(b(cd)_h)_g`, the path through `(ab)(cd)` (blocks `(x c d e)`,
`(a b h e)`) and the path through `(a(bc)_f)d` and `a((bc)_f d)` (blocks `(a b c y)`, `(a f d e)`, `(b c d g)`)
give the same coefficient (the left side has one 6-Γ fewer, hence one factor `s` more). -/
theorem pentagon (hG : IsSix B s G)
    (hself : ∀ x y z (r r' : M x y z), Bd x y z r * B x y z r' = if r = r' then s ^ 2 • (1 : Matrix (V z) (V z) K) else 0)
    (hne : ∀ x y z z' (r : M x y z) (r' : M x y z'), z ≠ z' → Bd x y z r * B x y z' r' = 0)
    (hK : ∀ t : K, s ^ 6 * t = 0 → t = 0) (v : V e)
    (x : C) (r : M a b x) (y : C) (i : M x c y) (q : M y d e)
    (h : C) (r1 : M c d h) (g : C) (r2 : M b h g) (q2 : M a g e) :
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
    rw [move15 B a b c d e hG, smul_sum_smul, cf_sum]
    simp only [move54 B a b c d e hG]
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
    rw [move12 B a b c d e hG, smul_sum_smul, smul_sum_smul, cf_sum]
    simp only [move23 B a b c d e hG]
    simp only [smul_sum_smul]
    simp only [move34 B a b c d e hG]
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

end Four

end PentMat
