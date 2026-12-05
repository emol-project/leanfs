import LeanFS.RacahGauge

/-!
# The blocks of the 6j do not depend on the unitary conventions (stage 249, step A of the referee checks)

With multiplicity, the 6j (6-Γ) of three-fold couplings is a matrix `F` on the labels `(x, r, s)` (intermediate
channel `x`, multiplicity labels `r`, `s`) and changes with the conventions of the four kinds of couplings
(`recoup_gauge`). Tables in different conventions can therefore be compared only through quantities that the change
of convention keeps. Here: **for unitary changes of all the couplings (orthogonal ones for real couplings), each block
`F_(x, y)` keeps its Frobenius norm and the spectrum of `F_(x, y) F_(x, y)ᴴ`** (its singular values). This is the
comparison used against Butler's tables in `check_butler_ostar.py`, `check_butler_istar.py`, `check_butler_dt.py`.

* `blk F x y` : the block of the intermediate channels `x` (left trees) and `y` (right trees).
* `blk_gauge` : the block of `bigGauge u w * F * bigGauge p q` is `(u x ⊗ w x) * blk F x y * (p y ⊗ q y)`.
* **`blk_trace_unitary`**, **`blk_charpoly_unitary`** : for unitary `u, w, p, q`, the block of
  `bigGauge u w * F * bigGauge pᴴ qᴴ` has the same `trace (B Bᴴ)` (`blockNorm`) and the same characteristic
  polynomial of `B Bᴴ`.
* `IsRecoup.unique` : with independent right trees, the recoupling matrix is unique; so
  **`sixj_block_invariant`** : the 6j of the trees in the new conventions is that matrix, and its blocks keep norm and
  spectrum.
-/

open Matrix Kronecker TensorProduct

namespace RacahGauge

section Block

variable {K : Type*} [CommRing K]
variable {C D : Type*} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
variable {R S : C → Type*} [∀ x, Fintype (R x)] [∀ x, Fintype (S x)]
variable [∀ x, DecidableEq (R x)] [∀ x, DecidableEq (S x)]
variable {R' S' : D → Type*} [∀ y, Fintype (R' y)] [∀ y, Fintype (S' y)]
variable [∀ y, DecidableEq (R' y)] [∀ y, DecidableEq (S' y)]

/-- The block `(x, y)` of a matrix on channel-and-multiplicity labels. -/
def blk (F : Matrix (Σ x, R x × S x) (Σ y, R' y × S' y) K) (x : C) (y : D) :
    Matrix (R x × S x) (R' y × S' y) K := fun i j => F ⟨x, i⟩ ⟨y, j⟩

omit [DecidableEq D] [∀ y, DecidableEq (R' y)] [∀ y, DecidableEq (S' y)] [∀ x, DecidableEq (R x)]
  [∀ x, DecidableEq (S x)] in
lemma bd_mul_apply {ι : Type*} (A : ∀ x, Matrix (R x × S x) (R x × S x) K) (F : Matrix (Σ x, R x × S x) ι K)
    (x : C) (i : R x × S x) (k : ι) :
    (blockDiagonal' A * F) ⟨x, i⟩ k = ∑ i', A x i i' * F ⟨x, i'⟩ k := by
  rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single x]
  · simp only [blockDiagonal'_apply_eq]
  · intro y _ hy
    exact Finset.sum_eq_zero fun j _ => by rw [blockDiagonal'_apply_ne _ _ _ (Ne.symm hy), zero_mul]
  · simp

omit [DecidableEq C] [∀ x, DecidableEq (R x)] [∀ x, DecidableEq (S x)] [∀ y, DecidableEq (R' y)]
  [∀ y, DecidableEq (S' y)] in
lemma mul_bd_apply {ι : Type*} [Fintype ι] (F : Matrix ι (Σ y, R' y × S' y) K)
    (A : ∀ y, Matrix (R' y × S' y) (R' y × S' y) K) (k : ι) (y : D) (j : R' y × S' y) :
    (F * blockDiagonal' A) k ⟨y, j⟩ = ∑ j', F k ⟨y, j'⟩ * A y j' j := by
  rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single y]
  · simp only [blockDiagonal'_apply_eq]
  · intro x _ hx
    exact Finset.sum_eq_zero fun j' _ => by rw [blockDiagonal'_apply_ne _ _ _ hx, mul_zero]
  · simp

omit [∀ x, DecidableEq (R x)] [∀ x, DecidableEq (S x)] [∀ y, DecidableEq (R' y)] [∀ y, DecidableEq (S' y)] in
/-- **The block of a gauge transform** is the transform of the block by the Kronecker products. -/
theorem blk_gauge (u : ∀ x, Matrix (R x) (R x) K) (w : ∀ x, Matrix (S x) (S x) K)
    (p : ∀ y, Matrix (R' y) (R' y) K) (q : ∀ y, Matrix (S' y) (S' y) K)
    (F : Matrix (Σ x, R x × S x) (Σ y, R' y × S' y) K) (x : C) (y : D) :
    blk (bigGauge u w * F * bigGauge p q) x y = (u x ⊗ₖ w x) * blk F x y * (p y ⊗ₖ q y) := by
  ext i j
  simp only [blk, bigGauge]
  rw [mul_bd_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [bd_mul_apply, Matrix.mul_apply]
  rfl

/-- The norm of a block, `∑ |F_ij|²`. -/
def blockNorm [StarRing K] (F : Matrix (Σ x, R x × S x) (Σ y, R' y × S' y) K) (x : C) (y : D) : K :=
  ∑ i, ∑ j, blk F x y i j * star (blk F x y i j)

omit [Fintype C] [Fintype D] [DecidableEq C] [DecidableEq D] [∀ x, DecidableEq (R x)] [∀ x, DecidableEq (S x)]
  [∀ y, DecidableEq (R' y)] [∀ y, DecidableEq (S' y)] in
lemma blockNorm_eq_trace [StarRing K] (F : Matrix (Σ x, R x × S x) (Σ y, R' y × S' y) K) (x : C) (y : D) :
    blockNorm F x y = trace (blk F x y * (blk F x y)ᴴ) := by
  simp only [blockNorm, trace, diag, Matrix.mul_apply, conjTranspose_apply]

variable [StarRing K]

/-- **Unitary gauges keep the norm of each block.** -/
theorem blk_trace_unitary (u : ∀ x, Matrix (R x) (R x) K) (w : ∀ x, Matrix (S x) (S x) K)
    (p : ∀ y, Matrix (R' y) (R' y) K) (q : ∀ y, Matrix (S' y) (S' y) K)
    (hu : ∀ x, u x ∈ unitary (Matrix (R x) (R x) K)) (hw : ∀ x, w x ∈ unitary (Matrix (S x) (S x) K))
    (hp : ∀ y, p y ∈ unitary (Matrix (R' y) (R' y) K)) (hq : ∀ y, q y ∈ unitary (Matrix (S' y) (S' y) K))
    (F : Matrix (Σ x, R x × S x) (Σ y, R' y × S' y) K) (x : C) (y : D) :
    blockNorm (bigGauge u w * F * bigGauge (fun y => (p y)ᴴ) (fun y => (q y)ᴴ)) x y = blockNorm F x y := by
  have hP := kronecker_mem_unitary (hu x) (hw x)
  have hQ := kronecker_mem_unitary (hp y) (hq y)
  rw [Unitary.mem_iff, star_eq_conjTranspose] at hP hQ
  rw [blockNorm_eq_trace, blockNorm_eq_trace, blk_gauge, ← conjTranspose_kronecker]
  set P := u x ⊗ₖ w x
  set Q := p y ⊗ₖ q y
  have e : P * blk F x y * Qᴴ * (P * blk F x y * Qᴴ)ᴴ = P * (blk F x y * (blk F x y)ᴴ * Pᴴ) := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Qᴴ, hQ.1, Matrix.one_mul]
  rw [e, trace_mul_comm, Matrix.mul_assoc, hP.1, Matrix.mul_one]

/-- **Unitary gauges keep the spectrum of `B Bᴴ` of each block** (the singular values). -/
theorem blk_charpoly_unitary (u : ∀ x, Matrix (R x) (R x) K) (w : ∀ x, Matrix (S x) (S x) K)
    (p : ∀ y, Matrix (R' y) (R' y) K) (q : ∀ y, Matrix (S' y) (S' y) K)
    (hu : ∀ x, u x ∈ unitary (Matrix (R x) (R x) K)) (hw : ∀ x, w x ∈ unitary (Matrix (S x) (S x) K))
    (hp : ∀ y, p y ∈ unitary (Matrix (R' y) (R' y) K)) (hq : ∀ y, q y ∈ unitary (Matrix (S' y) (S' y) K))
    (F : Matrix (Σ x, R x × S x) (Σ y, R' y × S' y) K) (x : C) (y : D) :
    (blk (bigGauge u w * F * bigGauge (fun y => (p y)ᴴ) (fun y => (q y)ᴴ)) x y *
        (blk (bigGauge u w * F * bigGauge (fun y => (p y)ᴴ) (fun y => (q y)ᴴ)) x y)ᴴ).charpoly
      = (blk F x y * (blk F x y)ᴴ).charpoly := by
  rw [blk_gauge, ← conjTranspose_kronecker]
  exact block_charpoly_unitary ⟨_, kronecker_mem_unitary (hu x) (hw x)⟩ ⟨_, kronecker_mem_unitary (hp y) (hq y)⟩ _

end Block

section Unique

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

omit [Fintype ι] in
/-- **With independent right trees the recoupling matrix is unique.** -/
theorem IsRecoup.unique {L : ι → V} {R : κ → V} (hR : LinearIndependent K R) {F F' : Matrix ι κ K}
    (h : IsRecoup L R F) (h' : IsRecoup L R F') : F = F' := by
  ext i j
  have e : ∑ k, F i k • R k = ∑ k, F' i k • R k := congrFun (h.symm.trans h') i
  have hz : ∑ k, (F i k - F' i k) • R k = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, e, sub_self]
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hR _ hz j)

end Unique

section Trees

variable {K : Type*} [CommRing K] [StarRing K] {V₁ V₂ V₃ U : Type*}
variable [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
variable [AddCommGroup V₃] [Module K V₃] [AddCommGroup U] [Module K U]
variable {C D : Type*} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
variable {X : C → Type*} [∀ x, AddCommGroup (X x)] [∀ x, Module K (X x)]
variable {Y : D → Type*} [∀ y, AddCommGroup (Y y)] [∀ y, Module K (Y y)]
variable {R S : C → Type*} [∀ x, Fintype (R x)] [∀ x, Fintype (S x)]
variable [∀ x, DecidableEq (R x)] [∀ x, DecidableEq (S x)]
variable {R' S' : D → Type*} [∀ y, Fintype (R' y)] [∀ y, Fintype (S' y)]
variable [∀ y, DecidableEq (R' y)] [∀ y, DecidableEq (S' y)]

/-- **The blocks of the 6j are convention independent for unitary conventions.** If `F` is the 6j of the trees, and
all four kinds of couplings are changed by unitary matrices `u, w, p, q`, then the 6j of the new trees (unique when
the new right trees are independent) has, in every block `(x, y)`, the same norm and the same spectrum of `B Bᴴ`. -/
theorem sixj_block_invariant (α : ∀ x, R x → V₁ ⊗[K] V₂ →ₗ[K] X x) (β : ∀ x, S x → X x ⊗[K] V₃ →ₗ[K] U)
    (γ : ∀ y, R' y → V₂ ⊗[K] V₃ →ₗ[K] Y y) (δ : ∀ y, S' y → V₁ ⊗[K] Y y →ₗ[K] U)
    (F : Matrix (Σ x, R x × S x) (Σ y, R' y × S' y) K) (h : IsRecoup (leftTrees α β) (rightTrees γ δ) F)
    (u : ∀ x, Matrix (R x) (R x) K) (w : ∀ x, Matrix (S x) (S x) K)
    (p : ∀ y, Matrix (R' y) (R' y) K) (q : ∀ y, Matrix (S' y) (S' y) K)
    (hu : ∀ x, u x ∈ unitary (Matrix (R x) (R x) K)) (hw : ∀ x, w x ∈ unitary (Matrix (S x) (S x) K))
    (hp : ∀ y, p y ∈ unitary (Matrix (R' y) (R' y) K)) (hq : ∀ y, q y ∈ unitary (Matrix (S' y) (S' y) K))
    (F' : Matrix (Σ x, R x × S x) (Σ y, R' y × S' y) K)
    (h' : IsRecoup (leftTrees (fun x => gauge (u x) (α x)) (fun x => gauge (w x) (β x)))
      (rightTrees (fun y => gauge (p y) (γ y)) (fun y => gauge (q y) (δ y))) F')
    (hind : LinearIndependent K (rightTrees (fun y => gauge (p y) (γ y)) (fun y => gauge (q y) (δ y))))
    (x : C) (y : D) :
    blockNorm F' x y = blockNorm F x y ∧
      (blk F' x y * (blk F' x y)ᴴ).charpoly = (blk F x y * (blk F x y)ᴴ).charpoly := by
  have hpu : ∀ y, (p y)ᴴ * p y = 1 := fun y => by
    have := (Unitary.mem_iff.mp (hp y)).1; rwa [star_eq_conjTranspose] at this
  have hqu : ∀ y, (q y)ᴴ * q y = 1 := fun y => by
    have := (Unitary.mem_iff.mp (hq y)).1; rwa [star_eq_conjTranspose] at this
  have hg := recoup_gauge α β γ δ F h u w p (fun y => (p y)ᴴ) q (fun y => (q y)ᴴ) hpu hqu
  have e := IsRecoup.unique hind h' hg
  subst e
  exact ⟨blk_trace_unitary u w p q hu hw hp hq F x y, blk_charpoly_unitary u w p q hu hw hp hq F x y⟩

end Trees

end RacahGauge
