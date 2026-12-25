import LeanFS.TabShell
import LeanFS.StdBasis

/-!
# Certified tables of the operators of a shell (hexpr R19 (b))

The tables `tables/lf/shellops_<group>_<irrep>.json` give the reduced elements of the coupled products of up to four
creation and annihilation operators of a shell (docs/SHELL_ENGINE.md, section 2, convention L). This file says what
such a table means in the Fock space, and how the kernel checks it from the matrices of the creation operators that a
certificate `TabSh*` has already proved.

* `Op` : an operator: the identity, `a⁺`, `ã`, or the coupled product `(X Y)^(κ k)` of two operators.
* `Ctx.opF` : **its components on a Fock space**: `a⁺_(q, t)` is `S.cr (q + d t)`; `ã_(q, 0) = a_(q, 1)`,
  `ã_(q, 1) = -a_(q, 0)` (`t` counts down from `m = +½`); the coupled product is
  `∑ B^(κX κY → κ)[(qa, qb), q] ⟨kX μa kY μb|k μ⟩ X_(qa μa) Y_(qb μb)`, with `B` the couplings of the table and
  `⟨‥|‥⟩` the Clebsch–Gordan coefficient `RacahGeneral.cg` (Racah's formula, Condon–Shortley).
* `Ctx.rows` : the rows of its matrices between the states of the table, times `scl`: from the creation matrices for
  `a⁺`, `ã`, from the data `Mx` for a product; `Ctx.chk` : the kernel's check that the data of every product is the
  sum of products of the rows of its factors.
* **`Ctx.sound`** : then the operator acts on the states `Ψ` of the table by these matrices.
* `Ctx.weOK`, **`Ctx.we`** : the matrix elements are the coupling `B^(κ Γ' → Γ)` of the irreps, times
  `⟨k μ S' M'|S M⟩`, times the number of the table (the Wigner–Eckart form of the tables).
* `cg_emb` : a number `t m c` of the field is `D` times the Clebsch–Gordan coefficient when
  `c |c| (2^b₀ 3^b₁ 5^b₂) = D² · cgSq` (`cgOK`); `x ↦ x |x|` is injective.
-/

open Matrix TabCertQ TabLin TabShell
open scoped ComplexConjugate InnerProductSpace

namespace TabOps

/-! ### The Clebsch–Gordan coefficients as numbers of the field -/

/-- `x |x|` is injective. -/
lemma eq_of_mul_abs {x y : ℝ} (h : x * |x| = y * |y|) : x = y := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hx, abs_of_nonneg hy] at h
    nlinarith [sq_nonneg (x - y), sq_nonneg (x + y)]
  · rw [abs_of_nonneg hx, abs_of_nonpos hy] at h
    have h0 : x * x + y * y = 0 := by linarith
    have hx0 : x = 0 := by nlinarith [mul_self_nonneg x, mul_self_nonneg y]
    have hy0 : y = 0 := by nlinarith [mul_self_nonneg x, mul_self_nonneg y]
    rw [hx0, hy0]
  · rw [abs_of_nonpos hx, abs_of_nonneg hy] at h
    have h0 : x * x + y * y = 0 := by linarith
    have hx0 : x = 0 := by nlinarith [mul_self_nonneg x, mul_self_nonneg y]
    have hy0 : y = 0 := by nlinarith [mul_self_nonneg x, mul_self_nonneg y]
    rw [hx0, hy0]
  · rw [abs_of_nonpos hx, abs_of_nonpos hy] at h
    nlinarith [sq_nonneg (x - y), sq_nonneg (x + y)]

/-- The radicand `2^b₀ 3^b₁ 5^b₂` of the bits `b` of `m`. -/
def rad (m : ℕ) : ℕ :=
  (if m.testBit 0 then 2 else 1) * (if m.testBit 1 then 3 else 1) * (if m.testBit 2 then 5 else 1)

/-- **A real term of the field**: `t m c = c √(2^b₀ 3^b₁ 5^b₂)`. -/
theorem emb_t {m : ℕ} (hm : m < 8) (c : ℤ) : emb (dq (t m c)) = ((c * √(rad m : ℝ) : ℝ) : ℂ) := by
  have s6 : √(6 : ℝ) = √2 * √3 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have s10 : √(10 : ℝ) = √2 * √5 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have s15 : √(15 : ℝ) = √3 * √5 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have s30 : √(30 : ℝ) = √2 * √3 * √5 := by
    rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by norm_num)]; norm_num
  interval_cases m
  · rw [show rad 0 = 1 by decide]; exact (emb_mono c 0 0 0 0 0 0 0).trans (by simp)
  · rw [show rad 1 = 2 by decide]; exact (emb_mono 0 c 0 0 0 0 0 0).trans (by simp)
  · rw [show rad 2 = 3 by decide]; exact (emb_mono 0 0 c 0 0 0 0 0).trans (by simp)
  · rw [show rad 3 = 6 by decide]; exact (emb_mono 0 0 0 c 0 0 0 0).trans (by push_cast; rw [s6]; push_cast; ring)
  · rw [show rad 4 = 5 by decide]; exact (emb_mono 0 0 0 0 c 0 0 0).trans (by simp)
  · rw [show rad 5 = 10 by decide]; exact (emb_mono 0 0 0 0 0 c 0 0).trans (by push_cast; rw [s10]; push_cast; ring)
  · rw [show rad 6 = 15 by decide]; exact (emb_mono 0 0 0 0 0 0 c 0).trans (by push_cast; rw [s15]; push_cast; ring)
  · rw [show rad 7 = 30 by decide]; exact (emb_mono 0 0 0 0 0 0 0 c).trans (by push_cast; rw [s30]; push_cast; ring)

/-- A table of Clebsch–Gordan coefficients: `(m, c)` stands for `c √(rad m)`, times a scale. -/
abbrev CgTab := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℤ

/-- `⟨j₁ m₁ j₂ m₂|J M⟩` from the table (`a = j₁ - m₁`, `b = j₂ - m₂`, `p = j₁ + j₂ - J`, `q = J - M`, doubled). -/
def cgV (cgT : CgTab) (n₁ n₂ p a b q : ℕ) : V :=
  if a + b = p + q then t (cgT n₁ n₂ p a b).1 (cgT n₁ n₂ p a b).2 else V.z

/-- The entry is `D` times the coefficient: `c |c| rad m = D² cgSq` (nothing to check when `a + b ≠ p + q`). -/
def cgOK (cgT : CgTab) (D n₁ n₂ p a b q : ℕ) : Bool :=
  !decide (a + b = p + q) ||
    (decide ((cgT n₁ n₂ p a b).1 < 8) &&
      decide (((cgT n₁ n₂ p a b).2 * |(cgT n₁ n₂ p a b).2| * rad (cgT n₁ n₂ p a b).1 : ℚ) =
        (D : ℚ) ^ 2 * Su2Coupling.cgSq n₁ n₂ p a b q))

/-- The arguments of a coefficient that the table covers: doubled spins below `N`, `J` below `N`, `j₁ + j₂` below
`N - 1` (for `N = 5` this leaves out `⟨3/2 2|5/2⟩`, `⟨2 2|2⟩` and the others outside the field). -/
def inBox (N n₁ n₂ p a b q : ℕ) : Bool :=
  decide (n₁ < N) && decide (n₂ < N) && decide (p ≤ min n₁ n₂) && decide (a ≤ n₁) && decide (b ≤ n₂) &&
    decide (q ≤ n₁ + n₂ - 2 * p) && decide (n₁ + n₂ - 2 * p < N) && decide (n₁ + n₂ + 2 < 2 * N)

/-- **`cg_emb`**: an entry that passes `cgOK` is `D` times the coefficient. -/
theorem cg_emb {cgT : CgTab} {D n₁ n₂ p a b q : ℕ} (h : cgOK cgT D n₁ n₂ p a b q = true) :
    emb (dq (cgV cgT n₁ n₂ p a b q)) = ((D * RacahGeneral.cg n₁ n₂ p a b q : ℝ) : ℂ) := by
  unfold cgV
  split_ifs with hab
  · unfold cgOK at h
    simp only [hab, decide_true, Bool.not_true, Bool.false_or] at h
    obtain ⟨hm, he⟩ := Bool.and_eq_true_iff.1 h
    have hm := of_decide_eq_true hm
    have he := of_decide_eq_true he
    rw [emb_t hm]
    congr 1
    apply eq_of_mul_abs
    set c := (cgT n₁ n₂ p a b).2
    set r := rad (cgT n₁ n₂ p a b).1
    have hr : √(r : ℝ) * √(r : ℝ) = r := Real.mul_self_sqrt (Nat.cast_nonneg _)
    have e1 : ((c : ℝ) * √(r : ℝ)) * |(c : ℝ) * √(r : ℝ)| = ((c * |c| * r : ℚ) : ℝ) := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      push_cast
      rw [show (c : ℝ) * √(r : ℝ) * (|(c : ℝ)| * √(r : ℝ)) = c * |(c : ℝ)| * (√(r : ℝ) * √(r : ℝ)) by ring, hr]
    have e2 : ((D : ℝ) * RacahGeneral.cg n₁ n₂ p a b q) * |(D : ℝ) * RacahGeneral.cg n₁ n₂ p a b q| =
        (((D : ℚ) ^ 2 * Su2Coupling.cgSq n₁ n₂ p a b q : ℚ) : ℝ) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), show ((D : ℝ) * RacahGeneral.cg n₁ n₂ p a b q) *
        ((D : ℝ) * |RacahGeneral.cg n₁ n₂ p a b q|) = (D : ℝ) ^ 2 * (RacahGeneral.cg n₁ n₂ p a b q *
          |RacahGeneral.cg n₁ n₂ p a b q|) by ring, RacahGeneral.cg_mul_abs]
      push_cast
      ring
    rw [e1, e2, he]
  · rw [dq_z, map_zero]
    simp [RacahGeneral.cg, hab]

/-- The kernel's check of a table of coefficients on all arguments of the box. -/
def cgAll (cgT : CgTab) (D N : ℕ) : Bool :=
  allF N fun n₁ => allF N fun n₂ => allF N fun p => allF N fun a => allF N fun b => allF (2 * N) fun q =>
    !inBox N n₁ n₂ p a b q || cgOK cgT D n₁ n₂ p a b q

lemma cgOK_of_all {cgT : CgTab} {D N n₁ n₂ p a b q : ℕ} (h : cgAll cgT D N = true)
    (hb : inBox N n₁ n₂ p a b q = true) : cgOK cgT D n₁ n₂ p a b q = true := by
  unfold inBox at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := hb
  have hp : p < N := lt_of_le_of_lt h3 (lt_of_le_of_lt (min_le_left _ _) h1)
  have := allF_sound (allF_sound (allF_sound (allF_sound (allF_sound (allF_sound h ⟨n₁, h1⟩) ⟨n₂, h2⟩) ⟨p, hp⟩)
    ⟨a, by omega⟩) ⟨b, by omega⟩) ⟨q, by omega⟩
  simp only [inBox, h1, h2, h3, h4, h5, h6, h7, h8, decide_true, Bool.and_self, Bool.not_true, Bool.false_or] at this
  exact this

/-! ### Operators -/

/-- An operator of the shell: the identity, `a⁺`, `ã`, or the coupled product `(X Y)^(κ k)` (`k` doubled); the last
number of a product names its matrices in the data. -/
inductive Op where
  | I : Op
  | C : Op
  | A : Op
  | cp : Op → Op → ℕ → ℕ → ℕ → Op

namespace Op

/-- The doubled spin of an operator. -/
def spn : Op → ℕ
  | .I => 0
  | .C => 1
  | .A => 1
  | .cp _ _ _ k _ => k

/-- The number of electrons after it. -/
def tgt : Op → ℕ → ℕ
  | .I, n => n
  | .C, n => n + 1
  | .A, n => n - 1
  | .cp x y _ _ _, n => tgt x (tgt y n)

end Op

/-- `(x.spn + y.spn - k) / 2`: `j₁ + j₂ - J` of the coupling. -/
def pk (x y : Op) (k : ℕ) : ℕ := (x.spn + y.spn - k) / 2

/-- The data of a table of operators: the shell (its creation matrices times `s`), the irreps (`g` that of the shell,
`d` its dimension, `unit` the trivial one, `dimI`), the couplings `Bc x y z (i dim y + j) k` times `sB`, the
Clebsch–Gordan coefficients times `D` for doubled spins below `N`, and the rows of the products times their scale. -/
structure Ctx where
  /-- the creation matrices -/
  T : Shell
  /-- their scale -/
  s : ℤ
  /-- the irrep of the shell -/
  g : ℕ
  /-- its dimension -/
  d : ℕ
  /-- the trivial irrep -/
  unit : ℕ
  /-- the dimensions of the irreps -/
  dimI : ℕ → ℕ
  /-- the couplings, times `sB` -/
  Bc : ℕ → ℕ → ℕ → ℕ → ℕ → V
  /-- their scale -/
  sB : ℤ
  /-- the Clebsch–Gordan coefficients, times `D` -/
  cgT : CgTab
  /-- their scale -/
  D : ℕ
  /-- a bound for the doubled spins -/
  N : ℕ
  /-- the rows of the products: `Mx id q t n c` -/
  Mx : ℕ → ℕ → ℕ → ℕ → ℕ → Row

namespace Ctx

variable (X : Ctx)

/-- The irrep of an operator. -/
def kap : Op → ℕ
  | .I => X.unit
  | .C => X.g
  | .A => X.g
  | .cp _ _ κ _ _ => κ

/-- The scale of its matrices. -/
def scl : Op → ℤ
  | .I => 1
  | .C => X.s
  | .A => X.s
  | .cp x y _ _ _ => X.sB * X.D * scl x * scl y

/-- The number of states of `n` electrons. -/
abbrev dim (n : ℕ) : ℕ := X.T.dim n

/-- Row `p` of the matrix of `a_u` from `n + 1` electrons to `n`: the conjugates of the entries of `a⁺_u`. -/
def colRow (n u p : ℕ) : Row := (List.range (X.dim (n + 1))).map fun c => (c, cjV (X.T.a n u c p))

/-- **The rows of the matrices** of an operator from `n` electrons, times `scl`: row `c` of the states after it. -/
def rows : Op → ℕ → ℕ → ℕ → ℕ → Row
  | .I, _, _, _, c => [(c, OQ.lit 1)]
  | .C, q, t, n, c => X.T.row n (q + X.d * t) c
  | .A, q, t, n, c => match n with
    | 0 => []
    | n + 1 => if t = 0 then X.colRow n (q + X.d) c else (X.colRow n q c).map fun e => (e.1, scV (-1) e.2)
  | .cp _ _ _ _ id, q, t, n, c => if n < X.T.dims.length then X.Mx id q t n c else []

/-- The sum of the products of the rows of the factors, for one component of a product. -/
def prodSum (x y : Op) (κ k q t n c p : ℕ) : V :=
  sumV (X.dimI (X.kap x)) fun qa => sumV (X.dimI (X.kap y)) fun qb => sumV (x.spn + 1) fun ta =>
    sumV (y.spn + 1) fun tb =>
      OQ.mul (OQ.mul (X.Bc (X.kap x) (X.kap y) κ (qa * X.dimI (X.kap y) + qb) q)
          (cgV X.cgT (x.spn) (y.spn) (pk x y k) ta tb t))
        (rsum (X.rows x qa ta (y.tgt n) c) fun r => ent (X.rows y qb tb n r) p)

/-- **The check of one product**: its coefficients are in the box, and its rows are the sums of the products. -/
def nodeOK (x y : Op) (κ k id : ℕ) : Bool :=
  (allF (x.spn + 1) fun ta => allF (y.spn + 1) fun tb => allF (k + 1) fun t =>
    inBox X.N (x.spn) (y.spn) (pk x y k) ta tb t) &&
  allF (X.dimI κ) fun q => allF (k + 1) fun t => allF X.T.dims.length fun n =>
    allF (X.dim (Op.tgt (.cp x y κ k id) n)) fun c =>
      bnd (X.dim n) (X.Mx id q t n c) &&
        allF (X.dim n) fun p => OQ.eq (ent (X.Mx id q t n c) p) (X.prodSum x y κ k q t n c p)

/-- The check of all products in an operator. -/
def chk : Op → Bool
  | .cp x y κ k id => X.nodeOK x y κ k id && chk x && chk y
  | _ => true

/-- The assumptions on the data: the creation matrices are those of a certified table, the shell has `2 d`
spin-orbitals, and the table of coefficients is right. -/
structure Good : Prop where
  s_ne : X.s ≠ 0
  sB_ne : X.sB ≠ 0
  D_ne : X.D ≠ 0
  m_eq : X.T.m = 2 * X.d
  dim_g : X.dimI X.g = X.d
  dim_unit : X.dimI X.unit = 1
  bndT : ∀ n, n < X.T.dims.length → X.T.bndOK n = true
  cfp : CfpCar.Cfp (κ := fun n => Fin (X.T.dim n)) (X.T.A X.s)
  cg : cgAll X.cgT X.D X.N = true
  dim0 : X.T.dim 0 = 1

/-! ### The operators on a Fock space -/

section Fock

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] (S : CfpCar.Fock F (Fin X.T.m))

/-- The couplings of the table. -/
noncomputable def bR (x y z i j : ℕ) : ℂ := (X.sB : ℂ)⁻¹ * emb (dq (X.Bc x y z i j))

/-- `a⁺` of the spin-orbital `q + d t`. -/
noncomputable def cre (q t : ℕ) : F →ₗ[ℂ] F := if h : q + X.d * t < X.T.m then S.cr ⟨_, h⟩ else 0

/-- `a` of the spin-orbital `q + d t`. -/
noncomputable def ann (q t : ℕ) : F →ₗ[ℂ] F := if h : q + X.d * t < X.T.m then S.an ⟨_, h⟩ else 0

/-- **The components of an operator** on the Fock space: `opF o q t` is the component `q` of the irrep and
`μ = k/2 - t` of the spin. -/
noncomputable def opF : Op → ℕ → ℕ → (F →ₗ[ℂ] F)
  | .I, _, _ => LinearMap.id
  | .C, q, t => X.cre S q t
  | .A, q, t => if t = 0 then X.ann S q 1 else -X.ann S q 0
  | .cp x y κ k _, q, t =>
    ∑ qa : Fin (X.dimI (X.kap x)), ∑ qb : Fin (X.dimI (X.kap y)), ∑ ta : Fin (x.spn + 1),
      ∑ tb : Fin (y.spn + 1),
        (X.bR (X.kap x) (X.kap y) κ (qa * X.dimI (X.kap y) + qb) q *
            (RacahGeneral.cg (x.spn) (y.spn) (pk x y k) ta tb t : ℂ)) •
          (opF x qa ta ∘ₗ opF y qb tb)

/-- The states of the table. -/
noncomputable abbrev Ψ := CfpCar.Ψ (κ := fun n => Fin (X.T.dim n)) S (X.T.A X.s)

/-- The matrix entry of an operator, from its rows. -/
noncomputable def mat (o : Op) (q t n c p : ℕ) : ℂ := (X.scl o : ℂ)⁻¹ * emb (dq (ent (X.rows o q t n c) p))

end Fock


/-! ### Soundness -/

section Sound

variable {X}

lemma dq_ent_single (c p : ℕ) (v : V) : dq (ent [(c, v)] p) = if c = p then dq v else 0 := by
  simp only [ent, Nat.beq_eq]
  split_ifs <;> simp [dq_add, dq_z]

lemma dq_ent_range (N : ℕ) (f : ℕ → V) {p : ℕ} (hp : p < N) :
    dq (ent ((List.range N).map fun c => (c, f c)) p) = dq (f p) := by
  have key : ∀ (l : List ℕ), l.Nodup → dq (ent (l.map fun c => (c, f c)) p) = if p ∈ l then dq (f p) else 0 := by
    intro l hl
    induction l with
    | nil => simp [ent, dq_z]
    | cons a l ih =>
      have ha : a ∉ l := (List.nodup_cons.1 hl).1
      rw [List.map_cons, ent]
      simp only [Nat.beq_eq]
      by_cases hap : a = p
      · subst hap
        rw [ite_eq_left rfl, dq_add, ih (List.nodup_cons.1 hl).2, ite_eq_right ha]
        simp
      · rw [ite_eq_right hap, ih (List.nodup_cons.1 hl).2]
        simp [Ne.symm hap]
  rw [key _ List.nodup_range, ite_eq_left (List.mem_range.2 hp)]

lemma dq_ent_neg (l : Row) (p : ℕ) : dq (ent (l.map fun e => (e.1, scV (-1) e.2)) p) = -dq (ent l p) := by
  induction l with
  | nil => simp [ent, dq_z]
  | cons e l ih =>
    obtain ⟨q, v⟩ := e
    simp only [List.map_cons, ent]
    split_ifs <;> simp [dq_add, dq_sc, ih]; ring

lemma bnd_range (N : ℕ) (f : ℕ → V) : bnd N ((List.range N).map fun c => (c, f c)) = true := by
  have key : ∀ l : List ℕ, (∀ c ∈ l, c < N) → bnd N (l.map fun c => (c, f c)) = true := by
    intro l hl
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.map_cons, bnd, Bool.and_eq_true]
      exact ⟨Eq.mpr Nat.blt_eq (hl a (by simp)), ih fun c hc => hl c (by simp [hc])⟩
  exact key _ fun c hc => List.mem_range.1 hc

lemma bnd_neg (N : ℕ) (l : Row) (h : bnd N l = true) : bnd N (l.map fun e => (e.1, scV (-1) e.2)) = true := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [List.map_cons, bnd, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ih h.2⟩

lemma u_lt (hX : X.Good) {q t : ℕ} (hq : q < X.d) (ht : t < 2) : q + X.d * t < X.T.m := by
  rw [hX.m_eq]
  interval_cases t <;> omega

/-- The rows have their columns among the states. -/
theorem rows_bnd (hX : X.Good) : ∀ o : Op, X.chk o = true → ∀ q, q < X.dimI (X.kap o) → ∀ t, t < o.spn + 1 →
    ∀ n (c : Fin (X.dim (o.tgt n))), bnd (X.dim n) (X.rows o q t n c) = true
  | .I, _, _, _, _, _, n, c => by
    simp only [rows, bnd, Bool.and_true]
    exact Eq.mpr Nat.blt_eq c.2
  | .C, _, q, hq, t, ht, n, c => by
    rw [kap, hX.dim_g] at hq
    rcases Nat.lt_or_ge n X.T.dims.length with hn | hn
    · exact allF_sound (allF_sound (hX.bndT n hn) ⟨_, u_lt hX hq ht⟩) c
    · have : X.dim (n + 1) = 0 := Shell.dim_zero (by omega)
      have hc := c.2
      simp only [Op.tgt] at hc
      omega
  | .A, _, q, hq, t, ht, n, c => by
    match n with
    | 0 => rfl
    | n + 1 =>
      simp only [rows]
      split_ifs
      · exact bnd_range _ _
      · exact bnd_neg _ _ (bnd_range _ _)
  | .cp x y κ k id, h, q, hq, t, ht, n, c => by
    simp only [rows]
    split_ifs with hn
    · have h1 := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 h).1).1).2
      exact (Bool.and_eq_true_iff.1 (allF_sound (allF_sound (allF_sound (allF_sound h1 ⟨q, hq⟩) ⟨t, ht⟩)
        ⟨n, hn⟩) c)).1
    · rfl

lemma scl_ne (hX : X.Good) : ∀ o : Op, X.scl o ≠ 0
  | .I => one_ne_zero
  | .C => hX.s_ne
  | .A => hX.s_ne
  | .cp x y _ _ _ => by
    simp only [scl]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hX.sB_ne (Int.natCast_ne_zero.2 hX.D_ne)) (scl_ne hX x)) (scl_ne hX y)

lemma emb_rows (hX : X.Good) (o : Op) (q t n c p : ℕ) :
    emb (dq (ent (X.rows o q t n c) p)) = (X.scl o : ℂ) * X.mat o q t n c p := by
  rw [mat, ← mul_assoc, mul_inv_cancel₀ (Int.cast_ne_zero.2 (scl_ne hX o)), one_mul]

lemma emb_Bc (hX : X.Good) (x y z i j : ℕ) : emb (dq (X.Bc x y z i j)) = (X.sB : ℂ) * X.bR x y z i j := by
  rw [bR, ← mul_assoc, mul_inv_cancel₀ (Int.cast_ne_zero.2 hX.sB_ne), one_mul]

/-- The entries of a product are the sums of the products of the entries of its factors. -/
theorem mat_cp (hX : X.Good) {x y : Op} {κ k id : ℕ} (h : X.chk (.cp x y κ k id) = true) {q t n : ℕ}
    (hq : q < X.dimI κ) (ht : t < k + 1) (hn : n < X.T.dims.length) (c : Fin (X.dim (x.tgt (y.tgt n))))
    (p : Fin (X.dim n)) :
    X.mat (.cp x y κ k id) q t n c p =
      ∑ qa : Fin (X.dimI (X.kap x)), ∑ qb : Fin (X.dimI (X.kap y)), ∑ ta : Fin (x.spn + 1),
        ∑ tb : Fin (y.spn + 1),
          (X.bR (X.kap x) (X.kap y) κ (qa * X.dimI (X.kap y) + qb) q *
              (RacahGeneral.cg (x.spn) (y.spn) (pk x y k) ta tb t : ℂ)) *
            ∑ r : Fin (X.dim (y.tgt n)), X.mat x qa ta (y.tgt n) c r * X.mat y qb tb n r p := by
  have hnode := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 h).1).1
  have hx := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 h).1).2
  have hbox := (Bool.and_eq_true_iff.1 hnode).1
  have hrow := (Bool.and_eq_true_iff.1 (allF_sound (allF_sound (allF_sound (allF_sound
    (Bool.and_eq_true_iff.1 hnode).2 ⟨q, hq⟩) ⟨t, ht⟩) ⟨n, hn⟩) c)).2
  have e := dq_eq.1 (allF_sound hrow p)
  have er : X.rows (.cp x y κ k id) q t n c = X.Mx id q t n c := by simp only [rows, hn, ↓reduceIte]
  rw [mat, er, e, prodSum, scl]
  simp only [dq_sumV, dq_mul, map_sum, map_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun qa _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun qb _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ta _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun tb _ => ?_
  have hb : inBox X.N x.spn y.spn (pk x y k) ta tb t = true :=
    allF_sound (allF_sound (allF_sound hbox ta) tb) ⟨t, ht⟩
  rw [dq_rsum _ (rows_bnd hX x hx qa qa.2 ta ta.2 (y.tgt n) c), map_sum, emb_Bc hX,
    cg_emb (cgOK_of_all hX.cg hb)]
  simp only [map_mul, emb_rows hX, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h1 := Int.cast_ne_zero (α := ℂ) |>.2 hX.sB_ne
  have h2 : ((X.D : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 (Int.natCast_ne_zero.2 hX.D_ne)
  have h3 := Int.cast_ne_zero (α := ℂ) |>.2 (scl_ne hX x)
  have h4 := Int.cast_ne_zero (α := ℂ) |>.2 (scl_ne hX y)
  push_cast at h2 ⊢
  field_simp


lemma mat_A {q : ℕ} (n : ℕ) (u : ℕ) (hu : u < X.T.m) (sg : Bool)
    (hrow : ∀ c, X.rows .A q (if sg then 0 else 1) (n + 1) c =
      if sg then X.colRow n u c else (X.colRow n u c).map fun e => (e.1, scV (-1) e.2))
    (c : Fin (X.dim n)) (p : Fin (X.dim (n + 1))) :
    X.mat .A q (if sg then 0 else 1) (n + 1) c p =
      (if sg then 1 else -1) * conj (X.T.A X.s n ⟨u, hu⟩ p c) := by
  have hs : conj ((X.s : ℂ)⁻¹) = (X.s : ℂ)⁻¹ := by rw [map_inv₀, map_intCast]
  rw [mat, hrow, Shell.A, map_mul, hs, scl]
  cases sg
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [dq_ent_neg, colRow, dq_ent_range _ _ p.2, dq_cj, map_neg, emb_cj, Shell.a]
    ring
  · simp only [↓reduceIte]
    rw [colRow, dq_ent_range _ _ p.2, dq_cj, emb_cj, Shell.a]
    ring

lemma sound_A (hX : X.Good) {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (S : CfpCar.Fock F (Fin X.T.m)) {q t : ℕ} (hq : q < X.d) (ht : t < 2) (n : ℕ) (p : Fin (X.dim n)) :
    X.opF S .A q t (X.Ψ S n p) = ∑ c : Fin (X.dim (Op.A.tgt n)), X.mat .A q t n c p • X.Ψ S (Op.A.tgt n) c := by
  match n, p with
  | 0, p =>
    have e : X.Ψ S 0 p = S.vac := rfl
    have z : ∀ u, X.ann S q u S.vac = 0 := fun u => by
      unfold ann
      split_ifs
      · exact S.vac_an _
      · rfl
    have m0 : ∀ c, X.mat .A q t 0 c p = 0 := fun c => by
      rw [mat]
      simp [rows, ent, dq_z]
    rw [e]
    simp only [m0, zero_smul, Finset.sum_const_zero]
    unfold opF
    split_ifs
    · exact z 1
    · rw [LinearMap.neg_apply, z 0, neg_zero]
  | n + 1, p =>
    have h1 := u_lt hX hq (show 1 < 2 by omega)
    have h0 := u_lt hX hq (show 0 < 2 by omega)
    change X.opF S .A q t (X.Ψ S (n + 1) p) = ∑ c : Fin (X.dim n), X.mat .A q t (n + 1) c p • X.Ψ S n c
    have ht' : t = 0 ∨ t = 1 := by omega
    rcases ht' with rfl | rfl
    · have hm := mat_A (q := q) n _ h1 true (fun c => by simp [rows, mul_one]) 
      simp only [↓reduceIte, one_mul] at hm
      have e1 : X.opF S .A q 0 = S.an ⟨q + X.d * 1, h1⟩ := by
        simp only [opF, ↓reduceIte, ann, h1, ↓reduceDIte]
      rw [e1, CfpCar.annih hX.cfp]
      exact Finset.sum_congr rfl fun c _ => by rw [hm c p]
    · have hm := mat_A (q := q) n _ h0 false (fun c => by simp [rows])
      simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul] at hm
      have e1 : X.opF S .A q 1 = -S.an ⟨q + X.d * 0, h0⟩ := by
        simp only [opF, one_ne_zero, ↓reduceIte, ann, h0, ↓reduceDIte]
      rw [e1, LinearMap.neg_apply, CfpCar.annih hX.cfp, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun c _ => by rw [hm c p, neg_smul]

/-- **Soundness**: when the kernel's checks pass, every component of the operator acts on the states of the table by
the matrix of its rows. -/
theorem sound (hX : X.Good) {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (S : CfpCar.Fock F (Fin X.T.m)) :
    ∀ o : Op, X.chk o = true → ∀ q, q < X.dimI (X.kap o) → ∀ t, t < o.spn + 1 → ∀ n (p : Fin (X.dim n)),
      X.opF S o q t (X.Ψ S n p) = ∑ c : Fin (X.dim (o.tgt n)), X.mat o q t n c p • X.Ψ S (o.tgt n) c
  | .I, _, _, _, _, _, n, p => by
    simp only [opF, LinearMap.id_apply, mat, scl, Int.cast_one, inv_one, one_mul, rows, dq_ent_single]
    change X.Ψ S n p = ∑ c : Fin (X.dim n), emb (if (c : ℕ) = p then dq (OQ.lit 1) else 0) • X.Ψ S n c
    rw [Finset.sum_eq_single p]
    · simp [dq_lit]
    · intro b _ hb
      have : (b : ℕ) ≠ p := fun e => hb (Fin.ext e)
      simp [this]
    · simp
  | .C, _, q, hq, t, ht, n, p => by
    rw [kap, hX.dim_g] at hq
    have hu := u_lt hX hq ht
    simp only [opF, cre, hu, ↓reduceDIte]
    rw [CfpCar.create hX.cfp]
    rfl
  | .A, _, q, hq, t, ht, n, p => by
    rw [kap, hX.dim_g] at hq
    exact sound_A hX S hq ht n p
  | .cp x y κ k id, h, q, hq, t, ht, n, p => by
    have hn : n < X.T.dims.length := by
      by_contra hn
      have h0 : X.dim n = 0 := Shell.dim_zero (T := X.T) (by omega)
      have := p.2
      omega
    have hy := (Bool.and_eq_true_iff.1 h).2
    have hx := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 h).1).2
    have IHy := fun (qb : Fin (X.dimI (X.kap y))) (tb : Fin (y.spn + 1)) => sound hX S y hy qb qb.2 tb tb.2 n p
    have IHx := fun (qa : Fin (X.dimI (X.kap x))) (ta : Fin (x.spn + 1)) (r : Fin (X.dim (y.tgt n))) =>
      sound hX S x hx qa qa.2 ta ta.2 (y.tgt n) r
    simp only [opF, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, IHy,
      map_sum, map_smul, IHx, Finset.smul_sum, smul_smul]
    simp only [kap] at hq
    simp only [Op.spn] at ht
    simp only [Op.tgt, mat_cp hX h hq ht hn, Finset.sum_smul, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun qa _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun qb _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ta _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun tb _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    ring

/-! ### The Wigner–Eckart form -/

/-- The numbers of a table: the labels of the states and the reduced elements `Rv o n' j' n j` of the operator `o`
from the term `j` of `n` electrons to the term `j'` of `n'`, times `sR`. -/
structure Wig where
  /-- the labels of the states -/
  lab : ℕ → ℕ → Lab
  /-- the reduced elements -/
  Rv : ℕ → ℕ → ℕ → ℕ → ℕ → V
  /-- their scale -/
  sR : ℤ

variable (X)

/-- `j₁ + j₂ - J` for `⟨k μ S' M'|S M⟩`. -/
def pW (o : Op) (a b : Lab) : ℕ := (o.spn + a.S - b.S) / 2

/-- `S - M` of a label, halved. -/
def dn (a : Lab) : ℕ := (((a.S : ℤ) - a.M) / 2).toNat

/-- The Wigner–Eckart form in the field: `B^(κ Γ' → Γ)[(q, k'), k] ⟨k μ S' M'|S M⟩ R`, times `sB D sR`. -/
def weV (W : Wig) (o : ℕ) (op : Op) (q t n c p : ℕ) : V :=
  let a := W.lab n p
  let b := W.lab (op.tgt n) c
  OQ.mul (OQ.mul (X.Bc (X.kap op) a.G b.G (q * X.dimI a.G + a.k) b.k)
      (cgV X.cgT op.spn a.S (pW op a b) t (dn a) (dn b)))
    (W.Rv o (op.tgt n) b.j n a.j)

/-- **The check of the Wigner–Eckart form** of the operator `op`, number `o` of the table. -/
def weOK (W : Wig) (o : ℕ) (op : Op) : Bool :=
  allF (X.dimI (X.kap op)) fun q => allF (op.spn + 1) fun t => allF X.T.dims.length fun n =>
    allF (X.dim (op.tgt n)) fun c => allF (X.dim n) fun p =>
      OQ.eq (scV (X.sB * X.D * W.sR) (ent (X.rows op q t n c) p)) (scV (X.scl op) (X.weV W o op q t n c p)) &&
        (OQ.eq (W.Rv o (op.tgt n) (W.lab (op.tgt n) c).j n (W.lab n p).j) V.z ||
          inBox X.N op.spn (W.lab n p).S (pW op (W.lab n p) (W.lab (op.tgt n) c)) t (dn (W.lab n p))
            (dn (W.lab (op.tgt n) c)))

/-- The Wigner–Eckart form: the coupling of the irreps, the Clebsch–Gordan coefficient of the spins, the number of
the table. -/
noncomputable def weC (W : Wig) (o : ℕ) (op : Op) (q t n c p : ℕ) : ℂ :=
  let a := W.lab n p
  let b := W.lab (op.tgt n) c
  X.bR (X.kap op) a.G b.G (q * X.dimI a.G + a.k) b.k *
    (RacahGeneral.cg op.spn a.S (pW op a b) t (dn a) (dn b) : ℂ) *
      ((W.sR : ℂ)⁻¹ * emb (dq (W.Rv o (op.tgt n) b.j n a.j)))

variable {X}

/-- The matrix of a checked operator is the Wigner–Eckart form. -/
theorem mat_we (hX : X.Good) {W : Wig} (hR : W.sR ≠ 0) {o : ℕ} {op : Op} (h : X.weOK W o op = true) {q t n : ℕ}
    (hq : q < X.dimI (X.kap op)) (ht : t < op.spn + 1) (hn : n < X.T.dims.length) (c : Fin (X.dim (op.tgt n)))
    (p : Fin (X.dim n)) : X.mat op q t n c p = X.weC W o op q t n c p := by
  have h' := Bool.and_eq_true_iff.1
    (allF_sound (allF_sound (allF_sound (allF_sound (allF_sound h ⟨q, hq⟩) ⟨t, ht⟩) ⟨n, hn⟩) c) p)
  simp only [Fin.val_mk] at h'
  have e := congrArg emb (dq_eq.1 h'.1)
  have hB := Int.cast_ne_zero (α := ℂ) |>.2 hX.sB_ne
  have hD : ((X.D : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 (Int.natCast_ne_zero.2 hX.D_ne)
  have hRc := Int.cast_ne_zero (α := ℂ) |>.2 hR
  have hs := Int.cast_ne_zero (α := ℂ) |>.2 (scl_ne hX op)
  simp only [dq_sc, zsmul_eq_mul, map_mul, map_intCast, emb_rows hX, weV, dq_mul, emb_Bc hX] at e
  rw [weC]
  rcases Bool.or_eq_true_iff.1 h'.2 with hz | hb
  · rw [dq_eq.1 hz, dq_z, map_zero] at e ⊢
    simp only [mul_zero] at e ⊢
    have hD' : (X.D : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hX.D_ne
    have hne : ((X.sB * X.D * W.sR : ℤ) : ℂ) * (X.scl op : ℂ) ≠ 0 := by
      push_cast
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hB hD') hRc) hs
    rw [← mul_assoc] at e
    exact (mul_eq_zero.1 e).resolve_left hne
  · rw [cg_emb (cgOK_of_all hX.cg hb)] at e
    push_cast at e hD ⊢
    field_simp at e ⊢
    linear_combination e

/-- **The table is right**: when the kernel's checks pass, the matrix elements of every component of the operator
between the states of the table have the Wigner–Eckart form with the numbers of the table. -/
theorem we (hX : X.Good) {W : Wig} (hR : W.sR ≠ 0) {o : ℕ} {op : Op} (hc : X.chk op = true)
    (hw : X.weOK W o op = true) {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (S : CfpCar.Fock F (Fin X.T.m)) {q t : ℕ} (hq : q < X.dimI (X.kap op)) (ht : t < op.spn + 1) (n : ℕ)
    (c : Fin (X.dim (op.tgt n))) (p : Fin (X.dim n)) :
    ⟪X.Ψ S (op.tgt n) c, X.opF S op q t (X.Ψ S n p)⟫_ℂ = X.weC W o op q t n c p := by
  have hn : n < X.T.dims.length := by
    by_contra hn
    have h0 : X.dim n = 0 := Shell.dim_zero (T := X.T) (by omega)
    have := p.2
    omega
  have : Subsingleton (Fin (X.T.dim 0)) := by rw [hX.dim0]; infer_instance
  have ho := orthonormal_iff_ite.1 (CfpCar.orthonormal (S := S) hX.cfp (op.tgt n))
  rw [sound hX S op hc q hq t ht n p, inner_sum]
  simp only [inner_smul_right, ho, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact mat_we hX hR hw hq ht hn c p

end Sound

end Ctx

end TabOps
