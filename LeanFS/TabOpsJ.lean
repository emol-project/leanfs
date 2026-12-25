import LeanFS.RadSum
import LeanFS.TabShellJ
import LeanFS.StdBasis

/-!
# Certified tables of the operators of a shell `jⁿ` (relativistic stage, step 4b)

The tables `tables/lf/shellops_j<2j>_2.json` give the reduced elements of the coupled products of up to four creation
and annihilation operators of the atomic shell `jⁿ` (docs/SHELL_ENGINE.md, section 22). This file says what such a table
means in the Fock space, and how the kernel checks it from the creation matrices that a certificate `TabShJ*` has proved.
The numbers are sums `∑ q √r` (`RadSum`), so no number field is fixed: the square roots of the norms of the states and
of the Clebsch–Gordan coefficients may contain any prime.

* `Op` : an operator: the identity, `a⁺`, `ã`, or the coupled product `(X Y)^k` of two operators (`k` doubled).
* `Ctx.opF` : **its components on a Fock space**: `a⁺_t = S.cr t` (the orbital `m = j - t`); `ã_t = (-1)^t a_(2j - t)`,
  that is `ã_m = (-1)^(j - m) a_(-m)`; the coupled product is `∑ ⟨kX μa kY μb|k μ⟩ X_(μa) Y_(μb)` with `⟨‥|‥⟩` the
  Clebsch–Gordan coefficient `RacahGeneral.cg` (Racah's formula, Condon–Shortley).
* `Ctx.rows` : the rows of its matrices between the states of the certificate, as sums of square roots: from the
  creation matrices for `a⁺`, `ã`, and **computed** for a product (no data).
* **`Ctx.sound`** : the operator acts on the states `Ψ` by these matrices (no check is needed).
* `Ctx.weOK`, **`Ctx.we`** : the kernel's check that the matrix elements are `⟨k μ J' M'|J M⟩ R` with the number `R`
  of the table, and the theorem that follows.
* `Ctx.Holds`, `Ctx.weOKP`, **`Ctx.holds_cp`** : a product holds when its factors hold and the kernel's check of its
  rows, computed from the Wigner–Eckart forms of the factors, passes (lighter than `weOK` for products).
These checks look at every element, which is too heavy for `5/2` and `7/2`. The certificates of `shellops_j3_2`, `_j5_2`,
`_j7_2` use the product formula of `TabOpsJ6`, with the meaning `Ctx.Holds` of this file.
-/

open Matrix TabShellJ
open TabCertQ (allF allF_sound)
open scoped ComplexConjugate InnerProductSpace

namespace TabOpsJ

/-! ### Rows with entries `∑ q √r` -/

/-- A sparse row: (column, entry). A column may occur several times; the entries add. -/
abbrev RRow := List (ℕ × RS.T)

/-- The entry at the column `p`. -/
def entR : RRow → ℕ → RS.T
  | [], _ => []
  | (q, v) :: l, p => if q = p then v ++ entR l p else entR l p

/-- The columns are below `N`. -/
def bndR (N : ℕ) (l : RRow) : Bool := l.all fun e => decide (e.1 < N)

lemma ev_entR_cons (q : ℕ) (v : RS.T) (l : RRow) (p : ℕ) :
    RS.ev (entR ((q, v) :: l) p) = (if q = p then RS.ev v else 0) + RS.ev (entR l p) := by
  simp only [entR]
  split_ifs <;> simp [RS.ev_append]

lemma ev_entR_append (a b : RRow) (p : ℕ) : RS.ev (entR (a ++ b) p) = RS.ev (entR a p) + RS.ev (entR b p) := by
  induction a with
  | nil => simp [entR]
  | cons x a ih =>
    obtain ⟨q, v⟩ := x
    rw [List.cons_append, ev_entR_cons, ih, ev_entR_cons]
    ring

lemma ev_entR_flatMap {α : Type*} (l : List α) (g : α → RRow) (p : ℕ) :
    RS.ev (entR (l.flatMap g) p) = (l.map fun a => RS.ev (entR (g a) p)).sum := by
  induction l with
  | nil => simp [entR]
  | cons a l ih => rw [List.flatMap_cons, ev_entR_append, ih]; simp

lemma ev_entR_range (n : ℕ) (g : ℕ → RRow) (p : ℕ) :
    RS.ev (entR ((List.range n).flatMap g) p) = ∑ i : Fin n, RS.ev (entR (g i) p) := by
  rw [ev_entR_flatMap, Fin.sum_univ_eq_sum_range (fun i => RS.ev (entR (g i) p))]
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

lemma ev_entR_scale (c : RS.T) (l : RRow) (p : ℕ) :
    RS.ev (entR (l.map fun e => (e.1, RS.mul c e.2)) p) = RS.ev c * RS.ev (entR l p) := by
  induction l with
  | nil => simp [entR]
  | cons x l ih =>
    obtain ⟨q, v⟩ := x
    rw [List.map_cons, ev_entR_cons, ih, ev_entR_cons, RS.ev_mul]
    split_ifs <;> ring

lemma ev_entR_neg (l : RRow) (p : ℕ) : RS.ev (entR (l.map fun e => (e.1, RS.neg e.2)) p) = -RS.ev (entR l p) := by
  induction l with
  | nil => simp [entR]
  | cons x l ih =>
    obtain ⟨q, v⟩ := x
    rw [List.map_cons, ev_entR_cons, ih, ev_entR_cons, RS.ev_neg]
    split_ifs <;> ring

/-- A sum over the entries of a row is a sum over the columns. -/
lemma sum_entries {N : ℕ} (f : ℕ → ℝ) : ∀ {l : RRow}, bndR N l = true →
    (l.map fun e => RS.ev e.2 * f e.1).sum = ∑ p : Fin N, RS.ev (entR l p) * f p
  | [], _ => by simp [entR]
  | (q, v) :: l, h => by
    simp only [bndR, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.map_cons, List.sum_cons, sum_entries f (l := l) h.2]
    simp only [ev_entR_cons, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
    congr 1
    rw [Finset.sum_eq_single ⟨q, h.1⟩ (fun b _ hb => by rw [ite_eq_right_iff]; intro e; exact absurd (Fin.ext e) (Ne.symm hb))
      (fun h' => absurd (Finset.mem_univ _) h'), ite_eq_left rfl]

lemma bndR_append {N : ℕ} {a b : RRow} (ha : bndR N a = true) (hb : bndR N b = true) : bndR N (a ++ b) = true := by
  simp only [bndR, List.all_append, Bool.and_eq_true] at *
  exact ⟨ha, hb⟩

lemma bndR_flatMap {N : ℕ} {α : Type*} (l : List α) (g : α → RRow) (h : ∀ a ∈ l, bndR N (g a) = true) :
    bndR N (l.flatMap g) = true := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons]
    exact bndR_append (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

lemma bndR_map {N : ℕ} (l : RRow) (g : RS.T → RS.T) (h : bndR N l = true) :
    bndR N (l.map fun e => (e.1, g e.2)) = true := by
  simp only [bndR, List.all_map, List.all_eq_true, Function.comp_apply, decide_eq_true_eq] at *
  exact h

/-- Add an entry to a row, merging it with the entry of the same column (in normal form). -/
def insR (x : ℕ × RS.T) : RRow → RRow
  | [] => [(x.1, RS.norm x.2)]
  | y :: l => if y.1 = x.1 then (y.1, RS.norm (y.2 ++ x.2)) :: l else y :: insR x l

lemma ev_entR_insR (x : ℕ × RS.T) (p : ℕ) : ∀ l : RRow,
    RS.ev (entR (insR x l) p) = (if x.1 = p then RS.ev x.2 else 0) + RS.ev (entR l p)
  | [] => by
    rw [insR, ev_entR_cons, RS.ev_norm]
  | (q, v) :: l => by
    by_cases h : q = x.1
    · simp only [insR, h, ↓reduceIte]
      rw [ev_entR_cons, ev_entR_cons, RS.ev_norm, RS.ev_append]
      split_ifs <;> ring
    · simp only [insR, h, ↓reduceIte]
      rw [ev_entR_cons, ev_entR_insR x p l, ev_entR_cons]
      ring

/-- **The normal form of a row**: one entry for every column. -/
def normR (l : RRow) : RRow := l.foldr insR []

lemma ev_entR_normR (l : RRow) (p : ℕ) : RS.ev (entR (normR l) p) = RS.ev (entR l p) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨q, v⟩ := x
    rw [normR, List.foldr_cons, ev_entR_insR, ← normR, ih, ev_entR_cons]

lemma bndR_insR {N : ℕ} (x : ℕ × RS.T) (hx : x.1 < N) : ∀ {l : RRow}, bndR N l = true → bndR N (insR x l) = true
  | [], _ => by simp [insR, bndR, hx]
  | y :: l, h => by
    simp only [bndR, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [insR]
    split_ifs
    · simp only [bndR, List.all_cons, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨h.1, h.2⟩
    · have := bndR_insR x hx (l := l) h.2
      simp only [bndR, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at this ⊢
      exact ⟨h.1, this⟩

lemma bndR_normR {N : ℕ} : ∀ {l : RRow}, bndR N l = true → bndR N (normR l) = true
  | [], _ => rfl
  | x :: l, h => by
    simp only [bndR, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [normR, List.foldr_cons, ← normR]
    exact bndR_insR x h.1 (bndR_normR (l := l) h.2)

/-! ### The Clebsch–Gordan coefficients -/

/-- `⟨j₁ m₁ j₂ m₂|J M⟩` as a sum of square roots (`a = j₁ - m₁`, `b = j₂ - m₂`, `p = j₁ + j₂ - J`, `q = J - M`). -/
def cgRS (n₁ n₂ p a b q : ℕ) : RS.T :=
  if a + b = p + q then RS.sqrtQ (Su2Coupling.racahSum n₁ n₂ p a b) (Su2Coupling.racahRad n₁ n₂ p a b q) else []

theorem ev_cgRS (n₁ n₂ p a b q : ℕ) : RS.ev (cgRS n₁ n₂ p a b q) = RacahGeneral.cg n₁ n₂ p a b q := by
  unfold cgRS RacahGeneral.cg
  split_ifs
  · rw [RS.ev_sqrtQ _ (by unfold Su2Coupling.racahRad; positivity)]
  · rfl

/-! ### Operators -/

/-- An operator of the shell: the identity, `a⁺`, `ã`, or the coupled product `(X Y)^k` (`k` doubled). -/
inductive Op where
  | I : Op
  | C : Op
  | A : Op
  | cp : Op → Op → ℕ → Op

namespace Op

/-- The doubled rank of an operator, in a shell `j = e/2`. -/
def spn (e : ℕ) : Op → ℕ
  | .I => 0
  | .C => e
  | .A => e
  | .cp _ _ k => k

/-- The number of electrons after it. -/
def tgt : Op → ℕ → ℕ
  | .I, n => n
  | .C, n => n + 1
  | .A, n => n - 1
  | .cp x y _, n => tgt x (tgt y n)

end Op

/-- The data: the certified creation matrices. -/
structure Ctx where
  /-- the shell -/
  T : JShell

namespace Ctx

variable (X : Ctx)

/-- `j₁ + j₂ - J` of a product. -/
def pk (x y : Op) (k : ℕ) : ℕ := (x.spn X.T.e + y.spn X.T.e - k) / 2

/-- `N c · B u · N p`. -/
def nrmR (n u c p : ℕ) : ℕ := X.T.N (n + 1) c * X.T.B u * X.T.N n p

/-- Row `c` of `a⁺_u` from `n` electrons: `a / √(N c B u N p) = (a / (N c B u N p)) √(N c B u N p)`. -/
def creR (n u c : ℕ) : RRow := (X.T.row n u c).map fun x => (x.1, [((x.2 : ℚ) / X.nrmR n u c x.1, X.nrmR n u c x.1)])

/-- Row `c` (of `n` electrons) of `a_u` from `n + 1` electrons. -/
def annR (n u c : ℕ) : RRow := (X.T.col n u c).map fun x => (x.1, [((x.2 : ℚ) / X.nrmR n u x.1 c, X.nrmR n u x.1 c)])

/-- **The rows of the matrices** of an operator from `n` electrons, component `t` (`μ = k/2 - t`): row `c` of the
states after it. The rows of a product are computed from those of its factors. -/
def rows : Op → ℕ → ℕ → ℕ → RRow
  | .I, _, _, c => [(c, RS.lit 1)]
  | .C, t, n, c => X.creR n t c
  | .A, t, n, c => match n with
    | 0 => []
    | n + 1 => if t % 2 = 0 then X.annR n (X.T.e - t) c else (X.annR n (X.T.e - t) c).map fun e => (e.1, RS.neg e.2)
  | .cp x y k, t, n, c => normR <|
    (List.range (x.spn X.T.e + 1)).flatMap fun ta => (List.range (y.spn X.T.e + 1)).flatMap fun tb =>
      if (cgRS (x.spn X.T.e) (y.spn X.T.e) (X.pk x y k) ta tb t).isEmpty then [] else
        (rows x ta (y.tgt n) c).flatMap fun e₁ => (rows y tb n e₁.1).map fun e₂ =>
          (e₂.1, RS.mul (RS.mul (cgRS (x.spn X.T.e) (y.spn X.T.e) (X.pk x y k) ta tb t) e₁.2) e₂.2)

/-- The assumptions: the creation matrices are those of a certified table. -/
structure Good : Prop where
  rel : ∀ n, n < X.T.dims.length → X.T.Rel n
  cfp : CfpCar.Cfp (κ := fun n => Fin (X.T.dim n)) X.T.A
  dim0 : X.T.dim 0 = 1

/-! ### The operators on a Fock space -/

section Fock

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] (S : CfpCar.Fock F (Fin (X.T.e + 1)))

/-- `a⁺` of the orbital `t`. -/
noncomputable def cre (t : ℕ) : F →ₗ[ℂ] F := if h : t < X.T.e + 1 then S.cr ⟨t, h⟩ else 0

/-- `a` of the orbital `t`. -/
noncomputable def ann (t : ℕ) : F →ₗ[ℂ] F := if h : t < X.T.e + 1 then S.an ⟨t, h⟩ else 0

/-- **The components of an operator** on the Fock space: `opF o t` is the component `μ = k/2 - t`. -/
noncomputable def opF : Op → ℕ → (F →ₗ[ℂ] F)
  | .I, _ => LinearMap.id
  | .C, t => X.cre S t
  | .A, t => ((-1 : ℂ) ^ t) • X.ann S (X.T.e - t)
  | .cp x y k, t =>
    ∑ ta : Fin (x.spn X.T.e + 1), ∑ tb : Fin (y.spn X.T.e + 1),
      (RacahGeneral.cg (x.spn X.T.e) (y.spn X.T.e) (X.pk x y k) ta tb t : ℂ) • (opF x ta ∘ₗ opF y tb)

/-- The states of the table. -/
noncomputable abbrev Ψ := CfpCar.Ψ (κ := fun n => Fin (X.T.dim n)) S X.T.A

end Fock

/-- The matrix entry of an operator, from its rows. -/
noncomputable def mat (o : Op) (t n c p : ℕ) : ℂ := (RS.ev (entR (X.rows o t n c) p) : ℂ)

/-! ### Soundness -/

section Sound

variable {X}

lemma ev_entR_one (l : Row) (D : ℕ → ℕ) (p : ℕ) :
    RS.ev (entR (l.map fun x => (x.1, [((x.2 : ℚ) / D x.1, D x.1)])) p) = ((ent l p : ℤ) : ℝ) / D p * √(D p : ℝ) := by
  induction l with
  | nil => simp [entR, ent]
  | cons x l ih =>
    obtain ⟨q, v⟩ := x
    rw [List.map_cons, ev_entR_cons, ih]
    simp only [ent]
    by_cases hq : q = p
    · subst hq
      simp only [↓reduceIte, Nat.beq_refl, RS.ev, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      push_cast
      ring
    · have : Nat.beq q p = false := by
        cases h : Nat.beq q p
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true h) hq
      simp only [hq, ↓reduceIte, this, zero_add, Bool.false_eq_true]

lemma div_sqrt_eq (a : ℝ) (D : ℕ) : a / D * √(D : ℝ) = a / √(D : ℝ) := by
  rcases Nat.eq_zero_or_pos D with h | h
  · subst h; simp
  · have hD : (0 : ℝ) < D := by exact_mod_cast h
    have hs : √(D : ℝ) ≠ 0 := (Real.sqrt_pos.2 hD).ne'
    field_simp
    rw [Real.sq_sqrt hD.le]

lemma nrm_eq (n u c p : ℕ) : X.T.nrm n u c p = √(X.nrmR n u c p : ℝ) := by
  rw [JShell.nrm, nrmR]
  push_cast
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]

lemma mat_C (n : ℕ) (u : Fin (X.T.e + 1)) (c : Fin (X.T.dim (n + 1))) (p : Fin (X.T.dim n)) :
    X.mat .C u n c p = X.T.A n u c p := by
  rw [mat, rows, creR, ev_entR_one, div_sqrt_eq, JShell.A, nrm_eq]
  rfl

lemma mat_A (hX : X.Good) (n : ℕ) {t : ℕ} (ht : t < X.T.e + 1) (c : Fin (X.T.dim n)) (p : Fin (X.T.dim (n + 1))) :
    X.mat .A t (n + 1) c p = (-1 : ℂ) ^ t * conj (X.T.A n ⟨X.T.e - t, by omega⟩ p c) := by
  have hn : n < X.T.dims.length := JShell.lt_len le_rfl c
  have e1 : RS.ev (entR (X.annR n (X.T.e - t) c) p) = X.T.a n (X.T.e - t) p c / X.T.nrm n (X.T.e - t) p c := by
    rw [annR, ev_entR_one (D := fun q => X.nrmR n (X.T.e - t) q c), div_sqrt_eq, nrm_eq]
    congr 2
    exact JShell.col_ent hX.rel ⟨X.T.e - t, by omega⟩ c p
  rw [mat, rows, JShell.A, Complex.conj_ofReal]
  rcases Nat.mod_two_eq_zero_or_one t with h | h
  · simp only [h, ↓reduceIte]
    rw [e1, (Nat.even_iff.2 h).neg_one_pow, one_mul]
  · simp only [h, one_ne_zero, ↓reduceIte]
    rw [ev_entR_neg, e1, (Nat.odd_iff.2 h).neg_one_pow]
    push_cast
    ring

lemma bndR_of_bnd {N : ℕ} (g : ℕ × ℤ → RS.T) : ∀ {l : Row}, bnd N l = true → bndR N (l.map fun x => (x.1, g x)) = true
  | [], _ => rfl
  | x :: l, h => by
    simp only [bnd, Bool.and_eq_true] at h
    simp only [List.map_cons, bndR, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at ⊢
    exact ⟨Eq.mp Nat.blt_eq h.1, bndR_of_bnd g h.2⟩

/-- The rows have their columns among the states. -/
theorem rows_bnd (hX : X.Good) : ∀ (o : Op) (t : ℕ), t < o.spn X.T.e + 1 → ∀ n (c : Fin (X.T.dim (o.tgt n))),
    bndR (X.T.dim n) (X.rows o t n c) = true
  | .I, _, _, n, c => by
    simp only [rows, bndR, List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq]
    exact c.2
  | .C, t, ht, n, c => JShell.row_bnd hX.rel (n := n) ⟨t, ht⟩ c |> bndR_of_bnd _
  | .A, t, ht, n, c => by
    match n, c with
    | 0, _ => rfl
    | n + 1, c =>
      have key : bndR (X.T.dim (n + 1)) (X.annR n (X.T.e - t) c) = true :=
        bndR_of_bnd _ (JShell.col_bnd hX.rel (n := n) ⟨X.T.e - t, by omega⟩ c)
      simp only [rows]
      split_ifs
      · exact key
      · exact bndR_map _ _ key
  | .cp x y k, t, ht, n, c => by
    simp only [rows]
    apply bndR_normR
    refine bndR_flatMap _ _ fun ta hta => bndR_flatMap _ _ fun tb htb => ?_
    split_ifs
    · rfl
    · have hx := rows_bnd hX x ta (List.mem_range.1 hta) (y.tgt n) c
      refine bndR_flatMap _ _ fun e₁ he₁ => bndR_map _ _ ?_
      have hr : e₁.1 < X.T.dim (y.tgt n) := by
        simp only [bndR, List.all_eq_true, decide_eq_true_eq] at hx
        exact hx e₁ he₁
      exact rows_bnd hX y tb (List.mem_range.1 htb) n ⟨e₁.1, hr⟩

/-- The entries of a product are the sums of the products of the entries of its factors. -/
theorem mat_cp (hX : X.Good) (x y : Op) (k t n : ℕ) (c : Fin (X.T.dim (x.tgt (y.tgt n)))) (p : ℕ) :
    X.mat (.cp x y k) t n c p =
      ∑ ta : Fin (x.spn X.T.e + 1), ∑ tb : Fin (y.spn X.T.e + 1),
        (RacahGeneral.cg (x.spn X.T.e) (y.spn X.T.e) (X.pk x y k) ta tb t : ℂ) *
          ∑ r : Fin (X.T.dim (y.tgt n)), X.mat x ta (y.tgt n) c r * X.mat y tb n r p := by
  rw [mat, rows, ev_entR_normR, ev_entR_range]
  push_cast
  refine Finset.sum_congr rfl fun ta _ => ?_
  rw [ev_entR_range]
  push_cast
  refine Finset.sum_congr rfl fun tb _ => ?_
  split_ifs with he
  · rw [List.isEmpty_iff] at he
    have h0 := ev_cgRS (x.spn X.T.e) (y.spn X.T.e) (X.pk x y k) ta tb t
    rw [he, RS.ev_nil] at h0
    rw [← h0]
    simp [entR]
  · rw [ev_entR_flatMap]
    have hx := rows_bnd hX x ta ta.2 (y.tgt n) c
    have e := sum_entries (N := X.T.dim (y.tgt n))
      (fun r => RS.ev (cgRS (x.spn X.T.e) (y.spn X.T.e) (X.pk x y k) ta tb t) * RS.ev (entR (X.rows y tb n r) p)) hx
    have e2 : ((X.rows x ta (y.tgt n) c).map fun e₁ => RS.ev (entR ((X.rows y tb n e₁.1).map fun e₂ =>
        (e₂.1, RS.mul (RS.mul (cgRS (x.spn X.T.e) (y.spn X.T.e) (X.pk x y k) ta tb t) e₁.2) e₂.2)) p)) =
        ((X.rows x ta (y.tgt n) c).map fun e₁ => RS.ev e₁.2 *
          (RS.ev (cgRS (x.spn X.T.e) (y.spn X.T.e) (X.pk x y k) ta tb t) * RS.ev (entR (X.rows y tb n e₁.1) p))) := by
      refine List.map_congr_left fun e₁ _ => ?_
      rw [ev_entR_scale, RS.ev_mul]
      ring
    rw [e2, e, ev_cgRS]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [mat]
    ring

lemma sound_A (hX : X.Good) {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (S : CfpCar.Fock F (Fin (X.T.e + 1))) {t : ℕ} (ht : t < X.T.e + 1) (n : ℕ) (p : Fin (X.T.dim n)) :
    X.opF S .A t (X.Ψ S n p) = ∑ c : Fin (X.T.dim (Op.A.tgt n)), X.mat .A t n c p • X.Ψ S (Op.A.tgt n) c := by
  have hu : X.T.e - t < X.T.e + 1 := by omega
  match n, p with
  | 0, p =>
    have e : X.Ψ S 0 p = S.vac := rfl
    have m0 : ∀ c, X.mat .A t 0 c p = 0 := fun c => by simp [mat, rows, entR]
    rw [e]
    simp only [m0, zero_smul, Finset.sum_const_zero, opF, ann, hu, ↓reduceDIte, LinearMap.smul_apply, S.vac_an,
      smul_zero]
  | n + 1, p =>
    change X.opF S .A t (X.Ψ S (n + 1) p) = ∑ c : Fin (X.T.dim n), X.mat .A t (n + 1) c p • X.Ψ S n c
    simp only [opF, ann, hu, ↓reduceDIte, LinearMap.smul_apply]
    rw [CfpCar.annih hX.cfp, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mat_A hX n ht c p, smul_smul]

/-- **Soundness**: every component of the operator acts on the states of the table by the matrix of its rows. -/
theorem sound (hX : X.Good) {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (S : CfpCar.Fock F (Fin (X.T.e + 1))) :
    ∀ o : Op, ∀ t, t < o.spn X.T.e + 1 → ∀ n (p : Fin (X.T.dim n)),
      X.opF S o t (X.Ψ S n p) = ∑ c : Fin (X.T.dim (o.tgt n)), X.mat o t n c p • X.Ψ S (o.tgt n) c
  | .I, _, _, n, p => by
    change X.Ψ S n p = ∑ c : Fin (X.T.dim n), X.mat .I 0 n c p • X.Ψ S n c
    simp only [mat, rows]
    rw [Finset.sum_eq_single_of_mem p (Finset.mem_univ _)]
    · simp [entR, RS.ev_lit]
    · intro b _ hb
      have : (b : ℕ) ≠ p := fun e => hb (Fin.ext e)
      simp [entR, this]
  | .C, t, ht, n, p => by
    simp only [opF, cre, show t < X.T.e + 1 from ht, ↓reduceDIte]
    rw [CfpCar.create hX.cfp]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mat_C (u := ⟨t, ht⟩)]
    rfl
  | .A, t, ht, n, p => sound_A hX S ht n p
  | .cp x y k, t, ht, n, p => by
    have IHy := fun (tb : Fin (y.spn X.T.e + 1)) => sound hX S y tb tb.2 n p
    have IHx := fun (ta : Fin (x.spn X.T.e + 1)) (r : Fin (X.T.dim (y.tgt n))) =>
      sound hX S x ta ta.2 (y.tgt n) r
    simp only [opF, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, IHy,
      map_sum, map_smul, IHx, Finset.smul_sum, smul_smul]
    simp only [Op.tgt, mat_cp hX, Finset.sum_smul, Finset.mul_sum]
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

/-- The numbers of a table: the term `tm n p` of every state, and the reduced elements `Rv o n' j' n j` of the
operator `o` from the term `j` of `n` electrons to the term `j'` of `n'`. -/
structure Wig where
  /-- the term of a state -/
  tm : ℕ → ℕ → ℕ
  /-- the reduced elements -/
  Rv : ℕ → ℕ → ℕ → ℕ → ℕ → RS.T

variable (X)

/-- `j₁ + j₂ - J` for `⟨k μ J' M'|J M⟩`. -/
def pW (op : Op) (n p c : ℕ) : ℕ := (op.spn X.T.e + X.T.J n p - X.T.J (op.tgt n) c) / 2

/-- The Wigner–Eckart form: `⟨k μ J' M'|J M⟩ R`. The cheap test of `M` comes first, then the number of the table,
and the Clebsch–Gordan coefficient last (`weV_ev`). -/
def weV (W : Wig) (o : ℕ) (op : Op) (t n c p : ℕ) : RS.T :=
  if t + X.T.k n p = X.pW op n p c + X.T.k (op.tgt n) c then
    RS.mul (W.Rv o (op.tgt n) (W.tm (op.tgt n) c) n (W.tm n p))
      (cgRS (op.spn X.T.e) (X.T.J n p) (X.pW op n p c) t (X.T.k n p) (X.T.k (op.tgt n) c))
  else []

lemma weV_ev (W : Wig) (o : ℕ) (op : Op) (t n c p : ℕ) :
    RS.ev (X.weV W o op t n c p) =
      RS.ev (cgRS (op.spn X.T.e) (X.T.J n p) (X.pW op n p c) t (X.T.k n p) (X.T.k (op.tgt n) c)) *
        RS.ev (W.Rv o (op.tgt n) (W.tm (op.tgt n) c) n (W.tm n p)) := by
  unfold weV
  split_ifs with h
  · rw [RS.ev_mul, mul_comm]
  · simp [cgRS, h]

/-- The check of one row. -/
def rowOK (row : RRow) (N : ℕ) (f : ℕ → RS.T) : Bool := allF N fun p => RS.eqZ (entR row p) (f p)

/-- **The check of the Wigner–Eckart form** of the operator `op`, number `o` of the table. -/
def weOK (W : Wig) (o : ℕ) (op : Op) : Bool :=
  allF (op.spn X.T.e + 1) fun t => allF X.T.dims.length fun n => allF (X.T.dim (op.tgt n)) fun c =>
    rowOK (X.rows op t n c) (X.T.dim n) fun p => X.weV W o op t n c p

/-- The Wigner–Eckart form as a number. -/
noncomputable def weC (W : Wig) (o : ℕ) (op : Op) (t n c p : ℕ) : ℂ :=
  (RacahGeneral.cg (op.spn X.T.e) (X.T.J n p) (X.pW op n p c) t (X.T.k n p) (X.T.k (op.tgt n) c) : ℂ) *
    (RS.ev (W.Rv o (op.tgt n) (W.tm (op.tgt n) c) n (W.tm n p)) : ℂ)

variable {X}

/-- The matrix of a checked operator is the Wigner–Eckart form. -/
theorem mat_we {W : Wig} {o : ℕ} {op : Op} (h : X.weOK W o op = true) {t n : ℕ} (ht : t < op.spn X.T.e + 1)
    (hn : n < X.T.dims.length) (c : Fin (X.T.dim (op.tgt n))) (p : Fin (X.T.dim n)) :
    X.mat op t n c p = X.weC W o op t n c p := by
  have h' := allF_sound (allF_sound (allF_sound (allF_sound h ⟨t, ht⟩) ⟨n, hn⟩) c) p
  have e := RS.eqZ_sound h'
  simp only [mat, e, weV_ev, ev_cgRS, weC]
  push_cast
  rfl

/-- **The table is right**: when the kernel's check passes, the matrix elements of every component of the operator
between the states of the table have the Wigner–Eckart form `⟨k μ J' M'|J M⟩ R` with the numbers of the table. -/
theorem we (hX : X.Good) {W : Wig} {o : ℕ} {op : Op} (hw : X.weOK W o op = true)
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] (S : CfpCar.Fock F (Fin (X.T.e + 1))) {t : ℕ}
    (ht : t < op.spn X.T.e + 1) (n : ℕ) (c : Fin (X.T.dim (op.tgt n))) (p : Fin (X.T.dim n)) :
    ⟪X.Ψ S (op.tgt n) c, X.opF S op t (X.Ψ S n p)⟫_ℂ = X.weC W o op t n c p := by
  have hn : n < X.T.dims.length := JShell.lt_len le_rfl p
  have : Subsingleton (Fin (X.T.dim 0)) := by rw [hX.dim0]; infer_instance
  have ho := orthonormal_iff_ite.1 (CfpCar.orthonormal (S := S) hX.cfp (op.tgt n))
  rw [sound hX S op t ht n p, inner_sum]
  simp only [inner_smul_right, ho, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact mat_we hw ht hn c p


/-! ### Products through the Wigner–Eckart forms of their factors

The check `weOK` computes the rows of a product from those of `a⁺`, `ã` on the states, which is heavy for products of
three and four. `weOKP` computes the row of `(x y)^k` from the Wigner–Eckart forms of the factors, once these are
proved (`Holds`): `⟨c|(x y)^k_t|p⟩ = Σ ⟨..|..⟩ Σ_r ⟨c|x_ta|r⟩ ⟨r|y_tb|p⟩` with the numbers of the table. -/

variable (X)

/-- Row `c` of the Wigner–Eckart form of the operator `op`, number `o` (the nonzero entries). -/
def wrow (W : Wig) (o : ℕ) (op : Op) (t n c : ℕ) : RRow :=
  (List.range (X.T.dim n)).flatMap fun p =>
    if (X.weV W o op t n c p).isEmpty then [] else [(p, X.weV W o op t n c p)]

/-- Row `c` of `(x y)^k`, component `t`, from the Wigner–Eckart forms of `x` (number `ox`) and `y` (number `oy`). -/
def rowsP (W : Wig) (ox oy : ℕ) (x y : Op) (k t n c : ℕ) : RRow := normR <|
  (List.range (x.spn X.T.e + 1)).flatMap fun ta => (List.range (y.spn X.T.e + 1)).flatMap fun tb =>
    if (cgRS (x.spn X.T.e) (y.spn X.T.e) (X.pk x y k) ta tb t).isEmpty then [] else
      (X.wrow W ox x ta (y.tgt n) c).flatMap fun e₁ => (X.wrow W oy y tb n e₁.1).map fun e₂ =>
        (e₂.1, RS.mul (RS.mul (cgRS (x.spn X.T.e) (y.spn X.T.e) (X.pk x y k) ta tb t) e₁.2) e₂.2)

/-- **The check of a product** `(x y)^k`, number `o`, against the forms of its factors, numbers `ox`, `oy`. -/
def weOKP (W : Wig) (o ox oy : ℕ) (x y : Op) (k : ℕ) : Bool :=
  allF (k + 1) fun t => allF X.T.dims.length fun n => allF (X.T.dim (x.tgt (y.tgt n))) fun c =>
    rowOK (X.rowsP W ox oy x y k t n c) (X.T.dim n) fun p => X.weV W o (.cp x y k) t n c p

/-- **The Wigner–Eckart form holds** for the operator `op` with the numbers `o` of the table, on every Fock space. -/
def Holds (W : Wig) (o : ℕ) (op : Op) : Prop :=
  ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] (S : CfpCar.Fock F (Fin (X.T.e + 1))) {t : ℕ},
    t < op.spn X.T.e + 1 → ∀ (n : ℕ) (c : Fin (X.T.dim (op.tgt n))) (p : Fin (X.T.dim n)),
      ⟪X.Ψ S (op.tgt n) c, X.opF S op t (X.Ψ S n p)⟫_ℂ = X.weC W o op t n c p

variable {X}

lemma ev_entR_wrow (W : Wig) (o : ℕ) (op : Op) (t n c : ℕ) (p : Fin (X.T.dim n)) :
    RS.ev (entR (X.wrow W o op t n c) p) = RS.ev (X.weV W o op t n c p) := by
  rw [wrow, ev_entR_range]
  have e : ∀ i : Fin (X.T.dim n), RS.ev (entR (if (X.weV W o op t n c i).isEmpty then [] else
      [((i : ℕ), X.weV W o op t n c i)]) p) = if i = p then RS.ev (X.weV W o op t n c i) else 0 := by
    intro i
    split_ifs with h1 h2 h2
    · rw [List.isEmpty_iff] at h1
      rw [h1]
      simp [entR]
    · simp [entR]
    · rw [ev_entR_cons]
      simp [h2, entR]
    · rw [ev_entR_cons]
      have : (i : ℕ) ≠ p := fun e => h2 (Fin.ext e)
      simp [this, entR]
  simp only [e, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

lemma bndR_wrow (W : Wig) (o : ℕ) (op : Op) (t n c : ℕ) : bndR (X.T.dim n) (X.wrow W o op t n c) = true := by
  refine bndR_flatMap _ _ fun p hp => ?_
  split_ifs
  · rfl
  · simp [bndR, List.mem_range.1 hp]

lemma weC_eq (W : Wig) (o : ℕ) (op : Op) (t n c p : ℕ) :
    X.weC W o op t n c p = (RS.ev (X.weV W o op t n c p) : ℂ) := by
  rw [weV_ev, ev_cgRS, weC]
  push_cast
  rfl

lemma ev_rowsP (W : Wig) (ox oy : ℕ) (x y : Op) (k t n c : ℕ) (p : Fin (X.T.dim n)) :
    RS.ev (entR (X.rowsP W ox oy x y k t n c) p) =
      ∑ ta : Fin (x.spn X.T.e + 1), ∑ tb : Fin (y.spn X.T.e + 1),
        RacahGeneral.cg (x.spn X.T.e) (y.spn X.T.e) (X.pk x y k) ta tb t *
          ∑ r : Fin (X.T.dim (y.tgt n)), RS.ev (X.weV W ox x ta (y.tgt n) c r) * RS.ev (X.weV W oy y tb n r p) := by
  rw [rowsP, ev_entR_normR, ev_entR_range]
  refine Finset.sum_congr rfl fun ta _ => ?_
  rw [ev_entR_range]
  refine Finset.sum_congr rfl fun tb _ => ?_
  split_ifs with he
  · rw [List.isEmpty_iff] at he
    have h0 := ev_cgRS (x.spn X.T.e) (y.spn X.T.e) (X.pk x y k) ta tb t
    rw [he, RS.ev_nil] at h0
    rw [← h0]
    simp [entR]
  · rw [ev_entR_flatMap]
    have e := sum_entries (N := X.T.dim (y.tgt n))
      (fun r => RS.ev (cgRS (x.spn X.T.e) (y.spn X.T.e) (X.pk x y k) ta tb t) * RS.ev (entR (X.wrow W oy y tb n r) p))
      (bndR_wrow W ox x ta (y.tgt n) c)
    have e2 : ((X.wrow W ox x ta (y.tgt n) c).map fun e₁ => RS.ev (entR ((X.wrow W oy y tb n e₁.1).map fun e₂ =>
        (e₂.1, RS.mul (RS.mul (cgRS (x.spn X.T.e) (y.spn X.T.e) (X.pk x y k) ta tb t) e₁.2) e₂.2)) p)) =
        ((X.wrow W ox x ta (y.tgt n) c).map fun e₁ => RS.ev e₁.2 *
          (RS.ev (cgRS (x.spn X.T.e) (y.spn X.T.e) (X.pk x y k) ta tb t) *
            RS.ev (entR (X.wrow W oy y tb n e₁.1) p))) := by
      refine List.map_congr_left fun e₁ _ => ?_
      rw [ev_entR_scale, RS.ev_mul]
      ring
    rw [e2, e, ev_cgRS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [ev_entR_wrow, ev_entR_wrow]
    ring

/-- The inner product of the states with an operator is its matrix. -/
lemma inner_mat (hX : X.Good) {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (S : CfpCar.Fock F (Fin (X.T.e + 1))) {op : Op} {t : ℕ} (ht : t < op.spn X.T.e + 1) (n : ℕ)
    (c : Fin (X.T.dim (op.tgt n))) (p : Fin (X.T.dim n)) :
    ⟪X.Ψ S (op.tgt n) c, X.opF S op t (X.Ψ S n p)⟫_ℂ = X.mat op t n c p := by
  have : Subsingleton (Fin (X.T.dim 0)) := by rw [hX.dim0]; infer_instance
  have ho := orthonormal_iff_ite.1 (CfpCar.orthonormal (S := S) hX.cfp (op.tgt n))
  rw [sound hX S op t ht n p, inner_sum]
  simp only [inner_smul_right, ho, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- `a⁺`, `ã` and the operators checked on the states hold. -/
theorem holds_of_we (hX : X.Good) {W : Wig} {o : ℕ} {op : Op} (hw : X.weOK W o op = true) : X.Holds W o op :=
  fun S _ ht n c p => we hX hw S ht n c p

/-- **A product holds when its factors hold and the kernel's check `weOKP` passes.** -/
theorem holds_cp (hX : X.Good) {W : Wig} {o ox oy : ℕ} {x y : Op} {k : ℕ} (hx : X.Holds W ox x)
    (hy : X.Holds W oy y) (h : X.weOKP W o ox oy x y k = true) : X.Holds W o (.cp x y k) := by
  intro F _ _ S t ht n c p
  change Fin (X.T.dim (x.tgt (y.tgt n))) at c
  have hn : n < X.T.dims.length := JShell.lt_len le_rfl p
  have h' := allF_sound (allF_sound (allF_sound (allF_sound h ⟨t, ht⟩) ⟨n, hn⟩) c) p
  have e := RS.eqZ_sound h'
  refine (inner_mat hX S ht n c p).trans ((mat_cp hX x y k t n c p).trans ?_)
  rw [weC_eq, ← e, ev_rowsP]
  push_cast
  refine Finset.sum_congr rfl fun ta _ => Finset.sum_congr rfl fun tb _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← inner_mat hX S ta.2 (y.tgt n) c r, ← inner_mat hX S tb.2 n r p, hx S ta.2, hy S tb.2, weC_eq, weC_eq]

end Sound

end Ctx

end TabOpsJ
