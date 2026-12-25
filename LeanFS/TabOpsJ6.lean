import LeanFS.TabOpsJ
import LeanFS.RadInt

/-!
# Products of operators of a `j` shell from the reduced elements of their factors (relativistic stage, step 4b)

The check `TabOpsJ.Ctx.weOKP` of a product sums over the states. Here the sums over the magnetic quantum numbers are
done once and for all (`RacahGeneral.cg_recouple`), and the kernel's check of a product `(x y)^k` has only terms:
`R_(xy) (J, J') = ∑_r (-1)^((kx+ky+J'+J)/2) √((k+1)(J_r+1)) {kx ky k; J' J J_r} R_x (J, r) R_y (r, J')`
(all `k`, `J` doubled; `r` runs over the terms of the intermediate number of electrons).

* `Ctx.mulOK` : the states of every number of electrons are complete multiplets of the listed terms;
  **`Ctx.sum_mult`** : then a sum over the states is a sum over the terms and over `M`.
* `Ctx.RecP`, **`Ctx.holds_rec`** : a product holds when its factors hold and its reduced elements are these sums.
* `Ctx.recI`, **`Ctx.holds_recI`** : the kernel's check of it, in integers (`RadInt`): no state, no component and no `M`.
* `Ctx.dirI`, **`Ctx.holds_dirI`** : the check of `a⁺`, `ã` on the states, only where `M` fits (elsewhere the certified
  table of cfp has zeros).
Certified with it: `shellops_j3_2`, `_j5_2`, `_j7_2` (`TabOpsJ32`, `TabOpsJ52`, `TabOpsJ72`).
-/

open TabShellJ RacahGeneral
open RI
open RS (force force_eq)
open TabCertQ (allF allF_sound)
open scoped InnerProductSpace

namespace TabOpsJ

/-- The terms of every number of electrons: the number of the first state, and `2J`. -/
abbrev Terms := List (List (ℕ × ℕ))

namespace Terms

variable (L : Terms)

/-- The number of terms. -/
def nt (n : ℕ) : ℕ := (L.getD n []).length
/-- `2J` of a term. -/
def jt (n j : ℕ) : ℕ := ((L.getD n []).getD j (0, 0)).2
/-- The first state of a term. -/
def st (n j : ℕ) : ℕ := ((L.getD n []).getD j (0, 0)).1

end Terms

namespace Ctx

variable (X : Ctx)

/-- The check that the states are complete multiplets: the state `p` is the one with `J - M = k` of its term, and the
numbers of states agree. -/
def mulOK (W : Wig) (L : Terms) : Bool :=
  Nat.beq L.length X.T.dims.length && allF X.T.dims.length fun n =>
    Nat.beq ((List.range (L.nt n)).map fun j => L.jt n j + 1).sum (X.T.dim n) && allF (X.T.dim n) fun p =>
      Nat.blt (W.tm n p) (L.nt n) && Nat.beq (X.T.J n p) (L.jt n (W.tm n p)) && Nat.ble (X.T.k n p) (X.T.J n p) &&
        Nat.beq p (L.st n (W.tm n p) + X.T.k n p)

/-- The product formula: the reduced elements number `o` are those of `(x y)^k`, from those of the factors, numbers `ox`,
`oy`; the elements of the factors that are not zero belong to triangles. -/
def RecP (W : Wig) (L : Terms) (o ox oy : ℕ) (x y : Op) (k : ℕ) : Prop :=
  Tri (x.spn X.T.e) (y.spn X.T.e) k = true ∧ ∀ n < X.T.dims.length, ∀ jc < L.nt (x.tgt (y.tgt n)), ∀ jp < L.nt n,
    (∀ r < L.nt (y.tgt n), W.Rv ox (x.tgt (y.tgt n)) jc (y.tgt n) r = [] ∨ W.Rv oy (y.tgt n) r n jp = [] ∨
      (Tri (x.spn X.T.e) (L.jt (y.tgt n) r) (L.jt (x.tgt (y.tgt n)) jc) = true ∧
        Tri (y.spn X.T.e) (L.jt n jp) (L.jt (y.tgt n) r) = true)) ∧
    if Tri k (L.jt n jp) (L.jt (x.tgt (y.tgt n)) jc) = true then
      ∑ r : Fin (L.nt (y.tgt n)), RS.ev (W.Rv ox (x.tgt (y.tgt n)) jc (y.tgt n) r) *
        RS.ev (W.Rv oy (y.tgt n) r n jp) * recU (x.spn X.T.e) (y.spn X.T.e) k (L.jt n jp) (L.jt (y.tgt n) r)
          (L.jt (x.tgt (y.tgt n)) jc) = RS.ev (W.Rv o (x.tgt (y.tgt n)) jc n jp)
    else W.Rv o (x.tgt (y.tgt n)) jc n jp = []

variable {X}

lemma sum_range_list (n : ℕ) (g : ℕ → ℕ) : ((List.range n).map g).sum = ∑ i : Fin n, g i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => g i)]
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

section Mult

variable {W : Wig} {L : Terms} (h : X.mulOK W L = true)
include h

lemma mul_state {n : ℕ} (p : Fin (X.T.dim n)) : W.tm n p < L.nt n ∧ X.T.J n p = L.jt n (W.tm n p) ∧
    X.T.k n p ≤ X.T.J n p ∧ (p : ℕ) = L.st n (W.tm n p) + X.T.k n p := by
  have hn : n < X.T.dims.length := JShell.lt_len le_rfl p
  have h1 := allF_sound ((Bool.and_eq_true_iff.1 h).2) ⟨n, hn⟩
  have h2 := allF_sound ((Bool.and_eq_true_iff.1 h1).2) p
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq] at h2
  exact ⟨h2.1.1.1, h2.1.1.2, h2.1.2, h2.2⟩

/-- **A sum over the states is a sum over the terms and over `J - M`.** -/
theorem sum_mult (n : ℕ) (f : ℕ → ℕ → ℝ) : ∑ r : Fin (X.T.dim n), f (W.tm n r) (X.T.k n r) =
    ∑ j : Fin (L.nt n), ∑ m : Fin (L.jt n j + 1), f j m := by
  by_cases hn : n < X.T.dims.length
  · have h1 := allF_sound ((Bool.and_eq_true_iff.1 h).2) ⟨n, hn⟩
    have hc : ∑ j : Fin (L.nt n), (L.jt n j + 1) = X.T.dim n := by
      rw [← sum_range_list (L.nt n) fun j => L.jt n j + 1]
      exact Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.1 h1).1
    let φ : Fin (X.T.dim n) → Σ j : Fin (L.nt n), Fin (L.jt n j + 1) := fun p =>
      ⟨⟨W.tm n p, (mul_state h p).1⟩, ⟨X.T.k n p, by have := mul_state h p; simp only; omega⟩⟩
    have hφ : Function.Injective φ := fun p q e => by
      have e1 : W.tm n p = W.tm n q := congrArg (fun x => (x.1 : ℕ)) e
      have e2 : X.T.k n p = X.T.k n q := congrArg (fun x => (x.2 : ℕ)) e
      refine Fin.ext ?_
      rw [(mul_state h p).2.2.2, (mul_state h q).2.2.2, e1, e2]
    have hb : Function.Bijective φ := (Fintype.bijective_iff_injective_and_card φ).2 ⟨hφ, by
      rw [Fintype.card_sigma]
      simp only [Fintype.card_fin]
      exact hc.symm⟩
    rw [← Fintype.sum_sigma (fun x : Σ j : Fin (L.nt n), Fin (L.jt n j + 1) => f x.1 x.2)]
    exact Fintype.sum_bijective φ hb _ (fun x => f x.1 x.2) fun p => rfl
  · have hl : L.length = X.T.dims.length := Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.1 h).1
    have e1 : X.T.dim n = 0 := by
      rw [JShell.dim, List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 hn)]; rfl
    have e2 : L.nt n = 0 := by
      rw [Terms.nt, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    have : IsEmpty (Fin (X.T.dim n)) := by rw [e1]; infer_instance
    have : IsEmpty (Fin (L.nt n)) := by rw [e2]; infer_instance
    simp

end Mult

/-- **A product holds when its factors hold and its reduced elements are the sums of the product formula.** -/
theorem holds_rec (hX : X.Good) {W : Wig} {L : Terms} (hL : X.mulOK W L = true) {o ox oy : ℕ} {x y : Op} {k : ℕ}
    (hx : X.Holds W ox x) (hy : X.Holds W oy y) (h : X.RecP W L o ox oy x y k) : X.Holds W o (.cp x y k) := by
  intro F _ _ S t ht n c p
  change Fin (X.T.dim (x.tgt (y.tgt n))) at c
  have hn : n < X.T.dims.length := JShell.lt_len le_rfl p
  obtain ⟨c1, c2, c3, -⟩ := mul_state hL c
  obtain ⟨p1, p2, p3, -⟩ := mul_state hL p
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := h2 n hn _ c1 _ p1
  refine (inner_mat hX S ht n c p).trans ((mat_cp hX x y k t n c p).trans ?_)
  have e0 : ∀ (ta : Fin (x.spn X.T.e + 1)) (tb : Fin (y.spn X.T.e + 1)) (r : Fin (X.T.dim (y.tgt n))),
      X.mat x ta (y.tgt n) c r * X.mat y tb n r p = (((cg (x.spn X.T.e) (L.jt (y.tgt n) (W.tm (y.tgt n) r))
        ((x.spn X.T.e + L.jt (y.tgt n) (W.tm (y.tgt n) r) - X.T.J (x.tgt (y.tgt n)) c) / 2) ta (X.T.k (y.tgt n) r) (X.T.k (x.tgt (y.tgt n)) c) *
        RS.ev (W.Rv ox (x.tgt (y.tgt n)) (W.tm (x.tgt (y.tgt n)) c) (y.tgt n) (W.tm (y.tgt n) r))) * (cg (y.spn X.T.e) (X.T.J n p)
        ((y.spn X.T.e + X.T.J n p - L.jt (y.tgt n) (W.tm (y.tgt n) r)) / 2) tb (X.T.k n p) (X.T.k (y.tgt n) r) *
        RS.ev (W.Rv oy (y.tgt n) (W.tm (y.tgt n) r) n (W.tm n p))) : ℝ) : ℂ) := by
    intro ta tb r
    rw [← inner_mat hX S ta.2 (y.tgt n) c r, ← inner_mat hX S tb.2 n r p, hx S ta.2, hy S tb.2, weC, weC, pW, pW,
      (mul_state hL r).2.1]
    push_cast
    rfl
  simp only [e0]
  rw [weC, pW]
  change _ = (cg k (X.T.J n p) ((k + X.T.J n p - X.T.J (x.tgt (y.tgt n)) c) / 2) t (X.T.k n p) (X.T.k (x.tgt (y.tgt n)) c) : ℂ) *
    (RS.ev (W.Rv o (x.tgt (y.tgt n)) (W.tm (x.tgt (y.tgt n)) c) n (W.tm n p)) : ℂ)
  norm_cast
  -- the sum over the states
  have e1 : ∀ (ta : Fin (x.spn X.T.e + 1)) (tb : Fin (y.spn X.T.e + 1)), _ := fun ta tb => sum_mult hL (y.tgt n) fun j m =>
    (cg (x.spn X.T.e) (L.jt (y.tgt n) j) ((x.spn X.T.e + L.jt (y.tgt n) j - X.T.J (x.tgt (y.tgt n)) c) / 2) ta m (X.T.k (x.tgt (y.tgt n)) c) *
      RS.ev (W.Rv ox (x.tgt (y.tgt n)) (W.tm (x.tgt (y.tgt n)) c) (y.tgt n) j)) * (cg (y.spn X.T.e) (X.T.J n p)
        ((y.spn X.T.e + X.T.J n p - L.jt (y.tgt n) j) / 2) tb (X.T.k n p) m * RS.ev (W.Rv oy (y.tgt n) j n (W.tm n p)))
  simp only [e1]
  -- the terms to the front
  have e2 : ∀ j : Fin (L.nt (y.tgt n)), RS.ev (W.Rv ox (x.tgt (y.tgt n)) (W.tm (x.tgt (y.tgt n)) c) (y.tgt n) j) * RS.ev (W.Rv oy (y.tgt n) j n (W.tm n p)) *
      (∑ ta : Fin (x.spn X.T.e + 1), ∑ tb : Fin (y.spn X.T.e + 1),
        cg (x.spn X.T.e) (y.spn X.T.e) ((x.spn X.T.e + y.spn X.T.e - k) / 2) ta tb t *
        ∑ m : Fin (L.jt (y.tgt n) j + 1), cg (x.spn X.T.e) (L.jt (y.tgt n) j) ((x.spn X.T.e + L.jt (y.tgt n) j - X.T.J (x.tgt (y.tgt n)) c) / 2) ta m
          (X.T.k (x.tgt (y.tgt n)) c) * cg (y.spn X.T.e) (X.T.J n p) ((y.spn X.T.e + X.T.J n p - L.jt (y.tgt n) j) / 2) tb (X.T.k n p) m) =
      RS.ev (W.Rv ox (x.tgt (y.tgt n)) (W.tm (x.tgt (y.tgt n)) c) (y.tgt n) j) * RS.ev (W.Rv oy (y.tgt n) j n (W.tm n p)) *
        if Tri k (X.T.J n p) (X.T.J (x.tgt (y.tgt n)) c) = true then recU (x.spn X.T.e) (y.spn X.T.e) k (X.T.J n p) (L.jt (y.tgt n) j)
          (X.T.J (x.tgt (y.tgt n)) c) * cg k (X.T.J n p) ((k + X.T.J n p - X.T.J (x.tgt (y.tgt n)) c) / 2) t (X.T.k n p) (X.T.k (x.tgt (y.tgt n)) c) else 0 := by
    intro j
    rcases h3 j j.2 with h5 | h5 | ⟨h6, h7⟩
    · rw [h5]; simp
    · rw [h5]; simp
    · rw [← c2] at h6
      rw [← p2] at h7
      rw [cg_recouple h1 h7 h6 (Nat.lt_succ_iff.1 ht) p3 c3]
  trans ∑ j : Fin (L.nt (y.tgt n)), RS.ev (W.Rv ox (x.tgt (y.tgt n)) (W.tm (x.tgt (y.tgt n)) c) (y.tgt n) j) * RS.ev (W.Rv oy (y.tgt n) j n (W.tm n p)) *
      (∑ ta : Fin (x.spn X.T.e + 1), ∑ tb : Fin (y.spn X.T.e + 1),
        cg (x.spn X.T.e) (y.spn X.T.e) ((x.spn X.T.e + y.spn X.T.e - k) / 2) ta tb t *
        ∑ m : Fin (L.jt (y.tgt n) j + 1), cg (x.spn X.T.e) (L.jt (y.tgt n) j) ((x.spn X.T.e + L.jt (y.tgt n) j - X.T.J (x.tgt (y.tgt n)) c) / 2) ta m
          (X.T.k (x.tgt (y.tgt n)) c) * cg (y.spn X.T.e) (X.T.J n p) ((y.spn X.T.e + X.T.J n p - L.jt (y.tgt n) j) / 2) tb (X.T.k n p) m)
  · simp only [Finset.mul_sum]
    -- ta, tb, j, m  ->  j, ta, tb, m
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ta _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun tb _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
    simp only [pk]
    ring
  · rw [Finset.sum_congr rfl fun j _ => e2 j]
    rw [← c2, ← p2] at h4
    split_ifs at h4 ⊢ with h5
    · rw [← h4, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      ring
    · rw [h4]
      simp

/-- Reduced elements as data: for an operator and a number of electrons, the rows (the terms after the operator). -/
abbrev Data := ℕ → ℕ → List (List (List I3))

/-- The element of the data. -/
def Data.Rv (Dt : Data) (o _n' j' n j : ℕ) : RS.T := toT (((Dt o n).getD j' []).getD j [])

variable (X) in
/-- **The kernel's check of a product** `(x y)^k`, number `o`, from its factors, numbers `ox`, `oy`. -/
def recI (Dt : Data) (L : Terms) (o ox oy : ℕ) (x y : Op) (k : ℕ) : Bool :=
  force (x.spn X.T.e) fun ex => force (y.spn X.T.e) fun ey => Tri ex ey k && allF X.T.dims.length fun n =>
    force n fun n => force (y.tgt n) fun nq => force (x.tgt nq) fun n' => allF (L.nt n') fun jc => allF (L.nt n) fun jp =>
      force jc fun jc => force jp fun jp => force (L.jt n' jc) fun Jc => force (L.jt n jp) fun Jp =>
        loopR ex ey k Jp Jc jp (fun r₀ N D => if Tri k Jp Jc then finR (((Dt o n).getD jc []).getD jp []) r₀ N D
          else (((Dt o n).getD jc []).getD jp []).isEmpty) (L.getD nq []) ((Dt ox nq).getD jc []) (Dt oy n) 0 0 1

lemma recP_of (W : Wig) {Dt : Data} (hW : W.Rv = Dt.Rv) {L : Terms} {o ox oy : ℕ} {x y : Op} {k : ℕ}
    (h : X.recI Dt L o ox oy x y k = true) : X.RecP W L o ox oy x y k := by
  simp only [recI, force_eq] at h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
  refine ⟨h1, fun n hn jc hjc jp hjp => ?_⟩
  have h3 := allF_sound (allF_sound (allF_sound h2 ⟨n, hn⟩) ⟨jc, hjc⟩) ⟨jp, hjp⟩
  obtain ⟨h4, r₀, N, D, hD, h5, h6⟩ := loopR_sound _ _ _ _ _ _ h3 Nat.one_pos
  rw [hW]
  refine ⟨fun r hr => ?_, ?_⟩
  · rcases h4 r hr with h7 | h7 | h7
    · left; simp only [Data.Rv, h7, toT, List.map_nil]
    · right; left; simp only [Data.Rv, h7, toT, List.map_nil]
    · exact Or.inr (Or.inr h7)
  · simp only at h5
    split_ifs at h5 ⊢ with h7
    · rw [Data.Rv, ← finR_sound h5 hD, h6, Finset.sum_range]
      simp only [evI, Int.cast_zero, zero_div, zero_mul, zero_add]
      rfl
    · rw [Data.Rv, List.isEmpty_iff.1 h5]; rfl

/-- **A product holds when its factors hold and the kernel's check in integers passes.** -/
theorem holds_recI (hX : X.Good) {W : Wig} {Dt : Data} (hW : W.Rv = Dt.Rv) {L : Terms} (hL : X.mulOK W L = true)
    {o ox oy : ℕ} {x y : Op} {k : ℕ} (hx : X.Holds W ox x) (hy : X.Holds W oy y)
    (h : X.recI Dt L o ox oy x y k = true) : X.Holds W o (.cp x y k) :=
  holds_rec hX hL hx hy (recP_of W hW h)

/-! ### `a⁺` and `ã` -/

variable (X) in
/-- The numerator of the element of `a⁺` or `ã` between the state `p` of `n` electrons and the state `c` after it, from the
integers of the certified table of cfp. -/
def vN : Op → ℕ → ℕ → ℕ → ℕ → ℤ
  | .C, t, n, c, p => X.T.a n t c p
  | .A, t, n, c, p => match n with
    | 0 => 0
    | n + 1 => if Nat.beq (t % 2) 0 then X.T.a n (X.T.e - t) p c else -X.T.a n (X.T.e - t) p c
  | _, _, _, _, _ => 0

variable (X) in
/-- The number under the square root of its denominator. -/
def vD : Op → ℕ → ℕ → ℕ → ℕ → ℕ
  | .C, t, n, c, p => X.nrmR n t c p
  | .A, t, n, c, p => match n with
    | 0 => 1
    | n + 1 => X.nrmR n (X.T.e - t) p c
  | _, _, _, _, _ => 1

/-- `a⁺` or `ã`. -/
def Op.one : Op → Bool
  | .C => true
  | .A => true
  | _ => false

lemma A_eq (n : ℕ) (u : Fin (X.T.e + 1)) (c : Fin (X.T.dim (n + 1))) (p : Fin (X.T.dim n)) :
    X.T.A n u c p = ((X.T.a n u c p / √(X.nrmR n u c p : ℝ) : ℝ) : ℂ) := by
  rw [← nrm_eq]; rfl

lemma evI_self (a : ℤ) (N : ℕ) : evI a N N = a / √(N : ℝ) := div_sqrt_eq _ _

lemma ev_val (hX : X.Good) {op : Op} (ho : Op.one op = true) {t : ℕ} (ht : t < op.spn X.T.e + 1) (n : ℕ)
    (c : Fin (X.T.dim (op.tgt n))) (p : Fin (X.T.dim n)) :
    X.mat op t n c p = (evI (X.vN op t n c p) (X.vD op t n c p) (X.vD op t n c p) : ℂ) := by
  match op, ho with
  | .C, _ =>
    refine (mat_C n ⟨t, ht⟩ c p).trans ((A_eq n ⟨t, ht⟩ c p).trans ?_)
    rw [evI_self, vN, vD]
  | .A, _ =>
    match n, c, p with
    | 0, c, p => simp [mat, rows, entR, vN, evI]
    | n + 1, c, p =>
      refine (mat_A hX n ht c p).trans ((congrArg (fun z => (-1 : ℂ) ^ t * starRingEnd ℂ z) (A_eq n _ p c)).trans ?_)
      simp only [vN, vD, evI_self, Complex.conj_ofReal]
      split_ifs with h
      · rw [(Nat.even_iff.2 (Nat.eq_of_beq_eq_true h)).neg_one_pow, one_mul]
      · have h' : t % 2 = 1 := by rw [Nat.beq_eq] at h; omega
        rw [(Nat.odd_iff.2 h').neg_one_pow]
        push_cast
        ring

/-- An element is zero, or `M` fits. -/
lemma val_M (hX : X.Good) {op : Op} (ho : Op.one op = true) {t : ℕ} (ht : t < op.spn X.T.e + 1) (n : ℕ)
    (c : Fin (X.T.dim (op.tgt n))) (p : Fin (X.T.dim n)) : X.vN op t n c p = 0 ∨
      X.T.J (op.tgt n) c + 2 * (t + X.T.k n p) = op.spn X.T.e + X.T.J n p + 2 * X.T.k (op.tgt n) c := by
  match op, ho with
  | .C, _ =>
    rcases JShell.ent_M hX.rel (n := n) ⟨t, ht⟩ c p with h | h
    · left; exact h
    · right
      simp only [JShell.M, Op.tgt, Op.spn] at h ⊢
      omega
  | .A, _ =>
    match n, c, p with
    | 0, c, p => left; rfl
    | n + 1, c, p =>
      have ht' : t < X.T.e + 1 := ht
      rcases JShell.ent_M hX.rel (n := n) ⟨X.T.e - t, by omega⟩ p c with h | h
      · left
        have h' : X.T.a n (X.T.e - t) p c = 0 := h
        rw [vN, h']
        simp
      · right
        change X.T.J n c + 2 * (t + X.T.k (n + 1) p) = X.T.e + X.T.J (n + 1) p + 2 * X.T.k n c
        simp only [JShell.M] at h
        omega

/-- The reduced element `l` times the Clebsch–Gordan coefficient is `(a / N) √N`. -/
def oneI (l : List I3) (e Jp w t kp kc : ℕ) (a : ℤ) (N : ℕ) : Bool := match l with
  | [] => isZ0 a
  | [(n₁, d₁, r₁)] => cgK e Jp w t kp kc fun n₂ d₂ r₂ => mulK n₁ d₁ r₁ n₂ d₂ r₂ fun n d r =>
      addK 0 0 1 n d r fun r₀ N' D => finR [(a, N, N)] r₀ N' D
  | _ => false

lemma oneI_sound {l : List I3} {e Jp w t kp kc N : ℕ} {a : ℤ} (h : oneI l e Jp w t kp kc a N = true) :
    evI a N N = RS.ev (toT l) * cg e Jp w t kp kc := by
  unfold oneI at h
  split at h
  · rw [isZ0_sound h]; simp [evI]
  · rename_i n₁ d₁ r₁
    obtain ⟨n₂, d₂, r₂, h, e1⟩ := cgK_sound h
    obtain ⟨n, d, r, h, e2⟩ := mulK_sound h
    obtain ⟨r₀, N', D, hD, h, e3⟩ := addK_sound h Nat.one_pos
    have e4 := finR_sound h hD
    rw [ev_toT_one] at e4 ⊢
    rw [← e1, ← e2, ← e4, e3]
    simp [evI]
  · exact absurd h Bool.false_ne_true

variable (X) in
/-- The check of `a⁺` or `ã` on the states: for every pair of states whose terms have an element, the one component that
fits `M`; and the other pairs have none. -/
def dirI (tm : ℕ → ℕ → ℕ) (Dt : Data) (o : ℕ) (op : Op) : Bool :=
  Op.one op && allF X.T.dims.length fun n => allF (X.T.dim (op.tgt n)) fun c => force n fun n => force c fun c =>
    force (op.spn X.T.e) fun e => force (op.tgt n) fun n' => force (X.T.J n' c) fun Jc => force (X.T.k n' c) fun kc =>
      force (tm n' c) fun tc => allF (X.T.dim n) fun p => force p fun p =>
        force (X.T.J n p) fun Jp => force (X.T.k n p) fun kp => force (tm n p) fun tp =>
          force (e + Jp + 2 * kc) fun s₁ => force (Jc + 2 * kp) fun s₂ =>
            ((((Dt o n).getD tc []).getD tp []).isEmpty || Tri e Jp Jc) &&
            if Nat.ble s₂ s₁ && Nat.beq ((s₁ - s₂) % 2) 0 && Nat.ble ((s₁ - s₂) / 2) e then
              force ((s₁ - s₂) / 2) fun t => forceZ (X.vN op t n c p) fun a => force (X.vD op t n c p) fun N =>
                force ((e + Jp - Jc) / 2) fun w => oneI (((Dt o n).getD tc []).getD tp []) e Jp w t kp kc a N
            else true

/-- **`a⁺` and `ã`, checked on the states, hold.** -/
theorem holds_dirI (hX : X.Good) {W : Wig} {Dt : Data} (hW : W.Rv = Dt.Rv) {o : ℕ} {op : Op}
    (h : X.dirI W.tm Dt o op = true) : X.Holds W o op := by
  intro F _ _ S t ht n c p
  have hn : n < X.T.dims.length := JShell.lt_len le_rfl p
  obtain ⟨ho, h0⟩ := Bool.and_eq_true_iff.1 h
  have h1 := allF_sound (allF_sound h0 ⟨n, hn⟩) c
  simp only [force_eq, forceZ_eq] at h1
  obtain ⟨h2, h3⟩ := Bool.and_eq_true_iff.1 (allF_sound h1 p)
  rw [inner_mat hX S ht n c p, ev_val hX ho ht n c p, weC, pW, hW, Data.Rv]
  by_cases hM : X.T.J (op.tgt n) c + 2 * (t + X.T.k n p) = op.spn X.T.e + X.T.J n p + 2 * X.T.k (op.tgt n) c
  · have e1 : (op.spn X.T.e + X.T.J n p + 2 * X.T.k (op.tgt n) c - (X.T.J (op.tgt n) c + 2 * X.T.k n p)) / 2 = t := by
      omega
    rw [e1, ite_eq_left (by
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]
      exact ⟨⟨by omega, by omega⟩, by omega⟩)] at h3
    rw [oneI_sound h3]
    push_cast
    ring
  · rw [(val_M hX ho ht n c p).resolve_right hM]
    rcases Bool.or_eq_true_iff.1 h2 with h4 | h4
    · rw [List.isEmpty_iff.1 h4]
      simp [evI]
    · have h5 := tri_iff.1 h4
      rw [cg, ite_eq_right (by omega)]
      simp [evI]

end Ctx

end TabOpsJ
