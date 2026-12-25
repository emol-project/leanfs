import LeanFS.TabOps

/-!
# The spin recoupling numbers of the chains (hexpr R19 (b), `chain_patterns.json`)

The table `tables/lf/chain_patterns.json` rearranges the one- and two-electron operators into chains over the shells
(docs/SHELL_ENGINE.md, section 6). Each case gives the spin recoupling numbers: the overlaps of coupling trees of
spins `½` with the source tree, in the Condon–Shortley convention. This file says what these numbers are and how the
kernel checks them.

* `ST` : a coupling tree of spins `½` over positions (doubled spins at the nodes); `Sh` : its shape.
* `ST.ten` : **its components** `T(w, q)`: the leaf `i` is `|½, ½ - (bit i of w)⟩`, a node couples its two subtrees
  by `RacahGeneral.cg` (Racah's formula) to the component `q = J - M`.
* `ov t s n` : **the overlap** `∑_w T_t(w, 0) T_s(w, 0)` over the `2ⁿ` leaf states (root spin `0`).
* `rootLabs` : every tree of a shape with the allowed spins at the nodes and spin `0` at the root.
* `tenV`, `ovV` : the same in the field, with a table of coefficients `cgT` (`TabOps.cgV`); `emb_ten`, `emb_ov` :
  **they are `Dᵐ` times the real numbers** (`m` the number of nodes) when the table passes `cgAll` and the nodes lie
  in its box (`okB`).
* `Case`, `caseOK`, **`case_sound`** : a case of the table; if the kernel's check passes, the trees listed are all the
  trees of the shape, and the overlap `x` of each with the source tree has `x |x|` equal to the listed number
  (`value_ssq` of the table).
-/

open TabCertQ TabLin TabOps

namespace TabChain

/-- The shape of a coupling tree over positions. -/
inductive Sh where
  | lf (i : ℕ) : Sh
  | nd (l r : Sh) : Sh

/-- A coupling tree of spins `½`: a leaf at a position, or two subtrees coupled to the doubled spin `k`. -/
inductive ST where
  | lf (i : ℕ) : ST
  | nd (l r : ST) (k : ℕ) : ST
  deriving DecidableEq

namespace ST

/-- The doubled spin of a tree. -/
def spn : ST → ℕ
  | lf _ => 1
  | nd _ _ k => k

/-- The number of nodes. -/
def nn : ST → ℕ
  | lf _ => 0
  | nd l r _ => l.nn + r.nn + 1

/-- The component of the leaf `i` in the state `w`: `bit i` of `w` (`0` for `m = ½`, `1` for `m = -½`). -/
def bit (w i : ℕ) : ℕ := if w.testBit i then 1 else 0

/-- **The components of a tree**: `T(w, q)` with `q = J - M`. -/
noncomputable def ten : ST → ℕ → ℕ → ℝ
  | lf i, w, q => if q = bit w i then 1 else 0
  | nd l r k, w, q => ∑ a : Fin (l.spn + 1), ∑ b : Fin (r.spn + 1),
      RacahGeneral.cg l.spn r.spn ((l.spn + r.spn - k) / 2) a b q * (l.ten w a * r.ten w b)

/-- The same in the field, with a table of coefficients. -/
def tenV (cgT : CgTab) : ST → ℕ → ℕ → V
  | lf i, w, q => if q = bit w i then OQ.lit 1 else V.z
  | nd l r k, w, q => sumV (l.spn + 1) fun a => sumV (r.spn + 1) fun b =>
      OQ.mul (cgV cgT l.spn r.spn ((l.spn + r.spn - k) / 2) a b q) (OQ.mul (tenV cgT l w a) (tenV cgT r w b))

/-- Every node lies in the box of the table: the arguments of its coefficients pass `inBox`. -/
def okB (N : ℕ) : ST → Bool
  | lf _ => true
  | nd l r k => okB N l && okB N r &&
      (allF (l.spn + 1) fun a => allF (r.spn + 1) fun b => allF (k + 1) fun q =>
        inBox N l.spn r.spn ((l.spn + r.spn - k) / 2) a b q)

/-- **`emb_ten`**: the field's components are `Dᵐ` times the real ones. -/
theorem emb_ten {cgT : CgTab} {D N : ℕ} (hc : cgAll cgT D N = true) :
    ∀ t : ST, okB N t = true → ∀ w q, q < t.spn + 1 →
      emb (dq (tenV cgT t w q)) = (((D : ℝ) ^ t.nn * t.ten w q : ℝ) : ℂ)
  | lf i, _, w, q, _ => by
    simp only [tenV, ten, nn, pow_zero, one_mul]
    split_ifs
    · rw [dq_lit]; simp
    · rw [dq_z]; simp
  | nd l r k, hok, w, q, hq => by
    simp only [okB, Bool.and_eq_true] at hok
    obtain ⟨⟨hl, hr⟩, hb⟩ := hok
    simp only [tenV, ten, nn, dq_sumV, map_sum, dq_mul, map_mul]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hbox : inBox N l.spn r.spn ((l.spn + r.spn - k) / 2) a b q = true :=
      allF_sound (allF_sound (allF_sound hb a) b) ⟨q, hq⟩
    rw [cg_emb (cgOK_of_all hc hbox), emb_ten hc l hl w a a.2, emb_ten hc r hr w b b.2]
    push_cast
    ring

/-- **The overlap** of two trees with root spin `0` over the states of `n` leaves. -/
noncomputable def ov (t s : ST) (n : ℕ) : ℝ := ∑ w : Fin (2 ^ n), t.ten w 0 * s.ten w 0

/-- The same in the field. -/
def ovV (cgT : CgTab) (t s : ST) (n : ℕ) : V :=
  sumV (2 ^ n) fun w => OQ.mul (tenV cgT t w 0) (tenV cgT s w 0)

/-- **`emb_ov`**: the field's overlap is `D^(m + m')` times the real one. -/
theorem emb_ov {cgT : CgTab} {D N : ℕ} (hc : cgAll cgT D N = true) {t s : ST} (ht : okB N t = true)
    (hs : okB N s = true) (n : ℕ) :
    emb (dq (ovV cgT t s n)) = (((D : ℝ) ^ (t.nn + s.nn) * ov t s n : ℝ) : ℂ) := by
  simp only [ovV, ov, dq_sumV, map_sum, dq_mul, map_mul]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [emb_ten hc t ht w 0 (Nat.succ_pos _), emb_ten hc s hs w 0 (Nat.succ_pos _)]
  push_cast
  ring

end ST

/-- All trees of a shape with the allowed doubled spins at the nodes (`|a - b| ≤ k ≤ a + b`, highest first). -/
def labs : Sh → List ST
  | .lf i => [.lf i]
  | .nd l r => (labs l).flatMap fun x => (labs r).flatMap fun y =>
      (List.range (min x.spn y.spn + 1)).map fun p => .nd x y (x.spn + y.spn - 2 * p)

/-- The trees of a shape with spin `0` at the root. -/
def rootLabs (s : Sh) : List ST := (labs s).filter fun t => t.spn == 0

/-- A case of the table: `n` positions, the shape, the source tree, and for every tree of the shape with root spin
`0` the overlap with the source tree as `c √(rad m)` times the scale, and its signed square `value_ssq`. -/
structure Case where
  n : ℕ
  sh : Sh
  src : ST
  es : List (ST × ℕ × ℤ × ℚ)

/-- The kernel's check of a case, with the table `cgT` (scale `D`, box `N`). -/
def caseOK (cgT : CgTab) (D N : ℕ) (c : Case) : Bool :=
  decide (rootLabs c.sh = c.es.map Prod.fst) && ST.okB N c.src &&
    c.es.all fun e => ST.okB N e.1 && decide (e.2.1 < 8) &&
      OQ.eq (ST.ovV cgT e.1 c.src c.n) (t e.2.1 e.2.2.1) &&
      decide ((e.2.2.1 * |e.2.2.1| * rad e.2.1 : ℚ) = e.2.2.2 * (D : ℚ) ^ (2 * (e.1.nn + c.src.nn)))

/-- **`case_sound`**: if a case passes the check, its trees are all the trees of the shape with root spin `0`, and the
overlap `x` of each with the source tree has `x |x|` equal to the listed number. -/
theorem case_sound {cgT : CgTab} {D N : ℕ} (hc : cgAll cgT D N = true) (hD : D ≠ 0) {c : Case}
    (h : caseOK cgT D N c = true) :
    rootLabs c.sh = c.es.map Prod.fst ∧
      ∀ e ∈ c.es, ST.ov e.1 c.src c.n * |ST.ov e.1 c.src c.n| = (e.2.2.2 : ℝ) := by
  simp only [caseOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hl, hs⟩, he⟩ := h
  refine ⟨hl, fun e he' => ?_⟩
  obtain ⟨⟨⟨ht, hm⟩, hv⟩, hq⟩ := he e he'
  have hv := dq_eq.1 hv
  have h1 := ST.emb_ov hc ht hs c.n
  rw [hv, emb_t hm] at h1
  have h2 := Complex.ofReal_injective h1
  set x := ST.ov e.1 c.src c.n
  set M := e.1.nn + c.src.nn
  set cc := e.2.2.1
  set r := rad e.2.1
  have hr : √(r : ℝ) * √(r : ℝ) = r := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hDM : (0 : ℝ) < (D : ℝ) ^ M := pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hD)) _
  have e1 : ((cc : ℝ) * √(r : ℝ)) * |(cc : ℝ) * √(r : ℝ)| = ((cc * |cc| * r : ℚ) : ℝ) := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    push_cast
    rw [show (cc : ℝ) * √(r : ℝ) * (|(cc : ℝ)| * √(r : ℝ)) = cc * |(cc : ℝ)| * (√(r : ℝ) * √(r : ℝ)) by ring, hr]
  have e2 : ((D : ℝ) ^ M * x) * |(D : ℝ) ^ M * x| = ((D : ℝ) ^ M) ^ 2 * (x * |x|) := by
    rw [abs_mul, abs_of_pos hDM]; ring
  rw [h2, e2, hq] at e1
  push_cast at e1
  have hD2 : ((D : ℝ) ^ M) ^ 2 ≠ 0 := pow_ne_zero _ hDM.ne'
  apply mul_left_cancel₀ hD2
  rw [e1, ← pow_mul, mul_comm M 2]
  ring

end TabChain
