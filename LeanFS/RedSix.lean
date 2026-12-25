import LeanFS.RadInt

/-!
# A table of 6j symbols for the kernel

In the checks of a shell the kernel needs the same recoupling factor many times (for `(9/2)ⁿ`, 12 500 different ones
250 000 times), and one factor costs it 12 ms. Here the factor is taken from a source `G`:
* `Six`, `Good` : a source of factors `recU ex ey k J_p J J_c`, and that its numbers are right; `good_U6K` : the direct computation.
* `Ent`, `tabG`, `chkT`, **`good_tab`** : a tree of entries, each checked once by the kernel.
* `loopG`, **`loopG_sound`** : the sum over the intermediate terms (`RI.loopR`) with a source.
-/

open Finset RacahGeneral
open RS (force force_eq)
open TabCertQ (BT)

namespace RI

/-- A source of the factors `recU ex ey k J_p J J_c`, as a function of `k`, `J_p`, `J`, `J_c`. -/
abbrev Six := ℕ → ℕ → ℕ → ℕ → (ℤ → ℕ → ℕ → Bool) → Bool

/-- The numbers of the source are right. -/
def Good (ex ey : ℕ) (G : Six) : Prop := ∀ {k Jp J Jc : ℕ} {f : ℤ → ℕ → ℕ → Bool}, G k Jp J Jc f = true →
  ∃ n d r, f n d r = true ∧ evI n d r = recU ex ey k Jp J Jc

theorem good_U6K (ex ey : ℕ) : Good ex ey (U6K ex ey) := fun h => U6K_sound h

/-- An entry: `k`, `J_p`, `J`, `J_c` and the number `(n / d) √r`. -/
abbrev Ent := (ℕ × ℕ × ℕ × ℕ) × I3

/-- The place of an entry in the tree. -/
def keyT (k Jp J Jc : ℕ) : ℕ := k / 2 + 16 * (Jp + 32 * (J + 32 * Jc))

/-- The source of a tree of entries; the entry found is compared with what is asked for. -/
def tabG (t : BT (List Ent)) : Six := fun k Jp J Jc f => force (keyT k Jp J Jc) fun i => match t.get i with
  | [((k', Jp', J', Jc'), (n, d, r))] =>
    (Nat.beq k' k && Nat.beq Jp' Jp && Nat.beq J' J && Nat.beq Jc' Jc) && f n d r
  | _ => false

/-- The check of an entry. -/
def chkE (ex ey : ℕ) : List Ent → Bool
  | [] => true
  | ((k, Jp, J, Jc), x) :: l => (U6K ex ey k Jp J Jc fun n d r => addK 0 0 1 n d r (finR [x])) && chkE ex ey l

/-- The check of a tree. -/
def chkT (ex ey : ℕ) : BT (List Ent) → Bool
  | .lf l => chkE ex ey l
  | .nd a b => chkT ex ey a && chkT ex ey b

lemma chkT_nd {ex ey : ℕ} {a b : BT (List Ent)} (ha : chkT ex ey a = true) (hb : chkT ex ey b = true) :
    chkT ex ey (.nd a b) = true := Bool.and_eq_true_iff.2 ⟨ha, hb⟩

lemma chkT_get {ex ey : ℕ} : ∀ {t : BT (List Ent)}, chkT ex ey t = true → ∀ i, chkE ex ey (t.get i) = true
  | .lf _, h, _ => h
  | .nd a b, h, i => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    rw [BT.get]
    split_ifs
    · exact chkT_get h1 _
    · exact chkT_get h2 _

/-- **A checked tree is a good source.** -/
theorem good_tab {ex ey : ℕ} {t : BT (List Ent)} (h : chkT ex ey t = true) : Good ex ey (tabG t) := by
  intro k Jp J Jc f hf
  have h1 := chkT_get h (keyT k Jp J Jc)
  rw [tabG, force_eq] at hf
  split at hf
  · rename_i k' Jp' J' Jc' n d r he
    obtain ⟨hk, hf'⟩ := Bool.and_eq_true_iff.1 hf
    simp only [Bool.and_eq_true] at hk
    obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩ := hk
    have e1 := Nat.eq_of_beq_eq_true e1
    have e2 := Nat.eq_of_beq_eq_true e2
    have e3 := Nat.eq_of_beq_eq_true e3
    have e4 := Nat.eq_of_beq_eq_true e4
    subst e1 e2 e3 e4
    rw [he] at h1
    obtain ⟨h2, -⟩ := Bool.and_eq_true_iff.1 h1
    obtain ⟨n', d', r', h3, h4⟩ := U6K_sound h2
    obtain ⟨r₀, N, D, hD, h5, h6⟩ := addK_sound h3 Nat.one_pos
    refine ⟨n, d, r, hf', ?_⟩
    have h7 := finR_sound h5 hD
    rw [ev_toT_one] at h7
    rw [← h7, h6, h4]
    simp [evI]
  · exact absurd hf Bool.false_ne_true

/-- The sum over the terms `J` between the two factors of `R_x (J) R_y (J) recU`, from the row of `x` and the rows of `y`;
the result goes to `fin`. The triangles of the elements that are not zero are checked. -/
def loopG (G : Six) (ex ey k Jp Jc jp : ℕ) (fin : ℕ → ℤ → ℕ → Bool) :
    List (ℕ × ℕ) → List (List I3) → List (List (List I3)) → ℕ → ℤ → ℕ → Bool
  | t :: Js, a :: l₁, b :: l₂, r₀, N, D => match a with
    | [] => loopG G ex ey k Jp Jc jp fin Js l₁ l₂ r₀ N D
    | [(n₁, d₁, r₁)] => match b.getD jp [] with
      | [] => loopG G ex ey k Jp Jc jp fin Js l₁ l₂ r₀ N D
      | [(n₂, d₂, r₂)] => force t.2 fun J => (Tri ex J Jc && Tri ey Jp J) && G k Jp J Jc fun n₃ d₃ r₃ =>
        mulK n₁ d₁ r₁ n₂ d₂ r₂ fun n d r => mulK n d r n₃ d₃ r₃ fun n d r =>
          addK r₀ N D n d r (loopG G ex ey k Jp Jc jp fin Js l₁ l₂)
      | _ => false
    | _ => false
  | _, _, _, r₀, N, D => fin r₀ N D

theorem loopG_sound {G : Six} {ex ey : ℕ} (hG : Good ex ey G) {k Jp Jc jp : ℕ} {fin : ℕ → ℤ → ℕ → Bool} : ∀ (Js : List (ℕ × ℕ)) (l₁ : List (List I3))
    (l₂ : List (List (List I3))) (r₀ : ℕ) (N : ℤ) (D : ℕ), loopG G ex ey k Jp Jc jp fin Js l₁ l₂ r₀ N D = true → 0 < D →
    (∀ r < Js.length, l₁.getD r [] = [] ∨ (l₂.getD r []).getD jp [] = [] ∨
      (Tri ex (Js.getD r (0, 0)).2 Jc = true ∧ Tri ey Jp (Js.getD r (0, 0)).2 = true)) ∧
    ∃ r₀' N' D', 0 < D' ∧ fin r₀' N' D' = true ∧ evI N' D' r₀' = evI N D r₀ + ∑ r ∈ range Js.length,
      RS.ev (toT (l₁.getD r [])) * RS.ev (toT ((l₂.getD r []).getD jp [])) *
        recU ex ey k Jp (Js.getD r (0, 0)).2 Jc := by
  intro Js
  induction Js with
  | nil =>
    intro l₁ l₂ r₀ N D h hD
    simp only [loopG] at h
    exact ⟨fun r hr => absurd hr (Nat.not_lt_zero r), r₀, N, D, hD, h, by simp⟩
  | cons t Js ih =>
    intro l₁ l₂ r₀ N D h hD
    match l₁, l₂ with
    | [], l₂ =>
      simp only [loopG] at h
      exact ⟨fun r _ => Or.inl (by simp), r₀, N, D, hD, h, by simp⟩
    | a :: l₁, [] =>
      simp only [loopG] at h
      exact ⟨fun r _ => Or.inr (Or.inl (by simp)), r₀, N, D, hD, h, by simp⟩
    | a :: l₁, b :: l₂ =>
      -- the step: the first term, and the rest from the state after it
      have step : ∀ (r₁ : ℕ) (N₁ : ℤ) (D₁ : ℕ), 0 < D₁ → loopG G ex ey k Jp Jc jp fin Js l₁ l₂ r₁ N₁ D₁ = true →
          evI N₁ D₁ r₁ = evI N D r₀ + RS.ev (toT a) * RS.ev (toT (b.getD jp [])) * recU ex ey k Jp t.2 Jc →
          (a = [] ∨ b.getD jp [] = [] ∨ (Tri ex t.2 Jc = true ∧ Tri ey Jp t.2 = true)) →
          (∀ r < (t :: Js).length, (a :: l₁).getD r [] = [] ∨ ((b :: l₂).getD r []).getD jp [] = [] ∨
            (Tri ex ((t :: Js).getD r (0, 0)).2 Jc = true ∧ Tri ey Jp ((t :: Js).getD r (0, 0)).2 = true)) ∧
          ∃ r₀' N' D', 0 < D' ∧ fin r₀' N' D' = true ∧ evI N' D' r₀' = evI N D r₀ + ∑ r ∈ range (t :: Js).length,
            RS.ev (toT ((a :: l₁).getD r [])) * RS.ev (toT (((b :: l₂).getD r []).getD jp [])) *
              recU ex ey k Jp ((t :: Js).getD r (0, 0)).2 Jc := by
        intro r₁ N₁ D₁ hD₁ h₁ e₁ t₁
        obtain ⟨h2, r₂, N₂, D₂, hD₂, hf, e₂⟩ := ih l₁ l₂ r₁ N₁ D₁ h₁ hD₁
        refine ⟨fun r hr => ?_, r₂, N₂, D₂, hD₂, hf, ?_⟩
        · cases r with
          | zero => simpa using t₁
          | succ r => simpa using h2 r (by simpa using hr)
        · rw [e₂, e₁, List.length_cons, Finset.sum_range_succ']
          simp only [List.getD_cons_succ, List.getD_cons_zero]
          ring
      unfold loopG at h
      split at h
      · exact step _ _ _ hD h (by simp) (Or.inl rfl)
      · rename_i n₁ d₁ r₁
        split at h
        · rename_i hb
          exact step _ _ _ hD h (by rw [hb]; simp) (Or.inr (Or.inl hb))
        · rename_i n₂ d₂ r₂ hb
          rw [force_eq] at h
          obtain ⟨ht, h⟩ := Bool.and_eq_true_iff.1 h
          obtain ⟨n₃, d₃, r₃, h, e3⟩ := hG h
          obtain ⟨n, d, r, h, e4⟩ := mulK_sound h
          obtain ⟨n', d', r', h, e5⟩ := mulK_sound h
          obtain ⟨r₂', N₂, D₂, hD₂, h, e6⟩ := addK_sound h hD
          refine step _ _ _ hD₂ h ?_ (Or.inr (Or.inr (Bool.and_eq_true_iff.1 ht)))
          rw [e6, e5, e4, e3, hb, ev_toT_one, ev_toT_one]
        · exact absurd h Bool.false_ne_true
      · exact absurd h Bool.false_ne_true

end RI
