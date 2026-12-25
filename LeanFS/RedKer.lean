import LeanFS.RedCar
import LeanFS.TabOpsJ6
import LeanFS.RedSix
import LeanFS.JPair

/-!
# The kernel's check of a table of cfp on its terms alone (relativistic stage, step 4c)

The data of a shell of spin `e/2`: the terms of every number of electrons, the reduced elements of `a⁺` and of `ã`, as
numbers `(n / d) √r` (`RadInt`); `G` is the source of 6j symbols (`RedSix`). The checks have sums over terms with 6j symbols only: no state, no projection.

* `Dat`, `Dat.tab` : the data, and the `RedTab` they mean.
* `Dat.triOK`, `tldOK`, `antiOK`, `carOK`, `numOK` : the checks, for one number of electrons each.
* **`Dat.red`** : they give `RedTab.Red`; so `Dat.cfp` : `CfpCar.Cfp`, the states exist in every Fock space.
* `Dat.st` : the states; **`Dat.acts_cr`**, **`Dat.acts_tl`** : `a⁺` and `ã` act on them with the
  reduced elements of the data.
* `Dat.Holds`, `Dat.cpOK`, **`Dat.holds_cp`** : the check of the reduced elements of a coupled product.
* **`Dat.elem`** : the matrix elements between the states, `⟨k t, J' m'|J m⟩ R`.
-/

open RacahGeneral RI
open RS (force force_eq)
open TabCertQ (allF allF_sound)
open TabOpsJ (Terms)
open scoped InnerProductSpace ComplexConjugate

namespace RedKer

/-- The reduced elements of an operator from a number of electrons: the rows are the terms after it. -/
abbrev Rows := List (List (List I3))

/-- An element. -/
def cell (T : Rows) (c p : ℕ) : List I3 := (T.getD c []).getD p []

/-- Its value. -/
noncomputable def val (T : Rows) (c p : ℕ) : ℝ := RS.ev (toT (cell T c p))

lemma val_nil {T : Rows} {c p : ℕ} (h : cell T c p = []) : val T c p = 0 := by rw [val, h, ev_toT_nil]

/-- The data of a shell. -/
structure Dat where
  /-- twice the spin -/
  e : ℕ
  /-- the terms of every number of electrons, the second number is `2J` -/
  L : Terms
  /-- the reduced elements of `a⁺` from `n` electrons -/
  C : ℕ → Rows
  /-- the reduced elements of `ã` to `n` electrons, from `n + 1` -/
  A : ℕ → Rows

/-! ### The sum over the terms between two factors -/

/-- The sum of the product formula over the list of terms `Js`. -/
noncomputable def S (ex ey k Jp Jc : ℕ) (Js : List (ℕ × ℕ)) (X Y : Rows) (jc jp : ℕ) : ℝ :=
  ∑ r : Fin Js.length, val X jc r * val Y r jp * recU ex ey k Jp (Js.getD r (0, 0)).2 Jc

/-- The loop of the kernel adds this sum to its accumulator. -/
lemma loop {G : Six} {ex ey : ℕ} (hG : Good ex ey G) {k Jp Jc jc jp : ℕ} {fin : ℕ → ℤ → ℕ → Bool} {Js : List (ℕ × ℕ)} {X Y : Rows} {r₀ : ℕ} {N : ℤ} {D : ℕ}
    (h : loopG G ex ey k Jp Jc jp fin Js (X.getD jc []) Y r₀ N D = true) (hD : 0 < D) :
    ∃ r₀' N' D', 0 < D' ∧ fin r₀' N' D' = true ∧ evI N' D' r₀' = evI N D r₀ + S ex ey k Jp Jc Js X Y jc jp := by
  obtain ⟨-, r, N', D', h1, h2, h3⟩ := loopG_sound hG _ _ _ _ _ _ h hD
  exact ⟨r, N', D', h1, h2, by rw [h3, S, Finset.sum_range]; rfl⟩

lemma ev0 : evI 0 1 0 = 0 := by simp [evI]

lemma evI_neg (N : ℤ) (D r : ℕ) : evI (-N) D r = -evI N D r := by simp [evI, neg_div]

/-- `∑ x_q y_q` over two rows. -/
def dotK (fin : ℕ → ℤ → ℕ → Bool) : List (List I3) → List (List I3) → ℕ → ℤ → ℕ → Bool
  | a :: l₁, b :: l₂, r₀, N, D => match a, b with
    | [(n₁, d₁, r₁)], [(n₂, d₂, r₂)] => mulK n₁ d₁ r₁ n₂ d₂ r₂ fun n d r => addK r₀ N D n d r (dotK fin l₁ l₂)
    | [], _ => dotK fin l₁ l₂ r₀ N D
    | _, [] => dotK fin l₁ l₂ r₀ N D
    | _, _ => false
  | _, _, r₀, N, D => fin r₀ N D

lemma dotK_sound {fin : ℕ → ℤ → ℕ → Bool} : ∀ (l₁ l₂ : List (List I3)) (r₀ : ℕ) (N : ℤ) (D : ℕ),
    dotK fin l₁ l₂ r₀ N D = true → 0 < D → ∀ m, l₁.length ≤ m → ∃ r₀' N' D', 0 < D' ∧ fin r₀' N' D' = true ∧
      evI N' D' r₀' = evI N D r₀ + ∑ q ∈ Finset.range m, RS.ev (toT (l₁.getD q [])) * RS.ev (toT (l₂.getD q [])) := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ r₀ N D h hD m _
    simp only [dotK] at h
    exact ⟨r₀, N, D, hD, h, by simp⟩
  | cons a l₁ ih =>
    intro l₂ r₀ N D h hD m hm
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp at hm; omega⟩
    match l₂ with
    | [] =>
      simp only [dotK] at h
      exact ⟨r₀, N, D, hD, h, by simp⟩
    | b :: l₂ =>
      have step : ∀ (r₁ : ℕ) (N₁ : ℤ) (D₁ : ℕ), 0 < D₁ → dotK fin l₁ l₂ r₁ N₁ D₁ = true →
          evI N₁ D₁ r₁ = evI N D r₀ + RS.ev (toT a) * RS.ev (toT b) → ∃ r₀' N' D', 0 < D' ∧ fin r₀' N' D' = true ∧
          evI N' D' r₀' = evI N D r₀ + ∑ q ∈ Finset.range (m + 1),
            RS.ev (toT ((a :: l₁).getD q [])) * RS.ev (toT ((b :: l₂).getD q [])) := by
        intro r₁ N₁ D₁ hD₁ h₁ e₁
        obtain ⟨r₂, N₂, D₂, hD₂, hf, e₂⟩ := ih l₂ r₁ N₁ D₁ h₁ hD₁ m (by simpa using hm)
        refine ⟨r₂, N₂, D₂, hD₂, hf, ?_⟩
        rw [e₂, e₁, Finset.sum_range_succ']
        simp only [List.getD_cons_succ, List.getD_cons_zero]
        ring
      unfold dotK at h
      split at h
      · rename_i n₁ d₁ r₁ n₂ d₂ r₂
        obtain ⟨n, d, r, h, e4⟩ := mulK_sound h
        obtain ⟨r₂', N₂, D₂, hD₂, h, e6⟩ := addK_sound h hD
        exact step _ _ _ hD₂ h (by rw [e6, e4, ev_toT_one, ev_toT_one])
      · exact step _ _ _ hD h (by simp)
      · exact step _ _ _ hD h (by simp)
      · exact absurd h Bool.false_ne_true

/-! ### The checks -/

namespace Dat

variable (T : Dat)

/-- The meaning of the data. -/
noncomputable def tab : RedTab where
  e := T.e
  ι n := Fin (T.L.nt n)
  J n j := T.L.jt n j
  R n c p := val (T.C n) c p

/-- The elements of `a⁺` belong to triangles. -/
def triOK (n : ℕ) : Bool := allF (T.L.nt (n + 1)) fun c => allF (T.L.nt n) fun p =>
  (cell (T.C n) c p).isEmpty || Tri T.e (T.L.jt n p) (T.L.jt (n + 1) c)

/-- The elements of `ã` are those of `a⁺` with the factor of `tld`. -/
def tldOK (n : ℕ) : Bool := allF (T.L.nt n) fun q => allF (T.L.nt (n + 1)) fun p =>
  force (T.L.jt n q) fun Jq => force (T.L.jt (n + 1) p) fun Jp => match cell (T.C n) p q with
    | [] => (cell (T.A n) q p).isEmpty
    | [(n₁, d₁, r₁)] => mulK n₁ d₁ r₁ (SixJFast.sgn (T.e + (T.e + Jp - Jq) / 2) 1) (Jq + 1) ((Jp + 1) * (Jq + 1)) fun m d r =>
        addK 0 0 1 m d r (finR (cell (T.A n) q p))
    | _ => false

/-- `{a⁺, a⁺} = 0` in reduced form, from `n` electrons. -/
def antiOK (G : Six) (n : ℕ) : Bool := allF (T.L.nt (n + 2)) fun c => allF (T.L.nt n) fun p => force c fun c => force p fun p =>
  force (T.L.jt (n + 2) c) fun Jc => force (T.L.jt n p) fun Jp => force T.e fun e => allF (e + e + 1) fun π => force π fun π =>
    !(Tri e e π && Nat.beq (((e + e - π) / 2) % 2) 0 && Tri π Jp Jc) ||
      loopG G e e π Jp Jc p (finR []) (T.L.getD (n + 1) []) ((T.C (n + 1)).getD c []) (T.C n) 0 0 1

/-- The terms below. -/
def low : ℕ → List (ℕ × ℕ)
  | 0 => []
  | n + 1 => T.L.getD n []

/-- `a⁺_u a_v + a_v a⁺_u = δ` in reduced form, on `n` electrons. -/
def carOK (G : Six) (n : ℕ) : Bool := allF (T.L.nt n) fun c => allF (T.L.nt n) fun p => force c fun c => force p fun p =>
  force (T.L.jt n c) fun Jc => force (T.L.jt n p) fun Jp => force T.e fun e => allF (e + e + 1) fun π => force π fun π =>
    !(Tri e e π && Tri π Jp Jc) ||
      loopG G e e π Jp Jc p (fun r N D => loopG G e e π Jp Jc p
        (finR (if Nat.beq π 0 && Nat.beq c p then [(1, 1, e + 1)] else []))
        (T.L.getD (n + 1) []) ((T.A n).getD c []) (T.C n) r (if Nat.beq (((e + e - π) / 2) % 2) 0 then N else -N) D)
        (T.low n) ((T.C (n - 1)).getD c []) (T.A (n - 1)) 0 0 1

/-- The number of electrons. -/
def numOK (n : ℕ) : Bool := allF (T.L.nt (n + 1)) fun c => allF (T.L.nt (n + 1)) fun c' =>
  !(Nat.beq (T.L.jt (n + 1) c) (T.L.jt (n + 1) c')) ||
    (Nat.ble ((T.C n).getD c []).length (T.L.nt n) &&
      dotK (finR (if Nat.beq c c' then [(((n + 1 : ℕ) : ℤ), 1, 1)] else [])) ((T.C n).getD c []) ((T.C n).getD c' []) 0 0 1)

/-- All checks; `N` is the last number of electrons. -/
structure OK (G : Six) (N : ℕ) : Prop where
  good : Good T.e T.e G
  len : T.L.length = N + 1
  vac : T.L.getD 0 [] = [(0, 0)]
  tri : ∀ n < N, T.triOK n = true
  tld : ∀ n < N, T.tldOK n = true
  anti : ∀ n, n + 1 < N → T.antiOK G n = true
  car : ∀ n ≤ N, T.carOK G n = true
  num : ∀ n < N, T.numOK n = true

variable {T}

/-- The checks as the kernel runs them: one loop over the numbers of electrons for each relation. -/
theorem OK.of {G : Six} {N : ℕ} (hG : Good T.e T.e G) (hl : (Nat.beq T.L.length (N + 1) && Nat.beq (T.L.nt 0) 1 && Nat.beq (T.L.jt 0 0) 0 && Nat.beq
    ((T.L.getD 0 []).getD 0 (0, 0)).1 0) = true) (ht : allF N (fun n => T.triOK n) = true)
    (hd : allF N (fun n => T.tldOK n) = true) (ha : allF (N - 1) (fun n => T.antiOK G n) = true)
    (hc : allF (N + 1) (fun n => T.carOK G n) = true) (hn : allF N (fun n => T.numOK n) = true) : T.OK G N := by
  simp only [Bool.and_eq_true] at hl
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hl
  refine ⟨hG, Nat.eq_of_beq_eq_true h1, ?_, fun n h => allF_sound ht ⟨n, h⟩, fun n h => allF_sound hd ⟨n, h⟩,
    fun n h => allF_sound ha ⟨n, by omega⟩, fun n h => allF_sound hc ⟨n, by omega⟩, fun n h => allF_sound hn ⟨n, h⟩⟩
  have h2 := Nat.eq_of_beq_eq_true h2
  have h3 := Nat.eq_of_beq_eq_true h3
  have h4 := Nat.eq_of_beq_eq_true h4
  simp only [Terms.nt, Terms.jt] at h2 h3
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 h2
  rw [hx] at h3 h4 ⊢
  exact congrArg (fun z => [z]) (Prod.ext h4 h3)

lemma nt_zero {G : Six} {N n : ℕ} (h : T.OK G N) (hn : N < n) : T.L.nt n = 0 := by
  rw [Terms.nt, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [h.len]; omega)]; rfl

lemma lt_of_fin {G : Six} {N n : ℕ} (h : T.OK G N) (c : Fin (T.L.nt n)) : n ≤ N := by
  by_contra h'
  have := nt_zero h (not_le.1 h')
  exact absurd c.2 (by omega)

lemma tri_sound {G : Six} {N n : ℕ} (h : T.OK G N) (c : Fin (T.L.nt (n + 1))) (p : Fin (T.L.nt n)) (hr : val (T.C n) c p ≠ 0) :
    Tri T.e (T.L.jt n p) (T.L.jt (n + 1) c) = true := by
  have h1 := allF_sound (allF_sound (h.tri n (by have := lt_of_fin h c; omega)) c) p
  refine (Bool.or_eq_true_iff.1 h1).resolve_left fun h2 => hr (val_nil (List.isEmpty_iff.1 h2))

lemma tld_sound {G : Six} {N n : ℕ} (h : T.OK G N) (q : Fin (T.L.nt n)) (p : Fin (T.L.nt (n + 1))) :
    val (T.A n) q p = tld T.e (T.L.jt n q) (T.L.jt (n + 1) p) (val (T.C n) p q) := by
  have h1 := allF_sound (allF_sound (h.tld n (by have := lt_of_fin h p; omega)) q) p
  simp only [force_eq] at h1
  split at h1
  · rename_i hc
    rw [val_nil hc, val_nil (List.isEmpty_iff.1 h1), RacahGeneral.tld, mul_zero]
  · rename_i n₁ d₁ r₁ hc
    obtain ⟨n', d, r, h2, e1⟩ := mulK_sound h1
    obtain ⟨r₀, N', D, hD, h3, e2⟩ := addK_sound h2 Nat.one_pos
    have e3 := finR_sound h3 hD
    have e4 : val (T.A n) q p = evI n' d r := by rw [val, ← e3, e2, ev0, zero_add]
    rw [e4, e1, val, hc, ev_toT_one, RacahGeneral.tld]
    have hq : (0 : ℝ) < (T.L.jt n q : ℝ) + 1 := by positivity
    have hs : evI (SixJFast.sgn (T.e + (T.e + T.L.jt (n + 1) p - T.L.jt n q) / 2) 1) (T.L.jt n q + 1)
        ((T.L.jt (n + 1) p + 1) * (T.L.jt n q + 1)) =
        (-1) ^ T.e * (-1) ^ ((T.e + T.L.jt (n + 1) p - T.L.jt n q) / 2) *
          (√((T.L.jt (n + 1) p : ℝ) + 1) / √((T.L.jt n q : ℝ) + 1)) := by
      rw [evI, SixJFast.sgn_eq, pow_add]
      push_cast
      rw [Real.sqrt_mul (by positivity)]
      have h5 := Real.mul_self_sqrt hq.le
      have h6 : √((T.L.jt n q : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.2 hq).ne'
      field_simp
      rw [Real.sq_sqrt hq.le]
    rw [hs]
    ring
  · exact absurd h1 Bool.false_ne_true

lemma S_eq {ex ey k Jp Jc n : ℕ} {X Y : Rows} {jc jp : ℕ} : S ex ey k Jp Jc (T.L.getD n []) X Y jc jp =
    ∑ q : Fin (T.L.nt n), val X jc q * val Y q jp * recU ex ey k Jp (T.L.jt n q) Jc := rfl

lemma S_low {ex ey k Jp Jc n : ℕ} {X Y : Rows} {jc jp : ℕ} : S ex ey k Jp Jc (T.low (n + 1)) X Y jc jp =
    ∑ q : Fin (T.L.nt n), val X jc q * val Y q jp * recU ex ey k Jp (T.L.jt n q) Jc := rfl

/-- What the kernel has checked: the relation times the sign. -/
lemma relation {G : Six} {N n : ℕ} (h : T.OK G N) (c p : Fin (T.L.nt n)) (π : ℕ) (hπ : Tri T.e T.e π = true)
    (ht : Tri π (T.L.jt n p) (T.L.jt n c) = true) :
    (-1) ^ ((T.e + T.e - π) / 2) * S T.e T.e π (T.L.jt n p) (T.L.jt n c) (T.low n) (T.C (n - 1)) (T.A (n - 1)) c p +
      S T.e T.e π (T.L.jt n p) (T.L.jt n c) (T.L.getD (n + 1) []) (T.A n) (T.C n) c p =
      if π = 0 ∧ p = c then √((T.e : ℝ) + 1) else 0 := by
  have h1 := allF_sound (allF_sound (h.car n (lt_of_fin h c)) c) p
  simp only [force_eq] at h1
  have h2 := allF_sound h1 ⟨π, Nat.lt_succ_of_le (tri_iff.1 hπ).1⟩
  simp only [hπ, ht, Bool.and_self, Bool.not_true, Bool.false_or] at h2
  obtain ⟨r, N', D, hD, h3, h4⟩ := loop h.good h2 Nat.one_pos
  obtain ⟨r', N'', D', hD', h5, h6⟩ := loop h.good h3 hD
  rw [finR_sound h5 hD'] at h6
  have e1 : evI (if Nat.beq (((T.e + T.e - π) / 2) % 2) 0 then N' else -N') D r =
      (-1) ^ ((T.e + T.e - π) / 2) * evI N' D r := by
    split_ifs with hs
    · rw [(Nat.even_iff.2 (Nat.eq_of_beq_eq_true hs)).neg_one_pow, one_mul]
    · have : ((T.e + T.e - π) / 2) % 2 = 1 := by rw [Nat.beq_eq] at hs; omega
      rw [evI_neg, (Nat.odd_iff.2 this).neg_one_pow]; ring
  rw [e1, h4, ev0, zero_add] at h6
  rw [← h6]
  by_cases h0 : π = 0 ∧ p = c
  · obtain ⟨rfl, rfl⟩ := h0
    simp [ev_toT_one, evI]
  · rw [ite_eq_right h0]
    have hb : (Nat.beq π 0 && Nat.beq (c : ℕ) p) = false := by
      rw [Bool.eq_false_iff]
      intro hb
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 hb
      exact h0 ⟨Nat.eq_of_beq_eq_true ha, (Fin.ext (Nat.eq_of_beq_eq_true hb)).symm⟩
    simp [hb]

/-- The relation `{a⁺, a} = 1` for a pair of terms, from its check. -/
lemma car_level {G : Six} {N n : ℕ} (h : T.OK G N) (c p : Fin (T.L.nt n)) (π : ℕ) (hπ : Tri T.e T.e π = true) :
    (if Tri π (T.L.jt n p) (T.L.jt n c) = true then
      S T.e T.e π (T.L.jt n p) (T.L.jt n c) (T.low n) (T.C (n - 1)) (T.A (n - 1)) c p else 0) +
    (-1) ^ ((T.e + T.e - π) / 2) * (if Tri π (T.L.jt n p) (T.L.jt n c) = true then
      S T.e T.e π (T.L.jt n p) (T.L.jt n c) (T.L.getD (n + 1) []) (T.A n) (T.C n) c p else 0) =
      if π = 0 ∧ p = c then (-1) ^ T.e * √((T.e : ℝ) + 1) else 0 := by
  split_ifs with ht h0 h0
  · obtain ⟨rfl, rfl⟩ := h0
    have hx := relation h p p 0 hπ ht
    rw [ite_eq_left ⟨rfl, rfl⟩, show (T.e + T.e - 0) / 2 = T.e by omega] at hx
    rw [show (T.e + T.e - 0) / 2 = T.e by omega]
    have hs : ((-1 : ℝ) ^ T.e) * (-1) ^ T.e = 1 := by rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    linear_combination (-1) ^ T.e * hx - S T.e T.e 0 (T.L.jt n p) (T.L.jt n p) (T.low n) (T.C (n - 1)) (T.A (n - 1)) p p * hs
  · have hx := relation h c p π hπ ht
    rw [ite_eq_right h0] at hx
    have hs : ((-1 : ℝ) ^ ((T.e + T.e - π) / 2)) * (-1) ^ ((T.e + T.e - π) / 2) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    linear_combination (-1) ^ ((T.e + T.e - π) / 2) * hx -
      S T.e T.e π (T.L.jt n p) (T.L.jt n c) (T.low n) (T.C (n - 1)) (T.A (n - 1)) c p * hs
  · obtain ⟨rfl, rfl⟩ := h0
    exact absurd (tri_iff.2 ⟨by omega, by omega, by omega, by omega⟩) ht
  · simp

/-- **The checks give the relations of creation operators in reduced form.** -/
theorem red {G : Six} {N : ℕ} (h : T.OK G N) : T.tab.Red where
  tri := fun n (c : Fin (T.L.nt (n + 1))) (p : Fin (T.L.nt n)) hr => tri_sound h c p hr
  anti := fun n (c : Fin (T.L.nt (n + 2))) (p : Fin (T.L.nt n)) π hπ hev => by
    change redMul T.e T.e π (T.L.jt n p) (T.L.jt (n + 2) c) (fun q : Fin (T.L.nt (n + 1)) => T.L.jt (n + 1) q)
      (fun q => val (T.C (n + 1)) c q) (fun q => val (T.C n) q p) = 0
    rw [redMul]
    split_ifs with ht
    · have h1 := allF_sound (allF_sound (h.anti n (by have := lt_of_fin h c; omega)) c) p
      simp only [force_eq] at h1
      have hle : π < T.e + T.e + 1 := Nat.lt_succ_of_le (tri_iff.1 hπ).1
      have h2 := allF_sound h1 ⟨π, hle⟩
      have hb : (Tri T.e T.e π && Nat.beq (((T.e + T.e - π) / 2) % 2) 0 && Tri π (T.L.jt n p) (T.L.jt (n + 2) c)) = true := by
        rw [show Tri T.e T.e π = true from hπ, ht, show Nat.beq (((T.e + T.e - π) / 2) % 2) 0 = true by
          rw [show ((T.e + T.e - π) / 2) % 2 = 0 from hev]; rfl]; rfl
      simp only [hb, Bool.not_true, Bool.false_or] at h2
      obtain ⟨r, N', D, hD, h3, h4⟩ := loop h.good h2 Nat.one_pos
      rw [finR_sound h3 hD, ev0, zero_add, ev_toT_nil] at h4
      exact h4.symm
    · rfl
  zero := fun (c : Fin (T.L.nt 0)) (p : Fin (T.L.nt 0)) π hπ => by
    have e1 := car_level h c p π hπ
    have e2 : S T.e T.e π (T.L.jt 0 p) (T.L.jt 0 c) (T.low 0) (T.C (0 - 1)) (T.A (0 - 1)) c p = 0 := Fin.sum_univ_zero _
    rw [e2, ite_self, zero_add] at e1
    refine Eq.trans ?_ e1
    congr 1
    change redMul T.e T.e π (T.L.jt 0 p) (T.L.jt 0 c) (fun q : Fin (T.L.nt 1) => T.L.jt 1 q)
      (fun s => RacahGeneral.tld T.e (T.L.jt 0 c) (T.L.jt 1 s) (val (T.C 0) s c)) (fun s => val (T.C 0) s p) = _
    simp only [← fun s => tld_sound h c s]
    rfl
  car := fun n (c : Fin (T.L.nt (n + 1))) (p : Fin (T.L.nt (n + 1))) π hπ => by
    refine Eq.trans ?_ (car_level h c p π hπ)
    change redMul T.e T.e π (T.L.jt (n + 1) p) (T.L.jt (n + 1) c) (fun q : Fin (T.L.nt n) => T.L.jt n q) (fun q => val (T.C n) c q)
      (fun q => RacahGeneral.tld T.e (T.L.jt n q) (T.L.jt (n + 1) p) (val (T.C n) p q)) + (-1) ^ ((T.e + T.e - π) / 2) *
      redMul T.e T.e π (T.L.jt (n + 1) p) (T.L.jt (n + 1) c) (fun q : Fin (T.L.nt (n + 2)) => T.L.jt (n + 2) q)
      (fun s => RacahGeneral.tld T.e (T.L.jt (n + 1) c) (T.L.jt (n + 2) s) (val (T.C (n + 1)) s c)) (fun s => val (T.C (n + 1)) s p) = _
    simp only [← tld_sound h]
    rfl
  num := fun n (c : Fin (T.L.nt (n + 1))) (c' : Fin (T.L.nt (n + 1))) hJ => by
    have h1 := allF_sound (allF_sound (h.num n (by have := lt_of_fin h c; omega)) c) c'
    have hJ' : T.L.jt (n + 1) c = T.L.jt (n + 1) c' := hJ
    rw [show Nat.beq (T.L.jt (n + 1) c) (T.L.jt (n + 1) c') = true by rw [hJ']; exact Nat.beq_refl _, Bool.not_true, Bool.false_or] at h1
    obtain ⟨h0, h1⟩ := Bool.and_eq_true_iff.1 h1
    obtain ⟨r, N', D, hD, h3, h4⟩ := dotK_sound _ _ _ _ _ h1 Nat.one_pos _ (Nat.le_of_ble_eq_true h0)
    rw [finR_sound h3 hD, ev0, zero_add, Finset.sum_range] at h4
    change ∑ q : Fin (T.L.nt n), val (T.C n) c q * val (T.C n) c' q = _
    refine (Eq.trans h4.symm ?_ : _)
    by_cases hc : c = c'
    · subst hc
      rw [ite_eq_left (Nat.beq_refl _), ev_toT_one]
      refine Eq.trans ?_ (ite_eq_left rfl).symm
      simp [evI]
    · rw [ite_eq_right fun h => hc (Fin.ext (Nat.eq_of_beq_eq_true h)), ev_toT_nil]
      exact (ite_eq_right hc).symm

/-! ### The states and the operators -/

section Fock

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] (Φ : CfpCar.Fock F (Fin (T.e + 1)))

variable (T) in
/-- **The states**: the term `j` of `n` electrons, `m = J - M`. -/
noncomputable def st (n : ℕ) (j : Fin (T.L.nt n)) (m : ℕ) : F :=
  if h : m < T.L.jt n j + 1 then CfpCar.Ψ (κ := T.tab.κ) Φ T.tab.A n ⟨j, ⟨m, h⟩⟩ else 0

lemma st_fin {n : ℕ} (j : Fin (T.L.nt n)) (m : Fin (T.L.jt n j + 1)) :
    T.st Φ n j m = CfpCar.Ψ (κ := T.tab.κ) Φ T.tab.A n ⟨j, m⟩ := dite_eq_left m.2

/-- **`a⁺` acts on the states with the reduced elements of the data.** -/
theorem acts_cr {G : Six} {N : ℕ} (h : T.OK G N) (n : ℕ) : Acts T.e (JPair.cr Φ) (fun j : Fin (T.L.nt n) => T.L.jt n j) (T.st Φ n)
    (fun j : Fin (T.L.nt (n + 1)) => T.L.jt (n + 1) j) (T.st Φ (n + 1)) (fun c p => val (T.C n) c p) := by
  refine ⟨fun c p hr => tri_sound h c p hr, fun t ht p m hm => ?_⟩
  have e1 := CfpCar.create (S := Φ) (RedTab.cfp (red h)) n ⟨t, Nat.lt_succ_of_le ht⟩
    (⟨p, ⟨m, Nat.lt_succ_of_le hm⟩⟩ : T.tab.κ n)
  rw [show JPair.cr Φ t = Φ.cr ⟨t, Nat.lt_succ_of_le ht⟩ from dite_eq_left _,
    show T.st Φ n p m = _ from dite_eq_left (Nat.lt_succ_of_le hm)]
  refine e1.trans ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun m' _ => ?_
  rw [show T.st Φ (n + 1) c m' = _ from st_fin Φ c m']
  rfl

/-- **`ã` acts on the states with the reduced elements of the data.** -/
theorem acts_tl {G : Six} {N : ℕ} (h : T.OK G N) (n : ℕ) : Acts T.e (JPair.tl Φ) (fun j : Fin (T.L.nt (n + 1)) => T.L.jt (n + 1) j)
    (T.st Φ (n + 1)) (fun j : Fin (T.L.nt n) => T.L.jt n j) (T.st Φ n) (fun c p => val (T.A n) c p) := by
  refine ⟨fun c p hr => ?_, fun t ht p m hm => ?_⟩
  · have hr : val (T.A n) c p ≠ 0 := hr
    rw [tld_sound h] at hr
    exact tri_rot (tri_sound h p c (tld_ne hr))
  have e1 := CfpCar.annih (S := Φ) (RedTab.cfp (red h)) n ⟨T.e - t, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩
    (⟨p, ⟨m, Nat.lt_succ_of_le hm⟩⟩ : T.tab.κ (n + 1))
  rw [JPair.tl, LinearMap.smul_apply, show T.st Φ (n + 1) p m = _ from dite_eq_left (Nat.lt_succ_of_le hm)]
  refine (congrArg (fun x => (-1 : ℂ) ^ t • x) e1).trans ?_
  rw [Fintype.sum_sigma, Finset.smul_sum]
  refine Finset.sum_congr rfl fun (c : Fin (T.L.nt n)) _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun m' _ => ?_
  rw [show T.st Φ n c m' = _ from st_fin Φ c m', smul_smul]
  change _ = (we T.e (T.L.jt (n + 1) p) (T.L.jt n c) t m m' (val (T.A n) c p) : ℂ) • _
  rw [tld_sound h c p, ← we_tld (tri_sound h p c) ht (Nat.lt_succ_iff.1 m'.2) hm]
  congr 1
  change _ * conj ((we T.e (T.L.jt n c) (T.L.jt (n + 1) p) (T.e - t) m' m (val (T.C n) p c) : ℝ) : ℂ) = _
  rw [Complex.conj_ofReal]
  push_cast
  ring

/-- `ã` on no electron. -/
theorem acts_tl_vac {R : Rows} (hR : R = []) : Acts T.e (JPair.tl Φ)
    (fun j : Fin (T.L.nt 0) => T.L.jt 0 j) (T.st Φ 0) (fun j : Fin (T.L.nt 0) => T.L.jt 0 j) (T.st Φ 0)
    (fun c p => val R c p) := by
  have h0 : ∀ c p, val R c p = 0 := fun c p => val_nil (by simp [cell, hR])
  refine ⟨fun c p hr => absurd (h0 c p) hr, fun t ht p m hm => ?_⟩
  rw [show T.st Φ 0 p m = Φ.vac from dite_eq_left (Nat.lt_succ_of_le hm), JPair.tl_vac]
  symm
  exact Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun m' _ => by simp [h0, we]

/-! ### Products -/

/-- The check of the reduced elements `Z` of a coupled product, from those of its factors; `Lp`, `Lq`, `Lc` : the terms
before, between and after. -/
def mulOK (G : Six) (kx ky π : ℕ) (Lp Lq Lc : List (ℕ × ℕ)) (X Y Z : Rows) : Bool :=
  force kx fun kx => force ky fun ky => force π fun π => allF Lc.length fun c => allF Lp.length fun p =>
    force c fun c => force p fun p => force (Lc.getD c (0, 0)).2 fun Jc => force (Lp.getD p (0, 0)).2 fun Jp =>
      if Tri π Jp Jc then loopG G kx ky π Jp Jc p (finR (cell Z c p)) Lq (X.getD c []) Y 0 0 1 else (cell Z c p).isEmpty

/-- **The check of a product.** -/
theorem acts_mul {G : Six} {kx ky π n nq n' : ℕ} {X Y : ℕ → F →ₗ[ℂ] F} {Rx Ry Rz : Rows}
    (hx : Acts kx X (fun j : Fin (T.L.nt nq) => T.L.jt nq j) (T.st Φ nq) (fun j : Fin (T.L.nt n') => T.L.jt n' j) (T.st Φ n')
      (fun c p => val Rx c p))
    (hy : Acts ky Y (fun j : Fin (T.L.nt n) => T.L.jt n j) (T.st Φ n) (fun j : Fin (T.L.nt nq) => T.L.jt nq j) (T.st Φ nq)
      (fun c p => val Ry c p)) (hπ : Tri kx ky π = true)
    (hG : Good kx ky G) (h : mulOK G kx ky π (T.L.getD n []) (T.L.getD nq []) (T.L.getD n' []) Rx Ry Rz = true) :
    Acts π (cpl kx ky π X Y) (fun j : Fin (T.L.nt n) => T.L.jt n j) (T.st Φ n) (fun j : Fin (T.L.nt n') => T.L.jt n' j)
      (T.st Φ n') (fun c p => val Rz c p) := by
  have e : (fun (c : Fin (T.L.nt n')) (p : Fin (T.L.nt n)) => val Rz c p) = fun (c : Fin (T.L.nt n')) (i : Fin (T.L.nt n)) => redMul kx ky π (T.L.jt n i) (T.L.jt n' c)
      (fun j : Fin (T.L.nt nq) => T.L.jt nq j) (fun q => val Rx c q) (fun r => val Ry r i) := by
    funext c p
    simp only [mulOK, force_eq] at h
    have h1 := allF_sound (allF_sound h c) p
    rw [redMul]
    by_cases ht : Tri π (T.L.jt n p) (T.L.jt n' c) = true
    · rw [ite_eq_left ht]
      rw [ite_eq_left (show Tri π ((T.L.getD n []).getD p (0, 0)).2 ((T.L.getD n' []).getD c (0, 0)).2 = true from ht)] at h1
      obtain ⟨r, N', D, hD, h3, h4⟩ := loop hG h1 Nat.one_pos
      rw [finR_sound h3 hD, ev0, zero_add] at h4
      exact h4
    · rw [ite_eq_right ht]
      rw [ite_eq_right (show ¬ Tri π ((T.L.getD n []).getD p (0, 0)).2 ((T.L.getD n' []).getD c (0, 0)).2 = true from ht)] at h1
      exact val_nil (List.isEmpty_iff.1 h1)
  rw [e]
  exact hx.comp hy hπ

/-! ### The operators of a table -/

open TabOpsJ (Op)

/-- The components of an operator. -/
noncomputable def opF : Op → ℕ → F →ₗ[ℂ] F
  | .I, _ => LinearMap.id
  | .C, t => JPair.cr Φ t
  | .A, t => JPair.tl Φ t
  | .cp x y k, t => cpl (x.spn T.e) (y.spn T.e) k (opF x) (opF y) t

/-- **The meaning of a table**: `R n` has the reduced elements of the operator from `n` electrons. -/
def Holds (o : Op) (R : ℕ → Rows) : Prop := ∀ n, Acts (o.spn T.e) (opF Φ o) (fun j : Fin (T.L.nt n) => T.L.jt n j) (T.st Φ n)
  (fun j : Fin (T.L.nt (o.tgt n)) => T.L.jt (o.tgt n) j) (T.st Φ (o.tgt n)) (fun c p => val (R n) c p)

theorem holds_C {G : Six} {N : ℕ} (h : T.OK G N) : Holds Φ .C T.C := acts_cr Φ h

/-- The data of `ã`, by the number of electrons before it. -/
def At (A : ℕ → Rows) : ℕ → Rows
  | 0 => []
  | n + 1 => A n

theorem holds_A {G : Six} {N : ℕ} (h : T.OK G N) : Holds Φ .A (At T.A)
  | 0 => acts_tl_vac Φ rfl
  | n + 1 => acts_tl Φ h n

/-- The check of a product for every number of electrons. -/
def cpOK (G : Six) (T : Dat) (N : ℕ) (x y : Op) (k : ℕ) (X Y Z : ℕ → Rows) : Bool := Tri (x.spn T.e) (y.spn T.e) k && allF (N + 1) fun n =>
  force n fun n => force (y.tgt n) fun nq => force (x.tgt nq) fun n' =>
    mulOK G (x.spn T.e) (y.spn T.e) k (T.L.getD n []) (T.L.getD nq []) (T.L.getD n' []) (X nq) (Y n) (Z n)

/-- **A product holds when its factors hold and the check passes.** -/
theorem holds_cp {G G' : Six} {N : ℕ} (hT : T.OK G N) {x y : Op} {k : ℕ} {X Y Z : ℕ → Rows} (hx : Holds Φ x X) (hy : Holds Φ y Y)
    (hG : Good (x.spn T.e) (y.spn T.e) G') (h : cpOK G' T N x y k X Y Z = true) : Holds Φ (.cp x y k) Z := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
  intro n
  by_cases hn : n < N + 1
  · have h3 := allF_sound h2 ⟨n, hn⟩
    simp only [force_eq] at h3
    exact acts_mul Φ (hx (y.tgt n)) (hy n) h1 hG h3
  · have h0 := nt_zero hT (by omega : N < n)
    exact ⟨fun c p => absurd p.2 (by omega), fun t ht p => absurd p.2 (by omega)⟩

/-- **The states are orthonormal.** -/
theorem orth {G : Six} {N : ℕ} (h : T.OK G N) (n : ℕ) (j j' : Fin (T.L.nt n)) {m m' : ℕ} (hm : m ≤ T.L.jt n j) (hm' : m' ≤ T.L.jt n j') :
    ⟪T.st Φ n j m, T.st Φ n j' m'⟫_ℂ = if j = j' ∧ m = m' then 1 else 0 := by
  have : Subsingleton (T.tab.κ 0) := by
    have h0 : T.L.nt 0 = 1 := by rw [Terms.nt, h.vac]; rfl
    have hJ : ∀ j : Fin (T.L.nt 0), T.L.jt 0 j = 0 := fun j => by
      have : (j : ℕ) = 0 := by omega
      rw [this, Terms.jt, h.vac]; rfl
    refine ⟨fun ⟨(a : Fin (T.L.nt 0)), u⟩ ⟨(b : Fin (T.L.nt 0)), v⟩ => ?_⟩
    have hab : a = b := Fin.ext (by omega)
    subst hab
    have hu : (u : ℕ) < T.L.jt 0 a + 1 := u.2
    have hv : (v : ℕ) < T.L.jt 0 a + 1 := v.2
    rw [hJ a] at hu hv
    exact congrArg _ (Fin.ext (by omega))
  have o := orthonormal_iff_ite.1 (CfpCar.orthonormal (S := Φ) (RedTab.cfp (red h)) n) (⟨j, ⟨m, Nat.lt_succ_of_le hm⟩⟩ : T.tab.κ n)
    (⟨j', ⟨m', Nat.lt_succ_of_le hm'⟩⟩ : T.tab.κ n)
  rw [show T.st Φ n j m = _ from dite_eq_left (Nat.lt_succ_of_le hm),
    show T.st Φ n j' m' = _ from dite_eq_left (Nat.lt_succ_of_le hm')]
  refine o.trans ?_
  by_cases hj : j = j'
  · subst hj
    by_cases hmm : m = m'
    · subst hmm; simp
    · rw [ite_eq_right (fun h => hmm (congrArg (fun x : T.tab.κ n => (x.2 : ℕ)) h)), ite_eq_right fun h => hmm h.2]
  · rw [ite_eq_right (fun h => hj (congrArg Sigma.fst h)), ite_eq_right fun h => hj h.1]

/-- **The matrix elements**: `⟨J m'|o_t|J' m⟩ = ⟨k t, J' m|J m'⟩ R`. -/
theorem elem {G : Six} {N : ℕ} (h : T.OK G N) {o : Op} {R : ℕ → Rows} (ho : Holds Φ o R) (n : ℕ) {t : ℕ} (ht : t ≤ o.spn T.e)
    (c : Fin (T.L.nt (o.tgt n))) (p : Fin (T.L.nt n)) {m m' : ℕ} (hm : m ≤ T.L.jt n p) (hm' : m' ≤ T.L.jt (o.tgt n) c) :
    ⟪T.st Φ (o.tgt n) c m', opF Φ o t (T.st Φ n p m)⟫_ℂ =
      (we (o.spn T.e) (T.L.jt n p) (T.L.jt (o.tgt n) c) t m m' (val (R n) c p) : ℂ) := by
  rw [(ho n).2 t ht p m hm, inner_sum, Finset.sum_eq_single c (fun d _ hd => ?_) (by simp), inner_sum,
    Finset.sum_eq_single (⟨m', Nat.lt_succ_of_le hm'⟩ : Fin (T.L.jt (o.tgt n) c + 1)) (fun d _ hd => ?_) (by simp)]
  · rw [inner_smul_right, orth Φ h _ _ _ hm' hm', ite_eq_left ⟨rfl, rfl⟩, mul_one]
  · rw [inner_smul_right, orth Φ h _ _ _ hm' (Nat.lt_succ_iff.1 d.2), ite_eq_right (fun h' => hd (Fin.ext h'.2.symm)), mul_zero]
  · rw [inner_sum]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [inner_smul_right, orth Φ h _ _ _ hm' (Nat.lt_succ_iff.1 q.2), ite_eq_right (fun h' => hd h'.1.symm), mul_zero]

end Fock

end Dat

end RedKer
