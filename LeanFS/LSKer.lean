import LeanFS.LSRed
import LeanFS.RedKer

/-!
# The kernel's check of a table of LS coupling on its terms alone (hexpr R37)

`RedKer` for two angular momenta: an electron has `(e/2, f/2)` (`e = 2l`, `f = 1`), a term `(L, S)`. The data: the
terms of every number of electrons as (index, `2L`, `2S`), the reduced elements of `a⁺` and of `ã` as numbers
`(n / d) √r`; `G`, `H` are the sources of the 6j symbols of `L` and of `S` (`RedSix`). The checks are sums over terms
with products of two 6j symbols: no state, no projection.

* `Dat2`, `Dat2.tab` : the data and the `LSRed.RedTab2` they mean.
* `triOK`, `tldOK`, `antiOK`, `carRow`/`carOK`, `numOK` : the checks; **`Dat2.red`** : they give `RedTab2.Red`.
* `Dat2.st` : the states; **`acts_cr`**, **`acts_tl`** : `a⁺`, `ã` act on them with the reduced elements of the data.
* `Op2`, `Holds`, `cpOK`, **`holds_cp`** : coupled products; **`elem`** : the matrix elements
  `⟨k t, L' m|L m'⟩ ⟨k' t', S' n|S n'⟩ R` between the states.
-/

open RacahGeneral RI LSRed LSPair
open RS (force force_eq)
open TabCertQ (allF allF_sound)
open RedKer (Rows cell val val_nil ev0 evI_neg dotK dotK_sound)
open scoped InnerProductSpace ComplexConjugate

namespace LSKer

/-- The terms of every number of electrons: (index, `2L`, `2S`). -/
abbrev Terms := List (List (ℕ × ℕ × ℕ))

namespace Terms

variable (L : Terms)

/-- The number of terms. -/
def nt (n : ℕ) : ℕ := (L.getD n []).length

/-- `2L` of a term. -/
def lt (n j : ℕ) : ℕ := ((L.getD n []).getD j (0, 0, 0)).2.1

/-- `2S` of a term. -/
def sp (n j : ℕ) : ℕ := ((L.getD n []).getD j (0, 0, 0)).2.2

end Terms

/-! ### The sum over the terms between two factors -/

/-- The sum over the terms `Js` between two factors of `R_x R_y U_L U_S`; the result goes to `fin`. -/
def loopG2 (G H : Six) (k k' Lp Sp Lc Sc jp : ℕ) (fin : ℕ → ℤ → ℕ → Bool) :
    List (ℕ × ℕ × ℕ) → List (List I3) → List (List (List I3)) → ℕ → ℤ → ℕ → Bool
  | t :: Js, a :: l₁, b :: l₂, r₀, N, D => match a with
    | [] => loopG2 G H k k' Lp Sp Lc Sc jp fin Js l₁ l₂ r₀ N D
    | [(n₁, d₁, r₁)] => match b.getD jp [] with
      | [] => loopG2 G H k k' Lp Sp Lc Sc jp fin Js l₁ l₂ r₀ N D
      | [(n₂, d₂, r₂)] => force t.2.1 fun J => force t.2.2 fun J' => G k Lp J Lc fun n₃ d₃ r₃ =>
        H k' Sp J' Sc fun n₄ d₄ r₄ => mulK n₁ d₁ r₁ n₂ d₂ r₂ fun n d r => mulK n d r n₃ d₃ r₃ fun n d r =>
          mulK n d r n₄ d₄ r₄ fun n d r => addK r₀ N D n d r (loopG2 G H k k' Lp Sp Lc Sc jp fin Js l₁ l₂)
      | _ => false
    | _ => false
  | _, _, _, r₀, N, D => fin r₀ N D

theorem loopG2_sound {G H : Six} {ex ey fx fy : ℕ} (hG : Good ex ey G) (hH : Good fx fy H) {k k' Lp Sp Lc Sc jp : ℕ}
    {fin : ℕ → ℤ → ℕ → Bool} : ∀ (Js : List (ℕ × ℕ × ℕ)) (l₁ : List (List I3)) (l₂ : List (List (List I3))) (r₀ : ℕ)
    (N : ℤ) (D : ℕ), loopG2 G H k k' Lp Sp Lc Sc jp fin Js l₁ l₂ r₀ N D = true → 0 < D →
    ∃ r₀' N' D', 0 < D' ∧ fin r₀' N' D' = true ∧ evI N' D' r₀' = evI N D r₀ + ∑ r ∈ Finset.range Js.length,
      RS.ev (toT (l₁.getD r [])) * RS.ev (toT ((l₂.getD r []).getD jp [])) *
        (recU ex ey k Lp (Js.getD r (0, 0, 0)).2.1 Lc * recU fx fy k' Sp (Js.getD r (0, 0, 0)).2.2 Sc) := by
  intro Js
  induction Js with
  | nil =>
    intro l₁ l₂ r₀ N D h hD
    simp only [loopG2] at h
    exact ⟨r₀, N, D, hD, h, by simp⟩
  | cons t Js ih =>
    intro l₁ l₂ r₀ N D h hD
    match l₁, l₂ with
    | [], l₂ =>
      simp only [loopG2] at h
      exact ⟨r₀, N, D, hD, h, by simp⟩
    | a :: l₁, [] =>
      simp only [loopG2] at h
      exact ⟨r₀, N, D, hD, h, by simp⟩
    | a :: l₁, b :: l₂ =>
      have step : ∀ (r₁ : ℕ) (N₁ : ℤ) (D₁ : ℕ), 0 < D₁ → loopG2 G H k k' Lp Sp Lc Sc jp fin Js l₁ l₂ r₁ N₁ D₁ = true →
          evI N₁ D₁ r₁ = evI N D r₀ + RS.ev (toT a) * RS.ev (toT (b.getD jp [])) *
            (recU ex ey k Lp t.2.1 Lc * recU fx fy k' Sp t.2.2 Sc) →
          ∃ r₀' N' D', 0 < D' ∧ fin r₀' N' D' = true ∧ evI N' D' r₀' = evI N D r₀ + ∑ r ∈ Finset.range (t :: Js).length,
            RS.ev (toT ((a :: l₁).getD r [])) * RS.ev (toT (((b :: l₂).getD r []).getD jp [])) *
              (recU ex ey k Lp ((t :: Js).getD r (0, 0, 0)).2.1 Lc * recU fx fy k' Sp ((t :: Js).getD r (0, 0, 0)).2.2 Sc) := by
        intro r₁ N₁ D₁ hD₁ h₁ e₁
        obtain ⟨r₂, N₂, D₂, hD₂, hf, e₂⟩ := ih l₁ l₂ r₁ N₁ D₁ h₁ hD₁
        refine ⟨r₂, N₂, D₂, hD₂, hf, ?_⟩
        rw [e₂, e₁, List.length_cons, Finset.sum_range_succ']
        simp only [List.getD_cons_succ, List.getD_cons_zero]
        ring
      unfold loopG2 at h
      split at h
      · exact step _ _ _ hD h (by simp)
      · rename_i n₁ d₁ r₁
        split at h
        · rename_i hb
          exact step _ _ _ hD h (by rw [hb]; simp)
        · rename_i n₂ d₂ r₂ hb
          simp only [force_eq] at h
          obtain ⟨n₃, d₃, r₃, h, e3⟩ := hG h
          obtain ⟨n₄, d₄, r₄, h, e4⟩ := hH h
          obtain ⟨n, d, r, h, e5⟩ := mulK_sound h
          obtain ⟨n', d', r', h, e6⟩ := mulK_sound h
          obtain ⟨n'', d'', r'', h, e7⟩ := mulK_sound h
          obtain ⟨r₂', N₂, D₂, hD₂, h, e8⟩ := addK_sound h hD
          refine step _ _ _ hD₂ h ?_
          rw [e8, e7, e6, e5, e3, e4, hb, ev_toT_one, ev_toT_one]
          ring
        · exact absurd h Bool.false_ne_true
      · exact absurd h Bool.false_ne_true

/-- The sum of the product formula over the list of terms `Js`. -/
noncomputable def S2 (ex ey fx fy k k' Lp Sp Lc Sc : ℕ) (Js : List (ℕ × ℕ × ℕ)) (X Y : Rows) (jc jp : ℕ) : ℝ :=
  ∑ r : Fin Js.length, val X jc r * val Y r jp *
    (recU ex ey k Lp (Js.getD r (0, 0, 0)).2.1 Lc * recU fx fy k' Sp (Js.getD r (0, 0, 0)).2.2 Sc)

lemma loop2 {G H : Six} {ex ey fx fy : ℕ} (hG : Good ex ey G) (hH : Good fx fy H) {k k' Lp Sp Lc Sc jc jp : ℕ}
    {fin : ℕ → ℤ → ℕ → Bool} {Js : List (ℕ × ℕ × ℕ)} {X Y : Rows} {r₀ : ℕ} {N : ℤ} {D : ℕ}
    (h : loopG2 G H k k' Lp Sp Lc Sc jp fin Js (X.getD jc []) Y r₀ N D = true) (hD : 0 < D) :
    ∃ r₀' N' D', 0 < D' ∧ fin r₀' N' D' = true ∧
      evI N' D' r₀' = evI N D r₀ + S2 ex ey fx fy k k' Lp Sp Lc Sc Js X Y jc jp := by
  obtain ⟨r, N', D', h1, h2, h3⟩ := loopG2_sound hG hH _ _ _ _ _ _ h hD
  exact ⟨r, N', D', h1, h2, by rw [h3, S2, Finset.sum_range]; rfl⟩

/-- The factor of `tld` as a number of the kernel. -/
lemma tld_ev (e Jq Jp : ℕ) : evI (SixJFast.sgn (e + (e + Jp - Jq) / 2) 1) (Jq + 1) ((Jp + 1) * (Jq + 1)) =
    (-1) ^ e * (-1) ^ ((e + Jp - Jq) / 2) * (√((Jp : ℝ) + 1) / √((Jq : ℝ) + 1)) := by
  rw [evI, SixJFast.sgn_eq, pow_add]
  push_cast
  rw [Real.sqrt_mul (by positivity)]
  have hq : (0 : ℝ) < (Jq : ℝ) + 1 := by positivity
  have h6 : √((Jq : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  field_simp
  rw [Real.sq_sqrt hq.le]

/-! ### The data and the checks -/

/-- The data of an LS shell. -/
structure Dat2 where
  /-- twice the orbital angular momentum of an electron -/
  e : ℕ
  /-- twice its spin -/
  f : ℕ
  /-- the terms of every number of electrons: (index, `2L`, `2S`) -/
  L : Terms
  /-- the reduced elements of `a⁺` from `n` electrons -/
  C : ℕ → Rows
  /-- the reduced elements of `ã` to `n` electrons, from `n + 1` -/
  A : ℕ → Rows

namespace Dat2

variable (T : Dat2)

/-- `2L` of the terms of `n` electrons. -/
abbrev Lf (n : ℕ) : Fin (T.L.nt n) → ℕ := fun j => T.L.lt n j

/-- `2S` of the terms of `n` electrons. -/
abbrev Sf (n : ℕ) : Fin (T.L.nt n) → ℕ := fun j => T.L.sp n j

/-- The meaning of the data. -/
noncomputable def tab : RedTab2 where
  e := T.e
  f := T.f
  ι n := Fin (T.L.nt n)
  L n j := T.L.lt n j
  S n j := T.L.sp n j
  R n c p := val (T.C n) c p

/-- The elements of `a⁺` belong to triangles. -/
def triOK (n : ℕ) : Bool := allF (T.L.nt (n + 1)) fun c => allF (T.L.nt n) fun p =>
  (cell (T.C n) c p).isEmpty || (Tri T.e (T.L.lt n p) (T.L.lt (n + 1) c) && Tri T.f (T.L.sp n p) (T.L.sp (n + 1) c))

/-- The elements of `ã` are those of `a⁺` with the factor of `tld2`. -/
def tldOK (n : ℕ) : Bool := allF (T.L.nt n) fun q => allF (T.L.nt (n + 1)) fun p =>
  force (T.L.lt n q) fun Lq => force (T.L.sp n q) fun Sq => force (T.L.lt (n + 1) p) fun Lp =>
    force (T.L.sp (n + 1) p) fun Sp => match cell (T.C n) p q with
    | [] => (cell (T.A n) q p).isEmpty
    | [(n₁, d₁, r₁)] => mulK n₁ d₁ r₁ (SixJFast.sgn (T.e + (T.e + Lp - Lq) / 2) 1) (Lq + 1) ((Lp + 1) * (Lq + 1)) fun m d r =>
        mulK m d r (SixJFast.sgn (T.f + (T.f + Sp - Sq) / 2) 1) (Sq + 1) ((Sp + 1) * (Sq + 1)) fun m d r =>
          addK 0 0 1 m d r (finR (cell (T.A n) q p))
    | _ => false

/-- `{a⁺, a⁺} = 0` in reduced form, from `n` electrons. -/
def antiOK (G H : Six) (n : ℕ) : Bool := allF (T.L.nt (n + 2)) fun c => allF (T.L.nt n) fun p =>
  force c fun c => force p fun p => force (T.L.lt (n + 2) c) fun Lc => force (T.L.sp (n + 2) c) fun Sc =>
  force (T.L.lt n p) fun Lp => force (T.L.sp n p) fun Sp => force T.e fun e => force T.f fun f =>
  allF (e + e + 1) fun π => force π fun π => allF (f + f + 1) fun π' => force π' fun π' =>
    !(Tri e e π && Tri f f π' && Nat.beq (((e + e - π) / 2 + (f + f - π') / 2) % 2) 0 && Tri π Lp Lc && Tri π' Sp Sc) ||
      loopG2 G H π π' Lp Sp Lc Sc p (finR []) (T.L.getD (n + 1) []) ((T.C (n + 1)).getD c []) (T.C n) 0 0 1

/-- The terms below. -/
def low : ℕ → List (ℕ × ℕ × ℕ)
  | 0 => []
  | n + 1 => T.L.getD n []

/-- `a⁺_u a_v + a_v a⁺_u = δ` in reduced form, on `n` electrons, for the term `c`. -/
def carRow (G H : Six) (n c : ℕ) : Bool := allF (T.L.nt n) fun p => force c fun c => force p fun p =>
  force (T.L.lt n c) fun Lc => force (T.L.sp n c) fun Sc => force (T.L.lt n p) fun Lp => force (T.L.sp n p) fun Sp =>
  force T.e fun e => force T.f fun f => allF (e + e + 1) fun π => force π fun π => allF (f + f + 1) fun π' =>
  force π' fun π' =>
    !(Tri e e π && Tri f f π' && Tri π Lp Lc && Tri π' Sp Sc) ||
      loopG2 G H π π' Lp Sp Lc Sc p (fun r N D => loopG2 G H π π' Lp Sp Lc Sc p
        (finR (if Nat.beq π 0 && Nat.beq π' 0 && Nat.beq c p then [(1, 1, (e + 1) * (f + 1))] else []))
        (T.L.getD (n + 1) []) ((T.A n).getD c []) (T.C n) r
        (if Nat.beq (((e + e - π) / 2 + (f + f - π') / 2) % 2) 0 then N else -N) D)
        (T.low n) ((T.C (n - 1)).getD c []) (T.A (n - 1)) 0 0 1

/-- `a⁺_u a_v + a_v a⁺_u = δ` in reduced form, on `n` electrons. -/
def carOK (G H : Six) (n : ℕ) : Bool := allF (T.L.nt n) fun c => T.carRow G H n c

/-- The number of electrons. -/
def numOK (n : ℕ) : Bool := allF (T.L.nt (n + 1)) fun c => allF (T.L.nt (n + 1)) fun c' =>
  !(Nat.beq (T.L.lt (n + 1) c) (T.L.lt (n + 1) c') && Nat.beq (T.L.sp (n + 1) c) (T.L.sp (n + 1) c')) ||
    (Nat.ble ((T.C n).getD c []).length (T.L.nt n) &&
      dotK (finR (if Nat.beq c c' then [(((n + 1 : ℕ) : ℤ), 1, 1)] else [])) ((T.C n).getD c []) ((T.C n).getD c' []) 0 0 1)

/-- All checks; `N` is the last number of electrons. -/
structure OK (G H : Six) (N : ℕ) : Prop where
  goodG : Good T.e T.e G
  goodH : Good T.f T.f H
  len : T.L.length = N + 1
  vac : T.L.getD 0 [] = [(0, 0, 0)]
  tri : ∀ n < N, T.triOK n = true
  tld : ∀ n < N, T.tldOK n = true
  anti : ∀ n, n + 1 < N → T.antiOK G H n = true
  car : ∀ n ≤ N, T.carOK G H n = true
  num : ∀ n < N, T.numOK n = true

variable {T}

/-- The checks as the kernel runs them: one loop over the numbers of electrons for each relation. -/
theorem OK.of {G H : Six} {N : ℕ} (hG : Good T.e T.e G) (hH : Good T.f T.f H) (hl : Nat.beq T.L.length (N + 1) = true)
    (hv : T.L.getD 0 [] = [(0, 0, 0)]) (ht : allF N (fun n => T.triOK n) = true)
    (hd : allF N (fun n => T.tldOK n) = true) (ha : allF (N - 1) (fun n => T.antiOK G H n) = true)
    (hc : allF (N + 1) (fun n => T.carOK G H n) = true) (hn : allF N (fun n => T.numOK n) = true) : T.OK G H N :=
  ⟨hG, hH, Nat.eq_of_beq_eq_true hl, hv, fun n h => allF_sound ht ⟨n, h⟩, fun n h => allF_sound hd ⟨n, h⟩,
    fun n h => allF_sound ha ⟨n, by omega⟩, fun n h => allF_sound hc ⟨n, by omega⟩, fun n h => allF_sound hn ⟨n, h⟩⟩

lemma nt_zero {G H : Six} {N n : ℕ} (h : T.OK G H N) (hn : N < n) : T.L.nt n = 0 := by
  rw [Terms.nt, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [h.len]; omega)]; rfl

lemma lt_of_fin {G H : Six} {N n : ℕ} (h : T.OK G H N) (c : Fin (T.L.nt n)) : n ≤ N := by
  by_contra h'
  have := nt_zero h (not_le.1 h')
  exact absurd c.2 (by omega)

lemma tri_sound {G H : Six} {N n : ℕ} (h : T.OK G H N) (c : Fin (T.L.nt (n + 1))) (p : Fin (T.L.nt n))
    (hr : val (T.C n) c p ≠ 0) :
    Tri T.e (T.L.lt n p) (T.L.lt (n + 1) c) = true ∧ Tri T.f (T.L.sp n p) (T.L.sp (n + 1) c) = true := by
  have h1 := allF_sound (allF_sound (h.tri n (by have := lt_of_fin h c; omega)) c) p
  exact Bool.and_eq_true_iff.1 ((Bool.or_eq_true_iff.1 h1).resolve_left fun h2 => hr (val_nil (List.isEmpty_iff.1 h2)))

lemma tld_sound {G H : Six} {N n : ℕ} (h : T.OK G H N) (q : Fin (T.L.nt n)) (p : Fin (T.L.nt (n + 1))) :
    val (T.A n) q p = tld2 T.e T.f (T.L.lt n q) (T.L.sp n q) (T.L.lt (n + 1) p) (T.L.sp (n + 1) p) (val (T.C n) p q) := by
  have h1 := allF_sound (allF_sound (h.tld n (by have := lt_of_fin h p; omega)) q) p
  simp only [force_eq] at h1
  split at h1
  · rename_i hc
    rw [val_nil hc, val_nil (List.isEmpty_iff.1 h1)]
    simp [tld2, tld]
  · rename_i n₁ d₁ r₁ hc
    obtain ⟨n', d, r, h2, e1⟩ := mulK_sound h1
    obtain ⟨n'', d', r', h3, e2⟩ := mulK_sound h2
    obtain ⟨r₀, N', D, hD, h4, e3⟩ := addK_sound h3 Nat.one_pos
    have e4 := finR_sound h4 hD
    have e5 : val (T.A n) q p = evI n'' d' r' := by rw [val, ← e4, e3, ev0, zero_add]
    rw [e5, e2, e1, val, hc, ev_toT_one, tld2, tld, tld, tld_ev, tld_ev]
    ring
  · exact absurd h1 Bool.false_ne_true

/-- What the kernel has checked: the relation times the sign. -/
lemma relation {G H : Six} {N n : ℕ} (h : T.OK G H N) (c p : Fin (T.L.nt n)) (π π' : ℕ) (hπ : Tri T.e T.e π = true)
    (hπ' : Tri T.f T.f π' = true) (ht : Tri π (T.L.lt n p) (T.L.lt n c) = true)
    (ht' : Tri π' (T.L.sp n p) (T.L.sp n c) = true) :
    (-1) ^ ((T.e + T.e - π) / 2 + (T.f + T.f - π') / 2) * S2 T.e T.e T.f T.f π π' (T.L.lt n p) (T.L.sp n p)
      (T.L.lt n c) (T.L.sp n c) (T.low n) (T.C (n - 1)) (T.A (n - 1)) c p +
      S2 T.e T.e T.f T.f π π' (T.L.lt n p) (T.L.sp n p) (T.L.lt n c) (T.L.sp n c) (T.L.getD (n + 1) []) (T.A n) (T.C n) c p =
      if π = 0 ∧ π' = 0 ∧ p = c then √((((T.e + 1) * (T.f + 1) : ℕ) : ℝ)) else 0 := by
  have h1 := allF_sound (allF_sound (h.car n (lt_of_fin h c)) c) p
  simp only [force_eq] at h1
  have h2 := allF_sound h1 ⟨π, Nat.lt_succ_of_le (tri_iff.1 hπ).1⟩
  have h3 := allF_sound h2 ⟨π', Nat.lt_succ_of_le (tri_iff.1 hπ').1⟩
  simp only [hπ, hπ', ht, ht', Bool.and_self, Bool.not_true, Bool.false_or] at h3
  obtain ⟨r, N', D, hD, h4, h5⟩ := loop2 h.goodG h.goodH h3 Nat.one_pos
  obtain ⟨r', N'', D', hD', h6, h7⟩ := loop2 h.goodG h.goodH h4 hD
  rw [finR_sound h6 hD'] at h7
  have e1 : evI (if Nat.beq (((T.e + T.e - π) / 2 + (T.f + T.f - π') / 2) % 2) 0 then N' else -N') D r =
      (-1) ^ ((T.e + T.e - π) / 2 + (T.f + T.f - π') / 2) * evI N' D r := by
    split_ifs with hs
    · rw [(Nat.even_iff.2 (Nat.eq_of_beq_eq_true hs)).neg_one_pow, one_mul]
    · have : ((T.e + T.e - π) / 2 + (T.f + T.f - π') / 2) % 2 = 1 := by rw [Nat.beq_eq] at hs; omega
      rw [evI_neg, (Nat.odd_iff.2 this).neg_one_pow]; ring
  rw [e1, h5, ev0, zero_add] at h7
  rw [← h7]
  by_cases h0 : π = 0 ∧ π' = 0 ∧ p = c
  · obtain ⟨rfl, rfl, rfl⟩ := h0
    simp [ev_toT_one, evI]
  · rw [ite_eq_right h0]
    have hb : (Nat.beq π 0 && Nat.beq π' 0 && Nat.beq (c : ℕ) p) = false := by
      rw [Bool.eq_false_iff]
      intro hb
      simp only [Bool.and_eq_true] at hb
      exact h0 ⟨Nat.eq_of_beq_eq_true hb.1.1, Nat.eq_of_beq_eq_true hb.1.2, (Fin.ext (Nat.eq_of_beq_eq_true hb.2)).symm⟩
    simp [hb]

/-- The relation `{a⁺, a} = 1` for a pair of terms, from its check. -/
lemma car_level {G H : Six} {N n : ℕ} (h : T.OK G H N) (c p : Fin (T.L.nt n)) (π π' : ℕ) (hπ : Tri T.e T.e π = true)
    (hπ' : Tri T.f T.f π' = true) :
    (if Tri π (T.L.lt n p) (T.L.lt n c) = true ∧ Tri π' (T.L.sp n p) (T.L.sp n c) = true then
      S2 T.e T.e T.f T.f π π' (T.L.lt n p) (T.L.sp n p) (T.L.lt n c) (T.L.sp n c) (T.low n) (T.C (n - 1)) (T.A (n - 1)) c p
      else 0) +
    (-1) ^ ((T.e + T.e - π) / 2 + (T.f + T.f - π') / 2) *
      (if Tri π (T.L.lt n p) (T.L.lt n c) = true ∧ Tri π' (T.L.sp n p) (T.L.sp n c) = true then
      S2 T.e T.e T.f T.f π π' (T.L.lt n p) (T.L.sp n p) (T.L.lt n c) (T.L.sp n c) (T.L.getD (n + 1) []) (T.A n) (T.C n) c p
      else 0) =
      if π = 0 ∧ π' = 0 ∧ p = c then (-1) ^ (T.e + T.f) * (√((T.e : ℝ) + 1) * √((T.f : ℝ) + 1)) else 0 := by
  have hr : √((((T.e + 1) * (T.f + 1) : ℕ) : ℝ)) = √((T.e : ℝ) + 1) * √((T.f : ℝ) + 1) := by
    push_cast; exact Real.sqrt_mul (by positivity) _
  split_ifs with ht h0 h0
  · obtain ⟨rfl, rfl, rfl⟩ := h0
    have hx := relation h p p 0 0 hπ hπ' ht.1 ht.2
    rw [ite_eq_left ⟨rfl, rfl, rfl⟩, show (T.e + T.e - 0) / 2 + (T.f + T.f - 0) / 2 = T.e + T.f by omega, hr] at hx
    rw [show (T.e + T.e - 0) / 2 + (T.f + T.f - 0) / 2 = T.e + T.f by omega]
    have hs : ((-1 : ℝ) ^ (T.e + T.f)) * (-1) ^ (T.e + T.f) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    linear_combination (-1) ^ (T.e + T.f) * hx -
      S2 T.e T.e T.f T.f 0 0 (T.L.lt n p) (T.L.sp n p) (T.L.lt n p) (T.L.sp n p) (T.low n) (T.C (n - 1)) (T.A (n - 1)) p p * hs
  · have hx := relation h c p π π' hπ hπ' ht.1 ht.2
    rw [ite_eq_right h0] at hx
    have hs : ((-1 : ℝ) ^ ((T.e + T.e - π) / 2 + (T.f + T.f - π') / 2)) *
        (-1) ^ ((T.e + T.e - π) / 2 + (T.f + T.f - π') / 2) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    linear_combination (-1) ^ ((T.e + T.e - π) / 2 + (T.f + T.f - π') / 2) * hx -
      S2 T.e T.e T.f T.f π π' (T.L.lt n p) (T.L.sp n p) (T.L.lt n c) (T.L.sp n c) (T.low n) (T.C (n - 1)) (T.A (n - 1)) c p * hs
  · obtain ⟨rfl, rfl, rfl⟩ := h0
    exact absurd ⟨tri_iff.2 ⟨by omega, by omega, by omega, by omega⟩, tri_iff.2 ⟨by omega, by omega, by omega, by omega⟩⟩ ht
  · simp

/-- **The checks give the relations of creation operators in reduced form.** -/
theorem red {G H : Six} {N : ℕ} (h : T.OK G H N) : T.tab.Red where
  tri := fun n (c : Fin (T.L.nt (n + 1))) (p : Fin (T.L.nt n)) hr => tri_sound h c p hr
  anti := fun n (c : Fin (T.L.nt (n + 2))) (p : Fin (T.L.nt n)) π π' hπ hπ' hev => by
    change redMul2 T.e T.f T.e T.f π π' (T.L.lt n p) (T.L.sp n p) (T.L.lt (n + 2) c) (T.L.sp (n + 2) c)
      (fun q : Fin (T.L.nt (n + 1)) => T.L.lt (n + 1) q) (fun q : Fin (T.L.nt (n + 1)) => T.L.sp (n + 1) q)
      (fun q => val (T.C (n + 1)) c q) (fun q => val (T.C n) q p) = 0
    rw [redMul2]
    split_ifs with ht
    · have h1 := allF_sound (allF_sound (h.anti n (by have := lt_of_fin h c; omega)) c) p
      simp only [force_eq] at h1
      have h2 := allF_sound h1 ⟨π, Nat.lt_succ_of_le (tri_iff.1 hπ).1⟩
      have h3 := allF_sound h2 ⟨π', Nat.lt_succ_of_le (tri_iff.1 hπ').1⟩
      have hb : (Tri T.e T.e π && Tri T.f T.f π' && Nat.beq (((T.e + T.e - π) / 2 + (T.f + T.f - π') / 2) % 2) 0 &&
          Tri π (T.L.lt n p) (T.L.lt (n + 2) c) && Tri π' (T.L.sp n p) (T.L.sp (n + 2) c)) = true := by
        rw [show Tri T.e T.e π = true from hπ, show Tri T.f T.f π' = true from hπ',
          show Tri π (T.L.lt n p) (T.L.lt (n + 2) c) = true from ht.1,
          show Tri π' (T.L.sp n p) (T.L.sp (n + 2) c) = true from ht.2,
          show ((T.e + T.e - π) / 2 + (T.f + T.f - π') / 2) % 2 = 0 from hev]; rfl
      simp only [hb, Bool.not_true, Bool.false_or] at h3
      obtain ⟨r, N', D, hD, h4, h5⟩ := loop2 h.goodG h.goodH h3 Nat.one_pos
      rw [finR_sound h4 hD, ev0, zero_add, ev_toT_nil] at h5
      exact h5.symm
    · rfl
  zero := fun (c : Fin (T.L.nt 0)) (p : Fin (T.L.nt 0)) π π' hπ hπ' => by
    have e1 := car_level h c p π π' hπ hπ'
    have e2 : S2 T.e T.e T.f T.f π π' (T.L.lt 0 p) (T.L.sp 0 p) (T.L.lt 0 c) (T.L.sp 0 c) (T.low 0) (T.C (0 - 1))
        (T.A (0 - 1)) c p = 0 := Fin.sum_univ_zero _
    rw [e2, ite_self, zero_add] at e1
    refine Eq.trans ?_ e1
    congr 1
    change redMul2 T.e T.f T.e T.f π π' (T.L.lt 0 p) (T.L.sp 0 p) (T.L.lt 0 c) (T.L.sp 0 c)
      (fun q : Fin (T.L.nt 1) => T.L.lt 1 q) (fun q : Fin (T.L.nt 1) => T.L.sp 1 q)
      (fun s => tld2 T.e T.f (T.L.lt 0 c) (T.L.sp 0 c) (T.L.lt 1 s) (T.L.sp 1 s) (val (T.C 0) s c))
      (fun s => val (T.C 0) s p) = _
    simp only [← fun s => tld_sound h c s]
    rfl
  car := fun n (c : Fin (T.L.nt (n + 1))) (p : Fin (T.L.nt (n + 1))) π π' hπ hπ' => by
    refine Eq.trans ?_ (car_level h c p π π' hπ hπ')
    change redMul2 T.e T.f T.e T.f π π' (T.L.lt (n + 1) p) (T.L.sp (n + 1) p) (T.L.lt (n + 1) c) (T.L.sp (n + 1) c)
      (fun q : Fin (T.L.nt n) => T.L.lt n q) (fun q : Fin (T.L.nt n) => T.L.sp n q) (fun q => val (T.C n) c q)
      (fun q => tld2 T.e T.f (T.L.lt n q) (T.L.sp n q) (T.L.lt (n + 1) p) (T.L.sp (n + 1) p) (val (T.C n) p q)) +
      (-1) ^ ((T.e + T.e - π) / 2 + (T.f + T.f - π') / 2) * redMul2 T.e T.f T.e T.f π π' (T.L.lt (n + 1) p)
        (T.L.sp (n + 1) p) (T.L.lt (n + 1) c) (T.L.sp (n + 1) c) (fun q : Fin (T.L.nt (n + 2)) => T.L.lt (n + 2) q)
        (fun q : Fin (T.L.nt (n + 2)) => T.L.sp (n + 2) q)
        (fun s => tld2 T.e T.f (T.L.lt (n + 1) c) (T.L.sp (n + 1) c) (T.L.lt (n + 2) s) (T.L.sp (n + 2) s)
          (val (T.C (n + 1)) s c)) (fun s => val (T.C (n + 1)) s p) = _
    simp only [← tld_sound h]
    rfl
  num := fun n (c : Fin (T.L.nt (n + 1))) (c' : Fin (T.L.nt (n + 1))) hL hS => by
    have h1 := allF_sound (allF_sound (h.num n (by have := lt_of_fin h c; omega)) c) c'
    have hL' : T.L.lt (n + 1) c = T.L.lt (n + 1) c' := hL
    have hS' : T.L.sp (n + 1) c = T.L.sp (n + 1) c' := hS
    rw [show (Nat.beq (T.L.lt (n + 1) c) (T.L.lt (n + 1) c') && Nat.beq (T.L.sp (n + 1) c) (T.L.sp (n + 1) c')) = true by
      rw [hL', hS', Nat.beq_refl, Nat.beq_refl]; rfl, Bool.not_true, Bool.false_or] at h1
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

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] (Φ : CfpCar.Fock F (Fin (T.e + 1) × Fin (T.f + 1)))

variable (T) in
/-- **The states**: the term `j` of `n` electrons, `m = L - M_L`, `m' = S - M_S`. -/
noncomputable def st (n : ℕ) (j : Fin (T.L.nt n)) (m m' : ℕ) : F :=
  if h : m < T.L.lt n j + 1 ∧ m' < T.L.sp n j + 1 then
    CfpCar.Ψ (κ := T.tab.κ) Φ T.tab.A n ⟨j, ⟨m, h.1⟩, ⟨m', h.2⟩⟩ else 0

lemma st_fin {n : ℕ} (j : Fin (T.L.nt n)) (m : Fin (T.L.lt n j + 1)) (m' : Fin (T.L.sp n j + 1)) :
    T.st Φ n j m m' = CfpCar.Ψ (κ := T.tab.κ) Φ T.tab.A n ⟨j, m, m'⟩ := dite_eq_left ⟨m.2, m'.2⟩

/-- **`a⁺` acts on the states with the reduced elements of the data.** -/
theorem acts_cr {G H : Six} {N : ℕ} (h : T.OK G H N) (n : ℕ) : Acts2 T.e T.f (LSPair.cr Φ) (T.Lf n) (T.Sf n) (T.st Φ n)
    (T.Lf (n + 1)) (T.Sf (n + 1)) (T.st Φ (n + 1)) (fun c p => val (T.C n) c p) := by
  refine ⟨fun c p hr => tri_sound h c p hr, fun t ht t' ht' p m hm m' hm' => ?_⟩
  have e1 := CfpCar.create (S := Φ) (RedTab2.cfp (red h)) n (⟨t, Nat.lt_succ_of_le ht⟩, ⟨t', Nat.lt_succ_of_le ht'⟩)
    (⟨p, ⟨m, Nat.lt_succ_of_le hm⟩, ⟨m', Nat.lt_succ_of_le hm'⟩⟩ : T.tab.κ n)
  rw [show LSPair.cr Φ t t' = Φ.cr (⟨t, Nat.lt_succ_of_le ht⟩, ⟨t', Nat.lt_succ_of_le ht'⟩) from
      dite_eq_left ⟨Nat.lt_succ_of_le ht, Nat.lt_succ_of_le ht'⟩,
    show T.st Φ n p m m' = _ from dite_eq_left ⟨Nat.lt_succ_of_le hm, Nat.lt_succ_of_le hm'⟩]
  refine e1.trans ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [show T.st Φ (n + 1) c.1 c.2.1 c.2.2 = _ from st_fin Φ c.1 c.2.1 c.2.2]
  rfl

/-- **`ã` acts on the states with the reduced elements of the data.** -/
theorem acts_tl {G H : Six} {N : ℕ} (h : T.OK G H N) (n : ℕ) : Acts2 T.e T.f (LSPair.tl Φ) (T.Lf (n + 1)) (T.Sf (n + 1))
    (T.st Φ (n + 1)) (T.Lf n) (T.Sf n) (T.st Φ n) (fun c p => val (T.A n) c p) := by
  refine ⟨fun c p hr => ?_, fun t ht t' ht' p m hm m' hm' => ?_⟩
  · have hr : val (T.A n) c p ≠ 0 := hr
    rw [tld_sound h] at hr
    have := tri_sound h p c (tld2_ne hr)
    exact ⟨tri_rot this.1, tri_rot this.2⟩
  have e1 := CfpCar.annih (S := Φ) (RedTab2.cfp (red h)) n
    (⟨T.e - t, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩, ⟨T.f - t', Nat.lt_succ_of_le (Nat.sub_le _ _)⟩)
    (⟨p, ⟨m, Nat.lt_succ_of_le hm⟩, ⟨m', Nat.lt_succ_of_le hm'⟩⟩ : T.tab.κ (n + 1))
  rw [LSPair.tl, LinearMap.smul_apply,
    show T.st Φ (n + 1) p m m' = _ from dite_eq_left ⟨Nat.lt_succ_of_le hm, Nat.lt_succ_of_le hm'⟩]
  refine (congrArg (fun x => (-1 : ℂ) ^ (t + t') • x) e1).trans ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun (c : Comp (T.Lf n) (T.Sf n)) _ => ?_
  rw [show T.st Φ n c.1 c.2.1 c.2.2 = _ from st_fin Φ c.1 c.2.1 c.2.2, smul_smul]
  change _ = (we2 T.e T.f (T.L.lt (n + 1) p) (T.L.sp (n + 1) p) (T.L.lt n c.1) (T.L.sp n c.1) t t' m m' c.2.1 c.2.2
    (val (T.A n) c.1 p) : ℂ) • _
  rw [tld_sound h c.1 p, ← we2_tld' (tri_sound h p c.1) ht ht' (Nat.lt_succ_iff.1 c.2.1.2) (Nat.lt_succ_iff.1 c.2.2.2) hm hm']
  congr 1
  change _ * conj ((we2 T.e T.f (T.L.lt n c.1) (T.L.sp n c.1) (T.L.lt (n + 1) p) (T.L.sp (n + 1) p) (T.e - t) (T.f - t')
    c.2.1 c.2.2 m m' (val (T.C n) p c.1) : ℝ) : ℂ) = _
  rw [Complex.conj_ofReal]
  push_cast
  ring

/-- `ã` on no electron. -/
theorem acts_tl_vac {R : Rows} (hR : R = []) : Acts2 T.e T.f (LSPair.tl Φ) (T.Lf 0) (T.Sf 0) (T.st Φ 0) (T.Lf 0) (T.Sf 0)
    (T.st Φ 0) (fun c p => val R c p) := by
  have h0 : ∀ c p, val R c p = 0 := fun c p => val_nil (by simp [cell, hR])
  refine ⟨fun c p hr => absurd (h0 c p) hr, fun t ht t' ht' p m hm m' hm' => ?_⟩
  rw [show T.st Φ 0 p m m' = Φ.vac from dite_eq_left ⟨Nat.lt_succ_of_le hm, Nat.lt_succ_of_le hm'⟩, LSPair.tl_vac]
  symm
  exact Finset.sum_eq_zero fun c _ => by simp [h0, we2, we]

/-! ### Products -/

/-- The check of the reduced elements `Z` of a coupled product, from those of its factors; `Lp`, `Lq`, `Lc` : the terms
before, between and after. -/
def mulOK (G H : Six) (π π' : ℕ) (Lp Lq Lc : List (ℕ × ℕ × ℕ)) (X Y Z : Rows) : Bool :=
  force π fun π => force π' fun π' => allF Lc.length fun c => allF Lp.length fun p =>
    force c fun c => force p fun p => force (Lc.getD c (0, 0, 0)).2.1 fun L₁ => force (Lc.getD c (0, 0, 0)).2.2 fun S₁ =>
    force (Lp.getD p (0, 0, 0)).2.1 fun L₀ => force (Lp.getD p (0, 0, 0)).2.2 fun S₀ =>
      if Tri π L₀ L₁ && Tri π' S₀ S₁ then loopG2 G H π π' L₀ S₀ L₁ S₁ p (finR (cell Z c p)) Lq (X.getD c []) Y 0 0 1
      else (cell Z c p).isEmpty

/-- **The check of a product.** -/
theorem acts_mul {G H : Six} {kx kx' ky ky' π π' n nq n' : ℕ} {X Y : ℕ → ℕ → F →ₗ[ℂ] F} {Rx Ry Rz : Rows}
    (hx : Acts2 kx kx' X (T.Lf nq) (T.Sf nq) (T.st Φ nq) (T.Lf n') (T.Sf n') (T.st Φ n') (fun c p => val Rx c p))
    (hy : Acts2 ky ky' Y (T.Lf n) (T.Sf n) (T.st Φ n) (T.Lf nq) (T.Sf nq) (T.st Φ nq) (fun c p => val Ry c p))
    (hπ : Tri kx ky π = true) (hπ' : Tri kx' ky' π' = true) (hG : Good kx ky G) (hH : Good kx' ky' H)
    (h : mulOK G H π π' (T.L.getD n []) (T.L.getD nq []) (T.L.getD n' []) Rx Ry Rz = true) :
    Acts2 π π' (cpl2 kx kx' ky ky' π π' X Y) (T.Lf n) (T.Sf n) (T.st Φ n) (T.Lf n') (T.Sf n') (T.st Φ n')
      (fun c p => val Rz c p) := by
  have e : (fun (c : Fin (T.L.nt n')) (p : Fin (T.L.nt n)) => val Rz c p) = fun (c : Fin (T.L.nt n')) (i : Fin (T.L.nt n)) =>
      redMul2 kx kx' ky ky' π π' (T.L.lt n i) (T.L.sp n i) (T.L.lt n' c) (T.L.sp n' c) (T.Lf nq) (T.Sf nq)
        (fun q => val Rx c q) (fun r => val Ry r i) := by
    funext c p
    simp only [mulOK, force_eq] at h
    have h1 := allF_sound (allF_sound h c) p
    rw [redMul2]
    by_cases ht : Tri π (T.L.lt n p) (T.L.lt n' c) = true ∧ Tri π' (T.L.sp n p) (T.L.sp n' c) = true
    · rw [ite_eq_left ht]
      rw [ite_eq_left (show (Tri π ((T.L.getD n []).getD p (0, 0, 0)).2.1 ((T.L.getD n' []).getD c (0, 0, 0)).2.1 &&
        Tri π' ((T.L.getD n []).getD p (0, 0, 0)).2.2 ((T.L.getD n' []).getD c (0, 0, 0)).2.2) = true from
          Bool.and_eq_true_iff.2 ht)] at h1
      obtain ⟨r, N', D, hD, h3, h4⟩ := loop2 hG hH h1 Nat.one_pos
      rw [finR_sound h3 hD, ev0, zero_add] at h4
      exact h4
    · rw [ite_eq_right ht]
      rw [ite_eq_right (show ¬ (Tri π ((T.L.getD n []).getD p (0, 0, 0)).2.1 ((T.L.getD n' []).getD c (0, 0, 0)).2.1 &&
        Tri π' ((T.L.getD n []).getD p (0, 0, 0)).2.2 ((T.L.getD n' []).getD c (0, 0, 0)).2.2) = true from
          fun hb => ht (Bool.and_eq_true_iff.1 hb))] at h1
      exact val_nil (List.isEmpty_iff.1 h1)
  rw [e]
  exact hx.comp hy hπ hπ'

/-- The operators of a table: `1`, `a⁺`, `ã` and coupled products `(x y)^(k k')`. -/
inductive Op2 where
  | I : Op2
  | C : Op2
  | A : Op2
  | cp : Op2 → Op2 → ℕ → ℕ → Op2

namespace Op2

/-- The doubled orbital rank. -/
def spL (e : ℕ) : Op2 → ℕ
  | .I => 0
  | .C => e
  | .A => e
  | .cp _ _ k _ => k

/-- The doubled spin rank. -/
def spS (f : ℕ) : Op2 → ℕ
  | .I => 0
  | .C => f
  | .A => f
  | .cp _ _ _ k' => k'

/-- The number of electrons after it. -/
def tgt : Op2 → ℕ → ℕ
  | .I, n => n
  | .C, n => n + 1
  | .A, n => n - 1
  | .cp x y _ _, n => tgt x (tgt y n)

end Op2

/-- The components of an operator. -/
noncomputable def opF : Op2 → ℕ → ℕ → F →ₗ[ℂ] F
  | .I, _, _ => LinearMap.id
  | .C, t, t' => LSPair.cr Φ t t'
  | .A, t, t' => LSPair.tl Φ t t'
  | .cp x y k k', t, t' => cpl2 (x.spL T.e) (x.spS T.f) (y.spL T.e) (y.spS T.f) k k' (opF x) (opF y) t t'

/-- **The meaning of a table**: `R n` has the reduced elements of the operator from `n` electrons. -/
def Holds (o : Op2) (R : ℕ → Rows) : Prop := ∀ n, Acts2 (o.spL T.e) (o.spS T.f) (opF Φ o) (T.Lf n) (T.Sf n) (T.st Φ n)
  (T.Lf (o.tgt n)) (T.Sf (o.tgt n)) (T.st Φ (o.tgt n)) (fun c p => val (R n) c p)

theorem holds_C {G H : Six} {N : ℕ} (h : T.OK G H N) : Holds Φ .C T.C := acts_cr Φ h

/-- The data of `ã`, by the number of electrons before it. -/
def At (A : ℕ → Rows) : ℕ → Rows
  | 0 => []
  | n + 1 => A n

theorem holds_A {G H : Six} {N : ℕ} (h : T.OK G H N) : Holds Φ .A (At T.A)
  | 0 => acts_tl_vac Φ rfl
  | n + 1 => acts_tl Φ h n

/-- The check of a product for every number of electrons. -/
def cpOK (G H : Six) (T : Dat2) (N : ℕ) (x y : Op2) (k k' : ℕ) (X Y Z : ℕ → Rows) : Bool :=
  Tri (x.spL T.e) (y.spL T.e) k && Tri (x.spS T.f) (y.spS T.f) k' && allF (N + 1) fun n =>
    force n fun n => force (y.tgt n) fun nq => force (x.tgt nq) fun n' =>
      mulOK G H k k' (T.L.getD n []) (T.L.getD nq []) (T.L.getD n' []) (X nq) (Y n) (Z n)

/-- **A product holds when its factors hold and the check passes.** -/
theorem holds_cp {G H G' H' : Six} {N : ℕ} (hT : T.OK G H N) {x y : Op2} {k k' : ℕ} {X Y Z : ℕ → Rows}
    (hx : Holds Φ x X) (hy : Holds Φ y Y) (hG : Good (x.spL T.e) (y.spL T.e) G') (hH : Good (x.spS T.f) (y.spS T.f) H')
    (h : cpOK G' H' T N x y k k' X Y Z = true) : Holds Φ (.cp x y k k') Z := by
  simp only [cpOK, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h1'⟩, h2⟩ := h
  intro n
  by_cases hn : n < N + 1
  · have h3 := allF_sound h2 ⟨n, hn⟩
    simp only [force_eq] at h3
    exact acts_mul Φ (hx (y.tgt n)) (hy n) h1 h1' hG hH h3
  · have h0 := nt_zero hT (by omega : N < n)
    exact ⟨fun c p => absurd p.2 (by omega), fun t ht t' ht' p => absurd p.2 (by omega)⟩

/-- **The states are orthonormal.** -/
theorem orth {G H : Six} {N : ℕ} (h : T.OK G H N) (n : ℕ) (j j' : Fin (T.L.nt n)) {m k m' k' : ℕ} (hm : m ≤ T.L.lt n j)
    (hk : k ≤ T.L.sp n j) (hm' : m' ≤ T.L.lt n j') (hk' : k' ≤ T.L.sp n j') :
    ⟪T.st Φ n j m k, T.st Φ n j' m' k'⟫_ℂ = if j = j' ∧ m = m' ∧ k = k' then 1 else 0 := by
  have : Subsingleton (T.tab.κ 0) := by
    have h0 : T.L.nt 0 = 1 := by rw [Terms.nt, h.vac]; rfl
    have hJ : ∀ j : Fin (T.L.nt 0), T.L.lt 0 j = 0 ∧ T.L.sp 0 j = 0 := fun j => by
      have : (j : ℕ) = 0 := by omega
      rw [this, Terms.lt, Terms.sp, h.vac]; exact ⟨rfl, rfl⟩
    refine ⟨fun ⟨(a : Fin (T.L.nt 0)), u, u'⟩ ⟨(b : Fin (T.L.nt 0)), v, v'⟩ => ?_⟩
    have hab : a = b := Fin.ext (by omega)
    subst hab
    have hu : (u : ℕ) < T.L.lt 0 a + 1 := u.2
    have hv : (v : ℕ) < T.L.lt 0 a + 1 := v.2
    have hu' : (u' : ℕ) < T.L.sp 0 a + 1 := u'.2
    have hv' : (v' : ℕ) < T.L.sp 0 a + 1 := v'.2
    rw [(hJ a).1] at hu hv
    rw [(hJ a).2] at hu' hv'
    have e1 : u = v := Fin.ext (by omega)
    have e2 : u' = v' := Fin.ext (by omega)
    subst e1 e2
    rfl
  have o := orthonormal_iff_ite.1 (CfpCar.orthonormal (S := Φ) (RedTab2.cfp (red h)) n)
    (⟨j, ⟨m, Nat.lt_succ_of_le hm⟩, ⟨k, Nat.lt_succ_of_le hk⟩⟩ : T.tab.κ n)
    (⟨j', ⟨m', Nat.lt_succ_of_le hm'⟩, ⟨k', Nat.lt_succ_of_le hk'⟩⟩ : T.tab.κ n)
  rw [show T.st Φ n j m k = _ from dite_eq_left ⟨Nat.lt_succ_of_le hm, Nat.lt_succ_of_le hk⟩,
    show T.st Φ n j' m' k' = _ from dite_eq_left ⟨Nat.lt_succ_of_le hm', Nat.lt_succ_of_le hk'⟩]
  refine o.trans ?_
  by_cases hj : j = j'
  · subst hj
    by_cases hmm : m = m'
    · subst hmm
      by_cases hkk : k = k'
      · subst hkk; simp
      · rw [ite_eq_right (fun h => hkk (congrArg (fun x : T.tab.κ n => (x.2.2 : ℕ)) h)), ite_eq_right fun h => hkk h.2.2]
    · rw [ite_eq_right (fun h => hmm (congrArg (fun x : T.tab.κ n => (x.2.1 : ℕ)) h)), ite_eq_right fun h => hmm h.2.1]
  · rw [ite_eq_right (fun h => hj (congrArg Sigma.fst h)), ite_eq_right fun h => hj h.1]

/-- **The matrix elements**: `⟨L m', S k'|o_(t t')|L' m, S' k⟩ = ⟨kL t, L' m|L m'⟩ ⟨kS t', S' k|S k'⟩ R`. -/
theorem elem {G H : Six} {N : ℕ} (h : T.OK G H N) {o : Op2} {R : ℕ → Rows} (ho : Holds Φ o R) (n : ℕ) {t t' : ℕ}
    (ht : t ≤ o.spL T.e) (ht' : t' ≤ o.spS T.f) (c : Fin (T.L.nt (o.tgt n))) (p : Fin (T.L.nt n)) {m k m' k' : ℕ}
    (hm : m ≤ T.L.lt n p) (hk : k ≤ T.L.sp n p) (hm' : m' ≤ T.L.lt (o.tgt n) c) (hk' : k' ≤ T.L.sp (o.tgt n) c) :
    ⟪T.st Φ (o.tgt n) c m' k', opF Φ o t t' (T.st Φ n p m k)⟫_ℂ =
      (we2 (o.spL T.e) (o.spS T.f) (T.L.lt n p) (T.L.sp n p) (T.L.lt (o.tgt n) c) (T.L.sp (o.tgt n) c) t t' m k m' k'
        (val (R n) c p) : ℂ) := by
  rw [(ho n).2 t ht t' ht' p m hm k hk, inner_sum,
    Finset.sum_eq_single (⟨c, ⟨m', Nat.lt_succ_of_le hm'⟩, ⟨k', Nat.lt_succ_of_le hk'⟩⟩ : Comp (T.Lf (o.tgt n)) (T.Sf (o.tgt n)))
      (fun d _ hd => ?_) (by simp)]
  · rw [inner_smul_right, orth Φ h _ _ _ hm' hk' hm' hk', ite_eq_left ⟨rfl, rfl, rfl⟩, mul_one]
  · rw [inner_smul_right, orth Φ h _ _ _ hm' hk' (Nat.lt_succ_iff.1 d.2.1.2) (Nat.lt_succ_iff.1 d.2.2.2), ite_eq_right, mul_zero]
    rintro ⟨h1, h2, h3⟩
    obtain ⟨d, a, b⟩ := d
    obtain rfl : c = d := h1
    exact hd (by rw [show a = ⟨m', Nat.lt_succ_of_le hm'⟩ from Fin.ext h2.symm,
      show b = ⟨k', Nat.lt_succ_of_le hk'⟩ from Fin.ext h3.symm])

end Fock

end Dat2

end LSKer
