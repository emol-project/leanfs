import LeanFS.SixJFast

/-!
# Numbers `(n / d) √r` in integers, for the kernel

The kernel evaluates its arguments by name, and an operation of rational numbers costs it milliseconds. Here a number is
a triple `(n, d, r)` of integers, every intermediate result is evaluated before it is used (`RS.force`, `forceZ`), and the
functions pass their result to a continuation `f`.
* `evI n d r = (n / d) √r`; `toT` : a list of triples as a sum of square roots (`RadSum`).
* `mulK`, `addK` : product, and sum of multiples of one square root (`addK` is `false` when the sum is not of this kind).
* `cgK`, `U6K` : the Clebsch–Gordan coefficient and the recoupling factor `recU`.
* `loopR`, **`loopR_sound`** : the sum over the intermediate terms of the product formula.
-/

open Finset RacahGeneral
open RS (force force_eq)
open SixJFast

namespace RI

/-- `(n / d) √r`. -/
abbrev I3 := ℤ × ℕ × ℕ

/-- `(n / d) √r`. -/
noncomputable def evI (n : ℤ) (d r : ℕ) : ℝ := (n : ℝ) / d * √(r : ℝ)

/-- A list of triples as a sum of square roots. -/
def toT (l : List I3) : RS.T := l.map fun x => ((x.1 : ℚ) / x.2.1, x.2.2)

@[simp] lemma ev_toT_nil : RS.ev (toT []) = 0 := rfl

lemma ev_toT_one (n : ℤ) (d r : ℕ) : RS.ev (toT [(n, d, r)]) = evI n d r := by simp [toT, RS.ev, evI]

/-- `f z`, with `z` evaluated first by the kernel. -/
def forceZ {A : Type} (z : ℤ) (f : ℤ → A) : A := match z with
  | .ofNat n => force n fun n => f (.ofNat n)
  | .negSucc n => force n fun n => f (.negSucc n)

@[simp] lemma forceZ_eq {A : Type} (z : ℤ) (f : ℤ → A) : forceZ z f = f z := by cases z <;> simp [forceZ]

/-- The test for zero. -/
def isZ0 : ℤ → Bool
  | .ofNat n => Nat.beq n 0
  | .negSucc _ => false

lemma isZ0_sound : ∀ {z : ℤ}, isZ0 z = true → z = 0
  | .ofNat _, h => congrArg Int.ofNat (Nat.eq_of_beq_eq_true h)
  | .negSucc _, h => absurd h Bool.false_ne_true

/-! ### Product and sum -/

/-- The product. -/
def mulK (n₁ : ℤ) (d₁ r₁ : ℕ) (n₂ : ℤ) (d₂ r₂ : ℕ) (f : ℤ → ℕ → ℕ → Bool) : Bool :=
  force (Nat.gcd r₁ r₂) fun g => forceZ (n₁ * n₂ * (g : ℤ)) fun n => force (d₁ * d₂) fun d =>
    force ((r₁ / g) * (r₂ / g)) fun r => f n d r

lemma mulK_sound {n₁ n₂ : ℤ} {d₁ r₁ d₂ r₂ : ℕ} {f : ℤ → ℕ → ℕ → Bool} (h : mulK n₁ d₁ r₁ n₂ d₂ r₂ f = true) :
    ∃ n d r, f n d r = true ∧ evI n d r = evI n₁ d₁ r₁ * evI n₂ d₂ r₂ := by
  simp only [mulK, force_eq, forceZ_eq] at h
  refine ⟨_, _, _, h, ?_⟩
  have e := RS.ev_mulT ((n₁ : ℚ) / d₁, r₁) ((n₂ : ℚ) / d₂, r₂)
  simp only [RS.mulT, force_eq] at e
  simp only [evI]
  push_cast at e ⊢
  rw [← e]
  ring

/-- `(N / D) √r₀ + (n / d) √r` as a multiple of `√r₀` (of `√r` when `r₀ = 0`). -/
def addK (r₀ : ℕ) (N : ℤ) (D : ℕ) (n : ℤ) (d r : ℕ) (f : ℕ → ℤ → ℕ → Bool) : Bool :=
  if isZ0 n then f r₀ N D else
    Nat.blt 0 d && if Nat.beq r₀ 0 then f r n d else
      force (r * r₀) fun u => force (Nat.sqrt u) fun s => Nat.beq (s * s) u &&
        forceZ (N * ((d * r₀ : ℕ) : ℤ) + n * ((s * D : ℕ) : ℤ)) fun N' => force (D * (d * r₀)) fun D' => f r₀ N' D'

lemma addK_sound {r₀ D d r : ℕ} {N n : ℤ} {f : ℕ → ℤ → ℕ → Bool} (h : addK r₀ N D n d r f = true) (hD : 0 < D) :
    ∃ r₀' N' D', 0 < D' ∧ f r₀' N' D' = true ∧ evI N' D' r₀' = evI N D r₀ + evI n d r := by
  unfold addK at h
  split_ifs at h with h0 h1
  · exact ⟨r₀, N, D, hD, h, by rw [isZ0_sound h0]; simp [evI]⟩
  · obtain ⟨hd, h⟩ := Bool.and_eq_true_iff.1 h
    refine ⟨r, n, d, Nat.blt_eq.mp hd, h, ?_⟩
    rw [Nat.eq_of_beq_eq_true h1]
    simp [evI]
  · obtain ⟨hd, h⟩ := Bool.and_eq_true_iff.1 h
    simp only [force_eq, forceZ_eq] at h
    obtain ⟨hs, h⟩ := Bool.and_eq_true_iff.1 h
    have hd' : 0 < d := Nat.blt_eq.mp hd
    have hr : 0 < r₀ := Nat.pos_of_ne_zero fun e => h1 (Nat.beq_eq.mpr e)
    refine ⟨r₀, _, _, by positivity, h, ?_⟩
    have hs' : Nat.sqrt (r * r₀) * Nat.sqrt (r * r₀) = r * r₀ := Nat.eq_of_beq_eq_true hs
    generalize Nat.sqrt (r * r₀) = s at hs' ⊢
    have hrR : (0 : ℝ) < r₀ := by exact_mod_cast hr
    have e1 : √(r : ℝ) * √(r₀ : ℝ) = s := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg r)]
      have : ((r : ℝ) * r₀) = (s : ℝ) * s := by exact_mod_cast hs'.symm
      rw [this, Real.sqrt_mul_self (Nat.cast_nonneg _)]
    have e2 : √(r : ℝ) = s / r₀ * √(r₀ : ℝ) := by
      rw [← e1, div_mul_eq_mul_div, mul_assoc, Real.mul_self_sqrt hrR.le, mul_div_assoc, div_self hrR.ne', mul_one]
    have hDR : (0 : ℝ) < D := by exact_mod_cast hD
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd'
    simp only [evI]
    rw [e2]
    push_cast
    field_simp

/-! ### The coefficients -/

/-- `(q / w) √(u / v)`. -/
def sqrtK (q : ℤ) (w u v : ℕ) (f : ℤ → ℕ → ℕ → Bool) : Bool :=
  force u fun u => force v fun v => force (Nat.gcd u v) fun g => force (v / g) fun v' => forceZ q fun q =>
    force (w * v') fun d => force (u / g * v') fun r => f q d r

lemma sqrtK_sound {q : ℤ} {w u v : ℕ} {f : ℤ → ℕ → ℕ → Bool} (h : sqrtK q w u v f = true) :
    ∃ n d r, f n d r = true ∧ evI n d r = RS.ev (sqrtD q w u v) := by
  simp only [sqrtK, force_eq, forceZ_eq] at h
  refine ⟨_, _, _, h, ?_⟩
  simp [evI, sqrtD, RS.ev]

/-- The recoupling factor. -/
def U6K (e₁ e₂ π z₀ z₁ z : ℕ) (f : ℤ → ℕ → ℕ → Bool) : Bool :=
  sqrtK (sgn ((e₁ + e₂ + z₀ + z) / 2) (fac ((e₁ + e₂ + π) / 2 + 1) * S6 e₁ e₂ π z₀ z z₁)) (den6 e₁ e₂ π z₀ z z₁)
    ((π + 1) * (z₁ + 1) * (triN e₁ e₂ π * triN e₁ z z₁ * triN z₀ e₂ z₁ * triN z₀ z π))
    (triD e₁ e₂ π * triD e₁ z z₁ * triD z₀ e₂ z₁ * triD z₀ z π) f

lemma U6K_sound {e₁ e₂ π z₀ z₁ z : ℕ} {f : ℤ → ℕ → ℕ → Bool} (h : U6K e₁ e₂ π z₀ z₁ z f = true) :
    ∃ n d r, f n d r = true ∧ evI n d r = recU e₁ e₂ π z₀ z₁ z := by
  obtain ⟨n, d, r, h1, h2⟩ := sqrtK_sound h
  refine ⟨n, d, r, h1, h2.trans ?_⟩
  rw [← ev_U6]
  simp only [U6, force_eq]

/-- The Clebsch–Gordan coefficient, where it can be different from zero (`false` elsewhere). -/
def cgK (n₁ n₂ p a b q : ℕ) (f : ℤ → ℕ → ℕ → Bool) : Bool :=
  Nat.beq (a + b) (p + q) && (Nat.ble p n₁ && Nat.ble p n₂) &&
    sqrtK (alt (trmC n₁ n₂ p a b) (p + 1)) (fac p * fac (n₁ - p) * fac (n₂ - p))
      ((n₁ + n₂ - 2 * p + 1) * fac (n₁ - p) * fac (n₂ - p) * fac p * fac (n₁ + n₂ - 2 * p - q) * fac q * fac a *
        fac (n₁ - a) * fac b * fac (n₂ - b)) (fac (n₁ + n₂ - p + 1)) f

lemma cgK_sound {n₁ n₂ p a b q : ℕ} {f : ℤ → ℕ → ℕ → Bool} (h : cgK n₁ n₂ p a b q f = true) :
    ∃ n d r, f n d r = true ∧ evI n d r = cg n₁ n₂ p a b q := by
  obtain ⟨h0, h⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h0
  obtain ⟨n, d, r, h3, h4⟩ := sqrtK_sound h
  refine ⟨n, d, r, h3, h4.trans ?_⟩
  rw [← ev_cgF]
  simp only [cgF, force_eq]
  rw [ite_eq_left h1, ite_eq_left h2]

/-! ### The sum over the intermediate terms -/

/-- The sum over the terms `J` between the two factors of `R_x (J) R_y (J) recU`, from the row of `x` and the rows of `y`;
the result goes to `fin`. The triangles of the elements that are not zero are checked. -/
def loopR (ex ey k Jp Jc jp : ℕ) (fin : ℕ → ℤ → ℕ → Bool) :
    List (ℕ × ℕ) → List (List I3) → List (List (List I3)) → ℕ → ℤ → ℕ → Bool
  | t :: Js, a :: l₁, b :: l₂, r₀, N, D => match a with
    | [] => loopR ex ey k Jp Jc jp fin Js l₁ l₂ r₀ N D
    | [(n₁, d₁, r₁)] => match b.getD jp [] with
      | [] => loopR ex ey k Jp Jc jp fin Js l₁ l₂ r₀ N D
      | [(n₂, d₂, r₂)] => force t.2 fun J => (Tri ex J Jc && Tri ey Jp J) && U6K ex ey k Jp J Jc fun n₃ d₃ r₃ =>
        mulK n₁ d₁ r₁ n₂ d₂ r₂ fun n d r => mulK n d r n₃ d₃ r₃ fun n d r =>
          addK r₀ N D n d r (loopR ex ey k Jp Jc jp fin Js l₁ l₂)
      | _ => false
    | _ => false
  | _, _, _, r₀, N, D => fin r₀ N D

theorem loopR_sound {ex ey k Jp Jc jp : ℕ} {fin : ℕ → ℤ → ℕ → Bool} : ∀ (Js : List (ℕ × ℕ)) (l₁ : List (List I3))
    (l₂ : List (List (List I3))) (r₀ : ℕ) (N : ℤ) (D : ℕ), loopR ex ey k Jp Jc jp fin Js l₁ l₂ r₀ N D = true → 0 < D →
    (∀ r < Js.length, l₁.getD r [] = [] ∨ (l₂.getD r []).getD jp [] = [] ∨
      (Tri ex (Js.getD r (0, 0)).2 Jc = true ∧ Tri ey Jp (Js.getD r (0, 0)).2 = true)) ∧
    ∃ r₀' N' D', 0 < D' ∧ fin r₀' N' D' = true ∧ evI N' D' r₀' = evI N D r₀ + ∑ r ∈ range Js.length,
      RS.ev (toT (l₁.getD r [])) * RS.ev (toT ((l₂.getD r []).getD jp [])) *
        recU ex ey k Jp (Js.getD r (0, 0)).2 Jc := by
  intro Js
  induction Js with
  | nil =>
    intro l₁ l₂ r₀ N D h hD
    simp only [loopR] at h
    exact ⟨fun r hr => absurd hr (Nat.not_lt_zero r), r₀, N, D, hD, h, by simp⟩
  | cons t Js ih =>
    intro l₁ l₂ r₀ N D h hD
    match l₁, l₂ with
    | [], l₂ =>
      simp only [loopR] at h
      exact ⟨fun r _ => Or.inl (by simp), r₀, N, D, hD, h, by simp⟩
    | a :: l₁, [] =>
      simp only [loopR] at h
      exact ⟨fun r _ => Or.inr (Or.inl (by simp)), r₀, N, D, hD, h, by simp⟩
    | a :: l₁, b :: l₂ =>
      -- the step: the first term, and the rest from the state after it
      have step : ∀ (r₁ : ℕ) (N₁ : ℤ) (D₁ : ℕ), 0 < D₁ → loopR ex ey k Jp Jc jp fin Js l₁ l₂ r₁ N₁ D₁ = true →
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
      unfold loopR at h
      split at h
      · exact step _ _ _ hD h (by simp) (Or.inl rfl)
      · rename_i n₁ d₁ r₁
        split at h
        · rename_i hb
          exact step _ _ _ hD h (by rw [hb]; simp) (Or.inr (Or.inl hb))
        · rename_i n₂ d₂ r₂ hb
          rw [force_eq] at h
          obtain ⟨ht, h⟩ := Bool.and_eq_true_iff.1 h
          obtain ⟨n₃, d₃, r₃, h, e3⟩ := U6K_sound h
          obtain ⟨n, d, r, h, e4⟩ := mulK_sound h
          obtain ⟨n', d', r', h, e5⟩ := mulK_sound h
          obtain ⟨r₂', N₂, D₂, hD₂, h, e6⟩ := addK_sound h hD
          refine step _ _ _ hD₂ h ?_ (Or.inr (Or.inr (Bool.and_eq_true_iff.1 ht)))
          rw [e6, e5, e4, e3, hb, ev_toT_one, ev_toT_one]
        · exact absurd h Bool.false_ne_true
      · exact absurd h Bool.false_ne_true

/-- The test of `(a / D) √r₀ = (b / d) √r` by the squares. -/
def sqEq (a D r₀ b d r : ℕ) : Bool := Nat.beq (a * a * r₀ * (d * d)) (b * b * r * (D * D))

lemma sqEq_sound {a D r₀ b d r : ℕ} (h : sqEq a D r₀ b d r = true) (hD : 0 < D) (hd : 0 < d) :
    (a : ℝ) / D * √(r₀ : ℝ) = b / d * √(r : ℝ) := by
  have e : ((a : ℝ) * a * r₀ * (d * d)) = b * b * r * (D * D) := by exact_mod_cast Nat.eq_of_beq_eq_true h
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
  field_simp
  linear_combination e

/-- The test of `(N / D) √r₀ = (n / d) √r`: the signs and the squares. -/
def eqK (N : ℤ) (D r₀ : ℕ) (n : ℤ) (d r : ℕ) : Bool := match N, n with
  | .ofNat a, .ofNat b => sqEq a D r₀ b d r
  | .negSucc a, .negSucc b => sqEq (a + 1) D r₀ (b + 1) d r
  | _, _ => false

lemma eqK_sound : ∀ {N : ℤ} {D r₀ : ℕ} {n : ℤ} {d r : ℕ}, eqK N D r₀ n d r = true → 0 < D → 0 < d →
    evI N D r₀ = evI n d r
  | .ofNat a, _, _, .ofNat b, _, _, h, hD, hd => by
    have := sqEq_sound h hD hd
    simpa [evI] using this
  | .negSucc a, _, _, .negSucc b, _, _, h, hD, hd => by
    have := sqEq_sound h hD hd
    simp only [evI, Int.cast_negSucc]
    push_cast at this ⊢
    linear_combination -this
  | .ofNat _, _, _, .negSucc _, _, _, h, _, _ => absurd h Bool.false_ne_true
  | .negSucc _, _, _, .ofNat _, _, _, h, _, _ => absurd h Bool.false_ne_true

/-- The end of the sum: it is the number `l`. -/
def finR (l : List I3) (r₀ : ℕ) (N : ℤ) (D : ℕ) : Bool := match l with
  | [] => isZ0 N
  | [(n, d, r)] => Nat.blt 0 d && eqK N D r₀ n d r
  | _ => false

lemma finR_sound {l : List I3} {r₀ : ℕ} {N : ℤ} {D : ℕ} (h : finR l r₀ N D = true) (hD : 0 < D) :
    evI N D r₀ = RS.ev (toT l) := by
  unfold finR at h
  split at h
  · rw [isZ0_sound h]; simp [evI]
  · obtain ⟨hd, h⟩ := Bool.and_eq_true_iff.1 h
    rw [ev_toT_one, eqK_sound h hD (Nat.blt_eq.mp hd)]
  · exact absurd h Bool.false_ne_true

end RI
