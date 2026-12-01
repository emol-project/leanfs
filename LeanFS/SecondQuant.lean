import LeanFS.Su2Coupling
import Mathlib.Tactic

/-!
# The second-quantized reference, and conventions compared with it

Part 1 (any algebra with anticommutation relations): `Û X = ∑ X i j a†_i a_j` respects
commutators.

Part 2: the `j = 3/2` shell, as explicit operators on the 16-dimensional Fock space. The
reference (creation operators, scalar products, operators) uses no coupling coefficients.
Against it we check: Racah's Clebsch–Gordan coefficients, the CFP `j³ ← j² j` with their
relative sign (Redmond's formula with Racah's 6j), the pair interaction, and the phases of
particle–hole conjugation `j¹ ↔ j³`. Then the statements are made for all scales of couplings.

The one-electron basis `v_k` is not normalized: `⟨v_k, v_k⟩ = binom(3, k)`. The annihilators
`an k` are dual to `cr k`.
-/

open Matrix

namespace SecondQuant

/-! ## Part 1: general -/

section General

variable {A ι : Type*} [Ring A] [Algebra ℚ A] [Fintype ι] [DecidableEq ι]

/-- Canonical anticommutation relations. -/
structure CAR (c d : ι → A) : Prop where
  cc : ∀ i j, c i * c j = -(c j * c i)
  dd : ∀ i j, d i * d j = -(d j * d i)
  dc : ∀ i j, d i * c j = (if i = j then 1 else 0) - c j * d i

/-- The one-body operator of a matrix. -/
def oneBody (c d : ι → A) (X : Matrix ι ι ℚ) : A := ∑ i, ∑ j, X i j • (c i * d j)

omit [Fintype ι] [Algebra ℚ A] in
lemma comm_pair {c d : ι → A} (h : CAR c d) (i j k l : ι) :
    (c i * d j) * (c k * d l) - (c k * d l) * (c i * d j)
      = (if j = k then c i * d l else 0) - (if l = i then c k * d j else 0) := by
  have e1 : (c i * d j) * (c k * d l) = (if j = k then c i * d l else 0)
      - c i * c k * (d j * d l) := by
    rw [mul_assoc, ← mul_assoc (d j), h.dc, sub_mul, mul_sub]
    split_ifs <;> simp [mul_assoc]
  have e2 : (c k * d l) * (c i * d j) = (if l = i then c k * d j else 0)
      - c k * c i * (d l * d j) := by
    rw [mul_assoc, ← mul_assoc (d l), h.dc, sub_mul, mul_sub]
    split_ifs <;> simp [mul_assoc]
  rw [e1, e2, h.cc k i, h.dd l j]
  simp

/-- `Û` respects commutators: the reference operators form the same Lie algebra. -/
theorem oneBody_comm {c d : ι → A} (h : CAR c d) (X Y : Matrix ι ι ℚ) :
    oneBody c d X * oneBody c d Y - oneBody c d Y * oneBody c d X
      = oneBody c d (X * Y - Y * X) := by
  have expand : oneBody c d X * oneBody c d Y
      = ∑ i, ∑ j, ∑ k, ∑ l, (X i j * Y k l) • ((c i * d j) * (c k * d l)) := by
    rw [oneBody, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [oneBody, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => smul_mul_smul_comm _ _ _ _
  have swap : oneBody c d Y * oneBody c d X
      = ∑ i, ∑ j, ∑ k, ∑ l, (X i j * Y k l) • ((c k * d l) * (c i * d j)) := by
    change oneBody c d Y * (∑ i, ∑ j, X i j • (c i * d j)) = _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [oneBody, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_mul_smul_comm, mul_comm (Y k l)]
  have h1 : ∑ i, ∑ j, ∑ k, ∑ l, (X i j * Y k l) • (if j = k then c i * d l else 0)
      = oneBody c d (X * Y) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.mul_apply, Finset.sum_smul]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) Finset.sum_comm
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [Ne.symm hk]
    · simp
  have h2 : ∑ i, ∑ j, ∑ k, ∑ l, (X i j * Y k l) • (if l = i then c k * d j else 0)
      = oneBody c d (Y * X) := by
    simp only [oneBody, Matrix.mul_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => Finset.sum_comm) ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp [mul_comm]
    · intro l _ hl
      simp [hl]
    · simp
  have h3 : oneBody c d (X * Y - Y * X) = oneBody c d (X * Y) - oneBody c d (Y * X) := by
    simp only [oneBody, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]
  rw [expand, swap, h3, ← h1, ← h2]
  simp only [← Finset.sum_sub_distrib, ← smul_sub, comm_pair h]

end General

/-! ## Part 2: the `j = 3/2` shell -/

/-- Fock space: the bits of `s` are the occupied orbitals `k = j - m`. -/
abbrev Fock := Fin 16 → ℚ

/-- Sign `(-1)^(number of occupied orbitals below k)`. -/
def sgn (k s : ℕ) : ℚ := if ((List.range k).countP fun i => s.testBit i) % 2 = 0 then 1 else -1

/-- Creation operator. -/
def cr (k : Fin 4) (v : Fock) : Fock := fun s =>
  if (s : ℕ).testBit k then sgn k s * v ⟨s - 2 ^ (k : ℕ), lt_of_le_of_lt (Nat.sub_le _ _) s.2⟩ else 0

/-- Annihilation operator (dual to `cr`). -/
def an (k : Fin 4) (v : Fock) : Fock := fun s =>
  if (s : ℕ).testBit k then 0 else sgn k s * v (Fin.ofNat 16 (s + 2 ^ (k : ℕ)))

def crL (k : Fin 4) : Fock →ₗ[ℚ] Fock where
  toFun := cr k
  map_add' v w := by ext s; simp only [cr, Pi.add_apply]; split_ifs <;> ring
  map_smul' c v := by ext s; simp only [cr, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

def anL (k : Fin 4) : Fock →ₗ[ℚ] Fock where
  toFun := an k
  map_add' v w := by ext s; simp only [an, Pi.add_apply]; split_ifs <;> ring
  map_smul' c v := by ext s; simp only [an, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

/-- A basis vector (one determinant). -/
def det (t : Fin 16) : Fock := fun s => if s = t then 1 else 0

lemma fock_ext {f g : Fock →ₗ[ℚ] Fock} (h : ∀ t s, f (det t) s = g (det t) s) : f = g := by
  refine LinearMap.pi_ext' fun t => LinearMap.ext_ring ?_
  have hd : (LinearMap.single ℚ (fun _ : Fin 16 => ℚ) t) 1 = det t := by
    ext s; simp [det, Pi.single_apply]
  show f (LinearMap.single ℚ (fun _ : Fin 16 => ℚ) t 1) = g (LinearMap.single ℚ (fun _ : Fin 16 => ℚ) t 1)
  rw [hd]
  exact funext (h t)

/-- The explicit operators satisfy the anticommutation relations. -/
theorem car : CAR (A := Module.End ℚ Fock) crL anL where
  cc i j := fock_ext fun t s => by
    have : ∀ i j t s, cr i (cr j (det t)) s = -(cr j (cr i (det t)) s) := by decide +kernel
    exact this i j t s
  dd i j := fock_ext fun t s => by
    have : ∀ i j t s, an i (an j (det t)) s = -(an j (an i (det t)) s) := by decide +kernel
    exact this i j t s
  dc i j := fock_ext fun t s => by
    have : ∀ i j t s, an i (cr j (det t)) s
        = (if i = j then det t s else 0) - cr j (an i (det t)) s := by decide +kernel
    have h := this i j t s
    by_cases hij : i = j
    · rw [ite_eq_left hij] at h ⊢; exact h
    · rw [ite_eq_right hij] at h ⊢; exact h

/-- The one-body operator, as a function. -/
def U (X : Matrix (Fin 4) (Fin 4) ℚ) (v : Fock) : Fock := fun s =>
  ∑ i, ∑ j, if X i j = 0 then 0 else X i j * cr i (an j v) s

lemma U_eq (X : Matrix (Fin 4) (Fin 4) ℚ) (v : Fock) : U X v = oneBody crL anL X v := by
  ext s
  simp only [U, oneBody, LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply,
    Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · rw [h, zero_mul]
  · rfl

/-- Scalar product of Fock space: determinants are orthogonal, with the product of the norms
`binom(3, k)` of the occupied orbitals. -/
def wt (s : Fin 16) : ℚ := ∏ k : Fin 4, if (s : ℕ).testBit k then ((Nat.choose 3 k : ℕ) : ℚ) else 1
def ip (v w : Fock) : ℚ := ∑ s, if v s = 0 then 0 else v s * w s * wt s

/-- `cr k` is adjoint to `binom(3,k) an k`. -/
theorem cr_adjoint : ∀ k t t', ip (cr k (det t)) (det t') =
    (Nat.choose 3 k : ℕ) * ip (det t) (an k (det t')) := by decide +kernel

/-! ### Coupled states built with Racah's coefficients -/

open Su2Coupling

/-- Vacuum. -/
def vac : Fock := det 0

/-- Pair creation operator `∑ R_Q(a, b) a†_a a†_b`, total spin `3 - p`. -/
def pair (p Q : ℕ) (v : Fock) : Fock := fun s =>
  ∑ a : Fin 4, ∑ b : Fin 4, if (a : ℕ) + b = p + Q then
    racahV 3 3 p Q (a, b) * cr a (cr b v) s else 0

/-- Explicit pair operators for `J = 0` and `J = 2`, coefficients of `a†_a a†_b`, `a < b`. -/
def pairC : ℕ → ℕ → Fin 4 → Fin 4 → ℚ
  | 3, 0, 0, 3 => 12
  | 3, 0, 1, 2 => -4
  | 1, 0, 0, 1 => 6
  | 1, 1, 0, 2 => 12
  | 1, 2, 0, 3 => 18
  | 1, 2, 1, 2 => 6
  | 1, 3, 1, 3 => 12
  | 1, 4, 2, 3 => 6
  | _, _, _, _ => 0

/-- The sum over `a, b` with Racah's coefficients is `pairC` (both orders `a b` and `b a`). -/
theorem pairC_eq : ∀ p ∈ [1, 3], ∀ Q ≤ 6 - 2 * p, ∀ a b : Fin 4, a < b →
    racahV 3 3 p Q (a, b) - racahV 3 3 p Q (b, a) = pairC p Q a b := by
  decide +kernel

/-- Odd `J` do not exist for two equivalent electrons: the coefficients are symmetric. -/
theorem pair_odd : ∀ p ∈ [0, 2], ∀ Q ≤ 6 - 2 * p, ∀ a b : Fin 4,
    racahV 3 3 p Q (a, b) = racahV 3 3 p Q (b, a) := by
  decide +kernel

/-- `(j²(J') j) J = 3/2` with `J' = 3 - p`, built with Racah's coefficients twice. -/
def three (p q : ℕ) : Fock := fun s =>
  ∑ Q : Fin (6 - 2 * p + 1), ∑ b : Fin 4, if (Q : ℕ) + b = (3 - p) + q then
    racahV (6 - 2 * p) 3 (3 - p) q (Q, b) * pair p Q (cr b vac) s else 0

/-- The determinant of the hole in orbital `3 - q`. -/
def hole : Fin 4 → Fin 16 := ![7, 11, 13, 14]
def holeC : Fin 4 → ℚ := ![1, 3, 3, 1]

/-- Values: both parents give the same state, with opposite signs. -/
theorem three_val : ∀ (q : Fin 4) (s : Fin 16),
    three 3 q s = -4 * holeC q * det (hole q) s ∧
    three 1 q s = 180 * holeC q * det (hole q) s := by
  decide +kernel

/-- The same states, as explicit vectors. -/
def th (q : Fin 4) : Fock := fun s => holeC q * det (hole q) s

theorem three0 (q : Fin 4) : three 3 q = (-4 : ℚ) • th q := by
  ext s; rw [(three_val q s).1]; simp [th, mul_assoc]
theorem three2 (q : Fin 4) : three 1 q = (180 : ℚ) • th q := by
  ext s; rw [(three_val q s).2]; simp [th, mul_assoc]

/-! ### Coefficients of fractional parentage -/

/-- Squared norm constant of `three p`: two for the pair, and the two Racah isometries. -/
def nrm (p : ℕ) : ℚ := normK (6 - 2 * p) 3 (3 - p) * (2 * normK 3 3 p)

/-- `CFP²` from the reference: `⟨S, S⟩ / 3`, `S` normalized. -/
def cfpSq (p q : ℕ) : ℚ := ip (three p q) (three p q) / (3 * nrm p * (Nat.choose 3 q : ℕ))

/-- Signed square of the product of the two CFP, from the reference. -/
def cfpCross (q : ℕ) : ℚ :=
  ip (three 3 q) (three 1 q) * |ip (three 3 q) (three 1 q)| /
    (9 * (Nat.choose 3 q : ℕ) ^ 2 * nrm 3 * nrm 1)

lemma ip_smul : ∀ (x y : ℚ) (v : Fock), ip (x • v) (y • v) = x * y * ip v v := by
  intro x y v
  simp only [ip, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hv : v s = 0
  · simp [hv]
  · by_cases hx : x = 0
    · simp [hx]
    · simp [hv, hx]; ring

theorem cfp_reference : ∀ q : Fin 4,
    cfpSq 3 q = 1 / 6 ∧ cfpSq 1 q = 5 / 6 ∧ cfpCross q = -5 / 36 := by
  intro q
  have h : ∀ q : Fin 4, ip (th q) (th q) = 9 * (Nat.choose 3 q : ℕ) := by decide +kernel
  have n3 : nrm 3 = 288 := by decide +kernel
  have n1 : nrm 1 = 116640 := by decide +kernel
  have hc : ((Nat.choose 3 q : ℕ) : ℚ) ≠ 0 := by
    have : ∀ q : Fin 4, ((Nat.choose 3 q : ℕ) : ℚ) ≠ 0 := by decide +kernel
    exact this q
  simp only [cfpSq, cfpCross, three0, three2, ip_smul, h, n3, n1]
  refine ⟨by field_simp; norm_num, by field_simp; norm_num, ?_⟩
  rw [abs_of_neg]
  · field_simp; norm_num
  · have : (0 : ℚ) < (Nat.choose 3 q : ℕ) := lt_of_le_of_ne (by positivity) (Ne.symm hc)
    linarith

/-- **CFP under a change of convention**: the couplings through `J' = 0, 2` are scaled by `g₀, g₂`
and normalized again. The squares do not change; the relative sign changes with `g₀ g₂`. -/
theorem cfp_gauge (g₀ g₂ : ℚ) (h₀ : g₀ ≠ 0) (h₂ : g₂ ≠ 0) (q : Fin 4) :
    ip (g₀ • three 3 q) (g₀ • three 3 q) / (3 * (g₀ ^ 2 * nrm 3) * (Nat.choose 3 q : ℕ)) = 1 / 6 ∧
    ip (g₂ • three 1 q) (g₂ • three 1 q) / (3 * (g₂ ^ 2 * nrm 1) * (Nat.choose 3 q : ℕ)) = 5 / 6 ∧
    ip (g₀ • three 3 q) (g₂ • three 1 q) * |ip (g₀ • three 3 q) (g₂ • three 1 q)| /
      (9 * (Nat.choose 3 q : ℕ) ^ 2 * (g₀ ^ 2 * nrm 3) * (g₂ ^ 2 * nrm 1))
      = (if 0 < g₀ * g₂ then 1 else -1) * (-5 / 36) := by
  have hip : ∀ (x y : ℚ) (v w : Fock), ip (x • v) (y • w) = x * y * ip v w := by
    intro x y v w
    simp only [ip, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hv : v s = 0
    · simp [hv]
    · by_cases hx : x = 0
      · simp [hx]
      · simp [hv, hx]; ring
  obtain ⟨a, b, c⟩ := cfp_reference q
  simp only [cfpSq, cfpCross] at a b c
  have hsq : ∀ g X Y Z : ℚ, g ≠ 0 → g * g * X / (3 * (g ^ 2 * Y) * Z) = X / (3 * Y * Z) := by
    intro g X Y Z hg
    rw [show g * g * X = (g * g) * X by ring,
      show 3 * (g ^ 2 * Y) * Z = (g * g) * (3 * Y * Z) by ring,
      mul_div_mul_left _ _ (mul_ne_zero hg hg)]
  refine ⟨?_, ?_, ?_⟩
  · rw [hip, hsq _ _ _ _ h₀, a]
  · rw [hip, hsq _ _ _ _ h₂, b]
  · rw [hip, abs_mul]
    have hne : g₀ * g₂ ≠ 0 := mul_ne_zero h₀ h₂
    have hs : g₀ * g₂ * |g₀ * g₂| = (if 0 < g₀ * g₂ then 1 else -1) * ((g₀ * g₂) * (g₀ * g₂)) := by
      split_ifs with hp
      · rw [abs_of_pos hp]; ring
      · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hp) hne)]; ring
    rw [← c]
    set I := ip (three 3 q) (three 1 q)
    rw [show g₀ * g₂ * I * (|g₀ * g₂| * |I|) = (g₀ * g₂ * |g₀ * g₂|) * (I * |I|) by ring, hs,
      show (if 0 < g₀ * g₂ then (1 : ℚ) else -1) * ((g₀ * g₂) * (g₀ * g₂)) * (I * |I|)
        = ((g₀ * g₂) * (g₀ * g₂)) * ((if 0 < g₀ * g₂ then 1 else -1) * (I * |I|)) by ring,
      show 9 * ((Nat.choose 3 q : ℕ) : ℚ) ^ 2 * (g₀ ^ 2 * nrm 3) * (g₂ ^ 2 * nrm 1)
        = ((g₀ * g₂) * (g₀ * g₂)) * (9 * ((Nat.choose 3 q : ℕ) : ℚ) ^ 2 * nrm 3 * nrm 1) by ring,
      mul_div_mul_left _ _ (mul_ne_zero hne hne), mul_div_assoc]

/-- Racah's 6j `{j j J₁; j j J₂}` for `j = 3/2` (rational, each triangle factor occurs twice). -/
def tri (J : ℕ) : ℚ := ((3 - J).factorial * J.factorial * J.factorial : ℕ) / ((J + 4).factorial : ℕ)
def sixj (J₁ J₂ : ℕ) : ℚ := tri J₁ * tri J₂ * ∑ t ∈ Finset.range 7,
  if 3 + J₁ ≤ t ∧ 3 + J₂ ≤ t ∧ t ≤ 6 ∧ t ≤ 3 + J₁ + J₂ then
    (-1) ^ t * ((t + 1).factorial : ℚ) / ((t - 3 - J₁).factorial ^ 2 * (t - 3 - J₂).factorial ^ 2 *
      (6 - t).factorial * (3 + J₁ + J₂ - t).factorial ^ 2 : ℕ)
  else 0

/-- **Redmond's formula** `3 x_{J₁} x_{J₂} = δ + 2 √((2J₁+1)(2J₂+1)) {j j J₁; j j J₂}` agrees with
the reference, including the relative sign. -/
theorem redmond_agrees : ∀ q : Fin 4,
    3 * cfpSq 3 q = 1 + 2 * sixj 0 0 ∧ 3 * cfpSq 1 q = 1 + 2 * 5 * sixj 2 2 ∧
    9 * cfpCross q = 4 * 5 * sixj 0 2 * |sixj 0 2| := by
  have h0 : sixj 0 0 = -1 / 4 := by decide +kernel
  have h2 : sixj 2 2 = 3 / 20 := by decide +kernel
  have h1 : sixj 0 2 = -1 / 4 := by decide +kernel
  intro q
  obtain ⟨a, b, c⟩ := cfp_reference q
  rw [a, b, c, h0, h1, h2]
  norm_num [abs_of_neg]

/-! ### Pair interaction -/

/-- Pair creation with the explicit coefficients, and its adjoint. -/
def pc (p Q : ℕ) (v : Fock) : Fock := fun s =>
  ∑ a : Fin 4, ∑ b : Fin 4, if pairC p Q a b = 0 then 0 else pairC p Q a b * cr a (cr b v) s
def pcA (p Q : ℕ) (v : Fock) : Fock := fun s =>
  ∑ a : Fin 4, ∑ b : Fin 4, if pairC p Q a b = 0 then 0 else
    pairC p Q a b * (Nat.choose 3 a * Nat.choose 3 b : ℕ) * an b (an a v) s

/-- Projector interaction on pairs of spin `3 - p`, where the pair operators of a convention
are `g • pc`; the normalization is the one of the same convention. -/
def V (g : ℚ) (p : ℕ) (v : Fock) : Fock := fun s =>
  ∑ Q : Fin (6 - 2 * p + 1), (g * g) * pc p Q (pcA p Q v) s /
    (g ^ 2 * (2 * normK 3 3 p * (Nat.choose (6 - 2 * p) Q : ℕ)))

theorem V_gauge (g : ℚ) (hg : g ≠ 0) (p : ℕ) (v : Fock) : V g p v = V 1 p v := by
  ext s
  simp only [V]
  refine Finset.sum_congr rfl fun Q _ => ?_
  rw [pow_two, mul_div_mul_left _ _ (mul_ne_zero hg hg)]
  simp

/-- On two electrons, `V` is the projector on one `J`. -/
theorem V_pair : ∀ s : Fin 16,
    V 1 3 (pc 3 0 vac) s = pc 3 0 vac s ∧ V 1 1 (pc 3 0 vac) s = 0 ∧
    ∀ Q : Fin 5, V 1 1 (pc 1 Q vac) s = pc 1 Q vac s ∧ V 1 3 (pc 1 Q vac) s = 0 := by
  decide +kernel

/-- **Energy of `j³`, `J = 3/2`**: reference operator = `3 (x₀² V₀ + x₂² V₂)` with the CFP, for every
scale `g₀ g₂` of the pair couplings. -/
theorem energy_three (g₀ g₂ V₀ V₂ : ℚ) (h₀ : g₀ ≠ 0) (h₂ : g₂ ≠ 0) (q : Fin 4) :
    V₀ • V g₀ 3 (th q) + V₂ • V g₂ 1 (th q)
      = (3 * (cfpSq 3 q * V₀ + cfpSq 1 q * V₂)) • th q := by
  have h : ∀ (q : Fin 4) (s : Fin 16), V 1 3 (th q) s = 1 / 2 * th q s ∧
      V 1 1 (th q) s = 5 / 2 * th q s := by decide +kernel
  obtain ⟨a, b, -⟩ := cfp_reference q
  rw [V_gauge g₀ h₀, V_gauge g₂ h₂, a, b]
  ext s
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, (h q s).1, (h q s).2]
  ring

/-! ### Particle–hole phases -/

/-- Tensor operators `t^k_q` of one electron: `t^k_0 = e^k`, then `t_(q+1) = [f, t_q]`. -/
def tens : ℕ → ℕ → Matrix (Fin 4) (Fin 4) ℚ
  | 1, 0 => !![0, 3, 0, 0; 0, 0, 2, 0; 0, 0, 0, 1; 0, 0, 0, 0]
  | 1, 1 => !![-3, 0, 0, 0; 0, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 3]
  | 1, 2 => !![0, 0, 0, 0; -2, 0, 0, 0; 0, -4, 0, 0; 0, 0, -6, 0]
  | 2, 0 => !![0, 0, 6, 0; 0, 0, 0, 2; 0, 0, 0, 0; 0, 0, 0, 0]
  | 2, 1 => !![0, -12, 0, 0; 0, 0, 0, 0; 0, 0, 0, 4; 0, 0, 0, 0]
  | 2, 2 => !![12, 0, 0, 0; 0, -12, 0, 0; 0, 0, -12, 0; 0, 0, 0, 12]
  | 2, 3 => !![0, 0, 0, 0; 24, 0, 0, 0; 0, 0, 0, 0; 0, 0, -72, 0]
  | 2, 4 => !![0, 0, 0, 0; 0, 0, 0, 0; 48, 0, 0, 0; 0, 144, 0, 0]
  | 3, 0 => !![0, 0, 0, 6; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
  | 3, 1 => !![0, 0, -18, 0; 0, 0, 0, 6; 0, 0, 0, 0; 0, 0, 0, 0]
  | 3, 2 => !![0, 36, 0, 0; 0, 0, -36, 0; 0, 0, 0, 12; 0, 0, 0, 0]
  | 3, 3 => !![-36, 0, 0, 0; 0, 108, 0, 0; 0, 0, -108, 0; 0, 0, 0, 36]
  | 3, 4 => !![0, 0, 0, 0; -144, 0, 0, 0; 0, 432, 0, 0; 0, 0, -432, 0]
  | 3, 5 => !![0, 0, 0, 0; 0, 0, 0, 0; -720, 0, 0, 0; 0, 2160, 0, 0]
  | 3, 6 => !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; -4320, 0, 0, 0]
  | _, _ => 0

theorem tens_def : tens 1 0 = Sl2Rep.eM 3 ∧ tens 2 0 = Sl2Rep.eM 3 * Sl2Rep.eM 3 ∧
    tens 3 0 = Sl2Rep.eM 3 * Sl2Rep.eM 3 * Sl2Rep.eM 3 ∧
    ∀ k ∈ [1, 2, 3], ∀ q < 7, tens k (q + 1) = Sl2Rep.fM 3 * tens k q - tens k q * Sl2Rep.fM 3 := by
  decide +kernel

/-- Phase of particle–hole conjugation for rank `k`. -/
def phase (k : ℕ) : ℚ := (-1) ^ (k + 1)

/-- **`j³` against `j¹`**: the reference operator of rank `k` acts on `j³` as `(-1)^(k+1)` times its
action on `j¹`, for every scale `g` of the `j³` coupling. -/
theorem particle_hole (g : ℚ) : ∀ k ∈ [1, 2, 3], ∀ q < 7, ∀ m : Fin 4,
    U (tens k q) (g • th m) = ∑ i, (phase k * tens k q i m) • (g • th i) := by
  have h : ∀ k ∈ [1, 2, 3], ∀ q < 7, ∀ (m : Fin 4) (s : Fin 16),
      U (tens k q) (th m) s = ∑ i, phase k * tens k q i m * th i s := by decide +kernel
  intro k hk q hq m
  have hl : U (tens k q) (g • th m) = g • U (tens k q) (th m) := by
    rw [U_eq, U_eq, map_smul]
  rw [hl]
  ext s
  rw [Pi.smul_apply, h k hk q hq m s, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- The action on `j¹` itself. -/
theorem one_particle : ∀ k ∈ [1, 2, 3], ∀ q < 7, ∀ (m : Fin 4) (s : Fin 16),
    U (tens k q) (cr m vac) s = ∑ i, tens k q i m * cr i vac s := by
  decide +kernel

/-- A wrong phase is detected: with `+1` for rank 2 the statement is false. -/
theorem wrong_phase_detected :
    ¬ ∀ m : Fin 4, U (tens 2 2) (th m) = ∑ i, tens 2 2 i m • th i := by
  intro h
  have := congrFun (h 0) 7
  revert this
  rw [Finset.sum_apply]
  decide +kernel

/-! ### A reduced matrix element that does depend on the convention -/

/-- Rank 2 between `J = 0` and `J = 2` of `j²`: with scales `g₀ g₂` the two reduced matrix elements
are `8 g₀ / g₂` and `72 g₂ / g₀`. Each depends on the convention, the product does not. -/
theorem rank2_j2 (g₀ g₂ : ℚ) (h₀ : g₀ ≠ 0) (h₂ : g₂ ≠ 0) :
    U (tens 2 0) (g₀ • pc 3 0 vac) = (8 * g₀ / g₂) • (g₂ • pc 1 0 vac) ∧
    U (tens 2 4) (g₂ • pc 1 0 vac) = (72 * g₂ / g₀) • (g₀ • pc 3 0 vac) ∧
    (8 * g₀ / g₂) * (72 * g₂ / g₀) = 576 := by
  have a : ∀ s, U (tens 2 0) (pc 3 0 vac) s = 8 * pc 1 0 vac s := by decide +kernel
  have b : ∀ s, U (tens 2 4) (pc 1 0 vac) s = 72 * pc 3 0 vac s := by decide +kernel
  have hl : ∀ X (g : ℚ) v, U X (g • v) = g • U X v := by
    intro X g v; rw [U_eq, U_eq, map_smul]
  refine ⟨?_, ?_, by field_simp; norm_num⟩
  · rw [hl]; ext s
    simp only [Pi.smul_apply, smul_eq_mul, a s]; field_simp
  · rw [hl]; ext s
    simp only [Pi.smul_apply, smul_eq_mul, b s]; field_simp

end SecondQuant
