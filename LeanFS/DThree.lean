import LeanFS.FockGeneral
import LeanFS.RacahGauge

/-!
# `d³ ²D`: a term that occurs twice

Reference: second-quantized operators on Fock space of the 10 `d` spin-orbitals
(`FockGeneral`). Orbital `k : Fin 10` has `k % 5 = l - m` and `k / 5 = 1/2 - m_s`.
The space of highest weight vectors of `²D` in `d³` has dimension two (`highest_complete`).
Its basis is a convention, and the gauge is a 2×2 matrix.

* `parent_expand` : `(d²(p) d) ²D` built with Racah's coefficients, in the basis `u 0, u 1`.
* `racah_table_II` : Racah, Phys. Rev. 63, 367 (1943), Table II, rows `²₁D` and `²₃D`.
* `pair_reference` : the pair interaction of the reference equals the CFP formula.
* `pair_any_gauge` : the CFP formula in any convention (any invertible 2×2 matrix and any scale
  of the parent couplings) equals the reference.
-/

open Matrix

namespace DThree

open FockGeneral Su2Coupling

def lv (k : Fin 10) : Fin 5 := ⟨k % 5, by omega⟩
def sv (k : Fin 10) : Fin 2 := ⟨k / 5, by omega⟩

/-- Parents `¹S, ³P, ¹D, ³F, ¹G` of `d²`: `L = 4 - pl`, `S = 1 - ps`. -/
def pl : Fin 5 → ℕ := ![4, 3, 2, 1, 0]
def ps : Fin 5 → ℕ := ![1, 0, 1, 0, 1]

/-- Integer tensors (fast to evaluate), and their antisymmetrization and one-body action. -/
abbrev T3Z := Fin 10 → Fin 10 → Fin 10 → ℤ
def q3 (t : T3Z) : T3 (Fin 10) := fun i j k => (t i j k : ℚ)
def altZ (t : T3Z) : T3Z := fun i j k =>
  t i j k - t j i k - t i k j - t k j i + t j k i + t k i j
def actZ (X : Matrix (Fin 10) (Fin 10) ℤ) (t : T3Z) : T3Z := fun i j k =>
  ∑ l, (X i l * t l j k + X j l * t i l k + X k l * t i j l)

lemma alt_q3 (t : T3Z) : alt (q3 t) = q3 (altZ t) := by
  funext i j k; simp only [alt, q3, altZ]; push_cast; ring
lemma act_q3 (X : Matrix (Fin 10) (Fin 10) ℤ) (t : T3Z) :
    act (fun i j => (X i j : ℚ)) (q3 t) = q3 (actZ X t) := by
  funext i j k; simp only [act, q3, actZ]; push_cast; rfl

/-- Equality of states is a finite integer check. -/
lemma state_congrZ {t t' : T3Z} (h : ∀ i j k, i < j → j < k → altZ t i j k = altZ t' i j k) :
    state (q3 t) = state (q3 t') := by
  refine state_congr fun i j k a b => ?_
  rw [alt_q3, alt_q3]
  exact congrArg _ (h i j k a b)

/-- Tables of Racah's coefficients (checked below). -/
def tabL : Fin 5 → Matrix (Fin 5) (Fin 5) ℤ
  | 0 => !![0, 0, 0, 0, 24; 0, 0, 0, -6, 0; 0, 0, 4, 0, 0; 0, -6, 0, 0, 0; 24, 0, 0, 0, 0]
  | 1 => !![0, 0, 0, 24, 96; 0, 0, -12, -12, 24; 0, 12, 0, -12, 0; -24, 12, 12, 0, 0; -96, -24, 0, 0, 0]
  | 2 => !![0, 0, 12, 36, 72; 0, -9, -6, 9, 36; 12, -6, -12, -6, 12; 36, 9, -6, -9, 0; 72, 36, 12, 0, 0]
  | 3 => !![0, 4, 8, 12, 16; -4, 0, 4, 8, 12; -8, -4, 0, 4, 8; -12, -8, -4, 0, 4; -16, -12, -8, -4, 0]
  | 4 => !![1, 1, 1, 1, 1; 1, 1, 1, 1, 1; 1, 1, 1, 1, 1; 1, 1, 1, 1, 1; 1, 1, 1, 1, 1]
def tabS : ℕ → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => !![1, 1; 1, 1]
  | 1 => !![0, 1; -1, 0]
  | _ => 0
def tabL3 : Fin 5 → Matrix (Fin 9) (Fin 5) ℤ
  | 0 => !![1, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0,
      0, 0, 0, 0; 0, 0, 0, 0, 0]
  | 1 => !![0, 2, 0, 0, 0; -4, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0,
      0, 0, 0, 0; 0, 0, 0, 0, 0]
  | 2 => !![0, 0, 12, 0, 0; 0, -9, 0, 0, 0; 12, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0,
      0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0]
  | 3 => !![0, 0, 0, 120, 0; 0, 0, -40, 0, 0; 0, 24, 0, 0, 0; -24, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0,
      0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0]
  | 4 => !![0, 0, 0, 0, 1680; 0, 0, 0, -210, 0; 0, 0, 60, 0, 0; 0, -30, 0, 0, 0; 24, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0,
      0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0]
def tabS3 : ℕ → Matrix (Fin 3) (Fin 2) ℤ
  | 0 => !![0, 2; -1, 0; 0, 0]
  | 1 => !![1, 0; 0, 0; 0, 0]
  | _ => 0

theorem tabL_ok : ∀ (p a b : Fin 5), (tabL p a b : ℚ) =
    if pl p ≤ (a : ℕ) + b ∧ (a : ℕ) + b ≤ 8 - pl p then racahV 4 4 (pl p) (a + b - pl p) (a, b)
    else 0 := by decide +kernel
theorem tabS_ok : ∀ (s a b : Fin 2), (tabS s a b : ℚ) =
    if (s : ℕ) ≤ (a : ℕ) + b ∧ (a : ℕ) + b ≤ 2 - s then racahV 1 1 s (a + b - s) (a, b)
    else 0 := by decide +kernel
theorem tabL3_ok : ∀ (p : Fin 5) (Q : Fin 9) (b : Fin 5), (Q : ℕ) ≤ 8 - 2 * pl p →
    (tabL3 p Q b : ℚ) = racahV (8 - 2 * pl p) 4 (4 - pl p) 0 (Fin.ofNat _ Q, b) := by
  decide +kernel
theorem tabS3_ok : ∀ (s : Fin 2) (T : Fin 3) (y : Fin 2), (T : ℕ) ≤ 2 - 2 * s →
    (tabS3 s T y : ℚ) = racahV (2 - 2 * s) 1 (1 - s) 0 (Fin.ofNat _ T, y) := by
  decide +kernel

/-- Pair coefficient of the parent `p`: `A†_(QT) = ∑ rr p i j a†_i a†_j`, `Q, T` fixed by `i, j`. -/
def rr (p : Fin 5) (i j : Fin 10) : ℤ := tabL p (lv i) (lv j) * tabS (ps p) (sv i) (sv j)

/-- Coefficient tensor of `(d²(p) d) ²D`, highest weight. -/
def par (p : Fin 5) : T3Z := fun i j k =>
  if pl p ≤ (lv i : ℕ) + lv j ∧ ps p ≤ (sv i : ℕ) + sv j then
    rr p i j * tabL3 p (Fin.ofNat 9 (lv i + lv j - pl p)) (lv k) *
      tabS3 (ps p) (Fin.ofNat 3 (sv i + sv j - ps p)) (sv k) else 0

/-- The six determinants with `M_L = 2`, `M_S = 1/2`. -/
def dets : Fin 6 → Fin 10 × Fin 10 × Fin 10 := ![(0, 1, 8), (0, 2, 7), (0, 3, 6), (0, 4, 5), (1, 2, 6), (1, 3, 5)]

theorem dets_all : ∀ i j k : Fin 10, i < j → j < k →
    (lv i : ℕ) + lv j + lv k = 4 → (sv i : ℕ) + sv j + sv k = 1 →
    ∃ d, dets d = (i, j, k) := by
  decide +kernel

/-- Integer tensor with given coefficients on the six determinants. -/
def code : Fin 6 → ℕ := ![18, 27, 36, 45, 126, 135]
theorem code_ok : ∀ d, code d = 100 * (dets d).1 + 10 * (dets d).2.1 + (dets d).2.2 := by
  decide +kernel
def ten (x : Fin 6 → ℤ) : T3Z := fun i j k =>
  ∑ d, if code d = 100 * (i : ℕ) + 10 * (j : ℕ) + (k : ℕ) then x d else 0
/-- The same with rational coefficients. -/
def tenq (x : Fin 6 → ℚ) : T3 (Fin 10) := fun i j k => ∑ d, x d * q3 (ten (Pi.single d 1)) i j k

/-- Two vectors: `u 0` is the parent `¹S` (seniority 1), `u 1` is orthogonal to it. -/
def uc : Fin 2 → Fin 6 → ℤ := ![![-3, 2, -3, 12, 0, 0], ![-3, 2, 1, -20, -2, 4]]
def u (α : Fin 2) : Fock (Fin 10) := state (q3 (ten (uc α)))

/-! ### Highest weight and completeness -/

def LpZ : Matrix (Fin 10) (Fin 10) ℤ := fun i j =>
  if (i : ℕ) / 5 = j / 5 ∧ (j : ℕ) % 5 = i % 5 + 1 then 4 - (i : ℤ) % 5 else 0
def SpZ : Matrix (Fin 10) (Fin 10) ℤ := fun i j =>
  if (i : ℕ) + 5 = j then 1 else 0
/-- `L₊` and `S₊`. -/
def Lp : Matrix (Fin 10) (Fin 10) ℚ := fun i j => (LpZ i j : ℚ)
def Sp : Matrix (Fin 10) (Fin 10) ℚ := fun i j => (SpZ i j : ℚ)

theorem Lp_ok : ∀ i j : Fin 10, ((LpZ i j : ℤ) : ℚ) =
    if sv i = sv j then Sl2Rep.eM 4 (lv i) (lv j) else 0 := by
  decide +kernel
theorem Sp_ok : ∀ i j : Fin 10, ((SpZ i j : ℤ) : ℚ) =
    if lv i = lv j then Sl2Rep.eM 1 (sv i) (sv j) else 0 := by
  decide +kernel

lemma state_zero : state (q3 fun _ _ _ => 0) = 0 := by simp [state, q3]

/-- Both vectors are highest weight vectors of `²D`. -/
theorem u_highest (α : Fin 2) : U Lp (u α) = 0 ∧ U Sp (u α) = 0 := by
  have hL : ∀ α i j k, i < j → j < k →
      altZ (actZ LpZ (ten (uc α))) i j k = altZ (fun _ _ _ => 0) i j k := by decide +kernel
  have hS : ∀ α i j k, i < j → j < k →
      altZ (actZ SpZ (ten (uc α))) i j k = altZ (fun _ _ _ => 0) i j k := by decide +kernel
  constructor
  · rw [u, U_state, show act Lp (q3 (ten (uc α))) = q3 (actZ LpZ (ten (uc α))) from act_q3 _ _,
       state_congrZ (hL α), state_zero]
  · rw [u, U_state, show act Sp (q3 (ten (uc α))) = q3 (actZ SpZ (ten (uc α))) from act_q3 _ _,
       state_congrZ (hS α), state_zero]

/-- A state is zero only if its antisymmetrized tensor is zero. -/
lemma alt_zero {t : T3 (Fin 10)} (h : state t = 0) (i j k : Fin 10) : alt t i j k = 0 := by
  have e : anL k (anL j (anL i (state t))) = alt t i j k • (vac : Fock (Fin 10)) := by
    rw [an_an_state]
    simp only [map_sum, map_smul, dc_apply, an_vac, map_zero, sub_zero, smul_ite, smul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [h, map_zero, map_zero, map_zero] at e
  have := congrFun e ∅
  simpa [vac] using this.symm

lemma alt_act_tenq (X : Matrix (Fin 10) (Fin 10) ℤ) (x : Fin 6 → ℚ) (i j k : Fin 10) :
    alt (act (fun i j => (X i j : ℚ)) (tenq x)) i j k
      = ∑ d, x d * (altZ (actZ X (ten (Pi.single d 1))) i j k : ℚ) := by
  have h : ∀ i j k, act (fun i j => (X i j : ℚ)) (tenq x) i j k
      = ∑ d, x d * q3 (actZ X (ten (Pi.single d 1))) i j k := by
    intro i j k
    simp only [← act_q3, act, tenq, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  simp only [alt, h, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [altZ, q3]; push_cast; ring

/-- **The space of `²D` highest weight vectors is two-dimensional**, with basis `u 0, u 1`. -/
theorem highest_complete (x : Fin 6 → ℚ) (hL : U Lp (state (tenq x)) = 0)
    (hS : U Sp (state (tenq x)) = 0) :
    ∃ c : Fin 2 → ℚ, ∀ d, x d = c 0 * uc 0 d + c 1 * uc 1 d := by
  rw [U_state] at hL hS
  have l := fun i j k => (alt_act_tenq LpZ x i j k).symm.trans (alt_zero hL i j k)
  have s := fun i j k => (alt_act_tenq SpZ x i j k).symm.trans (alt_zero hS i j k)
  have cL : ∀ d : Fin 6,
      altZ (actZ LpZ (ten (Pi.single d 1))) 1 2 5 = (![0, 0, 0, 0, 4, 2] : Fin 6 → ℤ) d ∧
      altZ (actZ LpZ (ten (Pi.single d 1))) 0 3 5 = (![0, 0, 4, 1, 0, 4] : Fin 6 → ℤ) d ∧
      altZ (actZ LpZ (ten (Pi.single d 1))) 0 2 6 = (![0, 3, 2, 0, 4, 0] : Fin 6 → ℤ) d ∧
      altZ (actZ LpZ (ten (Pi.single d 1))) 0 1 7 = (![2, 3, 0, 0, 0, 0] : Fin 6 → ℤ) d ∧
      altZ (actZ SpZ (ten (Pi.single d 1))) 0 1 3 = (![1, 0, -1, 0, 0, 1] : Fin 6 → ℤ) d := by
    decide +kernel
  have e1 := l 1 2 5
  have e2 := l 0 3 5
  have e3 := l 0 2 6
  have e4 := l 0 1 7
  have e5 := s 0 1 3
  simp only [(cL _).1] at e1
  simp only [(cL _).2.1] at e2
  simp only [(cL _).2.2.1] at e3
  simp only [(cL _).2.2.2.1] at e4
  simp only [(cL _).2.2.2.2] at e5
  simp [Fin.sum_univ_succ] at e1 e2 e3 e4 e5
  refine ⟨![(x 3 + 5 * x 5) / 12, x 5 / 4], fun d => ?_⟩
  fin_cases d <;> simp [uc] <;> linarith

/-! ### Fractional parentage -/

/-- Expansion of the five parents in the basis `u`. -/
def sc : Matrix (Fin 5) (Fin 2) ℤ := !![4, 0; -72, 72; -126, -162; -672, -288; -126, 90]

/-- `(d²(p) d) ²D`, built with Racah's coefficients, antisymmetrized by the operators. -/
def S (p : Fin 5) : Fock (Fin 10) := state (q3 (par p))

theorem parent_expand (p : Fin 5) : S p = ∑ α, (sc p α : ℚ) • u α := by
  have h : ∀ p i j k, i < j → j < k → altZ (par p) i j k =
      altZ (fun i j k => sc p 0 * ten (uc 0) i j k + sc p 1 * ten (uc 1) i j k) i j k := by
    decide +kernel
  rw [S, state_congrZ (h p), Fin.sum_univ_two, u, u, ← state_smul, ← state_smul, ← state_add]
  congr 1
  funext i j k
  simp only [q3]; push_cast; rfl

/-- Norm constants: the pair (`kap`), and the coupling of the third electron (`mu`). -/
def kap (p : Fin 5) : ℚ := 2 * normK 4 4 (pl p) * normK 1 1 (ps p)
def mu (p : Fin 5) : ℚ :=
  normK (8 - 2 * pl p) 4 (4 - pl p) * normK (2 - 2 * ps p) 1 (1 - ps p)
def nr (p : Fin 5) : ℚ := mu p * kap p

/-- Squared norms of `u 0`, `u 1`. -/
def nu : Fin 2 → ℚ := ![576, 1344]

/-- The norms are the ones required by `∑_p x_(pα) x_(pβ) = δ` (`x` = CFP). -/
theorem cfp_orthonormal : ∀ α β,
    (∑ p, (sc p α : ℚ) * sc p β / (3 * nr p)) * nu β = if α = β then 1 else 0 := by
  decide +kernel

/-- Signed squares of the CFP, from the reference. -/
def cfp (p : Fin 5) (α : Fin 2) : ℚ := (sc p α : ℚ) * |(sc p α : ℚ)| * nu α / (3 * nr p)

/-- Racah (1943), Table II, signed squares, rows `²₁D` (`N = 60^(-1/2)`) and `²₃D` (`140^(-1/2)`). -/
def tableII : Fin 5 → Fin 2 → ℚ := fun p α =>
  (![![16 / 60, 0], ![-9 / 60, -49 / 140], ![-5 / 60, 45 / 140], ![-21 / 60, 21 / 140],
    ![-9 / 60, -25 / 140]] : Fin 5 → Fin 2 → ℚ) p α

/-- **Racah's table agrees with the reference**, up to one sign of the state `²₃D`. -/
theorem racah_table_II : ∀ p, cfp p 0 = tableII p 0 ∧ cfp p 1 = -tableII p 1 := by
  decide +kernel

/-! ### The pair interaction -/

/-- Norm of `v_k`. -/
def g (k : Fin 10) : ℤ := ![1, 4, 6, 4, 1] (lv k)

/-- `1 / (binom(2L, Q) binom(2S, T))`, the norm of the pair state. -/
def wt (p : Fin 5) (Q : Fin 9) (T : Fin 3) : ℚ :=
  1 / ((Nat.choose (8 - 2 * pl p) Q * Nat.choose (2 - 2 * ps p) T : ℕ) : ℚ)
/-- The same times 1680, an integer (zero outside the range). -/
def wtZ (p : Fin 5) (Q : Fin 9) (T : Fin 3) : ℤ :=
  1680 / ((Nat.choose (8 - 2 * pl p) Q * Nat.choose (2 - 2 * ps p) T : ℕ) : ℤ)
theorem wt_ok : ∀ p Q T, wt p Q T = (wtZ p Q T : ℚ) / 1680 := by decide +kernel

/-- Same `Q, T` for the two pairs. -/
def samePair (i j k l : Fin 10) : Prop :=
  (lv i : ℕ) + lv j = lv k + lv l ∧ (sv i : ℕ) + sv j = sv k + sv l
instance (i j k l) : Decidable (samePair i j k l) := by unfold samePair; infer_instance

/-- Integer form of the pair operator. -/
def OZ (p : Fin 5) (i j k l : Fin 10) : ℤ :=
  if samePair i j k l then rr p i j * (rr p k l * (g k * g l)) *
    wtZ p (Fin.ofNat 9 (lv i + lv j - pl p)) (Fin.ofNat 3 (sv i + sv j - ps p)) else 0

/-- The reference operator: projector on pairs `p`, `∑_(QT) A†_(QT) A_(QT) / norm`, with
`A` the adjoint of `A†` (`a†_k` has adjoint `g k a_k`). -/
def O (p : Fin 5) (i j k l : Fin 10) : ℚ :=
  if samePair i j k l then (rr p i j : ℚ) * (rr p k l * (g k * g l)) *
    wt p (Fin.ofNat 9 (lv i + lv j - pl p)) (Fin.ofNat 3 (sv i + sv j - ps p)) / kap p else 0

lemma O_eq (p i j k l) : O p i j k l = (OZ p i j k l : ℚ) / (1680 * kap p) := by
  unfold O OZ
  split_ifs
  · rw [wt_ok]; push_cast
    rw [mul_div_assoc', div_div]
  · simp

/-- Weight of the determinants of `²D`. -/
def good (i j k : Fin 10) : Prop :=
  (lv i : ℕ) + lv j + lv k = 4 ∧ (sv i : ℕ) + sv j + sv k = 1
instance (i j k) : Decidable (good i j k) := by unfold good; infer_instance

lemma ten_good (x : Fin 6 → ℤ) (i j k) (h : ¬ good i j k) : ten x i j k = 0 := by
  have e : ∀ d (i j k : Fin 10), code d = 100 * (i : ℕ) + 10 * (j : ℕ) + (k : ℕ) → good i j k := by
    decide +kernel
  refine Finset.sum_eq_zero fun d _ => ite_eq_right fun q => h (e d i j k q)

lemma altZ_good (x : Fin 6 → ℤ) (i j k) (h : ¬ good i j k) : altZ (ten x) i j k = 0 := by
  have h1 : ¬ good j i k := fun q => h (by unfold good at *; omega)
  have h2 : ¬ good i k j := fun q => h (by unfold good at *; omega)
  have h3 : ¬ good k j i := fun q => h (by unfold good at *; omega)
  have h4 : ¬ good j k i := fun q => h (by unfold good at *; omega)
  have h5 : ¬ good k i j := fun q => h (by unfold good at *; omega)
  simp [altZ, ten_good, h, h1, h2, h3, h4, h5]

/-- The action on tensors, restricted to the weight of `²D` (it is zero elsewhere). -/
def pairZ (p : Fin 5) (x : Fin 6 → ℤ) : T3Z := fun i j m =>
  if good i j m then ∑ k, ∑ l, if samePair i j k l then OZ p i j k l * altZ (ten x) k l m else 0
  else 0

lemma act2_eq (p : Fin 5) (x : Fin 6 → ℤ) :
    act2 (O p) (q3 (ten x)) = fun i j m => 1 / (1680 * kap p) * q3 (pairZ p x) i j m := by
  funext i j m
  simp only [act2, alt_q3, O_eq, q3, pairZ]
  split_ifs with hg
  · push_cast
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    split_ifs with hs
    · ring
    · simp [OZ, hs]
  · rw [Int.cast_zero, mul_zero]
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
    by_cases hs : samePair i j k l
    · have : ¬ good k l m := fun q => hg (by unfold good samePair at *; omega)
      rw [altZ_good x k l m this]; simp
    · simp [OZ, hs]

/-- Integers `mu p`. -/
def muZ : Fin 5 → ℤ := ![1, 288, 3024, 967680, 5080320]
theorem mu_ok : ∀ p, mu p = (muZ p : ℚ) := by decide +kernel
theorem muZ_ne : ∀ p, (muZ p : ℚ) ≠ 0 := by decide +kernel
theorem kap_ne : ∀ p, kap p ≠ 0 := by decide +kernel
def nuZ : Fin 2 → ℤ := ![576, 1344]
theorem nu_ok : ∀ α, nu α = (nuZ α : ℚ) := by decide +kernel

/-- **Pair interaction of the reference**: `P_p u_β = (s_(pβ) ν_β / nr_p) S_p`. With
`parent_expand` this is the CFP formula `⟨α|P_p|β⟩ = 3 x_(pα) x_(pβ)`. -/
theorem pair_reference (p : Fin 5) (β : Fin 2) :
    twoBody (O p) (u β) = ((sc p β : ℚ) * nu β / nr p) • S p := by
  have h : ∀ p β i j k, i < j → j < k →
      altZ (fun i j k => muZ p * pairZ p (uc β) i j k) i j k =
      altZ (fun i j k => 1680 * (sc p β * nuZ β) * par p i j k) i j k := by
    decide +kernel
  have hs := state_congrZ (h p β)
  have e1 : state (q3 fun i j k => muZ p * pairZ p (uc β) i j k)
      = (muZ p : ℚ) • state (q3 (pairZ p (uc β))) := by
    rw [← state_smul]; congr 1; funext i j k; simp only [q3]; push_cast; rfl
  have e2 : state (q3 fun i j k => 1680 * (sc p β * nuZ β) * par p i j k)
      = ((1680 : ℚ) * (sc p β * nuZ β)) • S p := by
    rw [S, ← state_smul]; congr 1; funext i j k; simp only [q3]; push_cast; rfl
  rw [e1, e2] at hs
  have hm : (muZ p : ℚ) ≠ 0 := muZ_ne p
  rw [u, twoBody_state, act2_eq, state_smul]
  have hp : state (q3 (pairZ p (uc β)))
      = ((muZ p : ℚ)⁻¹ * ((1680 : ℚ) * (sc p β * nuZ β))) • S p := by
    rw [mul_smul, ← hs, smul_smul, inv_mul_cancel₀ hm, one_smul]
  rw [hp, smul_smul]
  congr 1
  have hk : kap p ≠ 0 := kap_ne p
  rw [nr, mu_ok, nu_ok]
  field_simp

/-! ### Any convention -/

lemma twoBody_smul_add (p : Fin 5) (a b : ℚ) (v w : Fock (Fin 10)) :
    twoBody (O p) (a • v + b • w) = a • twoBody (O p) v + b • twoBody (O p) w := by
  simp only [twoBody, map_add, map_smul, smul_add, Finset.sum_add_distrib, Finset.smul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => smul_comm _ _ _

/-- Data of a convention: gauge matrix `A` of the `²D` states (inverse `A'`), scale `h p` of the
parent couplings. Its CFP, norm matrix and normalization: -/
def s' (A' : Matrix (Fin 2) (Fin 2) ℚ) (h : Fin 5 → ℚ) (p : Fin 5) (α : Fin 2) : ℚ :=
  h p * ∑ γ, (sc p γ : ℚ) * A' γ α
def nu' (A : Matrix (Fin 2) (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
  A * Matrix.diagonal nu * Aᵀ
def nr' (h : Fin 5 → ℚ) (p : Fin 5) : ℚ := h p ^ 2 * nr p

/-- **The CFP formula in any convention equals the reference.** For every invertible `A` and all
scales `h`, the pair operator acts on the new states `gauge A u` by the matrix built from the
CFP `s'`, the norm matrix `nu'` and the normalization `nr'` of that same convention. -/
theorem pair_any_gauge (A A' : Matrix (Fin 2) (Fin 2) ℚ) (hA : A' * A = 1) (h : Fin 5 → ℚ)
    (hh : ∀ p, h p ≠ 0) (p : Fin 5) (β : Fin 2) :
    twoBody (O p) (RacahGauge.gauge A u β) =
      ∑ α, (s' A' h p α * (∑ γ, s' A' h p γ * nu' A γ β) / nr' h p) • RacahGauge.gauge A u α := by
  have hr : nr p ≠ 0 := by revert p; decide +kernel
  have hp := hh p
  have c00 : A' 0 0 * A 0 0 + A' 0 1 * A 1 0 = 1 := by
    have := congrFun (congrFun hA 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have c01 : A' 0 0 * A 0 1 + A' 0 1 * A 1 1 = 0 := by
    have := congrFun (congrFun hA 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have c10 : A' 1 0 * A 0 0 + A' 1 1 * A 1 0 = 0 := by
    have := congrFun (congrFun hA 1) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have c11 : A' 1 0 * A 0 1 + A' 1 1 * A 1 1 = 1 := by
    have := congrFun (congrFun hA 1) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  -- the contraction of the CFP with the norm matrix
  have hc : ∑ γ, s' A' h p γ * nu' A γ β
      = h p * ((sc p 0 : ℚ) * nu 0 * A β 0 + (sc p 1 : ℚ) * nu 1 * A β 1) := by
    simp only [s', nu', Fin.sum_univ_two, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.transpose_apply]
    simp
    linear_combination (h p * sc p 0 * nu 0 * A β 0) * c00 + (h p * sc p 0 * nu 1 * A β 1) * c01
      + (h p * sc p 1 * nu 0 * A β 0) * c10 + (h p * sc p 1 * nu 1 * A β 1) * c11
  -- the parent in the new basis
  have hS : ∑ α, s' A' h p α • RacahGauge.gauge A u α = h p • S p := by
    rw [parent_expand]
    simp only [s', RacahGauge.gauge, Fin.sum_univ_two, smul_add, smul_smul]
    have k0 : h p * (sc p 0 * A' 0 0 + sc p 1 * A' 1 0) * A 0 0
        + h p * (sc p 0 * A' 0 1 + sc p 1 * A' 1 1) * A 1 0 = h p * sc p 0 := by
      linear_combination (h p * sc p 0) * c00 + (h p * sc p 1) * c10
    have k1 : h p * (sc p 0 * A' 0 0 + sc p 1 * A' 1 0) * A 0 1
        + h p * (sc p 0 * A' 0 1 + sc p 1 * A' 1 1) * A 1 1 = h p * sc p 1 := by
      linear_combination (h p * sc p 0) * c01 + (h p * sc p 1) * c11
    rw [← k0, ← k1]
    module
  rw [hc]
  have lhs : twoBody (O p) (RacahGauge.gauge A u β)
      = (((sc p 0 : ℚ) * nu 0 * A β 0 + (sc p 1 : ℚ) * nu 1 * A β 1) / nr p) • S p := by
    simp only [RacahGauge.gauge, Fin.sum_univ_two, twoBody_smul_add, pair_reference]
    rw [smul_smul, smul_smul, ← add_smul]
    congr 1
    ring
  rw [lhs]
  set X := (sc p 0 : ℚ) * nu 0 * A β 0 + (sc p 1 : ℚ) * nu 1 * A β 1
  have e : ∀ α, (s' A' h p α * (h p * X) / nr' h p) • RacahGauge.gauge A u α
      = (h p * X / nr' h p) • (s' A' h p α • RacahGauge.gauge A u α) := by
    intro α; rw [smul_smul]; congr 1; ring
  simp only [e]
  rw [← Finset.smul_sum, hS, smul_smul]
  congr 1
  rw [nr']
  field_simp

end DThree
