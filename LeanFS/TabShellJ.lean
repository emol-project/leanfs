import LeanFS.CfpFock
import LeanFS.TabCertQ

/-!
# Certified tables of cfp of the atomic shells `jⁿ`

The same method as in `TabShell`: the matrices of the creation operators between the states `|jⁿ x J M⟩` are right when
they anticommute as creation operators do (`CfpCar`). Here the square roots are put into the norms of the states and of
the orbitals, so that every relation is an equation of integers and no number field is needed.

* `JShell` : the integers `a = ⟨Φ c| a⁺(e_u) |Φ p⟩` between states and orbitals that are not normalized, and their norms
  `N`, `B`; `A = a / √(N c · N p · B u)`.
* `zeroOK`, `antiOK`, `carOK`, `numOK` : the relations; **`JShell.cfp`** : then `CfpCar.Cfp`.
* `CfpCar.derivation` : an operator with `[J, a⁺_u] = ∑ ρ v u a⁺_v` acts on the states by the matrices that the
  creation operators intertwine; `lowOK`, `mOK` : with these checks **`lowering`** and **`weight`**: `J₋` and `J_z` act
  on the states as on `|J M⟩`.
* `cgTop` : `⟨j m, J₀ J₀|J J⟩²`; `topOK` : the elements between the states with `M = J` are `(-1)^(j-m)` times the
  Clebsch–Gordan coefficient times the cfp of the table (**`top`**).
* **`main`** : all of it in one statement.
-/

open Matrix
open scoped ComplexConjugate InnerProductSpace

namespace CfpCar

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : ℕ → Type*} [∀ n, Fintype (κ n)] [∀ n, DecidableEq (κ n)]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] {S : Fock F ι}
  {A : ∀ n, ι → Matrix (κ (n + 1)) (κ n) ℂ}

/-- **The action of an infinitesimal operator on the states.** Let `J` annihilate the vacuum, with
`[J, a⁺_u] = ∑ v, ρ v u a⁺_v`, and let `A_u D_n + ∑ v, ρ v u A_v = D_(n+1) A_u`. Then `J` acts on the states of `n`
electrons by `D n`. -/
theorem derivation (h : Cfp A) {J : F →ₗ[ℂ] F} {ρ : Matrix ι ι ℂ} {D : ∀ n, Matrix (κ n) (κ n) ℂ} (hv : J S.vac = 0)
    (hJ : ∀ u x, J (S.cr u x) = S.cr u (J x) + ∑ v, ρ v u • S.cr v x) (h0 : D 0 = 0)
    (hD : ∀ n u, A n u * D n + ∑ v, ρ v u • A n v = D (n + 1) * A n u) :
    ∀ n p, J (Ψ S A n p) = ∑ c, D n c p • Ψ S A n c
  | 0, p => by
    rw [h0]
    simp only [Matrix.zero_apply, zero_smul, Finset.sum_const_zero]
    exact hv
  | n + 1, c => by
    have ih := derivation h hv hJ h0 hD n
    have hc : ∀ u p, J (S.cr u (Ψ S A n p)) = ∑ c', (D (n + 1) * A n u) c' p • Ψ S A (n + 1) c' := fun u p => by
      rw [hJ, ih, map_sum]
      simp only [map_smul, create h, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset ι)), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c' _ => ?_
      rw [← hD, Matrix.add_apply, Matrix.mul_apply, Matrix.sum_apply, add_smul, Finset.sum_smul, Finset.sum_smul]
      simp only [Matrix.smul_apply, smul_eq_mul, mul_comm]
    have hn := congrArg (D (n + 1) * ·) (h.num n)
    simp only [Matrix.mul_sum, ← Matrix.mul_assoc, Matrix.mul_smul, Matrix.mul_one] at hn
    change J (((n + 1 : ℕ) : ℂ)⁻¹ • ∑ u, ∑ p, conj (A n u c p) • S.cr u (Ψ S A n p)) = _
    simp only [map_smul, map_sum, hc, Finset.smul_sum, smul_smul, mul_assoc]
    have e1 : ∀ u, ∑ p, ∑ c', (((n + 1 : ℕ) : ℂ)⁻¹ * (conj (A n u c p) * (D (n + 1) * A n u) c' p)) • Ψ S A (n + 1) c' =
        ∑ c', (((n + 1 : ℕ) : ℂ)⁻¹ * (D (n + 1) * A n u * (A n u)ᴴ) c' c) • Ψ S A (n + 1) c' := fun u => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c' _ => ?_
      rw [← Finset.sum_smul, Matrix.mul_apply, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Matrix.conjTranspose_apply, mul_comm (conj (A n u c p))]
      rfl
    rw [Finset.sum_congr rfl fun u _ => e1 u, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c' _ => ?_
    have e2 := congrFun (congrFun hn c') c
    rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at e2
    rw [← Finset.sum_smul, ← Finset.mul_sum, e2, ← mul_assoc, inv_mul_cancel₀ (ne_succ n), one_mul]

end CfpCar

namespace TabShellJ

open TabCertQ (allF allF_sound BT)

/-! ### Integers -/

/-- Equality of integers, evaluated by the kernel. -/
def eqZ : ℤ → ℤ → Bool
  | .ofNat a, .ofNat b => Nat.beq a b
  | .negSucc a, .negSucc b => Nat.beq a b
  | _, _ => false

theorem eqZ_sound : ∀ {a b : ℤ}, eqZ a b = true → a = b
  | .ofNat _, .ofNat _, h => congrArg Int.ofNat (Nat.eq_of_beq_eq_true h)
  | .negSucc _, .negSucc _, h => congrArg Int.negSucc (Nat.eq_of_beq_eq_true h)
  | .ofNat _, .negSucc _, h => absurd h Bool.false_ne_true
  | .negSucc _, .ofNat _, h => absurd h Bool.false_ne_true

theorem eqZ_refl : ∀ a : ℤ, eqZ a a = true
  | .ofNat n => Nat.beq_refl n
  | .negSucc n => Nat.beq_refl n

/-- A row: the columns and the entries that are not zero. -/
abbrev Row := List (ℕ × ℤ)

/-- The entry at the column `p`. -/
def ent : Row → ℕ → ℤ
  | [], _ => 0
  | (q, v) :: l, p => if Nat.beq q p then v + ent l p else ent l p

/-- `∑ p, l p * f p`. -/
def rsum : Row → (ℕ → ℤ) → ℤ
  | [], _ => 0
  | (q, v) :: l, f => v * f q + rsum l f

/-- The columns are below `N`. -/
def bnd (N : ℕ) : Row → Bool
  | [] => true
  | (q, _) :: l => Nat.blt q N && bnd N l

theorem rsum_eq {N : ℕ} (f : ℕ → ℤ) : ∀ {l : Row}, bnd N l = true → rsum l f = ∑ p : Fin N, ent l p * f p
  | [], _ => by simp [rsum, ent]
  | (q, v) :: l, h => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    have hq : q < N := Eq.mp Nat.blt_eq h1
    have e : ∀ p : Fin N, ent ((q, v) :: l) p * f p =
        (if (⟨q, hq⟩ : Fin N) = p then v * f p else 0) + ent l p * f p := fun p => by
      by_cases hp : q = p.val
      · have hp' : (⟨q, hq⟩ : Fin N) = p := Fin.ext hp
        rw [ite_eq_left hp', ent, ite_eq_left (Eq.mpr Nat.beq_eq hp), add_mul]
      · have hp' : (⟨q, hq⟩ : Fin N) ≠ p := fun e => hp (congrArg Fin.val e)
        rw [ite_eq_right hp', ent, ite_eq_right (fun e => hp (Eq.mp Nat.beq_eq e)), zero_add]
    rw [rsum, rsum_eq f h2]
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- The sum of two rows; sorted rows give a sorted row. The first argument is a bound for the number of steps. -/
def merge : ℕ → Row → Row → Row
  | 0, a, b => a ++ b
  | _ + 1, [], b => b
  | _ + 1, a, [] => a
  | k + 1, (q, v) :: a, (r, w) :: b =>
    if Nat.blt q r then (q, v) :: merge k a ((r, w) :: b)
    else if Nat.blt r q then (r, w) :: merge k ((q, v) :: a) b else (q, v + w) :: merge k a b

theorem ent_append (a b : Row) (p : ℕ) : ent (a ++ b) p = ent a p + ent b p := by
  induction a with
  | nil => simp [ent]
  | cons x a ih =>
    rw [List.cons_append, ent, ent, ih]
    split_ifs <;> ring

theorem ent_merge (p : ℕ) : ∀ (k : ℕ) (a b : Row), ent (merge k a b) p = ent a p + ent b p
  | 0, a, b => ent_append a b p
  | _ + 1, [], b => by simp [merge, ent]
  | _ + 1, _ :: _, [] => by simp [merge, ent]
  | k + 1, (q, v) :: a, (r, w) :: b => by
    rw [merge]
    split_ifs with h1 h2
    · rw [ent, ent_merge p k, ent, ent]
      split_ifs <;> ring
    · rw [ent, ent_merge p k, ent, ent]
      split_ifs <;> ring
    · have h : q = r := by
        have a1 : ¬ q < r := fun h => h1 (Eq.mpr Nat.blt_eq h)
        have a2 : ¬ r < q := fun h => h2 (Eq.mpr Nat.blt_eq h)
        omega
      subst h
      rw [ent, ent_merge p k, ent, ent]
      split_ifs <;> ring

/-- A multiple of a row. -/
def smulR (t : ℤ) : Row → Row
  | [] => []
  | (q, v) :: l => (q, t * v) :: smulR t l

theorem ent_smulR (t : ℤ) (p : ℕ) : ∀ l, ent (smulR t l) p = t * ent l p
  | [] => by simp [smulR, ent]
  | (q, v) :: l => by
    rw [smulR, ent, ent, ent_smulR t p l]
    split_ifs <;> ring

/-- `∑ q, l q * t q • g q`. -/
def lin (g : ℕ → Row) (t : ℕ → ℤ) : Row → Row
  | [] => []
  | (q, v) :: l => merge 400 (smulR (v * t q) (g q)) (lin g t l)

theorem ent_lin (g : ℕ → Row) (t : ℕ → ℤ) (p : ℕ) : ∀ l, ent (lin g t l) p = rsum l fun q => ent (g q) p * t q
  | [] => rfl
  | (q, v) :: l => by
    rw [lin, ent_merge, ent_smulR, ent_lin g t p l, rsum]
    ring

/-- The row has the entry `D` at `c` and no other. -/
def isD (c : ℕ) (D : ℤ) (l : Row) : Bool := eqZ (ent l c) D && l.all fun x => Nat.beq x.1 c || eqZ x.2 0

theorem isD_sound {c : ℕ} {D : ℤ} {l : Row} (h : isD c D l = true) (p : ℕ) : ent l p = if c = p then D else 0 := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
  split_ifs with hp
  · rw [← hp]
    exact eqZ_sound h1
  · clear h h1
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [List.all_cons] at h2
      obtain ⟨a1, a2⟩ := Bool.and_eq_true_iff.1 h2
      rw [ent, ih a2]
      split_ifs with hq
      · have hq : x.1 = p := Eq.mp Nat.beq_eq hq
        rcases Bool.or_eq_true_iff.1 a1 with h | h
        · exact absurd ((Eq.mp Nat.beq_eq h).symm.trans hq) hp
        · rw [eqZ_sound h, add_zero]
      · rfl

/-- `∑ i < n, t i • f i`. -/
def sumR (f : ℕ → Row) (t : ℕ → ℤ) : ℕ → Row
  | 0 => []
  | n + 1 => merge 400 (smulR (t n) (f n)) (sumR f t n)

theorem ent_sumR (f : ℕ → Row) (t : ℕ → ℤ) (p : ℕ) : ∀ n, ent (sumR f t n) p = ∑ i : Fin n, ent (f i) p * t i
  | 0 => by simp [sumR, ent]
  | n + 1 => by
    rw [sumR, ent_merge, ent_smulR, ent_sumR f t p n, Fin.sum_univ_castSucc, add_comm, mul_comm (t n)]
    rfl

/-! ### The shell -/

/-- The creation operators of a shell between states and orbitals that are not normalized. -/
structure JShell where
  /-- `2j` -/
  e : ℕ
  /-- the numbers of states for `0, 1, …` electrons -/
  dims : List ℕ
  /-- `row n u c`: the parents of the state `c` of `n + 1` electrons under `a⁺_u` -/
  row : ℕ → ℕ → ℕ → Row
  /-- the columns: `col n u p` the children of `p` -/
  col : ℕ → ℕ → ℕ → Row
  /-- the squares of the norms of the states -/
  N : ℕ → ℕ → ℕ
  /-- the squares of the norms of the orbitals -/
  B : ℕ → ℕ
  /-- common multiples of the `N n p`, with the quotients -/
  L : ℕ → ℕ
  /-- `L n / N n p` -/
  w : ℕ → ℕ → ℕ
  /-- a common multiple of the `B u` -/
  LB : ℕ
  /-- `LB / B u` -/
  wB : ℕ → ℕ
  /-- twice `J` of a state -/
  J : ℕ → ℕ → ℕ
  /-- `J - M` of a state -/
  k : ℕ → ℕ → ℕ

namespace JShell

variable (T : JShell)

/-- The number of states of `n` electrons. -/
def dim (n : ℕ) : ℕ := T.dims.getD n 0

/-- `⟨Φ c| a⁺(e_u) |Φ p⟩`. -/
def a (n u c p : ℕ) : ℤ := ent (T.row n u c) p

/-- `√(N c · B u · N p)`. -/
noncomputable def nrm (n u c p : ℕ) : ℝ := √(T.N (n + 1) c) * √(T.B u) * √(T.N n p)

/-- The matrices of the creation operators between the normalized states. -/
noncomputable def A (n : ℕ) (u : Fin (T.e + 1)) : Matrix (Fin (T.dim (n + 1))) (Fin (T.dim n)) ℂ :=
  fun c p => ((T.a n u c p / T.nrm n u c p : ℝ) : ℂ)

/-- The norms are positive, and the quotients are right. -/
def nrmOK (n : ℕ) : Bool :=
  Nat.blt 0 (T.L n) && allF (T.dim n) fun p => Nat.beq (T.N n p * T.w n p) (T.L n)

/-- The same for the orbitals. -/
def orbOK : Bool := Nat.blt 0 T.LB && allF (T.e + 1) fun u => Nat.beq (T.B u * T.wB u) T.LB

/-- The columns of the rows are states, and the lists of children are those of the rows. -/
def bndOK (n : ℕ) : Bool := allF (T.e + 1) fun u =>
  (allF (T.dim (n + 1)) fun c => bnd (T.dim n) (T.row n u c)) &&
    allF (T.dim n) fun p => bnd (T.dim (n + 1)) (T.col n u p) &&
      allF (T.dim (n + 1)) fun c => eqZ (ent (T.col n u p) c) (T.a n u c p)

/-- Twice `M` of a state. -/
def M (n c : ℕ) : ℤ := (T.J n c : ℤ) - 2 * T.k n c

/-- `M c = M p + m u` where the entry is not zero. -/
def mOK (n : ℕ) : Bool :=
  allF (T.e + 1) fun u => allF (T.dim (n + 1)) fun c => allF (T.dim n) fun p =>
    eqZ (T.a n u c p) 0 || eqZ (T.M (n + 1) c) (T.M n p + ((T.e : ℤ) - 2 * u.val))

/-- `a⁺_u a⁺_v + a⁺_v a⁺_u = 0` from `n` electrons. -/
def antiOK (n : ℕ) : Bool :=
  allF (T.e + 1) fun u => allF (T.e + 1) fun v => if Nat.blt v u then true else
    allF (T.dim (n + 2)) fun c =>
      isD 0 0 (merge 400 (lin (T.row n v) (fun p => T.w (n + 1) p) (T.row (n + 1) u c))
        (lin (T.row n u) (fun p => T.w (n + 1) p) (T.row (n + 1) v c)))

/-- `a⁺_u a_v + a_v a⁺_u = δ` on `n + 1` electrons, for one `u`. -/
def carAt (n : ℕ) (u : Fin (T.e + 1)) : Bool :=
  allF (T.e + 1) fun v => allF (T.dim (n + 1)) fun c =>
    isD c (if u.val = v.val then T.N (n + 1) c * T.B u * T.L n * T.L (n + 2) else 0)
      (merge 400 (lin (T.col n v) (fun p => T.w n p * T.L (n + 2)) (T.row n u c))
        (lin (T.row (n + 1) u) (fun d => T.w (n + 2) d * T.L n) (T.col (n + 1) v c)))

/-- `a_v a⁺_u = δ` on the vacuum. -/
def zeroOK : Bool :=
  allF (T.e + 1) fun u => allF (T.e + 1) fun v => allF (T.dim 0) fun c => allF (T.dim 0) fun c' =>
    eqZ (rsum (T.col 0 v c) fun d => T.a 0 u d c' * T.w 1 d)
      (if u.val = v.val ∧ c.val = c'.val then T.N 0 c * T.B u * T.L 1 else 0)

/-- `∑ a⁺_u a_u = n + 1` on `n + 1` electrons. -/
def numOK (n : ℕ) : Bool :=
  allF (T.dim (n + 1)) fun c => isD c ((n + 1 : ℕ) * T.N (n + 1) c * T.L n * T.LB)
    (sumR (fun u => lin (T.col n u) (fun p => T.w n p) (T.row n u c)) (fun u => T.wB u) (T.e + 1))

/-- The squares of the norms along `J₋`: `|Φ c|² = k (J - k + 1) |Φ (c-1)|²`, with `J` doubled. -/
def ladOK (n : ℕ) : Bool := allF (T.dim n) fun c =>
  Nat.ble (T.k n c) (T.J n c) &&
    ((if Nat.blt 0 (T.k n c) then Nat.blt 0 c && (Nat.beq (T.k n (c - 1) + 1) (T.k n c) &&
      Nat.beq (T.J n (c - 1)) (T.J n c)) else true) &&
    if Nat.blt (T.k n c) (T.J n c) then Nat.blt (c + 1) (T.dim n) && (Nat.beq (T.k n (c + 1)) (T.k n c + 1) &&
      (Nat.beq (T.J n (c + 1)) (T.J n c) &&
        Nat.beq (T.N n (c + 1)) ((T.k n c + 1) * (T.J n c - T.k n c) * T.N n c))) else true)

/-- The same for the orbitals. -/
def orbLadOK : Bool := allF T.e fun u => Nat.beq (T.B (u + 1)) ((u + 1) * (T.e - u) * T.B u)

/-- `a (c, J₋ p) + a (J₋ u) = a (J₊ c, p)`, with the norms. -/
def lowOK (n : ℕ) : Bool :=
  allF (T.e + 1) fun u => allF (T.dim (n + 1)) fun c => allF (T.dim n) fun p =>
    eqZ ((if Nat.blt (T.k n p) (T.J n p) then T.a n u c (p + 1) else 0) +
        if Nat.blt u T.e then T.a n (u + 1) c p else 0)
      (match T.k (n + 1) c with
        | 0 => 0
        | k + 1 => ((k + 1) * (T.J (n + 1) c - k) : ℕ) * T.a n u (c - 1) p)

/-- The numerator and the denominator of `⟨j m, J₀ J₀|J J⟩² = (2J+1)! (2J₀)! / ((j+J₀+J+1)! (J+J₀-j)!)`, with `j`, `J₀`, `J`
doubled. -/
def cgTop (e J₀ J : ℕ) : ℕ × ℕ := (Nat.factorial (J + 1) * Nat.factorial J₀,
  Nat.factorial ((e + J₀ + J) / 2 + 1) * Nat.factorial ((J + J₀ - e) / 2))

/-- **The stretched elements are those of the cfp**: `R n c p` is the signed square (numerator, denominator) of the
reduced element, for the states `c`, `p` with `M = J`. -/
def topOK (R : ℕ → ℕ → ℕ → ℤ × ℕ) (n : ℕ) : Bool :=
  allF (T.e + 1) fun u => allF (T.dim (n + 1)) fun c => allF (T.dim n) fun p =>
    if T.k (n + 1) c = 0 ∧ T.k n p = 0 ∧ T.J (n + 1) c + 2 * u.val = T.J n p + T.e then
      Nat.blt 0 (R n c p).2 &&
      (eqZ (T.a n u c p * T.a n u c p * ((T.J (n + 1) c + 1 : ℕ) * (cgTop T.e (T.J n p) (T.J (n + 1) c)).2 * (R n c p).2))
        (((R n c p).1.natAbs * (cgTop T.e (T.J n p) (T.J (n + 1) c)).1 : ℕ) *
          (T.N (n + 1) c * T.B u * T.N n p : ℕ)) &&
        decide (0 ≤ (if u.val % 2 = 0 then 1 else -1) * T.a n u c p * (R n c p).1))
    else true

/-- All the relations, from `n` electrons. -/
structure Rel (n : ℕ) : Prop where
  nrm : T.nrmOK n = true
  bnd : T.bndOK n = true
  anti : T.antiOK n = true
  car : ∀ u, T.carAt n u = true
  num : T.numOK n = true
  lad : T.ladOK n = true
  low : T.lowOK n = true
  m : T.mOK n = true

/-! ### Soundness -/

section Sound

lemma inv_sqrt {N w L : ℕ} (h : N * w = L) (hL : 0 < L) : (√(N : ℝ))⁻¹ * (√(N : ℝ))⁻¹ = (w : ℝ) * (L : ℝ)⁻¹ := by
  have hN : 0 < N := Nat.pos_of_ne_zero fun e => by subst e; omega
  have hw : 0 < w := Nat.pos_of_ne_zero fun e => by subst e; omega
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hw' : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hw.ne'
  rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg N), ← h]
  push_cast
  field_simp

/-- A sum over states that are not normalized. -/
lemma sum_nrm {D : ℕ} {N w : ℕ → ℕ} {L : ℕ} (hL : 0 < L) (h : ∀ p : Fin D, N p * w p = L) (f g : ℕ → ℤ) (α β : ℝ) :
    ∑ p : Fin D, (f p : ℝ) / (α * √(N p : ℝ)) * ((g p : ℝ) / (β * √(N p : ℝ))) =
      (α * β)⁻¹ * (L : ℝ)⁻¹ * ((∑ p : Fin D, f p * (g p * w p) : ℤ) : ℝ) := by
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have e := inv_sqrt (h p) hL
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv, mul_inv]
  linear_combination ((f p : ℝ) * α⁻¹ * g p * β⁻¹) * e

variable {T}

lemma dim_zero {n : ℕ} (h : T.dims.length ≤ n) : T.dim n = 0 := by simp [dim, h]

lemma lt_len {n k : ℕ} (hk : k ≤ n) (i : Fin (T.dim n)) : k < T.dims.length := by
  by_contra h
  have : T.dim n = 0 := dim_zero (by omega)
  exact absurd i.2 (by omega)

variable (hr : ∀ n, n < T.dims.length → T.Rel n)
include hr

lemma posL {n : ℕ} (h : n < T.dims.length) : 0 < T.L n :=
  Eq.mp Nat.blt_eq (Bool.and_eq_true_iff.1 (hr n h).nrm).1

lemma Nw {n : ℕ} (p : Fin (T.dim n)) : T.N n p * T.w n p = T.L n :=
  Eq.mp Nat.beq_eq (allF_sound (Bool.and_eq_true_iff.1 (hr n (lt_len le_rfl p)).nrm).2 p)

lemma posN {n : ℕ} (p : Fin (T.dim n)) : 0 < T.N n p :=
  Nat.pos_of_ne_zero fun e => by
    have h1 := Nw hr p
    have h2 := posL hr (lt_len le_rfl p)
    rw [e, Nat.zero_mul] at h1
    omega

lemma row_bnd {n : ℕ} (u : Fin (T.e + 1)) (c : Fin (T.dim (n + 1))) : bnd (T.dim n) (T.row n u c) = true :=
  allF_sound (Bool.and_eq_true_iff.1 (allF_sound (hr n (lt_len (Nat.le_succ n) c)).bnd u)).1 c

lemma col_bnd {n : ℕ} (u : Fin (T.e + 1)) (p : Fin (T.dim n)) : bnd (T.dim (n + 1)) (T.col n u p) = true :=
  (Bool.and_eq_true_iff.1
    (allF_sound (Bool.and_eq_true_iff.1 (allF_sound (hr n (lt_len le_rfl p)).bnd u)).2 p)).1

lemma col_ent {n : ℕ} (u : Fin (T.e + 1)) (p : Fin (T.dim n)) (c : Fin (T.dim (n + 1))) :
    ent (T.col n u p) c = T.a n u c p :=
  eqZ_sound (allF_sound (Bool.and_eq_true_iff.1
    (allF_sound (Bool.and_eq_true_iff.1 (allF_sound (hr n (lt_len le_rfl p)).bnd u)).2 p)).2 c)

/-- The sum over the states between. -/
lemma sumP {n : ℕ} (h : n < T.dims.length) (u : Fin (T.e + 1)) (c : Fin (T.dim (n + 1))) (g : ℕ → ℤ) (β : ℝ) :
    ∑ p : Fin (T.dim n), (T.a n u c p : ℝ) / T.nrm n u c p * ((g p : ℝ) / (β * √(T.N n p : ℝ))) =
      (√(T.N (n + 1) c) * √(T.B u) * β)⁻¹ * (T.L n : ℝ)⁻¹ *
        ((rsum (T.row n u c) fun p => g p * T.w n p : ℤ) : ℝ) := by
  rw [rsum_eq _ (row_bnd hr u c)]
  exact sum_nrm (posL hr h) (fun p => Nw hr p) (fun p => T.a n u c p) g _ β

/-- An entry that is not zero has the right `M`. -/
lemma ent_M {n : ℕ} (u : Fin (T.e + 1)) (c : Fin (T.dim (n + 1))) (p : Fin (T.dim n)) :
    T.a n u c p = 0 ∨ T.M (n + 1) c = T.M n p + ((T.e : ℤ) - 2 * u.val) :=
  (Bool.or_eq_true_iff.1 (allF_sound (allF_sound (allF_sound (hr n (lt_len le_rfl p)).m u) c) p)).imp eqZ_sound eqZ_sound

omit hr in
lemma rsum_congr {N : ℕ} {l : Row} (hl : bnd N l = true) {f g : ℕ → ℤ} (h : ∀ p : Fin N, f p = g p) :
    rsum l f = rsum l g := by
  rw [rsum_eq f hl, rsum_eq g hl]
  exact Finset.sum_congr rfl fun p _ => by rw [h p]

omit hr in
lemma rsum_mul (f : ℕ → ℤ) (t : ℤ) : ∀ l : Row, (rsum l fun p => f p * t) = rsum l f * t
  | [] => by simp [rsum]
  | (q, v) :: l => by rw [rsum, rsum, rsum_mul f t l]; ring

omit hr in
lemma posB (hB : T.orbOK = true) (u : Fin (T.e + 1)) : 0 < T.B u ∧ T.B u * T.wB u = T.LB ∧ 0 < T.LB := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hB
  have h1 : 0 < T.LB := Eq.mp Nat.blt_eq h1
  have h2 : T.B u * T.wB u = T.LB := Eq.mp Nat.beq_eq (allF_sound h2 u)
  exact ⟨Nat.pos_of_ne_zero fun e => by rw [e, Nat.zero_mul] at h2; omega, h2, h1⟩

/-- **A shell whose integers pass the checks satisfies the relations of `CfpCar`.** -/
theorem cfp (hB : T.orbOK = true) (h0 : T.zeroOK = true) (hd : ∀ n, T.dims.length ≤ n → T.L n = 1) :
    CfpCar.Cfp (κ := fun n => Fin (T.dim n)) T.A := by
  have hL : ∀ n, 0 < T.L n := fun n => by
    rcases Nat.lt_or_ge n T.dims.length with h | h
    · exact posL hr h
    · rw [hd n h]; exact one_pos
  have sq : ∀ {n : ℕ}, 0 < n → √(n : ℝ) * √(n : ℝ) = n ∧ √(n : ℝ) ≠ 0 := fun {n} h =>
    ⟨Real.mul_self_sqrt (Nat.cast_nonneg n), (Real.sqrt_pos.2 (Nat.cast_pos.2 h)).ne'⟩
  -- the two sums
  have s1 : ∀ {n : ℕ} (u v : Fin (T.e + 1)) (c : Fin (T.dim (n + 2))) (q : Fin (T.dim n)),
      (T.A (n + 1) u * T.A n v) c q = (((√(T.N (n + 2) c) * √(T.B u) * (√(T.B v) * √(T.N n q)))⁻¹ *
        (T.L (n + 1) : ℝ)⁻¹ * ((rsum (T.row (n + 1) u c) fun p => T.a n v p q * T.w (n + 1) p : ℤ) : ℝ) : ℝ) : ℂ) :=
    fun {n} u v c q => by
      rw [Matrix.mul_apply, ← sumP hr (lt_len (Nat.le_succ _) c) u c (fun p => T.a n v p q), Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [A, A, ← Complex.ofReal_mul]
      congr 3
      simp only [nrm]
      ring
  have s2 : ∀ {n : ℕ} (u v : Fin (T.e + 1)) (c c' : Fin (T.dim (n + 1))),
      (T.A n u * (T.A n v)ᴴ) c c' = (((√(T.N (n + 1) c) * √(T.B u) * (√(T.N (n + 1) c') * √(T.B v)))⁻¹ *
        (T.L n : ℝ)⁻¹ * ((rsum (T.row n u c) fun p => T.a n v c' p * T.w n p : ℤ) : ℝ) : ℝ) : ℂ) :=
    fun {n} u v c c' => by
      rw [Matrix.mul_apply, ← sumP hr (lt_len (Nat.le_succ _) c) u c (fun p => T.a n v c' p), Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Matrix.conjTranspose_apply, A, A, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
      rfl
  have s3 : ∀ {n : ℕ} (u v : Fin (T.e + 1)) (c c' : Fin (T.dim n)),
      ((T.A n v)ᴴ * T.A n u) c c' = (((√(T.B v) * √(T.N n c) * (√(T.B u) * √(T.N n c')))⁻¹ *
        (T.L (n + 1) : ℝ)⁻¹ * ((rsum (T.col n v c) fun d => T.a n u d c' * T.w (n + 1) d : ℤ) : ℝ) : ℝ) : ℂ) :=
    fun {n} u v c c' => by
      rw [Matrix.mul_apply, rsum_eq _ (col_bnd hr v c)]
      simp only [col_ent hr]
      rw [← sum_nrm (hL (n + 1)) (fun p => Nw hr p) (fun d => T.a n v d c) (fun d => T.a n u d c'), Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Matrix.conjTranspose_apply, A, A, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
      congr 3
      · simp only [nrm]; ring
      · simp only [nrm]; ring
  refine ⟨fun n u v => ?_, fun u v => ?_, fun n u v => ?_, fun n => ?_⟩
  · have key : ∀ u v : Fin (T.e + 1), u ≤ v → T.A (n + 1) u * T.A n v + T.A (n + 1) v * T.A n u = 0 := by
      intro u v huv
      ext c q
      have e := allF_sound (allF_sound (hr n (lt_len (by omega) c)).anti u) v
      have hh : Nat.blt v.val u.val = false := by
        rw [← Bool.not_eq_true, Nat.blt_eq]
        exact Nat.not_lt.2 huv
      rw [hh] at e
      have e := isD_sound (allF_sound e c) q
      rw [ite_self, ent_merge, ent_lin, ent_lin] at e
      change (rsum (T.row (n + 1) u c) fun p => T.a n v p q * T.w (n + 1) p) +
        (rsum (T.row (n + 1) v c) fun p => T.a n u p q * T.w (n + 1) p) = 0 at e
      have e := congrArg (Int.cast (R := ℝ)) e
      rw [Int.cast_add, Int.cast_zero] at e
      rw [Matrix.add_apply, s1, s1, ← Complex.ofReal_add, Matrix.zero_apply, Complex.ofReal_eq_zero]
      linear_combination ((√(T.N (n + 2) c) * √(T.B u) * (√(T.B v) * √(T.N n q)))⁻¹ * (T.L (n + 1) : ℝ)⁻¹) * e
    rcases le_total u v with huv | huv
    · exact key u v huv
    · exact (add_comm _ _).trans (key v u huv)
  · ext c c'
    have e := congrArg (Int.cast (R := ℝ)) (eqZ_sound
      (allF_sound (allF_sound (allF_sound (allF_sound h0 u) v) c) c'))
    rw [s3, e]
    by_cases hu : u = v
    · subst hu
      by_cases hcc : c = c'
      · subst hcc
        obtain ⟨b1, b2⟩ := sq (posB hB u).1
        obtain ⟨n1, n2⟩ := sq (posN hr c)
        have l1 : (T.L 1 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hL 1).ne'
        rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl, Matrix.one_apply_eq, Complex.ofReal_eq_one]
        push_cast
        generalize √(T.B u : ℝ) = x at b1 b2 ⊢
        generalize √(T.N 0 c : ℝ) = y at n1 n2 ⊢
        rw [← b1, ← n1]
        field_simp
      · have : c.val ≠ c'.val := fun h => hcc (Fin.ext h)
        simp [this, hcc]
    · have : u.val ≠ v.val := fun h => hu (Fin.ext h)
      simp [this, hu]
  · ext c c'
    have e := isD_sound (allF_sound (allF_sound ((hr n (lt_len (Nat.le_succ _) c)).car u) v) c) c'
    rw [ent_merge, ent_lin, ent_lin, rsum_congr (row_bnd hr u c) (g := fun p => T.a n v c' p * T.w n p * T.L (n + 2))
      (fun p => by rw [col_ent hr v p c', mul_assoc]), rsum_mul] at e
    simp only [← mul_assoc] at e
    rw [rsum_mul, show (if c.val = c'.val then (if u.val = v.val then (T.N (n + 1) c * T.B u * T.L n * T.L (n + 2) : ℤ)
      else 0) else 0) = if u.val = v.val ∧ c.val = c'.val then (T.N (n + 1) c * T.B u * T.L n * T.L (n + 2) : ℤ) else 0 from by
        by_cases h1 : c.val = c'.val <;> by_cases h2 : u.val = v.val <;> simp only [h1, h2, and_self, and_true,
          and_false, ↓reduceIte]] at e
    change (rsum (T.row n u c) fun p => T.a n v c' p * T.w n p) * T.L (n + 2) +
      (rsum (T.col (n + 1) v c) fun d => T.a (n + 1) u d c' * T.w (n + 2) d) * T.L n = _ at e
    have e := congrArg (Int.cast (R := ℝ)) e
    rw [Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast] at e
    rw [Matrix.add_apply, s2, s3, ← Complex.ofReal_add]
    have l1 : (T.L n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hL n).ne'
    have l2 : (T.L (n + 2) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hL (n + 2)).ne'
    obtain ⟨b1, b2⟩ := sq (posB hB u).1
    obtain ⟨_, b4⟩ := sq (posB hB v).1
    obtain ⟨n1, n2⟩ := sq (posN hr c)
    obtain ⟨_, n4⟩ := sq (posN hr c')
    have e' : (√(T.N (n + 1) c) * √(T.B u) * (√(T.N (n + 1) c') * √(T.B v)))⁻¹ * (T.L n : ℝ)⁻¹ *
          ((rsum (T.row n u c) fun p => T.a n v c' p * T.w n p : ℤ) : ℝ) +
        (√(T.B v) * √(T.N (n + 1) c) * (√(T.B u) * √(T.N (n + 1) c')))⁻¹ * (T.L (n + 1 + 1) : ℝ)⁻¹ *
          ((rsum (T.col (n + 1) v c) fun d => T.a (n + 1) u d c' * T.w (n + 1 + 1) d : ℤ) : ℝ) =
        (√(T.N (n + 1) c) * √(T.B u) * (√(T.N (n + 1) c') * √(T.B v)))⁻¹ * (T.L n : ℝ)⁻¹ * (T.L (n + 2) : ℝ)⁻¹ *
          ((if u.val = v.val ∧ c.val = c'.val then T.N (n + 1) c * T.B u * T.L n * T.L (n + 2) else 0 : ℤ) : ℝ) := by
      rw [← e]
      field_simp
    rw [e']
    by_cases hu : u = v
    · subst hu
      by_cases hcc : c = c'
      · subst hcc
        rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl, Matrix.one_apply_eq, Complex.ofReal_eq_one]
        push_cast
        clear b4 n4 e e'
        generalize √(T.B u : ℝ) = x at b1 b2 ⊢
        generalize √(T.N (n + 1) c : ℝ) = y at n1 n2 ⊢
        rw [← b1, ← n1]
        field_simp
      · have : c.val ≠ c'.val := fun h => hcc (Fin.ext h)
        simp [this, hcc]
    · have : u.val ≠ v.val := fun h => hu (Fin.ext h)
      simp [this, hu]
  · ext c c'
    have hl : n < T.dims.length := lt_len (Nat.le_succ _) c
    have e := isD_sound (allF_sound (hr n hl).num c) c'
    rw [ent_sumR, Finset.sum_congr rfl fun u _ => by
      rw [ent_lin, rsum_congr (row_bnd hr u c) (g := fun p => T.a n u c' p * T.w n p) fun p => by rw [col_ent hr u p c']]] at e
    have e := congrArg (Int.cast (R := ℝ)) e
    rw [Int.cast_sum] at e
    obtain ⟨n1, n2⟩ := sq (posN hr c)
    obtain ⟨_, n4⟩ := sq (posN hr c')
    have l1 : (T.L n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hL n).ne'
    have lb : (T.LB : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (posB hB 0).2.2.ne'
    rw [Matrix.sum_apply]
    simp only [s2]
    rw [← Complex.ofReal_sum]
    have e' : ∑ u : Fin (T.e + 1), (√(T.N (n + 1) c) * √(T.B u) * (√(T.N (n + 1) c') * √(T.B u)))⁻¹ * (T.L n : ℝ)⁻¹ *
          ((rsum (T.row n u c) fun p => T.a n u c' p * T.w n p : ℤ) : ℝ) =
        (√(T.N (n + 1) c) * √(T.N (n + 1) c'))⁻¹ * (T.L n : ℝ)⁻¹ * (T.LB : ℝ)⁻¹ *
          ((if c.val = c'.val then (n + 1 : ℕ) * T.N (n + 1) c * T.L n * T.LB else 0 : ℤ) : ℝ) := by
      rw [← e, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      obtain ⟨b1, b2, b3⟩ := posB hB u
      have hb := inv_sqrt b2 b3
      push_cast
      simp only [mul_inv]
      linear_combination ((√(T.N (n + 1) c))⁻¹ * (√(T.N (n + 1) c'))⁻¹ * (T.L n : ℝ)⁻¹ *
        ((rsum (T.row n u c) fun p => T.a n u c' p * T.w n p : ℤ) : ℝ)) * hb
    rw [e']
    by_cases hcc : c = c'
    · subst hcc
      rw [ite_eq_left rfl, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, ← Complex.ofReal_natCast]
      congr 1
      push_cast
      clear n4 e e'
      generalize √(T.N (n + 1) c : ℝ) = y at n1 n2 ⊢
      rw [← n1]
      field_simp
    · have : c.val ≠ c'.val := fun h => hcc (Fin.ext h)
      simp [this, hcc]

/-! ### The angular momentum of the states -/

/-- `J₋` on the orbitals: `e_u ↦ √((u+1)(2j-u)) e_(u+1)`. -/
noncomputable def ρlow (T : JShell) : Matrix (Fin (T.e + 1)) (Fin (T.e + 1)) ℂ := fun v u =>
  if v.val = u.val + 1 then ((√(((u.val + 1) * (T.e - u.val) : ℕ) : ℝ) : ℝ) : ℂ) else 0

/-- `J₋` on the states. -/
noncomputable def Dlow (T : JShell) (n : ℕ) : Matrix (Fin (T.dim n)) (Fin (T.dim n)) ℂ := fun c p =>
  if c.val = p.val + 1 ∧ T.k n p < T.J n p then
    ((√(((T.k n p + 1) * (T.J n p - T.k n p) : ℕ) : ℝ) : ℝ) : ℂ) else 0

lemma lad {n : ℕ} (c : Fin (T.dim n)) : T.k n c ≤ T.J n c ∧
    (0 < T.k n c → 0 < c.val ∧ T.k n (c - 1) + 1 = T.k n c ∧ T.J n (c - 1) = T.J n c) ∧
    (T.k n c < T.J n c → c.val + 1 < T.dim n ∧ T.k n (c + 1) = T.k n c + 1 ∧
      T.N n (c + 1) = (T.k n c + 1) * (T.J n c - T.k n c) * T.N n c) := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 (allF_sound (hr n (lt_len le_rfl c)).lad c)
  obtain ⟨h2, h3⟩ := Bool.and_eq_true_iff.1 h2
  refine ⟨Nat.le_of_ble_eq_true h1, fun h => ?_, fun h => ?_⟩
  · rw [ite_eq_left (Eq.mpr Nat.blt_eq h)] at h2
    obtain ⟨a1, a2⟩ := Bool.and_eq_true_iff.1 h2
    obtain ⟨a2, a3⟩ := Bool.and_eq_true_iff.1 a2
    exact ⟨Eq.mp Nat.blt_eq a1, Eq.mp Nat.beq_eq a2, Eq.mp Nat.beq_eq a3⟩
  · rw [ite_eq_left (Eq.mpr Nat.blt_eq h)] at h3
    obtain ⟨a1, a2⟩ := Bool.and_eq_true_iff.1 h3
    obtain ⟨a2, a3⟩ := Bool.and_eq_true_iff.1 a2
    obtain ⟨_, a4⟩ := Bool.and_eq_true_iff.1 a3
    exact ⟨Eq.mp Nat.blt_eq a1, Eq.mp Nat.beq_eq a2, Eq.mp Nat.beq_eq a4⟩

/-- The matrices intertwine `J₋`. -/
theorem low_inter (hB : T.orbOK = true) (hBl : T.orbLadOK = true) {n : ℕ} (u : Fin (T.e + 1)) :
    T.A n u * T.Dlow n + ∑ v, T.ρlow v u • T.A n v = T.Dlow (n + 1) * T.A n u := by
  ext c p
  have hl : n < T.dims.length := lt_len le_rfl p
  have e := congrArg (Int.cast (R := ℝ)) (eqZ_sound (allF_sound (allF_sound (allF_sound (hr n hl).low u) c) p))
  have hNc : √(T.N (n + 1) c : ℝ) ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 (posN hr c))).ne'
  have hNp : √(T.N n p : ℝ) ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 (posN hr p))).ne'
  have hBu : √(T.B u : ℝ) ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 (posB hB u).1)).ne'
  -- the three terms
  have t1 : (T.A n u * T.Dlow n) c p =
      ((((if Nat.blt (T.k n p) (T.J n p) then T.a n u c (p + 1) else 0 : ℤ) : ℝ) / T.nrm n u c p : ℝ) : ℂ) := by
    rw [Matrix.mul_apply]
    by_cases h : T.k n p < T.J n p
    · obtain ⟨a1, _, a3⟩ := (lad hr p).2.2 h
      rw [Finset.sum_eq_single (⟨p + 1, a1⟩ : Fin (T.dim n)), ite_eq_left (Eq.mpr Nat.blt_eq h)]
      · have hs : √(((T.k n p + 1) * (T.J n p - T.k n p) : ℕ) : ℝ) ≠ 0 :=
          (Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.mul_pos (Nat.succ_pos _) (Nat.sub_pos_of_lt h)))).ne'
        rw [A, Dlow, ite_eq_left ⟨rfl, h⟩, ← Complex.ofReal_mul]
        congr 1
        simp only [nrm, a3]
        rw [Nat.cast_mul _ (T.N n p), Real.sqrt_mul (Nat.cast_nonneg _)]
        field_simp
      · intro q _ hq
        rw [Dlow, ite_eq_right (fun h' => hq (Fin.ext h'.1)), mul_zero]
      · exact fun h' => absurd (Finset.mem_univ _) h'
    · rw [ite_eq_right (fun h' => h (Eq.mp Nat.blt_eq h')), Finset.sum_eq_zero fun q _ => by
        rw [Dlow, ite_eq_right (fun h' => h h'.2), mul_zero]]
      simp
  have t2 : (∑ v, T.ρlow v u • T.A n v) c p =
      ((((if Nat.blt u T.e then T.a n (u + 1) c p else 0 : ℤ) : ℝ) / T.nrm n u c p : ℝ) : ℂ) := by
    rw [Matrix.sum_apply]
    by_cases h : u.val < T.e
    · rw [Finset.sum_eq_single (⟨u + 1, Nat.succ_lt_succ h⟩ : Fin (T.e + 1)), ite_eq_left (Eq.mpr Nat.blt_eq h)]
      · have hs : √(((u.val + 1) * (T.e - u.val) : ℕ) : ℝ) ≠ 0 :=
          (Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.mul_pos (Nat.succ_pos _) (Nat.sub_pos_of_lt h)))).ne'
        have hb : T.B (u.val + 1) = (u.val + 1) * (T.e - u.val) * T.B u :=
          Eq.mp Nat.beq_eq (allF_sound hBl ⟨u.val, h⟩)
        rw [Matrix.smul_apply, smul_eq_mul, A, ρlow, ite_eq_left rfl, ← Complex.ofReal_mul]
        congr 1
        simp only [nrm, hb]
        rw [Nat.cast_mul _ (T.B u), Real.sqrt_mul (Nat.cast_nonneg _)]
        field_simp
      · intro q _ hq
        rw [Matrix.smul_apply, ρlow, ite_eq_right (fun h' => hq (Fin.ext h')), zero_smul]
      · exact fun h' => absurd (Finset.mem_univ _) h'
    · rw [ite_eq_right (fun h' => h (Eq.mp Nat.blt_eq h')), Finset.sum_eq_zero fun q _ => by
        rw [Matrix.smul_apply, ρlow, ite_eq_right (fun h' => by omega), zero_smul]]
      simp
  have t3 : (T.Dlow (n + 1) * T.A n u) c p =
      ((((match T.k (n + 1) c with
        | 0 => 0
        | k + 1 => ((k + 1) * (T.J (n + 1) c - k) : ℕ) * T.a n u (c - 1) p : ℤ) : ℝ) / T.nrm n u c p : ℝ) : ℂ) := by
    rw [Matrix.mul_apply]
    rcases hk : T.k (n + 1) c with _ | k
    · rw [Finset.sum_eq_zero fun d _ => by
        rw [Dlow, ite_eq_right, zero_mul]
        rintro ⟨h1, h2⟩
        have := ((lad hr d).2.2 h2).2.1
        rw [← h1] at this
        omega]
      simp
    · obtain ⟨b1, b2, b3⟩ := (lad hr c).2.1 (by omega)
      have b0 := (lad hr c).1
      have hlt : c.val - 1 < T.dim (n + 1) := by omega
      rw [Finset.sum_eq_single (⟨c - 1, hlt⟩ : Fin (T.dim (n + 1)))]
      · have hk1 : T.k (n + 1) (c - 1) = k := by omega
        have h2 : T.k (n + 1) (c - 1) < T.J (n + 1) (c - 1) := by omega
        have hN := ((lad hr (⟨c - 1, hlt⟩ : Fin (T.dim (n + 1)))).2.2 h2).2.2
        have hc1 : c.val - 1 + 1 = c.val := by omega
        simp only [hc1, hk1, b3] at hN
        have hs0 : 0 < (k + 1) * (T.J (n + 1) c - k) := Nat.mul_pos (Nat.succ_pos _) (by omega)
        have hs : √(((k + 1) * (T.J (n + 1) c - k) : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 hs0)).ne'
        have hs2 := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) ((k + 1) * (T.J (n + 1) c - k)))
        have hN' : √(T.N (n + 1) (c - 1) : ℝ) ≠ 0 :=
          (Real.sqrt_pos.2 (Nat.cast_pos.2 (posN hr (⟨c - 1, hlt⟩ : Fin (T.dim (n + 1)))))).ne'
        rw [A, Dlow, ite_eq_left ⟨hc1.symm, h2⟩, ← Complex.ofReal_mul]
        congr 1
        simp only [nrm, hN, hk1, b3]
        rw [Nat.cast_mul _ (T.N (n + 1) (c - 1)), Real.sqrt_mul (Nat.cast_nonneg _), Int.cast_mul, Int.cast_natCast]
        generalize √(((k + 1) * (T.J (n + 1) c - k) : ℕ) : ℝ) = x at hs hs2 ⊢
        rw [← hs2]
        field_simp
      · intro d _ hd
        rw [Dlow, ite_eq_right (fun h' => hd (Fin.ext (by simp only; omega))), zero_mul]
      · exact fun h' => absurd (Finset.mem_univ _) h'
  rw [Matrix.add_apply, t1, t2, t3, ← Complex.ofReal_add, ← add_div, ← e, Int.cast_add]

/-- The matrices intertwine `J_z`. -/
theorem weight_inter {n : ℕ} (u : Fin (T.e + 1)) :
    T.A n u * Matrix.diagonal (fun p : Fin (T.dim n) => ((T.M n p : ℤ) : ℂ)) +
      ∑ v, Matrix.diagonal (fun v : Fin (T.e + 1) => (((T.e : ℤ) - 2 * v.val : ℤ) : ℂ)) v u • T.A n v =
    Matrix.diagonal (fun p : Fin (T.dim (n + 1)) => ((T.M (n + 1) p : ℤ) : ℂ)) * T.A n u := by
  ext c p
  have hl : n < T.dims.length := lt_len le_rfl p
  rw [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.sum_apply, Finset.sum_eq_single u
    (fun v _ hv => by rw [Matrix.smul_apply, Matrix.diagonal_apply_ne _ hv, zero_smul])
    (fun h' => absurd (Finset.mem_univ _) h'), Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
  rcases ent_M hr u c p with h | h
  · have : T.A n u c p = 0 := by rw [A, h]; simp
    rw [this]
    ring
  · rw [h]
    push_cast
    ring

omit hr in
lemma eq_of_sq {x y : ℝ} (h : x * x = y * y) (h0 : 0 ≤ x * y) : x = y := by
  rcases mul_self_eq_mul_self_iff.1 h with h | h
  · exact h
  · have : y = 0 := by
      rw [h] at h0
      nlinarith [mul_self_nonneg y]
    rw [h, this, neg_zero]

/-- The number with the signed square `r.1 / r.2`. -/
noncomputable def sr (r : ℤ × ℕ) : ℝ := (if 0 ≤ r.1 then 1 else -1) * √((r.1.natAbs : ℝ) / r.2)

/-- **The elements between the states with `M = J`** are the Clebsch–Gordan coefficient times the reduced element of the
table over `√(2J+1)`. -/
theorem top (hB : T.orbOK = true) {R : ℕ → ℕ → ℕ → ℤ × ℕ} (hR : ∀ n, n < T.dims.length → T.topOK R n = true) {n : ℕ}
    (u : Fin (T.e + 1)) (c : Fin (T.dim (n + 1))) (p : Fin (T.dim n)) (hc : T.k (n + 1) c = 0) (hp : T.k n p = 0)
    (hu : T.J (n + 1) c + 2 * u.val = T.J n p + T.e) :
    T.A n u c p = (((-1) ^ u.val * √(((cgTop T.e (T.J n p) (T.J (n + 1) c)).1 : ℝ) / (cgTop T.e (T.J n p) (T.J (n + 1) c)).2) *
      sr (R n c p) / √((T.J (n + 1) c + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
  have e := allF_sound (allF_sound (allF_sound (hR n (lt_len le_rfl p)) u) c) p
  rw [ite_eq_left ⟨hc, hp, hu⟩] at e
  obtain ⟨e1, e2⟩ := Bool.and_eq_true_iff.1 e
  obtain ⟨e2, e3⟩ := Bool.and_eq_true_iff.1 e2
  have hd : ((R n c p).2 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt (Eq.mp Nat.blt_eq e1))
  have e2 := congrArg (Int.cast (R := ℝ)) (eqZ_sound e2)
  have e3 := of_decide_eq_true e3
  have hcg : ((cgTop T.e (T.J n p) (T.J (n + 1) c)).2 : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
  have hJ : ((T.J (n + 1) c + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  have pN := Nat.cast_pos (α := ℝ).2 (posN hr c)
  have pP := Nat.cast_pos (α := ℝ).2 (posN hr p)
  have pB := Nat.cast_pos (α := ℝ).2 (posB hB u).1
  have q1 := Real.mul_self_sqrt pN.le
  have q2 := Real.mul_self_sqrt pP.le
  have q3 := Real.mul_self_sqrt pB.le
  have hn : 0 < T.nrm n u c p := mul_pos (mul_pos (Real.sqrt_pos.2 pN) (Real.sqrt_pos.2 pB)) (Real.sqrt_pos.2 pP)
  have hnn : T.nrm n u c p * T.nrm n u c p = T.N (n + 1) c * T.B u * T.N n p := by
    rw [show T.nrm n u c p * T.nrm n u c p = √(T.N (n + 1) c) * √(T.N (n + 1) c) * (√(T.B u) * √(T.B u)) *
      (√(T.N n p) * √(T.N n p)) by simp only [nrm]; ring, q1, q2, q3]
  have hsg : ((-1 : ℝ) ^ u.val) * (-1) ^ u.val = 1 := by rw [← mul_pow]; simp
  have hsr : sr (R n c p) * sr (R n c p) = ((R n c p).1.natAbs : ℝ) / (R n c p).2 := by
    rw [sr, mul_mul_mul_comm, Real.mul_self_sqrt (by positivity)]
    split_ifs <;> simp
  rw [A]
  congr 1
  refine eq_of_sq ?_ ?_
  · have h1 := Real.mul_self_sqrt (show (0 : ℝ) ≤ ((cgTop T.e (T.J n p) (T.J (n + 1) c)).1 : ℝ) /
      (cgTop T.e (T.J n p) (T.J (n + 1) c)).2 by positivity)
    have h2 := Real.mul_self_sqrt (show (0 : ℝ) ≤ ((T.J (n + 1) c + 1 : ℕ) : ℝ) by positivity)
    rw [div_mul_div_comm, hnn, div_mul_div_comm, h2,
      show ∀ a b c : ℝ, a * b * c * (a * b * c) = a * a * (b * b) * (c * c) from fun a b c => by ring, hsg, h1, hsr]
    have ha : (((R n c p).1.natAbs : ℕ) : ℝ) = |((R n c p).1 : ℝ)| := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [ha]
    push_cast at e2 hJ ⊢
    field_simp
    linear_combination e2
  · have hs : (0 : ℝ) ≤ (T.a n u c p : ℝ) * (-1) ^ u.val * (if 0 ≤ (R n c p).1 then 1 else -1) := by
      have h3 : (0 : ℝ) ≤ (((if u.val % 2 = 0 then 1 else -1) * T.a n u c p * (R n c p).1 : ℤ) : ℝ) := by exact_mod_cast e3
      have h4 : ((-1 : ℝ) ^ u.val) = ((if u.val % 2 = 0 then 1 else -1 : ℤ) : ℝ) := by
        split_ifs with h
        · rw [Even.neg_one_pow (Nat.even_iff.2 h), Int.cast_one]
        · rw [Odd.neg_one_pow (Nat.odd_iff.2 (by omega))]
          simp
      rw [h4]
      rcases lt_trichotomy (R n c p).1 0 with h | h | h
      · rw [ite_eq_right (not_le.2 h)]
        have h5 : ((R n c p).1 : ℝ) < 0 := Int.cast_lt_zero.2 h
        push_cast at h3 ⊢
        nlinarith
      · -- then the entry is zero
        rw [h] at e2
        have : (T.a n u c p : ℝ) = 0 := by
          simp only [Int.natAbs_zero, Nat.cast_zero, zero_mul, Int.cast_zero, Int.cast_mul,
            Int.cast_natCast, mul_eq_zero, or_self, hJ, hcg, hd, or_false] at e2
          exact e2
        rw [this]
        simp
      · rw [ite_eq_left h.le]
        have h5 : (0 : ℝ) < ((R n c p).1 : ℝ) := Int.cast_pos.2 h
        push_cast at h3 ⊢
        nlinarith
    have : (T.a n u c p : ℝ) / T.nrm n u c p * ((-1) ^ u.val *
        √(((cgTop T.e (T.J n p) (T.J (n + 1) c)).1 : ℝ) / (cgTop T.e (T.J n p) (T.J (n + 1) c)).2) * sr (R n c p) /
        √((T.J (n + 1) c + 1 : ℕ) : ℝ)) = (T.a n u c p : ℝ) * (-1) ^ u.val * (if 0 ≤ (R n c p).1 then 1 else -1) *
        ((T.nrm n u c p)⁻¹ * (√(((cgTop T.e (T.J n p) (T.J (n + 1) c)).1 : ℝ) / (cgTop T.e (T.J n p) (T.J (n + 1) c)).2) *
          √(((R n c p).1.natAbs : ℝ) / (R n c p).2) * (√((T.J (n + 1) c + 1 : ℕ) : ℝ))⁻¹)) := by
      rw [sr]
      ring
    rw [this]
    exact mul_nonneg hs (by positivity)

/-- **What a certified table of cfp of `jⁿ` says.** The states `Ψ n c`, built from the table in a Fock space of the
orbitals `u = 0 … 2j` (`m = j - u`), are orthonormal; the creation operators have the matrix `A` between them; every operator
with the commutators of `J₋` (`Jm`) and of `2 J_z` (`Jz`) with the creation operators acts on them as on `|J M⟩` (`Dlow`:
`J₋ |J M⟩ = √((J+M)(J-M+1)) |J M-1⟩`, the next state in the list); for the states with `M = J` the elements of `A` are the
Clebsch–Gordan coefficient times the reduced element `sr (R n c p)` of the table over `√(2J+1)`. -/
def Right (T : JShell) (R : ℕ → ℕ → ℕ → ℤ × ℕ) {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (S : CfpCar.Fock F (Fin (T.e + 1))) : Prop :=
    (∀ n, Orthonormal ℂ (CfpCar.Ψ (κ := fun n => Fin (T.dim n)) S T.A n)) ∧
    (∀ (n : ℕ) (u : Fin (T.e + 1)) (c : Fin (T.dim (n + 1))) (p : Fin (T.dim n)),
      ⟪CfpCar.Ψ (κ := fun n => Fin (T.dim n)) S T.A (n + 1) c,
        S.cr u (CfpCar.Ψ (κ := fun n => Fin (T.dim n)) S T.A n p)⟫_ℂ = T.A n u c p) ∧
    (∀ Jm : F →ₗ[ℂ] F, Jm S.vac = 0 → (∀ u x, Jm (S.cr u x) = S.cr u (Jm x) + ∑ v, T.ρlow v u • S.cr v x) →
      ∀ n p, Jm (CfpCar.Ψ (κ := fun n => Fin (T.dim n)) S T.A n p) =
        ∑ c, T.Dlow n c p • CfpCar.Ψ (κ := fun n => Fin (T.dim n)) S T.A n c) ∧
    (∀ Jz : F →ₗ[ℂ] F, Jz S.vac = 0 →
      (∀ u x, Jz (S.cr u x) = S.cr u (Jz x) + (((T.e : ℤ) - 2 * u.val : ℤ) : ℂ) • S.cr u x) →
      ∀ n p, Jz (CfpCar.Ψ (κ := fun n => Fin (T.dim n)) S T.A n p) =
        ((T.M n p : ℤ) : ℂ) • CfpCar.Ψ (κ := fun n => Fin (T.dim n)) S T.A n p) ∧
    ∀ (n : ℕ) (u : Fin (T.e + 1)) (c : Fin (T.dim (n + 1))) (p : Fin (T.dim n)), T.k (n + 1) c = 0 → T.k n p = 0 →
      T.J (n + 1) c + 2 * u.val = T.J n p + T.e →
      T.A n u c p = (((-1) ^ u.val * √(((cgTop T.e (T.J n p) (T.J (n + 1) c)).1 : ℝ) /
        (cgTop T.e (T.J n p) (T.J (n + 1) c)).2) * sr (R n c p) / √((T.J (n + 1) c + 1 : ℕ) : ℝ) : ℝ) : ℂ)

/-- **A certified table of cfp of `jⁿ`** (`Right`). -/
theorem main (hB : T.orbOK = true) (hBl : T.orbLadOK = true) (h0 : T.zeroOK = true)
    (hd : ∀ n, T.dims.length ≤ n → T.L n = 1) (hd0 : T.dim 0 = 1) (hJ0 : T.J 0 0 = 0) (hk0 : T.k 0 0 = 0)
    {R : ℕ → ℕ → ℕ → ℤ × ℕ} (hR : ∀ n, n < T.dims.length → T.topOK R n = true)
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] (S : CfpCar.Fock F (Fin (T.e + 1))) : T.Right R S := by
  have hc := cfp hr hB h0 hd
  have hss : Subsingleton (Fin (T.dim 0)) := by rw [hd0]; infer_instance
  have hz : ∀ c : Fin (T.dim 0), c.val = 0 := fun c => by
    have := c.2
    omega
  refine ⟨CfpCar.orthonormal hc, fun n u c p => CfpCar.matrix_element hc n u c p, fun Jm hv hJ => ?_, fun Jz hv hJ => ?_,
    fun n u c p h1 h2 h3 => top hr hB hR u c p h1 h2 h3⟩
  · refine CfpCar.derivation hc hv hJ ?_ fun n u => low_inter hr hB hBl u
    ext c p
    rw [Dlow, ite_eq_right, Matrix.zero_apply]
    rintro ⟨h1, _⟩
    rw [hz c] at h1
    omega
  · intro n p
    have h := CfpCar.derivation hc hv (ρ := Matrix.diagonal fun v : Fin (T.e + 1) => (((T.e : ℤ) - 2 * v.val : ℤ) : ℂ))
      (D := fun n => Matrix.diagonal (fun p : Fin (T.dim n) => ((T.M n p : ℤ) : ℂ))) (fun u x => by
        rw [hJ, Finset.sum_eq_single u (fun v _ hv => by rw [Matrix.diagonal_apply_ne _ hv, zero_smul])
          (fun h' => absurd (Finset.mem_univ _) h'), Matrix.diagonal_apply_eq]) (by
        ext c p
        rw [Subsingleton.elim c p, Matrix.diagonal_apply_eq, hz p, M, hJ0, hk0]
        simp) (fun n u => weight_inter hr u) n p
    rw [h, Finset.sum_eq_single p (fun v _ hv => by rw [Matrix.diagonal_apply_ne _ hv, zero_smul])
      (fun h' => absurd (Finset.mem_univ _) h'), Matrix.diagonal_apply_eq]

end Sound

end JShell

end TabShellJ
