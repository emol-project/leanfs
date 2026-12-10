import LeanFS.CfpFock
import LeanFS.TabLin
import LeanFS.TabPent

/-!
# Certified tables of cfp

The cfp of a shell, times the couplings of the group and of the spin, are the matrix elements of the creation operators
between the states of the shell. The kernel checks that these matrices anticommute as creation operators do; by
`CfpCar` they are then the matrix elements between orthonormal states of the Fock space.

* `Shell` : the matrices as sparse rows: `row n u c` lists the parents `p` of the state `c` of `n + 1` electrons with
  the entry `⟨c| a⁺_u |p⟩` (times the scale `s`); `ent` reads an entry.
* `zeroOK`, `antiOK`, `carOK`, `numOK` : the relations, entry by entry; **`Shell.cfp`**: then `CfpCar.Cfp`.
* `rt k` : `6 √(k/12)` in `ℤ[√2, √3]` (`emb_rt`); `cgS` : the Clebsch–Gordan coefficients `⟨S₀ M₀ ½ σ|S M⟩` of
  spin 1/2, times `6`, for `S₀ ≤ 3/2` (`emb_cgS`).
-/

open Matrix TabCertQ TabLin
open scoped ComplexConjugate

namespace TabShell

/-! ### Sparse rows -/

/-- A row: the columns and the entries that are not zero. -/
abbrev Row := List (ℕ × V)

/-- The entry at the column `p`. -/
def ent : Row → ℕ → V
  | [], _ => V.z
  | (q, v) :: l, p => if Nat.beq q p then OQ.add v (ent l p) else ent l p

/-- `∑ p, l p * f p`. -/
def rsum : Row → (ℕ → V) → V
  | [], _ => V.z
  | (q, v) :: l, f => OQ.add (OQ.mul v (f q)) (rsum l f)

/-- The columns are below `N`. -/
def bnd (N : ℕ) : Row → Bool
  | [] => true
  | (q, _) :: l => Nat.blt q N && bnd N l

theorem dq_rsum {N : ℕ} (f : ℕ → V) : ∀ {l : Row}, bnd N l = true →
    dq (rsum l f) = ∑ p : Fin N, dq (ent l p) * dq (f p)
  | [], _ => by simp [rsum, ent, dq_z]
  | (q, v) :: l, h => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    have hq : q < N := Eq.mp Nat.blt_eq h1
    have e : ∀ p : Fin N, dq (ent ((q, v) :: l) p) * dq (f p) =
        (if (⟨q, hq⟩ : Fin N) = p then dq v * dq (f p) else 0) + dq (ent l p) * dq (f p) := fun p => by
      by_cases hp : q = p.val
      · have hp' : (⟨q, hq⟩ : Fin N) = p := Fin.ext hp
        rw [ite_eq_left hp', ent, ite_eq_left (Eq.mpr Nat.beq_eq hp), dq_add, add_mul]
      · have hp' : (⟨q, hq⟩ : Fin N) ≠ p := fun e => hp (congrArg Fin.val e)
        rw [ite_eq_right hp', ent, ite_eq_right (fun e => hp (Eq.mp Nat.beq_eq e)), zero_add]
    rw [rsum, dq_add, dq_mul, dq_rsum f h2]
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-! ### The shell -/

/-- The creation operators of a shell, times a scale. -/
structure Shell where
  /-- the number of spin-orbitals -/
  m : ℕ
  /-- the numbers of states for `0, 1, …` electrons -/
  dims : List ℕ
  /-- `row n u c`: the parents of the state `c` of `n + 1` electrons under `a⁺_u` -/
  row : ℕ → ℕ → ℕ → Row

namespace Shell

variable (T : Shell)

/-- The number of states of `n` electrons. -/
def dim (n : ℕ) : ℕ := T.dims.getD n 0

/-- `⟨c| a⁺_u |p⟩`, times the scale. -/
def a (n u c p : ℕ) : V := ent (T.row n u c) p

/-- The matrices of the creation operators. -/
noncomputable def A (s : ℤ) (n : ℕ) (u : Fin T.m) : Matrix (Fin (T.dim (n + 1))) (Fin (T.dim n)) ℂ :=
  fun c p => (s : ℂ)⁻¹ * emb (dq (T.a n u c p))

/-- The columns of the rows are states. -/
def bndOK (n : ℕ) : Bool := allF T.m fun u => allF (T.dim (n + 1)) fun c => bnd (T.dim n) (T.row n u c)

/-- `a⁺_u a⁺_v + a⁺_v a⁺_u = 0` from `n` electrons. -/
def antiOK (n : ℕ) : Bool :=
  allF T.m fun u => allF T.m fun v => if Nat.blt v u then true else
    allF (T.dim (n + 2)) fun c => allF (T.dim n) fun q =>
      OQ.eq (OQ.add (rsum (T.row (n + 1) u c) fun p => T.a n v p q) (rsum (T.row (n + 1) v c) fun p => T.a n u p q)) V.z

/-- `a⁺_u a_v + a_v a⁺_u = δ` on `n + 1` electrons, for one `u`. -/
def carAt (s : ℤ) (n : ℕ) (u : Fin T.m) : Bool :=
  allF T.m fun v => allF (T.dim (n + 1)) fun c => allF (T.dim (n + 1)) fun c' =>
    OQ.eq (OQ.add (rsum (T.row n u c) fun p => cjV (T.a n v c' p))
        (sumV (T.dim (n + 2)) fun d => OQ.mul (cjV (T.a (n + 1) v d c)) (T.a (n + 1) u d c')))
      (if u.val = v.val ∧ c.val = c'.val then OQ.lit (s ^ 2) else V.z)

/-- The same, for all `u`. -/
def carOK (s : ℤ) (n : ℕ) : Bool := allF T.m (T.carAt s n)

/-- `a_v a⁺_u = δ` on the vacuum. -/
def zeroOK (s : ℤ) : Bool :=
  allF T.m fun u => allF T.m fun v => allF (T.dim 0) fun c => allF (T.dim 0) fun c' =>
    OQ.eq (sumV (T.dim 1) fun d => OQ.mul (cjV (T.a 0 v d c)) (T.a 0 u d c'))
      (if u.val = v.val ∧ c.val = c'.val then OQ.lit (s ^ 2) else V.z)

/-- `∑ a⁺_u a_u = n + 1` on `n + 1` electrons. -/
def numOK (s : ℤ) (n : ℕ) : Bool :=
  allF (T.dim (n + 1)) fun c => allF (T.dim (n + 1)) fun c' =>
    OQ.eq (sumV T.m fun u => rsum (T.row n u c) fun p => cjV (T.a n u c' p))
      (if c.val = c'.val then OQ.lit ((n + 1 : ℕ) * s ^ 2) else V.z)

/-- The relations for the creation operators from `n` and `n + 1` electrons. -/
def relOK (s : ℤ) (n : ℕ) : Bool := T.bndOK n && (T.antiOK n && (T.carOK s n && T.numOK s n))

section Sound

variable {T} {s : ℤ}

/-- `relOK` from its parts, `carOK` from one check per spin-orbital: less memory in one declaration. -/
theorem relOK_of {n : ℕ} (hb : T.bndOK n = true) (ha : T.antiOK n = true) (hc : ∀ u, T.carAt s n u = true)
    (hn : T.numOK s n = true) : T.relOK s n = true := by
  have hc' : T.carOK s n = true := allF_of_forall hc
  simp only [relOK, hb, ha, hc', hn, Bool.and_self]

lemma dim_zero {n : ℕ} (h : T.dims.length ≤ n) : T.dim n = 0 := by
  simp [dim, h]

lemma allF_val {n : ℕ} {p : Fin n → Bool} (h : allF n p = true) (i : Fin n) : p i = true := allF_sound h i

lemma bnd_all (hr : ∀ n, n < T.dims.length → T.bndOK n = true) (n : ℕ) (u : Fin T.m) (c : Fin (T.dim (n + 1))) :
    bnd (T.dim n) (T.row n u c) = true := by
  rcases Nat.lt_or_ge n T.dims.length with h | h
  · exact allF_sound (allF_sound (hr n h) u) c
  · have : T.dim (n + 1) = 0 := dim_zero (by omega)
    exact absurd c.2 (by omega)

lemma emb_sq (z : ℂ) (hs : s ≠ 0) : (s : ℂ)⁻¹ * ((s : ℂ)⁻¹ * ((s : ℂ) ^ 2 * z)) = z := by
  have : (s : ℂ) ≠ 0 := Int.cast_ne_zero.2 hs
  field_simp

lemma prod_inv (x y : ℂ) : (s : ℂ)⁻¹ * x * ((s : ℂ)⁻¹ * y) = (s : ℂ)⁻¹ * ((s : ℂ)⁻¹ * (x * y)) := by ring

lemma star_entry (x : Zq) : star ((s : ℂ)⁻¹ * emb x) = (s : ℂ)⁻¹ * emb (cj x) := by
  rw [emb_cj]
  simp

/-- **A shell whose matrices pass the checks satisfies the relations of `CfpCar`.** -/
theorem cfp (hs : s ≠ 0) (h0 : T.zeroOK s = true) (hr : ∀ n, n < T.dims.length → T.relOK s n = true) :
    CfpCar.Cfp (κ := fun n => Fin (T.dim n)) (T.A s) := by
  have hb : ∀ n, n < T.dims.length → T.bndOK n = true := fun n h => (Bool.and_eq_true_iff.1 (hr n h)).1
  have ha : ∀ n, n < T.dims.length → T.antiOK n = true := fun n h =>
    (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (hr n h)).2).1
  have hc : ∀ n, n < T.dims.length → T.carOK s n = true := fun n h =>
    (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (hr n h)).2).2).1
  have hn : ∀ n, n < T.dims.length → T.numOK s n = true := fun n h =>
    (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (hr n h)).2).2).2
  have hlt : ∀ {n k : ℕ}, k ≤ n → Fin (T.dim n) → k < T.dims.length := fun {n k} hk i => by
    by_contra h
    have : T.dim n = 0 := dim_zero (by omega)
    exact absurd i.2 (by omega)
  refine ⟨fun n u v => ?_, fun u v => ?_, fun n u v => ?_, fun n => ?_⟩
  · -- anticommutation
    have key : ∀ u v : Fin T.m, u ≤ v → T.A s (n + 1) u * T.A s n v + T.A s (n + 1) v * T.A s n u = 0 := by
      intro u v huv
      ext c q
      have hl : n < T.dims.length := hlt (by omega) c
      have e := allF_sound (allF_sound (ha n hl) u) v
      have hh : Nat.blt v.val u.val = false := by
        rw [← Bool.not_eq_true, Nat.blt_eq]
        exact Nat.not_lt.2 huv
      rw [hh] at e
      have e := congrArg emb (dq_eq.1 (allF_sound (allF_sound e c) q))
      rw [dq_add, dq_rsum _ (bnd_all hb (n + 1) u c), dq_rsum _ (bnd_all hb (n + 1) v c), dq_z, map_add, map_sum, map_sum,
        map_zero] at e
      simp only [map_mul, Shell.a] at e
      simp only [Matrix.add_apply, Matrix.mul_apply, A, Shell.a, prod_inv, ← Finset.mul_sum, Matrix.zero_apply, ← mul_add]
      exact mul_eq_zero_of_right _ (mul_eq_zero_of_right _ e)
    rcases le_total u v with huv | huv
    · exact key u v huv
    · exact (add_comm _ _).trans (key v u huv)
  · -- on the vacuum
    ext c c'
    have e := congrArg emb (dq_eq.1 (allF_sound (allF_sound (allF_sound (allF_sound h0 u) v) c) c'))
    rw [dq_sumV, map_sum] at e
    simp only [dq_mul, dq_cj, map_mul] at e
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, A, star_entry, prod_inv, ← Finset.mul_sum]
    rw [e]
    by_cases hu : u = v
    · subst hu
      by_cases hcc : c = c'
      · subst hcc
        simp [dq_lit, pow_two, Int.cast_ne_zero.2 hs]
      · have : c.val ≠ c'.val := fun h => hcc (Fin.ext h)
        simp [this, hcc, dq_z]
    · have : u.val ≠ v.val := fun h => hu (Fin.ext h)
      simp [this, hu, dq_z]
  · -- on `n + 1` electrons
    ext c c'
    have hl : n < T.dims.length := hlt (by omega) c
    have e := congrArg emb (dq_eq.1 (allF_sound (allF_sound (allF_sound (allF_sound (hc n hl) u) v) c) c'))
    rw [dq_add, dq_rsum _ (bnd_all hb n u c), dq_sumV, map_add, map_sum, map_sum] at e
    simp only [dq_mul, dq_cj, map_mul, Shell.a] at e
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, A, Shell.a, star_entry, prod_inv,
      ← Finset.mul_sum, ← mul_add]
    rw [e]
    by_cases hu : u = v
    · subst hu
      by_cases hcc : c = c'
      · subst hcc
        simp [dq_lit, pow_two, Int.cast_ne_zero.2 hs]
      · have : c.val ≠ c'.val := fun h => hcc (Fin.ext h)
        simp [this, hcc, dq_z]
    · have : u.val ≠ v.val := fun h => hu (Fin.ext h)
      simp [this, hu, dq_z]
  · -- the number of electrons
    ext c c'
    have hl : n < T.dims.length := hlt (by omega) c
    have e := congrArg emb (dq_eq.1 (allF_sound (allF_sound (hn n hl) c) c'))
    rw [dq_sumV, map_sum] at e
    simp only [fun u : Fin T.m => dq_rsum (fun p => cjV (T.a n u c' p)) (bnd_all hb n u c)] at e
    simp only [map_sum, dq_cj, map_mul, Shell.a] at e
    rw [Matrix.sum_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, A, Shell.a, star_entry, prod_inv, ← Finset.mul_sum]
    rw [e]
    by_cases hcc : c = c'
    · subst hcc
      have hs' := (Int.cast_ne_zero (α := ℂ)).2 hs
      simp only [↓reduceIte, dq_lit, map_intCast, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      push_cast
      field_simp
    · have : c.val ≠ c'.val := fun h => hcc (Fin.ext h)
      simp [this, hcc, dq_z]

end Sound

end Shell

/-! ### The coupling with a spin 1/2 -/

/-- `6 √(k/12)`, for the `k` that occur for spins up to 3/2 (`0` for the others). -/
def rt : ℕ → V
  | 3 => t 0 3
  | 4 => t 2 2
  | 6 => t 1 3
  | 8 => t 3 2
  | 9 => t 2 3
  | 12 => t 0 6
  | _ => V.z

lemma emb_mono (a b c d e f g i : ℤ) :
    emb (⟨⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, ⟨⟨e, f⟩, ⟨g, i⟩⟩⟩, 0⟩ : Zq) =
      ((a + b * √2 + (c + d * √2) * √3 + (e + f * √2 + (g + i * √2) * √3) * √5 : ℝ) : ℂ) := by
  have h : emb (⟨⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, ⟨⟨e, f⟩, ⟨g, i⟩⟩⟩, 0⟩ : Zq) =
      ((a : ℂ) + (b : ℂ) * (√((2 : ℕ) : ℝ) : ℝ) + ((c : ℂ) + (d : ℂ) * (√((2 : ℕ) : ℝ) : ℝ)) * (√((3 : ℕ) : ℝ) : ℝ) +
        ((e : ℂ) + (f : ℂ) * (√((2 : ℕ) : ℝ) : ℝ) + ((g : ℂ) + (i : ℂ) * (√((2 : ℕ) : ℝ) : ℝ)) * (√((3 : ℕ) : ℝ) : ℝ)) *
          (√((5 : ℕ) : ℝ) : ℝ)) + e3 0 * Complex.I := rfl
  rw [h, map_zero]
  push_cast
  ring

/-- **`rt k` is `6 √(k/12)`**. -/
theorem emb_rt {k : ℕ} (hk : k ∈ [0, 3, 4, 6, 8, 9, 12]) : emb (dq (rt k)) = ((6 * √(k / 12) : ℝ) : ℂ) := by
  have key : ∀ {x : ℝ}, 0 ≤ x → x ^ 2 = 3 * k → x = 6 * √(k / 12) := fun {x} hx h => by
    have h1 : √(k / 12 : ℝ) = x / 6 := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
      linear_combination -h / 36
    rw [h1]
    ring
  have s2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have s3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have := emb_mono 0 0 0 0 0 0 0 0
    refine this.trans (congrArg _ (key ?_ ?_)) <;> norm_num
  · have := emb_mono 3 0 0 0 0 0 0 0
    refine this.trans (congrArg _ (key ?_ ?_)) <;> norm_num
  · have := emb_mono 0 0 2 0 0 0 0 0
    refine this.trans (congrArg _ (key ?_ ?_)) <;> norm_num [mul_pow]
  · have := emb_mono 0 3 0 0 0 0 0 0
    refine this.trans (congrArg _ (key ?_ ?_)) <;> norm_num [mul_pow]
  · have := emb_mono 0 0 0 2 0 0 0 0
    refine this.trans (congrArg _ (key ?_ ?_)) <;> norm_num [mul_pow]
  · have := emb_mono 0 0 3 0 0 0 0 0
    refine this.trans (congrArg _ (key ?_ ?_)) <;> norm_num [mul_pow]
  · have := emb_mono 6 0 0 0 0 0 0 0
    refine this.trans (congrArg _ (key ?_ ?_)) <;> norm_num

/-- `⟨S₀ M₀ ½ σ|S M⟩` in doubled quantum numbers (Condon–Shortley): `√((S₀+1 ± σM)/(2(S₀+1)))`, with the sign `-` for
`S = S₀ - 1`, `σ = 1`. -/
noncomputable def cgR (S0 : ℕ) (M0 σ : ℤ) (S : ℕ) (M : ℤ) : ℝ :=
  if M0 + σ = M then
    if S = S0 + 1 then √(((S0 + 1 + σ * M : ℤ) : ℝ) / (2 * (S0 + 1)))
    else if S + 1 = S0 then (if σ = 1 then -1 else 1) * √(((S0 + 1 - σ * M : ℤ) : ℝ) / (2 * (S0 + 1))) else 0
  else 0

/-- The same, times `6`, in `ℤ[√2, √3]`. -/
def cgS (S0 : ℕ) (M0 σ : ℤ) (S : ℕ) (M : ℤ) : V :=
  if M0 + σ = M then
    if S = S0 + 1 then rt (6 * (S0 + 1 + σ * M) / (S0 + 1)).toNat
    else if S + 1 = S0 then
      if σ = 1 then scV (-1) (rt (6 * (S0 + 1 - σ * M) / (S0 + 1)).toNat) else rt (6 * (S0 + 1 - σ * M) / (S0 + 1)).toNat
    else V.z
  else V.z

/-- The argument of `rt` is in the list. -/
def okR (S0 : ℕ) (n : ℤ) : Bool :=
  decide ((6 * n / (S0 + 1)).toNat ∈ [0, 3, 4, 6, 8, 9, 12]) && decide (((6 * n / (S0 + 1)).toNat : ℤ) * (S0 + 1) = 6 * n)

lemma emb_rtn {S0 : ℕ} {n : ℤ} (h : okR S0 n = true) :
    emb (dq (rt (6 * n / (S0 + 1)).toNat)) = ((6 * √((n : ℝ) / (2 * (S0 + 1))) : ℝ) : ℂ) := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
  rw [emb_rt (of_decide_eq_true h1)]
  have h2 := of_decide_eq_true h2
  have h3 : (((6 * n / (S0 + 1)).toNat : ℕ) : ℝ) * (S0 + 1) = 6 * n := by exact_mod_cast h2
  have hp : (S0 : ℝ) + 1 ≠ 0 := by positivity
  have h4 : (((6 * n / (S0 + 1)).toNat : ℕ) : ℝ) / 12 = (n : ℝ) / (2 * (S0 + 1)) := by
    rw [div_eq_div_iff (by norm_num) (mul_ne_zero two_ne_zero hp)]
    linarith
  rw [h4]

/-- **The Clebsch–Gordan coefficients**, for the quantum numbers where `okR` holds. -/
theorem emb_cgS {S0 S : ℕ} {M0 σ M : ℤ}
    (h : (if M0 + σ = M then if S = S0 + 1 then okR S0 (S0 + 1 + σ * M) else if S + 1 = S0 then okR S0 (S0 + 1 - σ * M)
      else true else true) = true) : emb (dq (cgS S0 M0 σ S M)) = ((6 * cgR S0 M0 σ S M : ℝ) : ℂ) := by
  have hz : emb (dq V.z) = ((6 * 0 : ℝ) : ℂ) := by rw [dq_z, map_zero]; simp
  unfold cgS cgR
  split_ifs at h ⊢ with h1 h2 h3 h4
  · exact emb_rtn h
  · rw [dq_sc, map_zsmul, emb_rtn h]
    push_cast
    rw [zsmul_eq_mul]
    push_cast
    ring
  · rw [emb_rtn h, one_mul]
  · exact hz
  · exact hz

/-! ### The table of cfp -/

/-- A state of the shell: the number `j` of its term in the table, twice its spin `S` and `M`, the irrep `G` and the
component `k`. -/
structure Lab where
  /-- the term -/
  j : ℕ
  /-- twice the spin -/
  S : ℕ
  /-- twice its projection -/
  M : ℤ
  /-- the irrep -/
  G : ℕ
  /-- the component -/
  k : ℕ

/-- The table: the cfp `R n j j₀ r` (times `sR`), the couplings `B G₀ G r (k₀ d + i) k` of the irreps `G₀ ⊗ γ → G`
(times `sB`), `r < mr` the multiplicity, the labels of the states, and the spin-orbitals `u = (i, σ)`; `spin = false` for a shell of spinors. -/
structure Cfpt where
  /-- the matrices -/
  T : Shell
  /-- with a spin 1/2 -/
  spin : Bool
  /-- the dimension of the irrep of the orbitals -/
  d : ℕ
  /-- the orbital and the spin of a spin-orbital -/
  orb : ℕ → ℕ × ℤ
  /-- the labels of the states of `n` electrons -/
  lab : ℕ → ℕ → Lab
  /-- a bound for the multiplicities -/
  mr : ℕ
  /-- the couplings -/
  B : ℕ → ℕ → ℕ → ℕ → ℕ → V
  /-- the cfp to `n + 1` electrons -/
  R : ℕ → ℕ → ℕ → ℕ → V

namespace Cfpt

variable (X : Cfpt)

/-- The spin factor, times `6`. -/
def cg (a b : Lab) (σ : ℤ) : V := if X.spin = true then cgS a.S a.M σ b.S b.M else OQ.lit 6

/-- The spin factor. -/
noncomputable def cgr (a b : Lab) (σ : ℤ) : ℝ := if X.spin = true then cgR a.S a.M σ b.S b.M else 1

/-- The arguments of the square roots. -/
def okC (a b : Lab) (σ : ℤ) : Bool := if X.spin = true then
  (if a.M + σ = b.M then if b.S = a.S + 1 then okR a.S (a.S + 1 + σ * b.M)
    else if b.S + 1 = a.S then okR a.S (a.S + 1 - σ * b.M) else true else true) else true

/-- The entry of the creation operator from the table, times `6 sB sR`. -/
def val (n u c p : ℕ) : V :=
  let a := X.lab n p
  let b := X.lab (n + 1) c
  let o := X.orb u
  OQ.mul (X.cg a b o.2) (sumV X.mr fun r => OQ.mul (cjV (X.B a.G b.G r (a.k * X.d + o.1) b.k)) (X.R n b.j a.j r))

/-- The sum over the multiplicity of the conjugate of the coupling `B` of the irreps times the cfp: `B` is the component
of the child on the products `|parent⟩|orbital⟩`, and the matrix element has the child on the left. -/
noncomputable def red (sB sR : ℤ) (n : ℕ) (a b : Lab) (i : ℕ) : ℂ :=
  ∑ r : Fin X.mr, ((sB : ℂ)⁻¹ * conj (emb (dq (X.B a.G b.G r (a.k * X.d + i) b.k)))) *
    ((sR : ℂ)⁻¹ * emb (dq (X.R n b.j a.j r)))

/-- **The matrices are those of the table.** -/
def valOK (s sB sR : ℤ) (n : ℕ) : Bool :=
  allF X.T.m fun u => allF (X.T.dim (n + 1)) fun c => allF (X.T.dim n) fun p =>
    X.okC (X.lab n p) (X.lab (n + 1) c) (X.orb u).2 &&
      OQ.eq (scV (6 * sB * sR) (X.T.a n u c p)) (scV s (X.val n u c p))

/-- **The entries of the creation operators are the coupling of the spins, times the coupling of the irreps, times the
cfp.** -/
theorem entry {s sB sR : ℤ} (hs : s ≠ 0) (hB : sB ≠ 0) (hR : sR ≠ 0)
    (h : ∀ n, n < X.T.dims.length → X.valOK s sB sR n = true) (n : ℕ) (u : Fin X.T.m) (c : Fin (X.T.dim (n + 1)))
    (p : Fin (X.T.dim n)) :
    X.T.A s n u c p = (X.cgr (X.lab n p) (X.lab (n + 1) c) (X.orb u).2 : ℂ) *
      X.red sB sR n (X.lab n p) (X.lab (n + 1) c) (X.orb u).1 := by
  have hn : n < X.T.dims.length := by
    by_contra h'
    have : X.T.dim n = 0 := Shell.dim_zero (by omega)
    exact absurd p.2 (by omega)
  obtain ⟨e1, e2⟩ := Bool.and_eq_true_iff.1 (allF_sound (allF_sound (allF_sound (h n hn) u) c) p)
  have e := congrArg emb (dq_eq.1 e2)
  have ec : emb (dq (X.cg (X.lab n p) (X.lab (n + 1) c) (X.orb u).2)) =
      6 * (X.cgr (X.lab n p) (X.lab (n + 1) c) (X.orb u).2 : ℂ) := by
    unfold cg cgr
    unfold okC at e1
    split_ifs at e1 ⊢ with hsp <;> first | (rw [emb_cgS (by simp_all)]; push_cast; rfl) | (rw [dq_lit, map_intCast]; simp)
  simp only [dq_sc, zsmul_eq_mul, val, dq_mul, map_mul, map_intCast, dq_sumV, map_sum, dq_cj, emb_cj, ec] at e
  have h1 : (s : ℂ) ≠ 0 := Int.cast_ne_zero.2 hs
  have h2 : (sB : ℂ) ≠ 0 := Int.cast_ne_zero.2 hB
  have h3 : (sR : ℂ) ≠ 0 := Int.cast_ne_zero.2 hR
  have er : X.red sB sR n (X.lab n p) (X.lab (n + 1) c) (X.orb u).1 = (sB : ℂ)⁻¹ * (sR : ℂ)⁻¹ *
      ∑ r : Fin X.mr, conj (emb (dq (X.B (X.lab n p).G (X.lab (n + 1) c).G r ((X.lab n p).k * X.d + (X.orb u).1)
        (X.lab (n + 1) c).k))) *
        emb (dq (X.R n (X.lab (n + 1) c).j (X.lab n p).j r)) := by
    rw [red, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring
  rw [Shell.A, er]
  push_cast at e
  field_simp
  linear_combination e / 6

/-- **A certified table of cfp.** In every Fock space: the states built from the table (`CfpCar.Ψ`) are orthonormal, and
the matrix elements of the creation operators between them are those of the table. -/
theorem main {s sB sR : ℤ} (hs : s ≠ 0) (hB : sB ≠ 0) (hR : sR ≠ 0) (hd : X.T.dim 0 = 1) (h0 : X.T.zeroOK s = true)
    (hr : ∀ n, n < X.T.dims.length → X.T.relOK s n = true) (h : ∀ n, n < X.T.dims.length → X.valOK s sB sR n = true)
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] (S : CfpCar.Fock F (Fin X.T.m)) :
    (∀ n, Orthonormal ℂ (CfpCar.Ψ (κ := fun n => Fin (X.T.dim n)) S (X.T.A s) n)) ∧
      ∀ (n : ℕ) (u : Fin X.T.m) (c : Fin (X.T.dim (n + 1))) (p : Fin (X.T.dim n)),
        inner ℂ (CfpCar.Ψ (κ := fun n => Fin (X.T.dim n)) S (X.T.A s) (n + 1) c)
            (S.cr u (CfpCar.Ψ (κ := fun n => Fin (X.T.dim n)) S (X.T.A s) n p)) =
          (X.cgr (X.lab n p) (X.lab (n + 1) c) (X.orb u).2 : ℂ) *
            X.red sB sR n (X.lab n p) (X.lab (n + 1) c) (X.orb u).1 := by
  have hc := Shell.cfp hs h0 hr
  have : Subsingleton (Fin (X.T.dim 0)) := by rw [hd]; infer_instance
  exact ⟨CfpCar.orthonormal hc, fun n u c p => (CfpCar.matrix_element hc n u c p).trans (X.entry hs hB hR h n u c p)⟩

end Cfpt

end TabShell
