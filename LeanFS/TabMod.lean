import LeanFS.TabCertQ
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Identities in `ℤ[√2, √3, √5, i]` by one residue

A product of two dense elements of `ℤ[√2, √3, √5, i]` (sixteen coordinates, as in the table of `I*`) costs the kernel
about 0.3 s on the trees `V` of `TabCertQ`. Here an identity is checked by its image under one ring homomorphism
`φ : ℤ[√2, √3, √5, i] → ℤ/M` (`M` a large number modulo which `2, 3, 5, -1` are squares) and a bound on the size of
its two sides, so that a product is one product of natural numbers (GMP in the kernel).

* `Size s`: `s : R → ℕ` is subadditive and submultiplicative; `s (a + b √r) = s a + c s b` with `s r ≤ c ^ 2` again is
  (`Size.succ`).
* `Faith φ s E`: `φ x = 0` and `s x ^ E < M` give `x = 0`. For `ℤ` with `E = 1`; `Faith.succ` passes from `E` to `2 E`
  in a quadratic extension: the norm `n = a ^ 2 - r b ^ 2` of `x = a + b √r` has `s n ≤ s x ^ 2` and `φ n = 0`, so
  `n = 0`, and `r` is not a square (`NS`).
* `NS R n`: `a ^ 2 = n b ^ 2` only for `a = b = 0`; `NS.succ` passes to `R[√p]` from `NS R n` and `NS R (p n)`.
-/

namespace TabMod

section Level

variable {R : Type} [CommRing R] {M : ℕ}

/-- A size: subadditive, submultiplicative. -/
structure Size (s : R → ℕ) : Prop where
  zero : s 0 = 0
  neg : ∀ x, s (-x) = s x
  add : ∀ x y, s (x + y) ≤ s x + s y
  mul : ∀ x y, s (x * y) ≤ s x * s y

/-- The size `s a + c s b` of `a + b √r`. -/
def sS (r : R) (c : ℕ) (s : R → ℕ) (x : QuadraticAlgebra R r 0) : ℕ := s x.re + c * s x.im

theorem Size.base : Size Int.natAbs where
  zero := rfl
  neg := Int.natAbs_neg
  add := Int.natAbs_add_le
  mul x y := (Int.natAbs_mul x y).le

theorem Size.succ {s : R → ℕ} (h : Size s) {r : R} {c : ℕ} (hc : s r ≤ c ^ 2) : Size (sS r c s) where
  zero := by simp [sS, h.zero]
  neg x := by simp [sS, h.neg]
  add x y := by
    have h1 := h.add x.re y.re
    have h2 := Nat.mul_le_mul_left c (h.add x.im y.im)
    simp only [sS, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]
    nlinarith
  mul x y := by
    have e1 : (x * y).re = x.re * y.re + r * (x.im * y.im) := by simp [mul_assoc]
    have e2 : (x * y).im = x.re * y.im + x.im * y.re := by simp
    have h1 : s (x * y).re ≤ s x.re * s y.re + c ^ 2 * (s x.im * s y.im) := by
      rw [e1]
      refine (h.add _ _).trans (Nat.add_le_add (h.mul _ _) ((h.mul _ _).trans ?_))
      exact Nat.mul_le_mul hc (h.mul _ _)
    have h2 : s (x * y).im ≤ s x.re * s y.im + s x.im * s y.re := by
      rw [e2]
      exact (h.add _ _).trans (Nat.add_le_add (h.mul _ _) (h.mul _ _))
    have h3 := Nat.mul_le_mul_left c h2
    simp only [sS]
    calc s (x * y).re + c * s (x * y).im
        ≤ (s x.re * s y.re + c ^ 2 * (s x.im * s y.im)) + c * (s x.re * s y.im + s x.im * s y.re) :=
          Nat.add_le_add h1 h3
      _ = (s x.re + c * s x.im) * (s y.re + c * s y.im) := by ring

/-- `a + b √r ↦ φ a + φ b ρ`. -/
def phiS {r : R} (φ : R →+* ZMod M) (ρ : ZMod M) (hρ : ρ * ρ = φ r) : QuadraticAlgebra R r 0 →+* ZMod M where
  toFun x := φ x.re + φ x.im * ρ
  map_zero' := by
    change φ (0 : QuadraticAlgebra R r 0).re + φ (0 : QuadraticAlgebra R r 0).im * ρ = 0
    rw [QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero, map_zero, zero_mul, add_zero]
  map_one' := by
    change φ (1 : QuadraticAlgebra R r 0).re + φ (1 : QuadraticAlgebra R r 0).im * ρ = 1
    rw [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, map_zero, map_one, zero_mul, add_zero]
  map_add' x y := by
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, map_add]
    ring
  map_mul' x y := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, map_add, map_mul, zero_mul, add_zero, ← hρ]
    ring

/-- No zero divisors. -/
def Dom (R : Type) [CommRing R] : Prop := ∀ x y : R, x * y = 0 → x = 0 ∨ y = 0

/-- `r` is not a square, in the form used here. -/
def NSr (r : R) : Prop := ∀ a b : R, a * a = r * (b * b) → a = 0 ∧ b = 0

/-- An element of size below the bound is determined by its residue. -/
def Faith (φ : R →+* ZMod M) (s : R → ℕ) (E : ℕ) : Prop := ∀ x, φ x = 0 → s x ^ E < M → x = 0

theorem Faith.base : Faith (Int.castRingHom (ZMod M)) Int.natAbs 1 := by
  intro x hx hs
  rw [pow_one] at hs
  exact Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd x M).1 hx) (by
    rw [Int.abs_eq_natAbs]; exact_mod_cast hs)

theorem Faith.succ {φ : R →+* ZMod M} {s : R → ℕ} {E : ℕ} (hf : Faith φ s E) (h : Size s) {r : R} {c : ℕ}
    (hc : s r ≤ c ^ 2) {ρ : ZMod M} (hρ : ρ * ρ = φ r) (hn : NSr r) :
    Faith (phiS φ ρ hρ) (sS r c s) (2 * E) := by
  intro x hx hs
  have hx' : φ x.re + φ x.im * ρ = 0 := hx
  have h1 : φ (x.re * x.re - r * (x.im * x.im)) = 0 := by
    rw [map_sub, map_mul, map_mul, map_mul, ← hρ]
    linear_combination (φ x.re - φ x.im * ρ) * hx'
  have h2 : s (x.re * x.re - r * (x.im * x.im)) ≤ sS r c s x ^ 2 := by
    rw [sub_eq_add_neg]
    refine (h.add _ _).trans ?_
    rw [h.neg]
    refine (Nat.add_le_add (h.mul _ _) ((h.mul _ _).trans (Nat.mul_le_mul hc (h.mul _ _)))).trans ?_
    simp only [sS]
    nlinarith [Nat.zero_le (s x.re * (c * s x.im))]
  have h3 := hf _ h1 (lt_of_le_of_lt ((Nat.pow_le_pow_left h2 E).trans (pow_mul _ 2 E).symm.le) hs)
  obtain ⟨ha, hb⟩ := hn _ _ (sub_eq_zero.1 h3)
  exact QuadraticAlgebra.ext ha hb

theorem Dom.succ (hd : Dom R) {r : R} (hn : NSr r) : Dom (QuadraticAlgebra R r 0) := by
  intro x y h
  have e1 := congrArg QuadraticAlgebra.re h
  have e2 := congrArg QuadraticAlgebra.im h
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_zero,
    QuadraticAlgebra.im_zero, zero_mul, add_zero] at e1 e2
  have e : (x.re * x.re - r * (x.im * x.im)) * (y.re * y.re - r * (y.im * y.im)) = 0 := by
    linear_combination (x.re * y.re + r * x.im * y.im) * e1 - r * (x.re * y.im + x.im * y.re) * e2
  rcases hd _ _ e with h | h
  · obtain ⟨ha, hb⟩ := hn _ _ (sub_eq_zero.1 h)
    exact Or.inl (QuadraticAlgebra.ext ha hb)
  · obtain ⟨ha, hb⟩ := hn _ _ (sub_eq_zero.1 h)
    exact Or.inr (QuadraticAlgebra.ext ha hb)

/-- The integer `n` is not a square in `R`. -/
def NS (R : Type) [CommRing R] (n : ℤ) : Prop := NSr (n : R)

theorem NS.succ (hd : Dom R) (h4 : (4 : R) ≠ 0) {p n : ℤ} (hp : (p : R) ≠ 0) (h1 : NS R n) (h2 : NS R (p * n)) :
    NS (QuadraticAlgebra R (p : R) 0) n := by
  intro x y h
  have e1 := congrArg QuadraticAlgebra.re h
  have e2 := congrArg QuadraticAlgebra.im h
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_intCast,
    QuadraticAlgebra.im_intCast, zero_mul, mul_zero, add_zero] at e1 e2
  have two : ∀ u : R, p * u = 0 → u = 0 := fun u hu => (hd _ _ hu).resolve_left hp
  have e : (x.re * x.re - n * (y.re * y.re)) * (4 * (x.re * x.re) - 4 * (p * n * (y.im * y.im))) = 0 := by
    linear_combination (4 * x.re * x.re) * e1 - p * (2 * x.re * x.im + 2 * n * y.re * y.im) * e2
  rcases hd _ _ e with h | h
  · obtain ⟨ha, hc⟩ := h1 _ _ (sub_eq_zero.1 h)
    rw [ha, hc] at e1
    have h5 := two (x.im * x.im - n * (y.im * y.im)) (by linear_combination e1)
    obtain ⟨hb, hd'⟩ := h1 _ _ (sub_eq_zero.1 h5)
    exact ⟨QuadraticAlgebra.ext ha hb, QuadraticAlgebra.ext hc hd'⟩
  · have h6 : x.re * x.re = ((p * n : ℤ) : R) * (y.im * y.im) := by
      refine sub_eq_zero.1 ((hd 4 _ ?_).resolve_left h4)
      push_cast
      linear_combination h
    obtain ⟨ha, hd'⟩ := h2 _ _ h6
    rw [ha, hd'] at e1
    obtain ⟨hb, hc⟩ := h2 (p * x.im) y.re (by push_cast; linear_combination (p : R) * e1)
    exact ⟨QuadraticAlgebra.ext ha (two _ hb), QuadraticAlgebra.ext hc hd'⟩

end Level

/-! ## The tower `Zq = ℤ[√2, √3, √5, i]` of `TabCertQ` -/

open TabCertQ

theorem dom0 : Dom ℤ := fun _ _ h => mul_eq_zero.1 h

theorem ns_pos {d : ℕ} (h : ∀ n : ℕ, d ≠ n * n) : NS ℤ d := by
  have : Zsqrtd.Nonsquare d := ⟨h⟩
  intro a b e
  exact Zsqrtd.divides_sq_eq_zero_z (d := d) (by simpa [mul_assoc] using e)

theorem ns_neg {d : ℕ} (h : 0 < d) : NS ℤ (-(d : ℤ)) := by
  intro a b e
  have hd : (0 : ℤ) < d := by exact_mod_cast h
  have e' : a * a + d * (b * b) = 0 := by simp at e; linarith
  have h1 := mul_self_nonneg a
  have h2 := mul_nonneg hd.le (mul_self_nonneg b)
  refine ⟨mul_self_eq_zero.1 (by linarith), mul_self_eq_zero.1 ?_⟩
  exact (mul_eq_zero.1 (by linarith : (d : ℤ) * (b * b) = 0)).resolve_left hd.ne'

theorem nsq {d k : ℕ} (h1 : k * k < d) (h2 : d < (k + 1) * (k + 1)) : ∀ n : ℕ, d ≠ n * n := by
  intro n e
  rcases Nat.lt_or_ge k n with h | h
  · have := Nat.mul_le_mul h h
    simp only [Nat.succ_eq_add_one] at this
    omega
  · have := Nat.mul_le_mul h h
    omega

theorem cast_ne {R : Type} [CommRing R] (hR : ∀ (u : R) (t : ℤ), t ≠ 0 → u * t = 0 → u = 0) (h1 : (1 : R) ≠ 0)
    {t : ℤ} (ht : t ≠ 0) : (t : R) ≠ 0 := fun h => h1 (hR 1 t ht (by rw [h, mul_zero]))

theorem tf0 : ∀ (u t : ℤ), t ≠ 0 → u * (t : ℤ) = 0 → u = 0 := noTors_int
theorem tf1 : ∀ (u : Q1) (t : ℤ), t ≠ 0 → u * t = 0 → u = 0 := noTors_succ noTors_int
theorem tf2 : ∀ (u : Q2) (t : ℤ), t ≠ 0 → u * t = 0 → u = 0 := noTors_succ tf1

theorem one1 : (1 : Q1) ≠ 0 := fun h => by
  have e := congrArg QuadraticAlgebra.re h
  rw [QuadraticAlgebra.re_one, QuadraticAlgebra.re_zero] at e
  exact one_ne_zero e
theorem one2 : (1 : Q2) ≠ 0 := fun h => by
  have e := congrArg QuadraticAlgebra.re h
  rw [QuadraticAlgebra.re_one, QuadraticAlgebra.re_zero] at e
  exact one1 e

theorem ns1 {n : ℤ} (h1 : NS ℤ n) (h2 : NS ℤ (2 * n)) : NS Q1 n :=
  NS.succ (p := 2) dom0 (by norm_num) (by norm_num) h1 h2

theorem dom1 : Dom Q1 := dom0.succ (r := (2 : ℤ)) (ns_pos (d := 2) (nsq (k := 1) (by norm_num) (by norm_num)))

theorem ns2 {n : ℤ} (h1 : NS Q1 n) (h2 : NS Q1 (3 * n)) : NS Q2 n :=
  NS.succ (p := 3) dom1 (by exact_mod_cast cast_ne tf1 one1 (t := 4) (by norm_num))
    (cast_ne tf1 one1 (by norm_num)) h1 h2

theorem ns3 {n : ℤ} (h1 : NS Q2 n) (h2 : NS Q2 (5 * n)) (hd : Dom Q2) : NS Q3 n :=
  NS.succ (p := 5) hd (by exact_mod_cast cast_ne tf2 one2 (t := 4) (by norm_num))
    (cast_ne tf2 one2 (by norm_num)) h1 h2

theorem p3 : NS ℤ 3 := ns_pos (d := 3) (nsq (k := 1) (by norm_num) (by norm_num))
theorem p5 : NS ℤ 5 := ns_pos (d := 5) (nsq (k := 2) (by norm_num) (by norm_num))
theorem p6 : NS ℤ 6 := ns_pos (d := 6) (nsq (k := 2) (by norm_num) (by norm_num))
theorem p10 : NS ℤ 10 := ns_pos (d := 10) (nsq (k := 3) (by norm_num) (by norm_num))
theorem p15 : NS ℤ 15 := ns_pos (d := 15) (nsq (k := 3) (by norm_num) (by norm_num))
theorem p30 : NS ℤ 30 := ns_pos (d := 30) (nsq (k := 5) (by norm_num) (by norm_num))

theorem n3 : NS Q1 3 := ns1 p3 p6
theorem dom2 : Dom Q2 := dom1.succ n3
theorem n5 : NS Q2 5 := ns2 (ns1 p5 p10) (ns1 p15 p30)

theorem nneg (d : ℕ) (h : 0 < d) : NS Q1 (-(d : ℤ)) :=
  ns1 (ns_neg h) (by
    have e : (2 * -(d : ℤ)) = -((2 * d : ℕ) : ℤ) := by push_cast; ring
    rw [e]; exact ns_neg (by omega))

theorem n1 : NS Q3 (-1) := ns3 (ns2 (nneg 1 (by norm_num)) (nneg 3 (by norm_num)))
  (ns2 (nneg 5 (by norm_num)) (nneg 15 (by norm_num))) dom2

/-- The sizes on the tower: `c = 2, 2, 3, 1` for `√2, √3, √5, i`. -/
def s1 : Q1 → ℕ := sS (2 : ℤ) 2 Int.natAbs
def s2 : Q2 → ℕ := sS ((3 : ℤ) : Q1) 2 s1
def s3 : Q3 → ℕ := sS ((5 : ℤ) : Q2) 3 s2
/-- The size on `Zq`. -/
def sq : Zq → ℕ := sS ((-1 : ℤ) : Q3) 1 s3

theorem s1_int (n : ℤ) : s1 n = n.natAbs := by simp [s1, sS]
theorem s2_int (n : ℤ) : s2 n = n.natAbs := by
  simp [s2, sS, s1]
theorem size1 : Size s1 := Size.base.succ (by decide)
theorem size2 : Size s2 := size1.succ (by rw [s1_int]; decide)
theorem size3 : Size s3 := size2.succ (by rw [s2_int]; decide)
theorem s3_int (n : ℤ) : s3 n = n.natAbs := by
  rw [s3, sS, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast, s2_int, size2.zero]; simp
theorem sizeq : Size sq := size3.succ (by rw [s3_int]; decide)

/-- A modulus with roots of `2, 3, 5, -1`. -/
structure Res where
  M : ℕ
  r2 : ℕ
  r3 : ℕ
  r5 : ℕ
  ri : ℕ

/-- The roots are roots. -/
def Res.ok (P : Res) : Bool :=
  Nat.beq (P.r2 * P.r2 % P.M) (2 % P.M) && Nat.beq (P.r3 * P.r3 % P.M) (3 % P.M) &&
    Nat.beq (P.r5 * P.r5 % P.M) (5 % P.M) && Nat.beq ((P.ri * P.ri + 1) % P.M) (0 % P.M)

variable {P : Res}

theorem root {M a b : ℕ} (h : Nat.beq (a % M) (b % M) = true) : (a : ZMod M) = b :=
  (ZMod.natCast_eq_natCast_iff' _ _ _).2 (Nat.eq_of_beq_eq_true h)

/-- The homomorphism `Zq → ℤ/M` of the roots, with what is needed of it. -/
theorem exists_hom (h : P.ok = true) : ∃ φ : Zq →+* ZMod P.M, Faith φ sq 16 ∧
    ∀ x : Zq, φ x = ((((x.re.re.re.re : ZMod P.M) + x.re.re.re.im * P.r2) +
      ((x.re.re.im.re : ZMod P.M) + x.re.re.im.im * P.r2) * P.r3) +
      (((x.re.im.re.re : ZMod P.M) + x.re.im.re.im * P.r2) +
      ((x.re.im.im.re : ZMod P.M) + x.re.im.im.im * P.r2) * P.r3) * P.r5) +
      ((((x.im.re.re.re : ZMod P.M) + x.im.re.re.im * P.r2) +
      ((x.im.re.im.re : ZMod P.M) + x.im.re.im.im * P.r2) * P.r3) +
      (((x.im.im.re.re : ZMod P.M) + x.im.im.re.im * P.r2) +
      ((x.im.im.im.re : ZMod P.M) + x.im.im.im.im * P.r2) * P.r3) * P.r5) * P.ri := by
  simp only [Res.ok, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h2, h3⟩, h5⟩, hi⟩ := h
  have e2 := root h2
  have e3 := root h3
  have e5 := root h5
  have ei := root hi
  push_cast at e2 e3 e5 ei
  let φ0 := Int.castRingHom (ZMod P.M)
  have f0 : Faith φ0 Int.natAbs 1 := Faith.base
  have k2 : (P.r2 : ZMod P.M) * P.r2 = φ0 (2 : ℤ) := by rw [e2]; simp [φ0]
  have f1 := f0.succ Size.base (r := (2 : ℤ)) (c := 2) (by decide) k2
    (ns_pos (d := 2) (nsq (k := 1) (by norm_num) (by norm_num)))
  have k3 : (P.r3 : ZMod P.M) * P.r3 = phiS φ0 _ k2 ((3 : ℤ) : Q1) := by rw [e3, map_intCast]; simp
  have f2 := Faith.succ (s := s1) f1 size1 (c := 2) (by rw [s1_int]; decide) k3 n3
  have k5 : (P.r5 : ZMod P.M) * P.r5 = phiS _ _ k3 ((5 : ℤ) : Q2) := by rw [e5, map_intCast]; simp
  have f3 := Faith.succ (s := s2) f2 size2 (c := 3) (by rw [s2_int]; decide) k5 n5
  have ki : (P.ri : ZMod P.M) * P.ri = phiS _ _ k5 ((-1 : ℤ) : Q3) := by
    rw [map_intCast]; push_cast; linear_combination ei
  exact ⟨phiS _ _ ki, Faith.succ (s := s3) f3 size3 (c := 1) (by rw [s3_int]; decide) ki n1, fun x => rfl⟩

end TabMod
