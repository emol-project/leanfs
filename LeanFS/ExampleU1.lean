import LeanFS.Pentagon
import Mathlib.Analysis.Complex.Circle
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# U(1): infinitely many channels (a check that the general theory is not empty)

Channels are all integers `n`, with `g z = g^n z`. They are irreducible and pairwise
inequivalent, and `n ⊗ m → n + m` is a complete coupling. So the pentagon applies with an
infinite list of channels.
-/

open TensorProduct

namespace ExampleU1

open Corep

/-- All elements are linear. -/
abbrev lin : Circle → Bool := fun _ => false

/-- The channel `n`. -/
noncomputable def chi (n : ℤ) : Cor lin ℂ where
  op :=
    { toFun := fun g => (LinearMap.lsmul ℂ ℂ ((g : ℂ) ^ n)).restrictScalars ℝ
      map_one' := by
        refine LinearMap.ext fun z => ?_
        change ((1 : Circle) : ℂ) ^ n * z = z
        simp
      map_mul' := fun g h => by
        refine LinearMap.ext fun z => ?_
        change ((g * h : Circle) : ℂ) ^ n * z = (g : ℂ) ^ n * ((h : ℂ) ^ n * z)
        rw [Circle.coe_mul, mul_zpow, mul_assoc] }
  semilinear g c v := by
    change (g : ℂ) ^ n * (c * v) = c * ((g : ℂ) ^ n * v)
    ring

lemma chi_op (n : ℤ) (g : Circle) (z : ℂ) : (chi n).op g z = (g : ℂ) ^ n * z := rfl

/-- An element that tells `n` and `m` apart. -/
lemma exists_ne {n m : ℤ} (h : n ≠ m) : ∃ g : Circle, (g : ℂ) ^ n ≠ (g : ℂ) ^ m := by
  by_contra hall
  push Not at hall
  -- the element `exp (i t)` with `t = π / (n - m)` has `g^(n-m) = -1`
  have hd : ((n - m : ℤ) : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr h
  have h1 := hall (Circle.exp (Real.pi / ((n - m : ℤ) : ℝ)))
  have hg : ((Circle.exp (Real.pi / ((n - m : ℤ) : ℝ)) : Circle) : ℂ) ≠ 0 := Circle.coe_ne_zero _
  have h2 : ((Circle.exp (Real.pi / ((n - m : ℤ) : ℝ)) : Circle) : ℂ) ^ (n - m) = 1 := by
    rw [zpow_sub₀ hg, h1, div_self (zpow_ne_zero _ hg)]
  rw [Circle.coe_exp, ← Complex.exp_int_mul] at h2
  have e : ((n - m : ℤ) : ℂ) * (((Real.pi / ((n - m : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I)
      = Real.pi * Complex.I := by
    have hd' : ((n - m : ℤ) : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr h
    rw [Complex.ofReal_div, Complex.ofReal_intCast]
    field_simp
  rw [e, Complex.exp_pi_mul_I] at h2
  norm_num at h2

/-- The channels are irreducible and pairwise inequivalent; there are infinitely many. -/
theorem distinct : Distinct chi := by
  refine ⟨fun n => ⟨inferInstance, fun p _ => eq_bot_or_eq_top p⟩, fun n m h f hf hb => ?_⟩
  obtain ⟨g, hg⟩ := exists_ne h
  have h1 := hf g 1
  rw [chi_op, chi_op, ← smul_eq_mul, map_smul, smul_eq_mul] at h1
  have h0 : f 1 ≠ 0 := fun q => one_ne_zero (hb.1 (q.trans (map_zero f).symm))
  exact hg (mul_right_cancel₀ h0 h1)

/-- The label set: one label in the channel `k`. -/
abbrev Lab (k : ℤ) (n : ℤ) := {_u : Unit // n = k}
instance (k n : ℤ) : Subsingleton (Lab k n) := inferInstance
instance (k : ℤ) : Fintype (Σ n, Lab k n) :=
  ⟨{⟨k, (), rfl⟩}, by rintro ⟨n, u, rfl⟩; simp⟩

/-- A coupling onto one channel is complete. -/
noncomputable def single {W : Type*} [AddCommGroup W] [Module ℂ W] {ω : Cor lin W} (k : ℤ)
    (e : W ≃ₗ[ℂ] ℂ) (he : Comm ω (chi k) e.toLinearMap) : Decomp ω chi (Lab k) where
  a _ _ := e.toLinearMap
  b _ _ := e.symm.toLinearMap
  ha n r := by obtain ⟨u, rfl⟩ := r; exact he
  hb n r := by obtain ⟨u, rfl⟩ := r; exact Comm.symm he
  complete w := by
    have : (Finset.univ : Finset (Σ n, Lab k n)) = {⟨k, (), rfl⟩} := rfl
    rw [this, Finset.sum_singleton]
    exact e.symm_apply_apply w
  orth n r s v := by
    rw [ite_eq_left (Subsingleton.elim r s)]
    exact e.apply_symm_apply v

/-- `n ⊗ m → n + m`. -/
noncomputable def coup (n m : ℤ) : Decomp ((chi n).tprod (chi m)) chi (Lab (n + m)) :=
  single (n + m) (TensorProduct.lid ℂ ℂ) (comm_of_tmul fun g z w => by
    change ((g : ℂ) ^ n * z) * ((g : ℂ) ^ m * w) = (g : ℂ) ^ (n + m) * (z * w)
    rw [zpow_add₀ (Circle.coe_ne_zero g)]
    ring)

/-- All couplings of the pentagon for charges `a b c d`. -/
noncomputable def data (a b c d : ℤ) : Data chi (chi a) (chi b) (chi c) (chi d)
    (Lab (a + b)) (Lab (b + c)) (Lab (c + d)) (fun x => Lab (a + x)) (fun x => Lab (b + x))
    (fun x => Lab (x + c)) (fun x => Lab (x + d)) (fun x z => Lab (x + z)) where
  A₁₂ := coup a b
  A₂₃ := coup b c
  A₃₄ := coup c d
  B₁ x := coup a x
  B₂ x := coup b x
  B₃ x := coup x c
  B₄ x := coup x d
  B₅ x z := coup x z

/-- The pentagon, with infinitely many channels. -/
theorem pentagon_U1 (a b c d u : ℤ) :
    gaugeMat (T₃ distinct (data a b c d)) (T₄ distinct (data a b c d)) u
        * gaugeMat (T₂ distinct (data a b c d)) (T₃ distinct (data a b c d)) u
        * gaugeMat (T₁ distinct (data a b c d)) (T₂ distinct (data a b c d)) u
      = gaugeMat (T₅ distinct (data a b c d)) (T₄ distinct (data a b c d)) u
        * gaugeMat (T₁ distinct (data a b c d)) (T₅ distinct (data a b c d)) u :=
  pentagon distinct (data a b c d) u

end ExampleU1
