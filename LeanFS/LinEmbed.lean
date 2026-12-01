import LeanFS.LinClosed
import LeanFS.PhysNorm

/-!
# From atoms to linear molecules: the channels inside the spins of SU(2)

The double group of a linear molecule is a subgroup of SU(2) (`axial`); a spin `n/2`, seen by the molecule, is
`spinL n`. The channels sit inside the spins with the primary `j`-values of Damhus–Harnung–Schäffer (Theor. Chim.
Acta 65, 389 (1984), Table 1, choice (i)):
* `embed_e` : **`E_m` is the pair `|j j⟩ = xᵐ`, `|j -j⟩ = yᵐ` of spin `j = m/2`** (`embE`, injective).
* `embed_zp` : `0⁺` is `|0 0⟩`.
* `embed_zm` : **`0⁻` is `i |1 0⟩`** (the factor `i` makes time reversal act by complex conjugation; `|1 0⟩` itself
  has `T |1 0⟩ = -|1 0⟩`).
With these embeddings the couplings `coup` of `LinSys` are the projections of the Condon–Shortley coupling
`⟨j₁ m₁ j₂ m₂|J M⟩` (checked in `check_linear.py` for `m ≤ 7`; all constants `+1`).
-/

open ComplexConjugate TensorProduct MvPolynomial

namespace LinMol

open Corep Su2Corep

/-- The inclusion of the group of a linear molecule into that of an atom. -/
def incl : axial × Multiplicative (ZMod 4) →* Gr := MonoidHom.prodMap axial.subtype (MonoidHom.id _)

/-- **A spin `n/2`, seen by a linear molecule.** -/
noncomputable def spinL (n : ℕ) : Cor (antiT (G₀ := axial)) (V n) := LS.pull incl (fun _ => rfl) (spin n)

lemma spinL_op (n : ℕ) (g : axial × Multiplicative (ZMod 4)) (v : V n) :
    (spinL n).op g v = (spin n).op (incl g) v := rfl

/-- A diagonal matrix on a monomial. -/
lemma sub_mono_diag {M : Matrix (Fin 2) (Fin 2) ℂ} (h01 : M 0 1 = 0) (h10 : M 1 0 = 0) (n : ℕ) (a : Fin (n + 1)) :
    sub M (mono n a).1 = (M 0 0 ^ (n - a) * M 1 1 ^ (a : ℕ)) • (mono n a).1 := by
  change sub M (MvPolynomial.X 0 ^ (n - a) * MvPolynomial.X 1 ^ (a : ℕ)) =
    _ • (MvPolynomial.X 0 ^ (n - a) * MvPolynomial.X 1 ^ (a : ℕ) : P)
  rw [map_mul, map_pow, map_pow, sub_X, sub_X, smul_eq_C_mul]
  simp [Fin.sum_univ_two, h01, h10, mul_pow]
  ring

/-- An antidiagonal matrix on a monomial. -/
lemma sub_mono_anti {M : Matrix (Fin 2) (Fin 2) ℂ} (h00 : M 0 0 = 0) (h11 : M 1 1 = 0) (n : ℕ) (a : Fin (n + 1)) :
    sub M (mono n a).1 = (M 1 0 ^ (n - a) * M 0 1 ^ (a : ℕ)) • (mono n a.rev).1 := by
  have hr : (a.rev : ℕ) = n - a := by rw [Fin.val_rev]; omega
  change sub M (MvPolynomial.X 0 ^ (n - a) * MvPolynomial.X 1 ^ (a : ℕ)) =
    _ • (MvPolynomial.X 0 ^ (n - a.rev) * MvPolynomial.X 1 ^ (a.rev : ℕ) : P)
  rw [hr, show n - (n - (a : ℕ)) = a by omega, map_mul, map_pow, map_pow, sub_X, sub_X, smul_eq_C_mul]
  simp [Fin.sum_univ_two, h00, h11, mul_pow]
  ring

lemma op_diag {n : ℕ} (h : axial) (a : Fin (n + 1)) (h01 : h.1.1 0 1 = 0) (h10 : h.1.1 1 0 = 0) :
    (spinL n).op (h, 1) (mono n a) = (h.1.1 0 0 ^ (n - a) * h.1.1 1 1 ^ (a : ℕ)) • mono n a := by
  apply Subtype.ext
  rw [spinL_op, spin_op, show incl (h, 1) = (h.1, 1) from rfl, act_su2, sub_mono_diag h01 h10]
  rfl

lemma op_anti {n : ℕ} (h : axial) (a : Fin (n + 1)) (h00 : h.1.1 0 0 = 0) (h11 : h.1.1 1 1 = 0) :
    (spinL n).op (h, 1) (mono n a) = (h.1.1 1 0 ^ (n - a) * h.1.1 0 1 ^ (a : ℕ)) • mono n a.rev := by
  apply Subtype.ext
  rw [spinL_op, spin_op, show incl (h, 1) = (h.1, 1) from rfl, act_su2, sub_mono_anti h00 h11]
  rfl

lemma op_T_mono {n : ℕ} (a : Fin (n + 1)) : (spinL n).op tr (mono n a) = ((-1 : ℂ) ^ (a : ℕ)) • mono n a.rev :=
  RacahGeneral.tr_mono n a

/-! ### `E_m` -/

/-- `(u₀, u₁) ↦ u₀ xᵐ + u₁ yᵐ`, `m = k + 1`. -/
noncomputable def embE (k : ℕ) : (Fin 2 → ℂ) →ₗ[ℂ] V (k + 1) := vecMap (mono (k + 1) 0) (mono (k + 1) (Fin.last _))

/-- **`E_m` inside spin `m/2`**: the pair `xᵐ = |j j⟩`, `yᵐ = |j -j⟩`. -/
theorem embed_e (k : ℕ) : Comm (τ (.e k)) (spinL (k + 1)) (embE k) := by
  refine comm_vecMap k _ _ (fun h a b _ => ?_) (fun h a b _ => ?_) ?_
  · rw [op_diag h 0 a b, op_diag h (Fin.last _) a b]
    simp
  · rw [op_anti h 0 a b, op_anti h (Fin.last _) a b, Fin.rev_zero, Fin.rev_last]
    simp
  · rw [op_T_mono, op_T_mono, Fin.rev_zero, Fin.rev_last]
    simp

/-- The embedding is injective. -/
theorem embE_injective (k : ℕ) : Function.Injective (embE k) := fun u w h => by
  have h0 := congrArg (co 0) h
  have h1 := congrArg (co (k + 1)) h
  simp only [embE, vecMap_apply, map_add, map_smul, co_mono, smul_eq_mul] at h0 h1
  funext i
  fin_cases i
  · simpa using h0
  · simpa using h1

/-! ### `0⁺` and `0⁻` -/

/-- **`0⁺` is `|0 0⟩`.** -/
theorem embed_zp : Comm (τ .zp) (spinL 0) (LinearMap.toSpanSingleton ℂ _ (mono 0 0)) := by
  refine comm_span_zp _ (fun h => ?_) ?_
  · rcases axial_cases h with ⟨a, b⟩ | ⟨a, b⟩
    · rw [op_diag h 0 a b]
      simp
    · rw [op_anti h 0 a b]
      simp
  · rw [op_T_mono]
    simp

/-- **`0⁻` is `i |1 0⟩`**: the vector `i x y` of spin 1, and `|1 0⟩ = √2 x y` (`RacahGeneral.std`). -/
theorem embed_zm : Comm (τ .zm) (spinL 2) (LinearMap.toSpanSingleton ℂ _ (Complex.I • mono 2 1)) := by
  refine comm_span_zm _ (fun h => ?_) ?_
  · rw [op_lin_smul, smul_comm]
    congr 1
    rcases rho_cases 0 h 0 with ⟨a, b, c, -⟩ | ⟨a, b, c, -⟩
    · rw [op_diag h 1 a b]
      simp [eps, a, b, c]
    · rw [op_anti h 1 a b, show (1 : Fin 3).rev = 1 from rfl]
      simp [eps, a, b, mul_comm (h.1.1 0 1)]
  · rw [op_tr_smul, op_T_mono, show (1 : Fin 3).rev = 1 from rfl, smul_smul, Complex.conj_I]
    simp

end LinMol
