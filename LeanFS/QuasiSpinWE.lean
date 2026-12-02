import LeanFS.QuasiSpin

/-!
# Quasi-spin Wigner–Eckart for creation and annihilation (stage 158, Q2)

In a shell with `N` spin-orbitals (antisymmetric nondegenerate `β`), a primitive state `p` of `m` electrons
(`Λ p = 0`, seniority `m`) spans the quasi-spin multiplet `Lᵏ p` with `m + 2k` electrons. Creation and annihilation
are a quasi-spin doublet (`QuasiSpin`), so their action on the multiplet is fixed by two states of the shell that
do not depend on `k`, the number of electrons:

* `prim_iw` : `ã_v p` is primitive (seniority `m - 1`).
* `dbl_split` : **`a†_v p = p₁ + c L ã_v p`** with `p₁` primitive (seniority `m + 1`) and `c = 1/(2m - 2 - N)`.
* `create_multiplet` : **`a†_v Lᵏ p = Lᵏ p₁ + c Lᵏ⁺¹ ã_v p`**.
* `annihilate_multiplet` : **`ã_v Lᵏ⁺¹ p = (1 + 2(k + 1) c) Lᵏ⁺¹ ã_v p + 2(k + 1) Lᵏ p₁`**.

The numbers `1`, `c`, `2(k + 1)` and `1 + 2(k + 1) c` carry all the dependence on `n = m + 2k`; `p₁` and `ã_v p`
are the reduced parts. Normalizing the states with `Λ_Lpow` would turn the numbers into quasi-spin Clebsch–Gordan
coefficients; that step is not done here. `L` and `Λ` are the same in every convention of the shell
(`Lp_indep`, `Λp_indep`).
-/

open TensorProduct exteriorPower

namespace Corep

variable {E : Type*} [AddCommGroup E] [Module ℂ E] {β : Bil E} {N : ℕ} (e : Module.Basis (Fin N) ℂ E)
  (bs : Fin N → E)

/-- Iterates of `L` as a linear map. -/
lemma Lpow_eq (k : ℕ) (x : ExteriorAlgebra ℂ E) : (Lp e bs)^[k] x = (LpL e bs ^ k) x := by
  rw [pow_apply_eq_iterate]
  have : ⇑(LpL e bs) = Lp e bs := funext (LpL_apply e bs)
  rw [this]

/-- `a†` passes `Lᵏ`. -/
lemma ι_Lpow (v : E) (k : ℕ) (x : ExteriorAlgebra ℂ E) :
    ExteriorAlgebra.ι ℂ v * (Lp e bs)^[k] x = (Lp e bs)^[k] (ExteriorAlgebra.ι ℂ v * x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, Lp_ι]

variable (hβ : ∀ u w, β w u = -β u w) (hn : Nondeg β) (hd : ∀ i j, β (bs i) (e j) = if i = j then 1 else 0)
include hβ hn hd

/-- **`ã Lᵏ⁺¹ = Lᵏ⁺¹ ã + 2(k + 1) Lᵏ a†`.** -/
theorem iw_Lpow (v : E) (k : ℕ) (x : ExteriorAlgebra ℂ E) :
    iw β v ((Lp e bs)^[k + 1] x) = (Lp e bs)^[k + 1] (iw β v x) +
      (2 * (k + 1) : ℂ) • (Lp e bs)^[k] (ExteriorAlgebra.ι ℂ v * x) := by
  induction k with
  | zero =>
    rw [Function.iterate_one, iw_Lp hβ hn e bs hd, Function.iterate_zero, id]
    norm_num
  | succ k ih =>
    rw [Function.iterate_succ_apply' _ (k + 1), iw_Lp hβ hn e bs hd, ih, ← LpL_apply, map_add, map_smul,
      LpL_apply, LpL_apply, ι_Lpow, ← Function.iterate_succ_apply' (Lp e bs) (k + 1),
      ← Function.iterate_succ_apply' (Lp e bs) k, add_assoc, ← add_smul]
    congr 2
    push_cast; ring

omit hβ hn hd in
/-- **`ã_v` keeps primitive states primitive.** -/
lemma prim_iw (v : E) {p : ExteriorAlgebra ℂ E} (hp : Λp e bs β p = 0) : Λp e bs β (iw β v p) = 0 := by
  rw [Λp_iw, hp, map_zero]

/-- **The doublet splits a primitive state**: `a†_v p - c L ã_v p` is primitive, `c = 1/(2m - 2 - N)`. -/
theorem dbl_split {m : ℕ} (v : E) {p : ExteriorAlgebra ℂ E} (hpm : p ∈ ⋀[ℂ]^m E) (hp : Λp e bs β p = 0)
    (hm : (2 * m : ℂ) - 2 - N ≠ 0) :
    Λp e bs β (ExteriorAlgebra.ι ℂ v * p - ((2 * m : ℂ) - 2 - N)⁻¹ • Lp e bs (iw β v p)) = 0 := by
  rw [← ΛpL_apply, map_sub, map_smul, ΛpL_apply, ΛpL_apply, Λp_ι hβ hn e bs hd, hp, mul_zero, zero_add]
  rcases m with _ | m
  · rw [(iw_mem (β := β) v hpm).2 rfl, ← LpL_apply, map_zero, ← ΛpL_apply, map_zero, smul_zero, smul_zero,
      sub_zero]
  · have hmem : iw β v p ∈ ⋀[ℂ]^m E := by simpa using (iw_mem (β := β) v hpm).1
    rw [quasispin' e bs hβ hn hd hmem, prim_iw e bs v hp, ← LpL_apply, map_zero, zero_add, smul_smul,
      ← sub_smul]
    have : (2 : ℂ) - ((2 * ((m + 1 : ℕ) : ℂ)) - 2 - N)⁻¹ * (4 * m - 2 * N) = 0 := by
      have hd' : (2 * ((m + 1 : ℕ) : ℂ)) - 2 - N = 2 * m - N := by push_cast; ring
      have hm' : (2 * (m : ℂ) - N) ≠ 0 := hd' ▸ hm
      rw [hd', show (4 * (m : ℂ) - 2 * N) = 2 * (2 * m - N) by ring, mul_left_comm, inv_mul_cancel₀ hm',
        mul_one, sub_self]
    rw [this, zero_smul]

omit hβ hn hd in
/-- **`a†_v` on the multiplet**: `a†_v Lᵏ p = Lᵏ p₁ + c Lᵏ⁺¹ ã_v p`. -/
theorem create_multiplet (v : E) (p : ExteriorAlgebra ℂ E) (c : ℂ) (k : ℕ) :
    ExteriorAlgebra.ι ℂ v * (Lp e bs)^[k] p =
      (Lp e bs)^[k] (ExteriorAlgebra.ι ℂ v * p - c • Lp e bs (iw β v p)) + c • (Lp e bs)^[k + 1] (iw β v p) := by
  rw [ι_Lpow, Lpow_eq, Lpow_eq, Lpow_eq, map_sub, map_smul, ← LpL_apply, ← mul_apply_eq_comp, ← pow_succ,
    sub_add_cancel]

/-- **`ã_v` on the multiplet**: `ã_v Lᵏ⁺¹ p = (1 + 2(k + 1) c) Lᵏ⁺¹ ã_v p + 2(k + 1) Lᵏ p₁`. -/
theorem annihilate_multiplet (v : E) (p : ExteriorAlgebra ℂ E) (c : ℂ) (k : ℕ) :
    iw β v ((Lp e bs)^[k + 1] p) = (1 + 2 * (k + 1) * c) • (Lp e bs)^[k + 1] (iw β v p) +
      (2 * (k + 1) : ℂ) • (Lp e bs)^[k] (ExteriorAlgebra.ι ℂ v * p - c • Lp e bs (iw β v p)) := by
  rw [iw_Lpow e bs hβ hn hd]
  have h : (Lp e bs)^[k] (ExteriorAlgebra.ι ℂ v * p) =
      (Lp e bs)^[k] (ExteriorAlgebra.ι ℂ v * p - c • Lp e bs (iw β v p)) + c • (Lp e bs)^[k + 1] (iw β v p) := by
    rw [← ι_Lpow, create_multiplet]
  rw [h, smul_add, smul_smul, add_smul, one_smul]
  abel

end Corep
