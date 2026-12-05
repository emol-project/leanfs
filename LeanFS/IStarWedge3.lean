import LeanFS.IStarMult
import LeanFS.OStarCoulomb3

/-!
# Three electrons in `I′`: `⋀³ I′ = 2G′ + 2I′` (stage 251)

`I′` is spin `5/2` restricted to `I*`. As SU(2), `⋀³ (5/2) = 9/2 + 5/2 + 3/2`, and `9/2 = G′ + I′` on `I*`
(`brI 9`), so `G′` and `I′` occur twice each. The four maps onto the channels are transvectants:

* `pW : ⋀² I′ → spin 2`, `u ∧ w ↦ (w, u)₃ - (u, w)₃`; `tW s N : ⋀³ I′ → V N`,
  `a ∧ b ∧ c ↦ (pW(b, c), a)_s - (pW(a, c), b)_s + (pW(a, b), c)_s` (`tW_val`).
* `aI0 = tW 2 5`, `aG0 = tW 3 3`; through spin `9/2` (`a9 = tW 0 9`) and Klein's invariant `f12`:
  `aI1 = (f12, a9)₈`, `aG1 = (f12, a9)₉`.
* real-linearly independent on each channel by two values at `(1, 1)` (`dI`, `dG`), so **`DW3I`: `⋀³ I′ = 2G′ + 2I′`,
  a complete set of couplings** (`decompOfM`), and in every convention of `⋀³ I′` the channels `G′`, `I′` occur twice
  and nothing else occurs (**`wedge3_countI`**).

`check_istar_wedge3.py`: the characters, the commutation of the four maps with the 120 elements, an exact `20 × 20`
determinant (the four maps together are a bijection), the values used here; controls (the two SU(2) routes onto `V 5`
are proportional; `x¹² + y¹²` in place of `f12` breaks the commutation).
-/

open MvPolynomial TensorProduct exteriorPower

namespace Corep

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

lemma pairSplit_det (u w : E) : pairSplit E (ιMulti ℂ 2 ![u, w]) = u ⊗ₜ w - w ⊗ₜ u := by
  rw [pairSplit, LinearMap.comp_apply, split_det, Fin.sum_univ_two]
  simp [oneEquiv_ιMulti, Fin.removeNth, sub_eq_add_neg]

lemma comm_pairSplit {G : Type*} [Group G] {anti : G → Bool} (hg : IsGrading anti) (ρ : Cor anti E) :
    Comm (extCor hg ρ 2) (ρ.tprod ρ) (pairSplit E) :=
  Comm.comp (comm_lTensor ρ (comm_one hg ρ)) (comm_split 1)

end Corep

namespace IStar

open Corep Su2Corep SpinRestrict Trv

/-! ### The maps -/

/-- `⋀² I′ → spin 2`: `u ∧ w ↦ (w, u)₃ - (u, w)₃`. -/
noncomputable def pW : ⋀[ℂ]^2 (V 5) →ₗ[ℂ] V 4 := trvB 3 5 5 4 rfl ∘ₗ pairSplit (V 5)

lemma comm_pW : Comm (extCor gradingT (spinH Istar 5) 2) (spinH Istar 4) pW :=
  Comm.comp (comm_trvB 3 5 5 4 rfl) (comm_pairSplit gradingT (spinH Istar 5))

lemma pW_val (u w : V 5) : (pW (ιMulti ℂ 2 ![u, w])).1 = trv 3 w.1 u.1 - trv 3 u.1 w.1 := by
  rw [pW, LinearMap.comp_apply, pairSplit_det, map_sub, Submodule.coe_sub, trvB_tmul, trvB_tmul]

/-- `⋀³ I′ → V N`: `a ∧ b ∧ c ↦ (pW(b, c), a)_s - (pW(a, c), b)_s + (pW(a, b), c)_s`. -/
noncomputable def tW (s N : ℕ) (hN : 4 + 5 - 2 * s = N) : ⋀[ℂ]^3 (V 5) →ₗ[ℂ] V N :=
  trvB s 5 4 N hN ∘ₗ pW.lTensor (V 5) ∘ₗ split (V 5) 2

lemma comm_tW (s N : ℕ) (hN : 4 + 5 - 2 * s = N) :
    Comm (extCor gradingT (spinH Istar 5) 3) (spinH Istar N) (tW s N hN) :=
  Comm.comp (comm_trvB s 5 4 N hN) (Comm.comp (comm_lTensor (spinH Istar 5) comm_pW) (comm_split 2))

lemma tW_val (s N : ℕ) (hN : 4 + 5 - 2 * s = N) (a b c : V 5) : (tW s N hN (ιMulti ℂ 3 ![a, b, c])).1 =
    trv s (pW (ιMulti ℂ 2 ![b, c])).1 a.1 - trv s (pW (ιMulti ℂ 2 ![a, c])).1 b.1 +
      trv s (pW (ιMulti ℂ 2 ![a, b])).1 c.1 := by
  have r0 : Fin.removeNth 0 ![a, b, c] = ![b, c] := by
    funext i
    fin_cases i <;> rfl
  have r1 : Fin.removeNth 1 ![a, b, c] = ![a, c] := by
    funext i
    fin_cases i <;> rfl
  have r2 : Fin.removeNth 2 ![a, b, c] = ![a, b] := by
    funext i
    fin_cases i <;> rfl
  rw [tW, LinearMap.comp_apply, LinearMap.comp_apply, split_det, Fin.sum_univ_three, r0, r1, r2]
  simp only [map_add, map_zsmul, LinearMap.lTensor_tmul, Submodule.coe_add, Submodule.coe_smul_of_tower,
    trvB_tmul]
  simp [sub_eq_add_neg]

/-- Onto `I′`, directly. -/
noncomputable abbrev aI0 : ⋀[ℂ]^3 (V 5) →ₗ[ℂ] V 5 := tW 2 5 rfl
/-- Onto `G′`, directly. -/
noncomputable abbrev aG0 : ⋀[ℂ]^3 (V 5) →ₗ[ℂ] V 3 := tW 3 3 rfl
/-- Onto spin `9/2`. -/
noncomputable abbrev a9 : ⋀[ℂ]^3 (V 5) →ₗ[ℂ] V 9 := tW 0 9 rfl
/-- Onto `I′` through spin `9/2`: `(f12, a9)₈`. -/
noncomputable def aI1 : ⋀[ℂ]^3 (V 5) →ₗ[ℂ] V 5 := trvV 8 f12_hom 9 5 rfl ∘ₗ a9
/-- Onto `G′` through spin `9/2`: `(f12, a9)₉`. -/
noncomputable def aG1 : ⋀[ℂ]^3 (V 5) →ₗ[ℂ] V 3 := trvV 9 f12_hom 9 3 rfl ∘ₗ a9

/-- The multiplicities of the channels in `⋀³ I′`. -/
def mW3 : Ch → ℕ
  | .g' => 2
  | .i' => 2
  | _ => 0

noncomputable def aW3I : ∀ x, Fin (mW3 x) → (⋀[ℂ]^3 (V 5) →ₗ[ℂ] XI x)
  | .g' => ![aG0, aG1]
  | .i' => ![aI0, aI1]
  | .a | .e1 | .t1 | .h | .t2 | .g | .e2 => finZeroElim

lemma comm_aW3I : ∀ x k, Comm (extCor gradingT (τI .i') 3) (τI x) (aW3I x k)
  | .g', k => by
    fin_cases k
    exacts [comm_tW 3 3 rfl, (comm_f12 9 9 3 rfl).comp (comm_tW 0 9 rfl)]
  | .i', k => by
    fin_cases k
    exacts [comm_tW 2 5 rfl, (comm_f12 8 9 5 rfl).comp (comm_tW 0 9 rfl)]
  | .a, k | .e1, k | .t1, k | .h, k | .t2, k | .g, k | .e2, k => k.elim0

/-! ### Values at `(1, 1)` -/

/-- Test vectors `x⁵ ∧ x⁴y ∧ x³y²`, `x⁵ ∧ x⁴y ∧ xy⁴`, `x⁵ ∧ x⁴y ∧ y⁵`. -/
noncomputable def w012 : ⋀[ℂ]^3 (V 5) := ιMulti ℂ 3 ![mono 5 0, mono 5 1, mono 5 2]
noncomputable def w014 : ⋀[ℂ]^3 (V 5) := ιMulti ℂ 3 ![mono 5 0, mono 5 1, mono 5 4]
noncomputable def w015 : ⋀[ℂ]^3 (V 5) := ιMulti ℂ 3 ![mono 5 0, mono 5 1, mono 5 5]

lemma vI0_012 : ev 5 (aI0 w012) = 0 := by
  rw [ev_apply, w012, tW_val, pW_val, pW_val, pW_val]
  simp only [mono]
  trv_num

lemma vI0_014 : ev 5 (aI0 w014) = 80640 := by
  rw [ev_apply, w014, tW_val, pW_val, pW_val, pW_val]
  simp only [mono]
  trv_num

lemma vI1_012 : ev 5 (aI1 w012) = 1042920603648000 := by
  rw [ev_apply, aI1, LinearMap.comp_apply, show ((trvV 8 f12_hom 9 5 rfl) (a9 w012)).1 = trv 8 f12 (a9 w012).1
    from rfl, w012, tW_val, pW_val, pW_val, pW_val]
  simp only [mono]
  trv_num

lemma vG0_012 : ev 3 (aG0 w012) = 0 := by
  rw [ev_apply, w012, tW_val, pW_val, pW_val, pW_val]
  simp only [mono]
  trv_num

lemma vG0_015 : ev 3 (aG0 w015) = 2073600 := by
  rw [ev_apply, w015, tW_val, pW_val, pW_val, pW_val]
  simp only [mono]
  trv_num

lemma vG1_012 : ev 3 (aG1 w012) = 3128761810944000 := by
  rw [ev_apply, aG1, LinearMap.comp_apply, show ((trvV 9 f12_hom 9 3 rfl) (a9 w012)).1 = trv 9 f12 (a9 w012).1
    from rfl, w012, tW_val, pW_val, pW_val, pW_val]
  simp only [mono]
  trv_num

lemma dI : ev 5 (aI0 w012) * ev 5 (aI1 w014) - ev 5 (aI0 w014) * ev 5 (aI1 w012) ≠ 0 := by
  rw [vI0_012, vI0_014, vI1_012, zero_mul, zero_sub, neg_ne_zero]
  norm_num

lemma dG : ev 3 (aG0 w012) * ev 3 (aG1 w015) - ev 3 (aG0 w015) * ev 3 (aG1 w012) ≠ 0 := by
  rw [vG0_012, vG0_015, vG1_012, zero_mul, zero_sub, neg_ne_zero]
  norm_num

lemma lin_aW3I : ∀ x (r : Fin (mW3 x) → ℝ), (∀ w, ∑ k, (r k : ℂ) • aW3I x k w = 0) → r = 0 := by
  intro x
  cases x
  case g' => exact ind2 (X := XI) (aW3I .g') (ev 3) w012 w015 rfl dG
  case i' => exact ind2 (X := XI) (aW3I .i') (ev 5) w012 w014 rfl dI
  all_goals exact ind0 (X := XI) _ rfl

/-! ### `⋀³ I′ = 2G′ + 2I′` -/

/-- **`⋀³ I′ = 2G′ + 2I′`**: a complete set of couplings with these channels, each twice. -/
noncomputable def DW3I : Decomp (extCor gradingT (τI .i') 3) τI (fun x => Fin (mW3 x)) :=
  decompOfM (ω := extCor gradingT (τI .i') 3) irrI aW3I comm_aW3I
    (hind_sigma distinct (fun x _ hf => endo_real x hf) aW3I lin_aW3I)
    (by rw [dimM, exteriorPower.finrank_eq, finrank_V]; rfl)

/-- **In every convention of `⋀³ I′`, `G′` and `I′` occur twice and nothing else occurs.** -/
theorem wedge3_countI {R : Ch → Type*} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]
    (D : Decomp (extCor gradingT (τI .i') 3) τI R) (x : Ch) : Fintype.card (R x) = mW3 x := by
  have h := (hom_finrank D distinct x).symm.trans (hom_finrank DW3I distinct x)
  have hd : 0 < Module.finrank ℝ (endo (τI x)) := by
    rcases endo_finrank (distinct.1 x) with e | e | e <;> rw [e] <;> norm_num
  rw [Fintype.card_fin] at h
  exact Nat.eq_of_mul_eq_mul_right hd h

/-- The numbers: `G′` and `I′` twice, the other seven channels not at all. -/
theorem wedge3_cardI (x : Ch) : mW3 x = if x = .g' ∨ x = .i' then 2 else 0 := by
  cases x <;> rfl

end IStar
