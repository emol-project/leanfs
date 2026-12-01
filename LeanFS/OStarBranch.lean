import LeanFS.OStarChannels
import LeanFS.Transvectant
import LeanFS.LSCoupling
import LeanFS.Csf

/-!
# The spins `0, …, 3` as sums of channels of `O*`, and refining couplings

* `Decomp.refine` : couplings `W → Y y` and couplings of each `Y y` give couplings of `W` (any group).
* `coupO`, `coupO_cross` : the SU(2) coupling `n₁/2 ⊗ n₂/2` seen by `O*`.
* `f8` : `x⁸ + 14x⁴y⁴ + y⁸`, invariant under `O*` and `T` (`sub_f8`, `T_f8`).
* The intertwiners into spins `2, 5/2, 3`, all transvectants (`Trv.trvV`) with `xy(x⁴ - y⁴)` (twisted by `χ`) or
  `f8`: `T₂ → V 4`, `E₂ → V 5`, `U → V 5`, `T₁ → V 6`, `T₂ → V 6`; with `E ⊂ V 4` and `A₂ → V 6` (`embA2`).
* `brO N` : **spin `N/2`, `N ≤ 6`, as a sum of channels of `O*`**: `0 = A₁`, `1/2 = E₁`, `1 = T₁`, `3/2 = U`,
  `2 = E + T₂`, `5/2 = E₂ + U`, `3 = A₂ + T₁ + T₂` (each channel once, `cO N`).
-/

open MvPolynomial ComplexConjugate

namespace Corep

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} {X : C → Type*} [∀ x, AddCommGroup (X x)]
  [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)} {C' : Type*} [DecidableEq C'] {Y : C' → Type*}
  [∀ y, AddCommGroup (Y y)] [∀ y, Module ℂ (Y y)] {σ : ∀ y, Cor anti (Y y)} {W : Type*} [AddCommGroup W]
  [Module ℂ W] {ω : Cor anti W} {R : C' → Type*} [∀ y, Fintype (R y)] [∀ y, DecidableEq (R y)]
  [Fintype (Σ y, R y)] {S : (Σ y, R y) → C → Type*} [∀ i x, Fintype (S i x)] [∀ i x, DecidableEq (S i x)]
  [∀ i, Fintype (Σ x, S i x)]

/-- **Refining a convention**: couplings to the channels `σ y`, then couplings of each `σ y` to the channels
`τ x`. -/
noncomputable def Decomp.refine (D : Decomp ω σ R)
    (hD : ∀ y y', y ≠ y' → ∀ (r : R y) (s : R y') v, D.a y r (D.b y' s v) = 0)
    (B : ∀ i : Σ y, R y, Decomp (σ i.1) τ (S i)) : Decomp ω τ (fun x => Σ i : (Σ y, R y), S i x) :=
  Decomp.sumOf (υ := fun i : Σ y, R y => σ i.1) B (fun i => D.b i.1 i.2) (fun i => D.a i.1 i.2)
    (fun i => D.hb i.1 i.2) (fun i => D.ha i.1 i.2) D.complete (fun i t => by simp [D.orth])
    (fun i j hij t => by
      obtain ⟨y, r⟩ := i
      obtain ⟨y', s⟩ := j
      by_cases h : y = y'
      · subst h
        have hrs : r ≠ s := fun e => hij (by rw [e])
        simp [D.orth, hrs]
      · exact hD y y' h r s t)

lemma Decomp.refine_b (D : Decomp ω σ R)
    (hD : ∀ y y', y ≠ y' → ∀ (r : R y) (s : R y') v, D.a y r (D.b y' s v) = 0)
    (B : ∀ i : Σ y, R y, Decomp (σ i.1) τ (S i)) (x : C) (i : Σ y, R y) (s : S i x) :
    (D.refine hD B).b x ⟨i, s⟩ = D.b i.1 i.2 ∘ₗ (B i).b x s := rfl

end Corep

namespace OStar

open Corep Su2Corep SpinRestrict Trv

/-! ### The SU(2) coupling seen by `O*` -/

/-- **The coupling `n₁/2 ⊗ n₂/2` seen by `O*`.** -/
noncomputable def coupO (n₁ n₂ : ℕ) :
    Decomp ((spinH Ostar n₁).tprod (spinH Ostar n₂)) (fun N => spinH Ostar N) (Lab n₁ n₂) :=
  LS.pullD (inclH Ostar) (fun _ => rfl) (coup n₁ n₂)

lemma coupO_cross (n₁ n₂ : ℕ) {N N' : ℕ} (h : N ≠ N') (r : Lab n₁ n₂ N) (s : Lab n₁ n₂ N') (v : V N') :
    (coupO n₁ n₂).a N r ((coupO n₁ n₂).b N' s v) = 0 :=
  (coup n₁ n₂).cross Su2Corep.distinct h r s v

/-! ### The invariant `x⁸ + 14x⁴y⁴ + y⁸` -/

/-- `x⁸ + 14x⁴y⁴ + y⁸`. -/
noncomputable def f8 : P := X 0 ^ 8 + 14 * (X 0 ^ 4 * X 1 ^ 4) + X 1 ^ 8

lemma f8_hom : f8.IsHomogeneous 8 := by
  have h := (isHomogeneous_C (Fin 2) (14 : ℂ)).mul
    ((isHomogeneous_X_pow (0 : Fin 2) 4).mul (isHomogeneous_X_pow (1 : Fin 2) 4))
  rw [map_ofNat] at h
  exact ((isHomogeneous_X_pow (0 : Fin 2) 8).add h).add (isHomogeneous_X_pow (1 : Fin 2) 8)

lemma sub_d4_f8 : sub d4.1.1 f8 = f8 := by
  apply MvPolynomial.funext
  intro x
  simp only [f8, map_add, map_mul, map_pow, map_ofNat, eval_sub0, eval_sub1, eval_X, d4_00, d4_01, d4_10, d4_11]
  linear_combination x 0 ^ 8 * (zz 3 ^ 4 - 1) * zz4 + 14 * x 0 ^ 4 * x 1 ^ 4 * (conj (zz 3) ^ 4 * zz4 - zz4') +
    x 1 ^ 8 * (conj (zz 3) ^ 4 - 1) * zz4'

lemma sub_r3_f8 : sub r3.1.1 f8 = f8 := by
  apply MvPolynomial.funext
  intro x
  simp only [f8, map_add, map_mul, map_pow, map_ofNat, eval_sub0, eval_sub1, eval_X, r3_00, r3_01, r3_10, r3_11]
  have ha : ca ^ 8 = 1 / 16 := by linear_combination (ca ^ 4 - 1 / 4) * ca4
  have hb : cb ^ 8 = 1 / 16 := by linear_combination (cb ^ 4 - 1 / 4) * cb4
  have hab : ca ^ 4 * cb ^ 4 = 1 / 16 := by linear_combination ca ^ 4 * cb4 - (1 / 4 : ℂ) * ca4
  linear_combination (x 0 + x 1) ^ 8 * ha + 14 * ((x 0 + x 1) ^ 4 * (x 1 - x 0) ^ 4) * hab + (x 1 - x 0) ^ 8 * hb

lemma T_f8 : Su2Corep.T f8 = f8 := by
  simp only [f8, map_add, map_mul, map_pow, map_ofNat, T_X0, T_X1]
  ring

/-- **`x⁸ + 14x⁴y⁴ + y⁸` is invariant under `O*`.** -/
lemma sub_f8 {x : SU2} (hx : x ∈ Ostar) : sub x.1 f8 = f8 := by
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact sub_d4_f8
    · exact sub_r3_f8
  | one =>
    change sub 1 f8 = f8
    rw [sub_one]
    rfl
  | mul x y _ _ hx hy =>
    change sub (x.1 * y.1) f8 = f8
    rw [Su2Corep.sub_mul, RingHom.comp_apply, hy, hx]
  | inv x _ hx =>
    have key := sub_inv_sub x f8
    rwa [hx] at key

/-! ### The intertwiners -/

/-- `T₂ → V 4`: the transvectant `(v, xy(x⁴ - y⁴))₂`. -/
noncomputable def bT2₄ : V 2 →ₗ[ℂ] V 4 := trvV 2 pA2_hom 2 4 rfl
/-- `E₂ → V 5`: `(v, xy(x⁴ - y⁴))₁`. -/
noncomputable def bE2₅ : V 1 →ₗ[ℂ] V 5 := trvV 1 pA2_hom 1 5 rfl
/-- `U → V 5`: `(v, f8)₃`. -/
noncomputable def bU₅ : V 3 →ₗ[ℂ] V 5 := trvV 3 f8_hom 3 5 rfl
/-- `T₁ → V 6`: `(v, f8)₂`. -/
noncomputable def bT1₆ : V 2 →ₗ[ℂ] V 6 := trvV 2 f8_hom 2 6 rfl
/-- `T₂ → V 6`: `(v, xy(x⁴ - y⁴))₁`. -/
noncomputable def bT2₆ : V 2 →ₗ[ℂ] V 6 := trvV 1 pA2_hom 2 6 rfl

lemma comm_bT2₄ : Comm cT2 (spinH Ostar 4) bT2₄ := comm_trv chi 2 pA2_hom chi_spec T_A2 2 4 rfl
lemma comm_bE2₅ : Comm cE2 (spinH Ostar 5) bE2₅ := comm_trv chi 1 pA2_hom chi_spec T_A2 1 5 rfl
lemma comm_bU₅ : Comm cU (spinH Ostar 5) bU₅ := comm_trv₀ 3 f8_hom (fun h => sub_f8 h.2) T_f8 3 5 rfl
lemma comm_bT1₆ : Comm cT1 (spinH Ostar 6) bT1₆ := comm_trv₀ 2 f8_hom (fun h => sub_f8 h.2) T_f8 2 6 rfl
lemma comm_bT2₆ : Comm cT2 (spinH Ostar 6) bT2₆ := comm_trv chi 1 pA2_hom chi_spec T_A2 2 6 rfl

/-- The value at `x = y = 1` of the image of `xⁿ`. -/
lemma trv_val {r : ℕ} {f : P} {d : ℕ} (hf : f.IsHomogeneous d) (m N : ℕ) (hN : d + m - 2 * r = N) :
    eval ![1, 1] (trvV r hf m N hN (mono m 0)).1 = eval ![1, 1] (trv r f (X 0 ^ m)) := by
  have h : (mono m 0).1 = X 0 ^ m := by simp [mono]
  rw [trvV_val, h]

@[simp] lemma pderiv_ofNat (i : Fin 2) (n : ℕ) [n.AtLeastTwo] : pderiv i (no_index (OfNat.ofNat n : P)) = 0 := by
  rw [← map_ofNat C n]
  exact pderiv_C

lemma ne_of_val {m N : ℕ} (b : V m →ₗ[ℂ] V N) (h : eval ![1, 1] (b (mono m 0)).1 ≠ 0) : b ≠ 0 := fun h0 => h (by
  rw [h0, LinearMap.zero_apply, ZeroMemClass.coe_zero, map_zero])

lemma bT2₄_ne : bT2₄ ≠ 0 := ne_of_val _ (by
  rw [bT2₄, trv_val]
  simp only [trv_succ, trv_zero]
  norm_num [pA2, pderiv_X])

lemma bE2₅_ne : bE2₅ ≠ 0 := ne_of_val _ (by
  rw [bE2₅, trv_val]
  simp only [trv_succ, trv_zero]
  norm_num [pA2, pderiv_X])

lemma bU₅_ne : bU₅ ≠ 0 := ne_of_val _ (by
  rw [bU₅, trv_val]
  simp only [trv_succ, trv_zero]
  norm_num [f8, pderiv_X])

lemma bT1₆_ne : bT1₆ ≠ 0 := ne_of_val _ (by
  rw [bT1₆, trv_val]
  simp only [trv_succ, trv_zero]
  norm_num [f8, pderiv_X])

lemma bT2₆_ne : bT2₆ ≠ 0 := ne_of_val _ (by
  rw [bT2₆, trv_val]
  simp only [trv_succ, trv_zero]
  norm_num [pA2, pderiv_X])

lemma pE_ne : pE.subtype ≠ 0 := fun h => e2_ne (by
  have := LinearMap.congr_fun h ⟨e2, e2_mem⟩
  exact this)

/-! ### The spins `0, …, 3` -/

/-- The number of channels in spin `N/2`. -/
def kO : ℕ → ℕ
  | 4 => 2
  | 5 => 2
  | 6 => 3
  | _ => 1

/-- **The channels in spin `N/2`**, `N ≤ 6`. -/
def cO : (N : ℕ) → Fin (kO N) → Ch
  | 0 => ![.a1]
  | 1 => ![.e1]
  | 2 => ![.t1]
  | 3 => ![.u]
  | 4 => ![.e, .t2]
  | 5 => ![.e2, .u]
  | 6 => ![.a2, .t1, .t2]
  | _ + 7 => ![.a1]

/-- Couplings of spin `N/2` from nonzero intertwiners of the channels `cO N` (each once). -/
noncomputable def mkBr (N : ℕ) (b : ∀ i, XO (cO N i) →ₗ[ℂ] V N) (hc : Function.Injective (cO N))
    (hb : ∀ i, Comm (τO (cO N i)) (spinH Ostar N) (b i)) (h0 : ∀ i, b i ≠ 0) (hd : ∑ i, dimO (cO N i) = N + 1) :
    Decomp (spinH Ostar N) τO (fun x => {i : Fin (kO N) // cO N i = x}) :=
  decompOf hc b hb (total_bijective distinct hc b hb h0 (by simp only [finrank_XO, finrank_V]; exact hd))

lemma id_ne (N : ℕ) : (LinearMap.id : V N →ₗ[ℂ] V N) ≠ 0 := fun h => mono_ne N 0 (LinearMap.congr_fun h _)

/-- **Spin `N/2`, `N ≤ 6`, as a sum of channels of `O*`.** -/
noncomputable def brO : (N : ℕ) → N ≤ 6 → Decomp (spinH Ostar N) τO (fun x => {i : Fin (kO N) // cO N i = x})
  | 0, _ => mkBr 0 (Fin.cases LinearMap.id finZeroElim) (by decide) (Fin.cases Comm.id finZeroElim)
      (Fin.cases (id_ne 0) finZeroElim) (by decide)
  | 1, _ => mkBr 1 (Fin.cases LinearMap.id finZeroElim) (by decide) (Fin.cases Comm.id finZeroElim)
      (Fin.cases (id_ne 1) finZeroElim) (by decide)
  | 2, _ => mkBr 2 (Fin.cases LinearMap.id finZeroElim) (by decide) (Fin.cases Comm.id finZeroElim)
      (Fin.cases (id_ne 2) finZeroElim) (by decide)
  | 3, _ => mkBr 3 (Fin.cases LinearMap.id finZeroElim) (by decide) (Fin.cases Comm.id finZeroElim)
      (Fin.cases (id_ne 3) finZeroElim) (by decide)
  | 4, _ => mkBr 4 (Fin.cases pE.subtype (Fin.cases bT2₄ finZeroElim)) (by decide)
      (Fin.cases (fun _ _ => rfl) (Fin.cases comm_bT2₄ finZeroElim)) (Fin.cases pE_ne (Fin.cases bT2₄_ne finZeroElim))
      (by decide)
  | 5, _ => mkBr 5 (Fin.cases bE2₅ (Fin.cases bU₅ finZeroElim)) (by decide)
      (Fin.cases comm_bE2₅ (Fin.cases comm_bU₅ finZeroElim)) (Fin.cases bE2₅_ne (Fin.cases bU₅_ne finZeroElim))
      (by decide)
  | 6, _ => mkBr 6 (Fin.cases embA2 (Fin.cases bT1₆ (Fin.cases bT2₆ finZeroElim))) (by decide)
      (Fin.cases comm_embA2 (Fin.cases comm_bT1₆ (Fin.cases comm_bT2₆ finZeroElim)))
      (Fin.cases embA2_ne (Fin.cases bT1₆_ne (Fin.cases bT2₆_ne finZeroElim))) (by decide)
  | _ + 7, h => absurd h (by omega)

end OStar
