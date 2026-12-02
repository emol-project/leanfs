import LeanFS.TStar

/-!
# The binary tetrahedral group `T*` without time reversal: branching and couplings (stage 177b)

* `comm_trvT` : **a transvectant with a semi-invariant intertwines twisted spins of `T*`**: if
  `β(g) g f = α(g) f`, then `(·, f)_r` maps `α ⊗ spin m` to `β ⊗ spin N` (`Trv.comm_trv` without time reversal,
  for complex characters).
* `ex_br` : **the spins `0, …, 2` as sums of channels of `T*`**: `0 = A`, `1/2 = E′`, `1 = T`,
  `3/2 = F₁ + F₂` (`(·, fq ω²)₃`, `(·, fq ω)₃`), `2 = ¹E + ²E + T` (`(·, fq ω²)₄`, `(·, fq ω)₄`,
  `(·, xy(x⁴ - y⁴))₄`).
* `Decomp.ctwist`, `twD` : couplings of `χ ⊗ ω` from those of `ω`, renamed by `χ ⊗ A = ¹E`, `χ ⊗ ¹E = ²E`,
  `χ ⊗ ²E = A` (`χ³ = 1`), the same for `E′, F₁, F₂`, and `χ ⊗ T ≅ T` by `(·, fq ω)₂` (`psiT`).
* `ex_coup` : **the couplings of `T*` exist** for every pair of channels: `χ^k ⊗ spin n/2` times `χ^l ⊗ spin m/2`
  is `χ^(k+l) ⊗ (spin n/2 ⊗ spin m/2)`, `n, m ≤ 2`, the SU(2) coupling refined by `ex_br`, then twisted.
* **`csysT`** : **`T*` as a complex system of couplings** (`CMSys`), so `CMSys.nine_sum` applies (the tables in
  `check_tetrahedral.py`).
-/

open ComplexConjugate MvPolynomial TensorProduct

namespace Corep

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} {X : C → Type*} [∀ x, AddCommGroup (X x)]
  [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)} {W : Type*} [AddCommGroup W] [Module ℂ W] {ω : Cor anti W}
  {R : C → Type*} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]

/-- **Couplings of `χ ⊗ ω`** for a complex character (no antilinear elements): the same maps. -/
def Decomp.ctwist (ha : ∀ g, anti g = false) (χ : G →* ℂ) (D : Decomp ω τ R) :
    Decomp (ω.ctwist ha χ) (fun x => (τ x).ctwist ha χ) R where
  a := D.a
  b := D.b
  ha x r := (comm_ctwist ha χ).mpr (D.ha x r)
  hb x r := (comm_ctwist ha χ).mpr (D.hb x r)
  complete := D.complete
  orth := D.orth

end Corep

namespace TStar

open Corep Su2Corep SpinRestrict OStar Trv

/-! ### Transvectants -/

/-- **A transvectant with a semi-invariant intertwines twisted spins.** -/
theorem comm_trvT {m N : ℕ} {ρ : Cor noT (V m)} {σ : Cor noT (V N)} {α β : Tstar → ℂ}
    (hρ : ∀ g v, ρ.op g v = α g • (res m).op g v) (hσ : ∀ g w, σ.op g w = β g • (res N).op g w)
    (r : ℕ) {f : P} {d : ℕ} (hf : f.IsHomogeneous d) (hfg : ∀ g : Tstar, β g • sub g.1.1 f = α g • f)
    (hN : d + m - 2 * r = N) : Comm ρ σ (trvV r hf m N hN) := fun g v => Subtype.ext (by
  rw [hρ, hσ, map_smul, Submodule.coe_smul, Submodule.coe_smul, trvV_val, res_lin, res_lin, trvV_val]
  have h := trv_sub g.1.1 r f v.1
  rw [su2_det g.1, one_pow, one_smul] at h
  have h2 := congrArg (β g • ·) h
  rw [← trv_smul_f, hfg, trv_smul_f] at h2
  exact h2)

lemma one_op {n : ℕ} (g : Tstar) (v : V n) : (res n).op g v = (1 : ℂ) • (res n).op g v := (one_smul _ _).symm

/-- A linear map is nonzero if one value has a nonzero evaluation. -/
lemma ne_of_eval {m N : ℕ} (b : V m →ₗ[ℂ] V N) (v : V m) (x : Fin 2 → ℂ) (h : eval x (b v).1 ≠ 0) : b ≠ 0 :=
  fun h0 => h (by rw [h0, LinearMap.zero_apply, ZeroMemClass.coe_zero, map_zero])

lemma mono_val (m : ℕ) (k : Fin (m + 1)) : (mono m k).1 = X 0 ^ (m - k) * X 1 ^ (k : ℕ) := rfl

/-- **Every element of `T*` fixes `xy(x⁴ - y⁴)`.** -/
lemma sub_A2T (g : Tstar) : sub g.1.1 pA2 = pA2 := by
  refine tstar_induction (P := fun g => sub g.1.1 pA2 = pA2)
    (by rw [sub_t2, sub_d4_A2, map_neg, sub_d4_A2, neg_neg]) sub_r3_A2
    (by change sub 1 _ = _; rw [sub_one]; rfl) (fun a b ha hb => by rw [sub_mulT, hb, ha])
    (fun a ha => by
      have := sub_inv a one_ne_zero (by rw [ha, one_smul])
      rwa [inv_one, one_smul] at this) g

lemma chi_pow3 (g : Tstar) (k : ℕ) : chi g ^ k = chi g ^ (k % 3) := by
  conv_lhs => rw [← Nat.div_add_mod k 3, pow_add, pow_mul, chi_cube, one_pow, one_mul]

/-! ### Spins `3/2` and `2` -/

lemma comm_F1 : Comm (res 3) (τT .f1) (trvV 3 (fq_hom (ω ^ 2)) 3 1 rfl) :=
  comm_trvT (α := fun _ => 1) (β := fun g => chi g ^ 1) one_op (τT_op .f1) 3 (fq_hom _) (fun g => by
    rw [sub_fq2, smul_smul, ← pow_add, chi_cube, one_smul]) rfl

lemma comm_F2 : Comm (res 3) (τT .f2) (trvV 3 (fq_hom ω) 3 1 rfl) :=
  comm_trvT (α := fun _ => 1) (β := fun g => chi g ^ 2) one_op (τT_op .f2) 3 (fq_hom _) (fun g => by
    rw [chi_apply, smul_smul, ← pow_succ, chi_cube, one_smul]) rfl

lemma comm_E1 : Comm (res 4) (τT .e1) (trvV 4 (fq_hom (ω ^ 2)) 4 0 rfl) :=
  comm_trvT (α := fun _ => 1) (β := fun g => chi g ^ 1) one_op (τT_op .e1) 4 (fq_hom _) (fun g => by
    rw [sub_fq2, smul_smul, ← pow_add, chi_cube, one_smul]) rfl

lemma comm_E2 : Comm (res 4) (τT .e2) (trvV 4 (fq_hom ω) 4 0 rfl) :=
  comm_trvT (α := fun _ => 1) (β := fun g => chi g ^ 2) one_op (τT_op .e2) 4 (fq_hom _) (fun g => by
    rw [chi_apply, smul_smul, ← pow_succ, chi_cube, one_smul]) rfl

lemma comm_T4 : Comm (res 4) (τT .t) (trvV 4 pA2_hom 4 2 rfl) :=
  comm_trvT (α := fun _ => 1) (β := fun g => chi g ^ 0) one_op (τT_op .t) 4 pA2_hom (fun g => by
    rw [sub_A2T, pow_zero]) rfl

lemma F1_ne : trvV 3 (fq_hom (ω ^ 2)) 3 1 rfl ≠ 0 := ne_of_eval _ (mono 3 0) ![1, 1] (by
  rw [trvV_val, mono_val]
  simp only [trv_succ, trv_zero]
  norm_num [fq, q1, q2, pderiv_X])

lemma F2_ne : trvV 3 (fq_hom ω) 3 1 rfl ≠ 0 := ne_of_eval _ (mono 3 0) ![1, 1] (by
  rw [trvV_val, mono_val]
  simp only [trv_succ, trv_zero]
  norm_num [fq, q1, q2, pderiv_X])

lemma E1_ne : trvV 4 (fq_hom (ω ^ 2)) 4 0 rfl ≠ 0 := ne_of_eval _ (mono 4 0) ![1, 1] (by
  rw [trvV_val, mono_val]
  simp only [trv_succ, trv_zero]
  norm_num [fq, q1, q2, pderiv_X])

lemma E2_ne : trvV 4 (fq_hom ω) 4 0 rfl ≠ 0 := ne_of_eval _ (mono 4 0) ![1, 1] (by
  rw [trvV_val, mono_val]
  simp only [trv_succ, trv_zero]
  norm_num [fq, q1, q2, pderiv_X])

lemma T4_ne : trvV 4 pA2_hom 4 2 rfl ≠ 0 := ne_of_eval _ (mono 4 0) ![1, 1] (by
  rw [trvV_val, mono_val]
  simp only [trv_succ, trv_zero]
  norm_num [pA2, pderiv_X])

lemma finrank_XT (x : Ch) : Module.finrank ℂ (XT x) = bN x + 1 := finrank_V _

lemma ex_self (x : Ch) {n : ℕ} (hn : bN x = n) (hp : pw x = 0) : ∃ (k : ℕ) (cls : Fin k → Ch),
    Nonempty (Decomp (res n) τT (fun y => {i : Fin k // cls i = y})) := by
  subst hn
  exact exists_sub (Decomp.self τT x) distinctT LinearMap.id
    (fun g v => by rw [LinearMap.id_apply, LinearMap.id_apply, τT_op, hp, pow_zero, one_smul])
    Function.injective_id

/-- **The spins `0, …, 2` as sums of channels of `T*`.** -/
theorem ex_br (n : ℕ) (hn : n ≤ 4) : ∃ (k : ℕ) (cls : Fin k → Ch),
    Nonempty (Decomp (res n) τT (fun y => {i : Fin k // cls i = y})) := by
  interval_cases n
  · exact ex_self .a rfl rfl
  · exact ex_self .s rfl rfl
  · exact ex_self .t rfl rfl
  · exact ⟨2, ![.f1, .f2], ⟨decompOfA distinctT (by decide)
      (Fin.cases (trvV 3 (fq_hom (ω ^ 2)) 3 1 rfl) (Fin.cases (trvV 3 (fq_hom ω) 3 1 rfl) finZeroElim))
      (Fin.cases comm_F1 (Fin.cases comm_F2 finZeroElim)) (Fin.cases F1_ne (Fin.cases F2_ne finZeroElim))
      (by rw [Fin.sum_univ_two, finrank_XT, finrank_XT, finrank_V]; rfl)⟩⟩
  · exact ⟨3, ![.e1, .e2, .t], ⟨decompOfA distinctT (by decide)
      (Fin.cases (trvV 4 (fq_hom (ω ^ 2)) 4 0 rfl) (Fin.cases (trvV 4 (fq_hom ω) 4 0 rfl)
        (Fin.cases (trvV 4 pA2_hom 4 2 rfl) finZeroElim)))
      (Fin.cases comm_E1 (Fin.cases comm_E2 (Fin.cases comm_T4 finZeroElim)))
      (Fin.cases E1_ne (Fin.cases E2_ne (Fin.cases T4_ne finZeroElim)))
      (by rw [Fin.sum_univ_three, finrank_XT, finrank_XT, finrank_XT, finrank_V]; rfl)⟩⟩

/-! ### Products of spins -/

/-- `g ↦ (g, 1)` into SU(2) with time reversal. -/
noncomputable def δT : Tstar →* Gr := (inclH Tstar).comp incT

lemma chan_le4 {n m : ℕ} (hn : n ≤ 2) (hm : m ≤ 2) (i : Σ N, Lab n m N) : i.1 ≤ 4 := by
  obtain ⟨N, p, hp⟩ := i
  change N ≤ 4
  simp only [chan] at hp
  omega

/-- The branching chosen for each spin `N ≤ 4`. -/
noncomputable def kB (N : ℕ) (h : N ≤ 4) : ℕ := (ex_br N h).choose
noncomputable def clsB (N : ℕ) (h : N ≤ 4) : Fin (kB N h) → Ch := (ex_br N h).choose_spec.choose
noncomputable def brD (N : ℕ) (h : N ≤ 4) : Decomp (res N) τT (fun y => {i : Fin (kB N h) // clsB N h i = y}) :=
  (ex_br N h).choose_spec.choose_spec.some

/-- **`spin n/2 ⊗ spin m/2` for `n, m ≤ 2` as channels of `T*`**: the SU(2) coupling, refined. -/
theorem ex_base {n m : ℕ} (hn : n ≤ 2) (hm : m ≤ 2) : ∃ (k : ℕ) (cls : Fin k → Ch),
    Nonempty (Decomp ((res n).tprod (res m)) τT (fun y => {i : Fin k // cls i = y})) :=
  exists_sub (((LS.pullD δT (fun _ => rfl) (coup n m) :
      Decomp ((res n).tprod (res m)) (fun N => res N) (Lab n m))).refine
      (fun _ _ h r s v => (coup n m).cross Su2Corep.distinct h r s v)
      (fun i => brD i.1 (chan_le4 hn hm i))) distinctT LinearMap.id Comm.id Function.injective_id

/-! ### Twisting -/

/-- `χ ⊗ x`, backwards: the channel `y` with `χ ⊗ y ≅ x`. -/
def shF : Ch → Ch
  | .a => .e2
  | .e1 => .a
  | .e2 => .e1
  | .t => .t
  | .s => .f2
  | .f1 => .s
  | .f2 => .f1

/-- The inverse: `x ↦ χ ⊗ x`. -/
def shB : Ch → Ch
  | .a => .e1
  | .e1 => .e2
  | .e2 => .a
  | .t => .t
  | .s => .f1
  | .f1 => .f2
  | .f2 => .s

noncomputable def shO : Ch ≃ Ch where
  toFun := shF
  invFun := shB
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

/-- The isomorphism `χ ⊗ T → T`: `(v, fq ω)₂`. -/
noncomputable def tT : V 2 →ₗ[ℂ] V 2 := trvV 2 (fq_hom ω) 2 2 rfl

lemma comm_tT : Comm ((res 2).ctwist noT_false chi) (res 2) tT :=
  comm_trvT (α := fun g => chi g) (β := fun _ => 1) (fun _ _ => rfl) one_op 2 (fq_hom _) (fun g => by
    rw [one_smul, chi_apply]) rfl

lemma tT_ne : tT ≠ 0 := ne_of_eval _ (mono 2 2) ![1, 0] (by
  rw [tT, trvV_val, mono_val]
  simp only [trv_succ, trv_zero]
  norm_num [fq, q1, q2, pderiv_X])

noncomputable def psiT : V 2 ≃ₗ[ℂ] V 2 :=
  LinearEquiv.ofBijective tT ((schur (irr_ctwist noT_false chi irr_V2) irr_V2 tT comm_tT).resolve_left tT_ne)

/-- **The isomorphisms `χ ⊗ shO x ≅ x`.** -/
noncomputable def psiS : ∀ x, XT (shO x) ≃ₗ[ℂ] XT x
  | .a => LinearEquiv.refl ℂ (V 0)
  | .e1 => LinearEquiv.refl ℂ (V 0)
  | .e2 => LinearEquiv.refl ℂ (V 0)
  | .t => psiT
  | .s => LinearEquiv.refl ℂ (V 1)
  | .f1 => LinearEquiv.refl ℂ (V 1)
  | .f2 => LinearEquiv.refl ℂ (V 1)

lemma comm_pow {n : ℕ} (a b : ℕ) (h : (a + 1) % 3 = b % 3) :
    Comm ((twk noT_false chi a (res n)).ctwist noT_false chi) (twk noT_false chi b (res n))
      (LinearEquiv.refl ℂ (V n)).toLinearMap := fun g v => by
  rw [LinearEquiv.refl_toLinearMap, LinearMap.id_apply, LinearMap.id_apply, ctwist_op, twk_op, twk_op, smul_smul,
    ← pow_succ', chi_pow3, h, ← chi_pow3]

lemma comm_psiS : ∀ x, Comm ((τT (shO x)).ctwist noT_false chi) (τT x) (psiS x).toLinearMap
  | .a => comm_pow 2 0 rfl
  | .e1 => comm_pow 0 1 rfl
  | .e2 => comm_pow 1 2 rfl
  | .t => comm_tT
  | .s => comm_pow 2 0 rfl
  | .f1 => comm_pow 0 1 rfl
  | .f2 => comm_pow 1 2 rfl

/-- **Couplings of `χ ⊗ ω`** in the channels of `T*`. -/
noncomputable def twD {W : Type*} [AddCommGroup W] [Module ℂ W] {ω : Cor noT W} {R : Ch → Type*}
    [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)] (D : Decomp ω τT R) :
    Decomp (ω.ctwist noT_false chi) τT (fun x => R (shO x)) :=
  (D.ctwist noT_false chi).relabel shO psiS comm_psiS

lemma ex_twk {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] {ω : Cor noT W}
    (h : ∃ (k : ℕ) (cls : Fin k → Ch), Nonempty (Decomp ω τT (fun y => {i : Fin k // cls i = y}))) (j : ℕ) :
    ∃ (k : ℕ) (cls : Fin k → Ch), Nonempty (Decomp (twk noT_false chi j ω) τT (fun y => {i : Fin k // cls i = y})) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    obtain ⟨k, cls, ⟨D⟩⟩ := ih
    let _ : Fintype (Σ x, {i : Fin k // cls i = shO x}) :=
      relabelFintype (R := fun y => {i : Fin k // cls i = y}) shO
    exact exists_sub (twD D) distinctT LinearMap.id Comm.id Function.injective_id

/-! ### The couplings of `T*` -/

lemma bN_le (x : Ch) : bN x ≤ 2 := by cases x <;> decide

/-- **The couplings of `T*` exist** for every pair of channels. -/
theorem ex_coup (x y : Ch) : ∃ (j : ℕ) (cls : Fin j → Ch),
    Nonempty (Decomp ((τT x).tprod (τT y)) τT (fun z => {i : Fin j // cls i = z})) := by
  obtain ⟨k, cls, ⟨D⟩⟩ := ex_twk (ex_base (bN_le x) (bN_le y)) (pw x + pw y)
  exact exists_sub D distinctT LinearMap.id (comm_of_tmul fun g v w => by
    rw [LinearMap.id_apply, LinearMap.id_apply, twk_op, tprod_tmul, τT_op, τT_op, smul_tmul_smul, pow_add])
    Function.injective_id

/-- The labels of the couplings. -/
noncomputable def kC (x y : Ch) : ℕ := (ex_coup x y).choose

noncomputable def clsC (x y : Ch) : Fin (kC x y) → Ch := (ex_coup x y).choose_spec.choose

/-- The labels `x, y → z`. -/
abbrev LT (x y z : Ch) := {i : Fin (kC x y) // clsC x y i = z}

/-- **The couplings of `T*`.** -/
noncomputable def coupT (x y : Ch) : Decomp ((τT x).tprod (τT y)) τT (LT x y) :=
  (ex_coup x y).choose_spec.choose_spec.some

/-- **`T*` as a complex system of couplings** (no time reversal; multiplicity allowed by the type). -/
noncomputable def csysT : CMSys τT LT := CMSys.ofLin noT_false distinctT coupT

end TStar
