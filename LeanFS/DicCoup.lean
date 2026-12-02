import LeanFS.DicCh
import LeanFS.ProdRes
import LeanFS.NineMult
import LeanFS.ElectronsExist
import LeanFS.Vacuum

/-!
# The dihedral double groups `D_n*`, `n` even: branching and couplings (stage 173, K3b)

* `ex_br` : **the branching of every channel of the linear molecule to `D_n*`**: with `r = m mod 2n` (`m` the weight
  of `E_m`), `E_m ≅ E_r` for `0 < r < n` (the identity), `E_m ≅ E_{2n-r}` for `n < r < 2n` (`ψ`), `E_m = B₁ + B₂` for
  `r = n` and `E_m = A₁ + A₂` for `r = 0` (`splitP`); `0^±` stay `A₁`, `A₂`.
* `ex_pair` : a sum of two channels has couplings.
* `ex_coup` : **the couplings of `D_n*` exist** for every pair of channels: `A`, `E` through the couplings of the linear
  molecule restricted and branched (`Decomp.branch`), `B` inside `E_n`.
* **`msysD`** : **`D_n*` as a system of couplings** (`MSys`, `D = ℝ`), so `MSys.nine_sum` and the 6-Γ of `NineMult`
  apply
  (the tables in `check_dihedral.py`).
-/

open ComplexConjugate TensorProduct

namespace LinMol

open Corep Su2Corep

namespace Dic

variable (p : ℕ)

noncomputable instance instFinD : ∀ x : ChD p, FiniteDimensional ℂ (XD p x)
  | .zp => inferInstanceAs (FiniteDimensional ℂ ℂ)
  | .zm => inferInstanceAs (FiniteDimensional ℂ ℂ)
  | .e _ => inferInstanceAs (FiniteDimensional ℂ (Fin 2 → ℂ))
  | .b s => inferInstanceAs (FiniteDimensional ℂ (lineB s))

/-! ### Powers modulo `2n` -/

lemma ζ_N : ζ p ^ (4 * p + 4) = 1 := (ζ_prim p).pow_eq_one

lemma pow_mod_N {M : Type*} [Monoid M] {x : M} (hx : x ^ (4 * p + 4) = 1) (m : ℕ) :
    x ^ m = x ^ (m % (4 * p + 4)) := by
  conv_lhs => rw [← Nat.div_add_mod m (4 * p + 4), pow_add, pow_mul, hx, one_pow, one_mul]

lemma neg_N : (-1 : ℂ) ^ (4 * p + 4) = 1 := by rw [show 4 * p + 4 = 2 * (2 * p + 2) by ring, pow_mul]; norm_num

lemma conj_N : conj (ζ p) ^ (4 * p + 4) = 1 := by rw [← map_pow, ζ_N, map_one]

/-- `conj ζ ^ r = ζ ^ (2n - r)`. -/
lemma conj_pow (r : ℕ) (hr : r ≤ 4 * p + 4) : conj (ζ p) ^ r = ζ p ^ (4 * p + 4 - r) := by
  have h := zz_conj (2 * p + 1)
  have hz : ζ p ≠ 0 := Complex.exp_ne_zero _
  have hc : conj (ζ p) = (ζ p)⁻¹ := eq_inv_of_mul_eq_one_right h
  rw [hc, inv_pow, eq_comm, ← mul_eq_one_iff_eq_inv₀ (pow_ne_zero _ hz), ← pow_add, Nat.sub_add_cancel hr, ζ_N]

lemma neg_sub (r : ℕ) (hr : r ≤ 4 * p + 4) : (-1 : ℂ) ^ (4 * p + 4 - r) = (-1) ^ r := by
  have h : (-1 : ℂ) ^ (4 * p + 4 - r) * (-1) ^ r = 1 := by rw [← pow_add, Nat.sub_add_cancel hr, neg_N]
  calc (-1 : ℂ) ^ (4 * p + 4 - r) = (-1) ^ (4 * p + 4 - r) * ((-1) ^ r * (-1) ^ r) := by
        rw [← mul_pow]; norm_num
    _ = (-1) ^ r := by rw [← mul_assoc, h, one_mul]

/-! ### Sums of two channels -/

lemma sumCor_op {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    (ρ : Cor (antiT (G₀ := dic p)) E) (σ : Cor (antiT (G₀ := dic p)) F) (g : dic p × Multiplicative (ZMod 4))
    (x : E × F) : (sumCor ρ σ).op g x = (ρ.op g x.1, σ.op g x.2) := rfl

lemma ex_self (c : ChD p) : ∃ (k : ℕ) (cls : Fin k → ChD p),
    Nonempty (Decomp (τD p c) (τD p) (fun y => {j : Fin k // cls j = y})) :=
  exists_sub (Decomp.self (τD p) c) (distinctD p) LinearMap.id Comm.id Function.injective_id

/-- **A sum of two channels has couplings.** -/
lemma ex_pair (c₁ c₂ : ChD p) : ∃ (k : ℕ) (cls : Fin k → ChD p),
    Nonempty (Decomp (sumCor (τD p c₁) (τD p c₂)) (τD p) (fun y => {j : Fin k // cls j = y})) :=
  exists_sub ((Decomp.self (τD p) c₁).sum2 (Decomp.self (τD p) c₂) (LinearMap.inl ℂ _ _) (LinearMap.inr ℂ _ _)
    (LinearMap.fst ℂ _ _) (LinearMap.snd ℂ _ _) (fun g v => by rw [sumCor_op]; exact Prod.ext rfl (map_zero _).symm)
    (fun g v => by rw [sumCor_op]; exact Prod.ext (map_zero _).symm rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun v => by simp) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    (distinctD p) LinearMap.id
    Comm.id Function.injective_id

/-- A corepresentation with an injective intertwiner into one with couplings has couplings. -/
lemma ex_of_inj {E W : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] [AddCommGroup W] [Module ℂ W]
    {ρ : Cor (antiT (G₀ := dic p)) E} {ω : Cor (antiT (G₀ := dic p)) W}
    (hW : ∃ (k : ℕ) (cls : Fin k → ChD p), Nonempty (Decomp ω (τD p) (fun y => {j : Fin k // cls j = y})))
    (f : E →ₗ[ℂ] W) (hf : Comm ρ ω f) (hi : Function.Injective f) :
    ∃ (k : ℕ) (cls : Fin k → ChD p), Nonempty (Decomp ρ (τD p) (fun y => {j : Fin k // cls j = y})) := by
  obtain ⟨k, cls, ⟨D⟩⟩ := hW
  exact exists_sub D (distinctD p) f hf hi

/-! ### The branching of the linear molecule -/

/-- The coordinates along `(1, 1)` and `(i, -i)`. -/
noncomputable def c0 : (Fin 2 → ℂ) →ₗ[ℂ] ℂ where
  toFun v := (v 0 + v 1) / 2
  map_add' v w := by simp; ring
  map_smul' c v := by simp; ring

noncomputable def c1 : (Fin 2 → ℂ) →ₗ[ℂ] ℂ where
  toFun v := (v 0 - v 1) * (-Complex.I / 2)
  map_add' v w := by simp; ring
  map_smul' c v := by simp; ring

lemma c0_apply (v : Fin 2 → ℂ) : c0 v = (v 0 + v 1) / 2 := rfl
lemma c1_apply (v : Fin 2 → ℂ) : c1 v = (v 0 - v 1) * (-Complex.I / 2) := rfl

lemma c01_inj {v w : Fin 2 → ℂ} (h0 : c0 v = c0 w) (h1 : c1 v = c1 w) : v = w := by
  rw [c0_apply, c0_apply] at h0
  rw [c1_apply, c1_apply] at h1
  have hI : (-Complex.I / 2) ≠ 0 := by simp
  have h1' := mul_right_cancel₀ hI h1
  funext i
  fin_cases i
  · show v 0 = w 0
    linear_combination h0 + h1' / 2
  · show v 1 = w 1
    linear_combination h0 - h1' / 2

/-- `a ↦ a vB`, onto the line of `B`. -/
noncomputable def mkBL (s : Bool) : ℂ →ₗ[ℂ] lineB s where
  toFun := mkB s
  map_add' a b := Subtype.ext (by simp [mkB, add_smul])
  map_smul' c a := Subtype.ext (by simp [mkB, smul_smul])

lemma mkBL_apply (s : Bool) (a : ℂ) : mkBL s a = mkB s a := rfl

/-- `(v₀, v₁) ↦ (v₁, (-1)^r v₀)`. -/
noncomputable def psi (r : ℕ) : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun v := ![v 1, (-1) ^ r * v 0]
  map_add' v w := by funext i; fin_cases i <;> simp; ring
  map_smul' c v := by funext i; fin_cases i <;> simp; ring

lemma psi_apply (r : ℕ) (v : Fin 2 → ℂ) : psi r v = ![v 1, (-1) ^ r * v 0] := rfl

lemma psi_inj (r : ℕ) : Function.Injective (psi r) := fun v w h => by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [psi_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  funext i
  fin_cases i
  · exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) h1
  · exact h0

lemma zp_T (z : ℂ) : (τD p .zp).op (tD p) z = conj z := rfl
lemma zm_T (z : ℂ) : (τD p .zm).op (tD p) z = conj z := op_zm_T z

lemma prod_ap {E F G : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F] [AddCommGroup G]
    [Module ℂ G] (f : E →ₗ[ℂ] F) (g : E →ₗ[ℂ] G) (v : E) : (LinearMap.prod f g) v = (f v, g v) := rfl

/-- The operations of a restricted `E_m` through `r = m mod 2n`. -/
lemma e_ops (k r : ℕ) (hr : (k + 1) % (4 * p + 4) = r) (v : Fin 2 → ℂ) :
    (res p (.e k)).op (gr p, 1) v = ![ζ p ^ r * v 0, conj (ζ p) ^ r * v 1] ∧
      (res p (.e k)).op (gf p, 1) v = ![(-1) ^ r * v 1, v 0] ∧
      (res p (.e k)).op (tD p) v = ![(-1) ^ r * conj (v 1), conj (v 0)] := by
  rw [res_r, res_f, res_T, pow_mod_N p (ζ_N p), pow_mod_N p (conj_N p), pow_mod_N p (neg_N p), hr]
  exact ⟨rfl, rfl, rfl⟩

lemma neg_n : (-1 : ℂ) ^ (2 * p + 2) = 1 := by rw [show 2 * p + 2 = 2 * (p + 1) by ring, pow_mul]; norm_num

/-- **The branching of `E_m` to `D_n*`.** -/
theorem ex_br_e (k : ℕ) : ∃ (j : ℕ) (cls : Fin j → ChD p),
    Nonempty (Decomp (res p (.e k)) (τD p) (fun y => {i : Fin j // cls i = y})) := by
  set r := (k + 1) % (4 * p + 4) with hr
  have hrN : r < 4 * p + 4 := Nat.mod_lt _ (by omega)
  have ops := e_ops p k r hr.symm
  rcases Nat.lt_trichotomy r (2 * p + 2) with hlt | heq | hgt
  · rcases Nat.eq_zero_or_pos r with h0 | hpos
    · -- `r = 0`: `A₁ + A₂`
      refine ex_of_inj p (ex_pair p .zp .zm) (LinearMap.prod c0 c1)
        (comm_gen (fun v => ?_) (fun v => ?_) (fun v => ?_))
        (fun v w h => c01_inj (congrArg Prod.fst h) (congrArg Prod.snd h))
      · rw [(ops v).1, h0, LinearMap.prod_apply, LinearMap.prod_apply, sumCor_op, zp_r, zm_r]
        simp [c0_apply, c1_apply]
      · rw [(ops v).2.1, h0, LinearMap.prod_apply, LinearMap.prod_apply, sumCor_op, zp_f, zm_f]
        refine Prod.ext ?_ ?_ <;> simp [c0_apply, c1_apply] <;> ring
      · rw [(ops v).2.2, h0, LinearMap.prod_apply, LinearMap.prod_apply, sumCor_op, zp_T, zm_T]
        refine Prod.ext ?_ ?_ <;> simp [c0_apply, c1_apply, map_ofNat] <;> ring
    · -- `0 < r < n`: `E_r`, the identity
      have e0 : ((⟨r - 1, by omega⟩ : Fin (2 * p + 1)) : ℕ) + 1 = r := Nat.sub_add_cancel hpos
      refine ex_of_inj p (ex_self p (.e ⟨r - 1, by omega⟩)) LinearMap.id
        (comm_gen (fun v => ?_) (fun v => ?_) (fun v => ?_)) Function.injective_id
      · rw [(ops v).1, LinearMap.id_apply, LinearMap.id_apply, τD_r, e0]
      · rw [(ops v).2.1, LinearMap.id_apply, LinearMap.id_apply, τD_f, e0]
      · rw [(ops v).2.2, LinearMap.id_apply, LinearMap.id_apply, τD_T, e0]
  · -- `r = n`: `B₁ + B₂`
    refine ex_of_inj p (ex_pair p (.b false) (.b true))
      (LinearMap.prod ((mkBL false).comp c0) ((mkBL true).comp c1))
      (comm_gen (fun v => ?_) (fun v => ?_) (fun v => ?_)) (fun v w h => c01_inj (mkB_inj false
        (congrArg Prod.fst h)) (mkB_inj true (congrArg Prod.snd h)))
    · rw [(ops v).1, heq, ζ_pow, ζ_pow', prod_ap, prod_ap, sumCor_op]
      refine Prod.ext ?_ ?_
      · exact (congrArg (mkB false) (by simp [c0_apply]; ring)).trans (B_opr p false (c0 v)).symm
      · exact (congrArg (mkB true) (by simp [c1_apply]; ring)).trans (B_opr p true (c1 v)).symm
    · rw [(ops v).2.1, heq, neg_n, prod_ap, prod_ap, sumCor_op]
      refine Prod.ext ?_ ?_
      · exact (congrArg (mkB false) (by simp [c0_apply, sB]; ring)).trans (B_opf p false (c0 v)).symm
      · exact (congrArg (mkB true) (by simp [c1_apply, sB]; ring)).trans (B_opf p true (c1 v)).symm
    · rw [(ops v).2.2, heq, neg_n, prod_ap, prod_ap, sumCor_op]
      refine Prod.ext ?_ ?_
      · exact (congrArg (mkB false) (by simp [c0_apply, map_ofNat]; ring)).trans (B_opT p false (c0 v)).symm
      · exact (congrArg (mkB true) (by simp [c1_apply, map_ofNat]; ring)).trans (B_opT p true (c1 v)).symm
  · -- `n < r < 2n`: `E_{2n-r}` through `ψ`
    have hle : r ≤ 4 * p + 4 := hrN.le
    have e1 : 4 * p + 4 - r - 1 + 1 = 4 * p + 4 - r := by omega
    have e2 : conj (ζ p) ^ (4 * p + 4 - r) = ζ p ^ r := by
      rw [conj_pow p _ (by omega), Nat.sub_sub_self hle]
    have e3 := conj_pow p r hle
    have e4 := neg_sub p r hle
    have e5 : (-1 : ℂ) ^ r * (-1) ^ r = 1 := by rw [← mul_pow]; norm_num
    refine ex_of_inj p (ex_self p (.e ⟨4 * p + 4 - r - 1, by omega⟩)) (psi r)
      (comm_gen (fun v => ?_) (fun v => ?_) (fun v => ?_)) (psi_inj r)
    · rw [(ops v).1, τD_r, psi_apply, psi_apply]
      simp only [e1, e2, e3]
      funext i
      fin_cases i <;> simp
      ring
    · rw [(ops v).2.1, τD_f, psi_apply, psi_apply]
      simp only [e1, e4]
      funext i
      fin_cases i <;> simp
      · linear_combination -(v 0) * e5
      · linear_combination (v 1) * e5
    · rw [(ops v).2.2, τD_T, psi_apply, psi_apply]
      simp only [e1, e4]
      funext i
      fin_cases i <;> simp
      · linear_combination -(conj (v 0)) * e5
      · linear_combination (conj (v 1)) * e5

/-- **The branching of every channel of the linear molecule to `D_n*`.** -/
theorem ex_br : ∀ z : Ch, ∃ (j : ℕ) (cls : Fin j → ChD p),
    Nonempty (Decomp (res p z) (τD p) (fun y => {i : Fin j // cls i = y}))
  | .zp => ex_of_inj p (ex_self p .zp) LinearMap.id Comm.id Function.injective_id
  | .zm => ex_of_inj p (ex_self p .zm) LinearMap.id Comm.id Function.injective_id
  | .e k => ex_br_e p k

/-- Two restricted channels of the linear molecule: the couplings restricted, then branched. -/
theorem ex_res2 (a b : Ch) : ∃ (j : ℕ) (cls : Fin j → ChD p),
    Nonempty (Decomp ((res p a).tprod (res p b)) (τD p) (fun y => {i : Fin j // cls i = y})) := by
  choose j cls D using ex_br p
  have Dbr := (coup a b).branch (incD p) (fun _ => rfl) distinct fun i => (D i.1).some
  exact exists_sub Dbr (distinctD p) LinearMap.id
    (comm_of_tmul fun g v w => by
      rw [LinearMap.id_apply, LinearMap.id_apply]; exact (tprod_tmul (τ a) (τ b) (incD p g) v w).symm)
    Function.injective_id

/-! ### The couplings of `D_n*` -/

/-- The channel of the linear molecule that contains a channel of `D_n*`. -/
def lift : ChD p → Ch
  | .zp => .zp
  | .zm => .zm
  | .e k => .e k
  | .b _ => .e (2 * p + 1)

/-- The inclusion into it. -/
noncomputable def ιD : ∀ x : ChD p, XD p x →ₗ[ℂ] X (lift p x)
  | .zp => LinearMap.id
  | .zm => LinearMap.id
  | .e _ => LinearMap.id
  | .b s => (lineB s).subtype

lemma comm_ιD : ∀ x : ChD p, Comm (τD p x) (res p (lift p x)) (ιD p x)
  | .zp => Comm.id
  | .zm => Comm.id
  | .e _ => Comm.id
  | .b _ => fun _ _ => rfl

lemma inj_ιD : ∀ x : ChD p, Function.Injective (ιD p x)
  | .zp => Function.injective_id
  | .zm => Function.injective_id
  | .e _ => Function.injective_id
  | .b _ => Subtype.val_injective

/-- **The couplings of `D_n*` exist** for every pair of channels. -/
theorem ex_coup (x y : ChD p) : ∃ (j : ℕ) (cls : Fin j → ChD p),
    Nonempty (Decomp ((τD p x).tprod (τD p y)) (τD p) (fun z => {i : Fin j // cls i = z})) :=
  ex_of_inj p (ex_res2 p (lift p x) (lift p y)) (TensorProduct.map (ιD p x) (ιD p y))
    (comm_map (comm_ιD p x) (comm_ιD p y)) (TensorProduct.map_injective_of_flat_flat _ _ (inj_ιD p x) (inj_ιD p y))

/-- The labels of the couplings. -/
noncomputable def kC (x y : ChD p) : ℕ := (ex_coup p x y).choose

noncomputable def clsC (x y : ChD p) : Fin (kC p x y) → ChD p := (ex_coup p x y).choose_spec.choose

/-- The labels `x, y → z`. -/
abbrev LD (x y z : ChD p) := {i : Fin (kC p x y) // clsC p x y i = z}

/-- **The couplings of `D_n*`.** -/
noncomputable def coupD (x y : ChD p) : Decomp ((τD p x).tprod (τD p y)) (τD p) (LD p x y) :=
  (ex_coup p x y).choose_spec.choose_spec.some

/-- **`D_n*` as a system of couplings** with `D = ℝ` (multiplicity allowed by the type, absent in fact). -/
noncomputable def msysD : MSys (τD p) (LD p) where
  distinct := distinctD p
  real := fun {x} {_} hf => endo_realD p x hf
  coup := coupD p

end Dic

end LinMol
