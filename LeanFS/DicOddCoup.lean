import LeanFS.DicOdd
import LeanFS.DicCoup

/-!
# The dihedral double groups `D_n*`, `n` odd, without time reversal: branching and couplings (stage 176b)

* `ex_br` : **the branching of every channel of the linear molecule to `D_n*`**, `n = 2p + 1`: with `r = m mod 2n`,
  `E_m ≅ E_r` for `0 < r < n`, `E_m ≅ E_{2n-r}` for `n < r < 2n` (`Dic.psi`), `E_m = B₁ + B₂` for `r = n` (the
  coordinates `(v₀ ± i v₁)/2`) and `E_m = A₁ + A₂` for `r = 0`.
* `ex_coup` : **the couplings of `D_n*` exist** for every pair of channels.
* **`csysO`** : **`D_n*`, `n` odd, as a complex system of couplings** (`CMSys`), so `CMSys.nine_sum` applies (the
  tables in `check_dihedral_odd.py`).
-/

open ComplexConjugate TensorProduct

namespace LinMol

open Corep Su2Corep

namespace DicO

variable (p : ℕ)

/-! ### Powers modulo `2n` -/

lemma ζ_N : ζ p ^ (4 * p + 2) = 1 := (ζ_prim p).pow_eq_one

lemma pow_mod_N {M : Type*} [Monoid M] {x : M} (hx : x ^ (4 * p + 2) = 1) (m : ℕ) :
    x ^ m = x ^ (m % (4 * p + 2)) := by
  conv_lhs => rw [← Nat.div_add_mod m (4 * p + 2), pow_add, pow_mul, hx, one_pow, one_mul]

lemma neg_N : (-1 : ℂ) ^ (4 * p + 2) = 1 := by rw [show 4 * p + 2 = 2 * (2 * p + 1) by ring, pow_mul]; norm_num

lemma conj_N : conj (ζ p) ^ (4 * p + 2) = 1 := by rw [← map_pow, ζ_N, map_one]

/-- `conj ζ ^ r = ζ ^ (2n - r)`. -/
lemma conj_pow (r : ℕ) (hr : r ≤ 4 * p + 2) : conj (ζ p) ^ r = ζ p ^ (4 * p + 2 - r) := by
  have h := zz_conj (2 * p)
  have hz : ζ p ≠ 0 := Complex.exp_ne_zero _
  have hc : conj (ζ p) = (ζ p)⁻¹ := eq_inv_of_mul_eq_one_right h
  rw [hc, inv_pow, eq_comm, ← mul_eq_one_iff_eq_inv₀ (pow_ne_zero _ hz), ← pow_add, Nat.sub_add_cancel hr, ζ_N]

lemma neg_sub (r : ℕ) (hr : r ≤ 4 * p + 2) : (-1 : ℂ) ^ (4 * p + 2 - r) = (-1) ^ r := by
  have h : (-1 : ℂ) ^ (4 * p + 2 - r) * (-1) ^ r = 1 := by rw [← pow_add, Nat.sub_add_cancel hr, neg_N]
  calc (-1 : ℂ) ^ (4 * p + 2 - r) = (-1) ^ (4 * p + 2 - r) * ((-1) ^ r * (-1) ^ r) := by
        rw [← mul_pow]; norm_num
    _ = (-1) ^ r := by rw [← mul_assoc, h, one_mul]

/-! ### Sums of two channels -/

lemma sumCor_op {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    (ρ : Cor (noT p) E) (σ : Cor (noT p) F) (g : dico p) (x : E × F) :
    (sumCor ρ σ).op g x = (ρ.op g x.1, σ.op g x.2) := rfl

lemma ex_self (c : ChO p) : ∃ (k : ℕ) (cls : Fin k → ChO p),
    Nonempty (Decomp (τO p c) (τO p) (fun y => {j : Fin k // cls j = y})) :=
  exists_sub (Decomp.self (τO p) c) (distinctO p) LinearMap.id Comm.id Function.injective_id

/-- **A sum of two channels has couplings.** -/
lemma ex_pair (c₁ c₂ : ChO p) : ∃ (k : ℕ) (cls : Fin k → ChO p),
    Nonempty (Decomp (sumCor (τO p c₁) (τO p c₂)) (τO p) (fun y => {j : Fin k // cls j = y})) :=
  exists_sub ((Decomp.self (τO p) c₁).sum2 (Decomp.self (τO p) c₂) (LinearMap.inl ℂ _ _) (LinearMap.inr ℂ _ _)
    (LinearMap.fst ℂ _ _) (LinearMap.snd ℂ _ _) (fun g v => by rw [sumCor_op]; exact Prod.ext rfl (map_zero _).symm)
    (fun g v => by rw [sumCor_op]; exact Prod.ext (map_zero _).symm rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun v => by simp) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    (distinctO p) LinearMap.id
    Comm.id Function.injective_id

/-- A representation with an injective intertwiner into one with couplings has couplings. -/
lemma ex_of_inj {E W : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] [AddCommGroup W] [Module ℂ W]
    {ρ : Cor (noT p) E} {ω : Cor (noT p) W}
    (hW : ∃ (k : ℕ) (cls : Fin k → ChO p), Nonempty (Decomp ω (τO p) (fun y => {j : Fin k // cls j = y})))
    (f : E →ₗ[ℂ] W) (hf : Comm ρ ω f) (hi : Function.Injective f) :
    ∃ (k : ℕ) (cls : Fin k → ChO p), Nonempty (Decomp ρ (τO p) (fun y => {j : Fin k // cls j = y})) := by
  obtain ⟨k, cls, ⟨D⟩⟩ := hW
  exact exists_sub D (distinctO p) f hf hi

/-! ### The branching of the linear molecule -/

/-- The coordinates along `(1, -i)` and `(1, i)`. -/
noncomputable def d0 : (Fin 2 → ℂ) →ₗ[ℂ] ℂ where
  toFun v := (v 0 + Complex.I * v 1) / 2
  map_add' v w := by simp; ring
  map_smul' c v := by simp; ring

noncomputable def d1 : (Fin 2 → ℂ) →ₗ[ℂ] ℂ where
  toFun v := (v 0 - Complex.I * v 1) / 2
  map_add' v w := by simp; ring
  map_smul' c v := by simp; ring

lemma d0_apply (v : Fin 2 → ℂ) : d0 v = (v 0 + Complex.I * v 1) / 2 := rfl
lemma d1_apply (v : Fin 2 → ℂ) : d1 v = (v 0 - Complex.I * v 1) / 2 := rfl

lemma d01_inj {v w : Fin 2 → ℂ} (h0 : d0 v = d0 w) (h1 : d1 v = d1 w) : v = w := by
  rw [d0_apply, d0_apply] at h0
  rw [d1_apply, d1_apply] at h1
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have h2 : Complex.I * v 1 = Complex.I * w 1 := by linear_combination h0 - h1
  funext i
  fin_cases i
  · show v 0 = w 0
    linear_combination h0 + h1
  · exact mul_left_cancel₀ hI h2

/-- `a ↦ a vB`, onto the line of `B`. -/
noncomputable def mkBL (s : Bool) : ℂ →ₗ[ℂ] lineB s where
  toFun := mkB s
  map_add' a b := Subtype.ext (by simp [mkB, add_smul])
  map_smul' c a := Subtype.ext (by simp [mkB, smul_smul])

/-- The operations of a restricted `E_m` through `r = m mod 2n`. -/
lemma e_ops (k r : ℕ) (hr : (k + 1) % (4 * p + 2) = r) (v : Fin 2 → ℂ) :
    (res p (.e k)).op (gr p) v = ![ζ p ^ r * v 0, conj (ζ p) ^ r * v 1] ∧
      (res p (.e k)).op (gf p) v = ![(-1) ^ r * v 1, v 0] := by
  rw [res_r, res_f, pow_mod_N p (ζ_N p), pow_mod_N p (conj_N p), pow_mod_N p (neg_N p), hr]
  exact ⟨rfl, rfl⟩

/-- **The branching of `E_m` to `D_n*`.** -/
theorem ex_br_e (k : ℕ) : ∃ (j : ℕ) (cls : Fin j → ChO p),
    Nonempty (Decomp (res p (.e k)) (τO p) (fun y => {i : Fin j // cls i = y})) := by
  set r := (k + 1) % (4 * p + 2) with hr
  have hrN : r < 4 * p + 2 := Nat.mod_lt _ (by omega)
  have ops := e_ops p k r hr.symm
  rcases Nat.lt_trichotomy r (2 * p + 1) with hlt | heq | hgt
  · rcases Nat.eq_zero_or_pos r with h0 | hpos
    · -- `r = 0`: `A₁ + A₂`
      refine ex_of_inj p (ex_pair p .zp .zm) (LinearMap.prod Dic.c0 Dic.c1)
        (comm_genO (fun v => ?_) (fun v => ?_))
        (fun v w h => Dic.c01_inj (congrArg Prod.fst h) (congrArg Prod.snd h))
      · rw [(ops v).1, h0, LinearMap.prod_apply, LinearMap.prod_apply, sumCor_op, zp_r, zm_r]
        simp [Dic.c0_apply, Dic.c1_apply]
      · rw [(ops v).2, h0, LinearMap.prod_apply, LinearMap.prod_apply, sumCor_op, zp_f, zm_f]
        refine Prod.ext ?_ ?_ <;> simp [Dic.c0_apply, Dic.c1_apply] <;> ring
    · -- `0 < r < n`: `E_r`, the identity
      have e0 : ((⟨r - 1, by omega⟩ : Fin (2 * p)) : ℕ) + 1 = r := Nat.sub_add_cancel hpos
      refine ex_of_inj p (ex_self p (.e ⟨r - 1, by omega⟩)) LinearMap.id
        (comm_genO (fun v => ?_) (fun v => ?_)) Function.injective_id
      · rw [(ops v).1, LinearMap.id_apply, LinearMap.id_apply, τO_r, e0]
      · rw [(ops v).2, LinearMap.id_apply, LinearMap.id_apply, τO_f, e0]
  · -- `r = n`: `B₁ + B₂`
    refine ex_of_inj p (ex_pair p (.b false) (.b true))
      (LinearMap.prod ((mkBL false).comp d0) ((mkBL true).comp d1))
      (comm_genO (fun v => ?_) (fun v => ?_)) (fun v w h => d01_inj (mkB_inj false
        (congrArg Prod.fst h)) (mkB_inj true (congrArg Prod.snd h)))
    · rw [(ops v).1, heq, ζ_pow, ζ_pow', Dic.prod_ap, Dic.prod_ap, sumCor_op]
      refine Prod.ext ?_ ?_
      · exact (congrArg (mkB false) (by simp [d0_apply]; ring)).trans (B_opr p false (d0 v)).symm
      · exact (congrArg (mkB true) (by simp [d1_apply]; ring)).trans (B_opr p true (d1 v)).symm
    · rw [(ops v).2, heq, neg_odd, Dic.prod_ap, Dic.prod_ap, sumCor_op]
      refine Prod.ext ?_ ?_
      · exact (congrArg (mkB false) (by simp [d0_apply, sB]; ring_nf; simp [Complex.I_sq]; ring)).trans
          (B_opf p false (d0 v)).symm
      · exact (congrArg (mkB true) (by simp [d1_apply, sB]; ring_nf; simp [Complex.I_sq]; ring)).trans
          (B_opf p true (d1 v)).symm
  · -- `n < r < 2n`: `E_{2n-r}` through `ψ`
    have hle : r ≤ 4 * p + 2 := hrN.le
    have e1 : 4 * p + 2 - r - 1 + 1 = 4 * p + 2 - r := by omega
    have e2 : conj (ζ p) ^ (4 * p + 2 - r) = ζ p ^ r := by
      rw [conj_pow p _ (by omega), Nat.sub_sub_self hle]
    have e3 := conj_pow p r hle
    have e4 := neg_sub p r hle
    have e5 : (-1 : ℂ) ^ r * (-1) ^ r = 1 := by rw [← mul_pow]; norm_num
    refine ex_of_inj p (ex_self p (.e ⟨4 * p + 2 - r - 1, by omega⟩)) (Dic.psi r)
      (comm_genO (fun v => ?_) (fun v => ?_)) (Dic.psi_inj r)
    · rw [(ops v).1, τO_r, Dic.psi_apply, Dic.psi_apply]
      simp only [e1, e2, e3]
      funext i
      fin_cases i <;> simp
      ring
    · rw [(ops v).2, τO_f, Dic.psi_apply, Dic.psi_apply]
      simp only [e1, e4]
      funext i
      fin_cases i <;> simp
      · linear_combination -(v 0) * e5
      · linear_combination (v 1) * e5

/-- **The branching of every channel of the linear molecule to `D_n*`.** -/
theorem ex_br : ∀ z : Ch, ∃ (j : ℕ) (cls : Fin j → ChO p),
    Nonempty (Decomp (res p z) (τO p) (fun y => {i : Fin j // cls i = y}))
  | .zp => ex_of_inj p (ex_self p .zp) LinearMap.id Comm.id Function.injective_id
  | .zm => ex_of_inj p (ex_self p .zm) LinearMap.id Comm.id Function.injective_id
  | .e k => ex_br_e p k

/-- Two restricted channels of the linear molecule: the couplings restricted, then branched. -/
theorem ex_res2 (a b : Ch) : ∃ (j : ℕ) (cls : Fin j → ChO p),
    Nonempty (Decomp ((res p a).tprod (res p b)) (τO p) (fun y => {i : Fin j // cls i = y})) := by
  choose j cls D using ex_br p
  have Dbr := (coup a b).branch (incO p) (fun _ => rfl) distinct fun i => (D i.1).some
  exact exists_sub Dbr (distinctO p) LinearMap.id
    (comm_of_tmul fun g v w => by
      rw [LinearMap.id_apply, LinearMap.id_apply]; exact (tprod_tmul (τ a) (τ b) (incO p g) v w).symm)
    Function.injective_id

/-! ### The couplings of `D_n*` -/

/-- The channel of the linear molecule that contains a channel of `D_n*`. -/
def lift : ChO p → Ch
  | .zp => .zp
  | .zm => .zm
  | .e k => .e k
  | .b _ => .e (2 * p)

/-- The inclusion into it. -/
noncomputable def ιO : ∀ x : ChO p, XO p x →ₗ[ℂ] X (lift p x)
  | .zp => LinearMap.id
  | .zm => LinearMap.id
  | .e _ => LinearMap.id
  | .b s => (lineB s).subtype

lemma comm_ιO : ∀ x : ChO p, Comm (τO p x) (res p (lift p x)) (ιO p x)
  | .zp => Comm.id
  | .zm => Comm.id
  | .e _ => Comm.id
  | .b _ => fun _ _ => rfl

lemma inj_ιO : ∀ x : ChO p, Function.Injective (ιO p x)
  | .zp => Function.injective_id
  | .zm => Function.injective_id
  | .e _ => Function.injective_id
  | .b _ => Subtype.val_injective

/-- **The couplings of `D_n*` exist** for every pair of channels. -/
theorem ex_coup (x y : ChO p) : ∃ (j : ℕ) (cls : Fin j → ChO p),
    Nonempty (Decomp ((τO p x).tprod (τO p y)) (τO p) (fun z => {i : Fin j // cls i = z})) :=
  ex_of_inj p (ex_res2 p (lift p x) (lift p y)) (TensorProduct.map (ιO p x) (ιO p y))
    (comm_map (comm_ιO p x) (comm_ιO p y)) (TensorProduct.map_injective_of_flat_flat _ _ (inj_ιO p x) (inj_ιO p y))

/-- The labels of the couplings. -/
noncomputable def kC (x y : ChO p) : ℕ := (ex_coup p x y).choose

noncomputable def clsC (x y : ChO p) : Fin (kC p x y) → ChO p := (ex_coup p x y).choose_spec.choose

/-- The labels `x, y → z`. -/
abbrev LO (x y z : ChO p) := {i : Fin (kC p x y) // clsC p x y i = z}

/-- **The couplings of `D_n*`, `n` odd.** -/
noncomputable def coupO (x y : ChO p) : Decomp ((τO p x).tprod (τO p y)) (τO p) (LO p x y) :=
  (ex_coup p x y).choose_spec.choose_spec.some

/-- **`D_n*`, `n` odd, as a complex system of couplings** (no time reversal; multiplicity allowed by the type). -/
noncomputable def csysO : CMSys (τO p) (LO p) := CMSys.ofLin (fun _ => rfl) (distinctO p) (coupO p)

end DicO

end LinMol
