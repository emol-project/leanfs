import LeanFS.G2Sym3Data

/-!
# `Sym³V₇ = 7 ⊕ 77` under `G₂` (stage 243, step C4c-8)

Racah's `W = (300) → U = (10) + (30)`. On the symmetric 3-tensors `Sym3` (dimension 84, `finrank_sym3_W77`):

* the `B`-trace `tr(T)_l = Σ_ij B_ij T_ijl` is `g₂`-equivariant (`trL3_equiv`, through the slices and `tB_inv`),
  and `P(w)_ijk = B_ij w_k + B_jk w_i + B_ki w_j` is too (`Pc_equiv`, from `Xᵀ B + B X = 0`), with
  `tr P(w) = 9 w` (`trL3_Pc`); so `Sym3 = W7c ⊕ W77` with `W7c` the image of `P'(v) = P(B v)` (`X·P'(v) = -P'(Xv)`)
  and `W77` the traceless part (`sym3_eq_sup`, `disjoint_W7c_W77`);
* `W77` is spanned by the seven `so(3)`-strings `l = 9, 7, 6, 5, 4, 3, 1` (`vT`, 84 sorted coordinates `c3Z` from
  `checks/check_sym3.py --lean`), with `L₋ v_k = a_k v_(k-1)`, `L₊ v_(k-1) = b_k v_k`, `L_z v_k = m_k v_k`, so
  `H = L₊·L₋· + L_z·L_z·` has the 77 distinct eigenvalues `a_k b_k + m_k² = l(l + 1) - m` (`HL3_vT`);
* **`W77_irr`**: the strings are joined by `L±` and, at their tops, by `Y₀, …, Y₃` (`cross_dn_vT`, `cross_up_vT`),
  as in `G2Irr27`; **`W7c_irr`** through `V7_irr_g2`.

The integer facts are checked on the sorted coordinates (`ms`, `idx3`), a symmetric tensor being determined by
them (`sym_ext`).
-/

namespace G2Phi

open Submodule Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

attribute [local irreducible] c3Z


/-! ### Symmetric 3-tensors -/

/-- Symmetric 3-tensors. -/
def IsSym3 (T : T3) : Prop := (∀ i j k, T j i k = T i j k) ∧ ∀ i j k, T i k j = T i j k

/-- **The symmetric 3-tensors** `Sym³V₇`. -/
def Sym3 : Submodule ℚ T3 where
  carrier := {T | IsSym3 T}
  add_mem' {S T} hS hT := ⟨fun i j k => by simp only [Pi.add_apply, hS.1 i j k, hT.1 i j k],
    fun i j k => by simp only [Pi.add_apply, hS.2 i j k, hT.2 i j k]⟩
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  smul_mem' c T hT := ⟨fun i j k => by simp only [Pi.smul_apply, hT.1 i j k],
    fun i j k => by simp only [Pi.smul_apply, hT.2 i j k]⟩

lemma actQ_sym3 (X : M7) {T : T3} (hT : IsSym3 T) : IsSym3 (actQ X T) := by
  constructor <;> intro i j k <;> simp only [actQ] <;> refine Finset.sum_congr rfl fun l _ => ?_
  · rw [hT.1 i j l, hT.1 i l k, hT.1 l j k]
    ring
  · rw [hT.2 l j k, hT.2 i j l, hT.2 i l k]
    ring

lemma sym_perm {T : T3} (hT : IsSym3 T) (i j k : Fin 7) :
    T (ms (idx3 i j k)).1 (ms (idx3 i j k)).2.1 (ms (idx3 i j k)).2.2 = T i j k := by
  rcases ms_perm i j k with h | h | h | h | h | h <;> rw [h]
  · rw [hT.1 i j k]
  · rw [hT.2 i j k]
  · rw [hT.1 j k i, hT.2 j i k, hT.1 i j k]
  · rw [hT.2 j i k, hT.1 i j k]
  · rw [hT.1 i k j, hT.2 i j k]

/-- The symmetric tensor with sorted coordinates `c`. -/
def symT3 : (Fin 84 → ℚ) →ₗ[ℚ] T3 where
  toFun c i j k := c (idx3 i j k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma symT3_apply (c : Fin 84 → ℚ) (i j k : Fin 7) : symT3 c i j k = c (idx3 i j k) := rfl

/-- The sorted coordinates. -/
def ev3 (T : T3) (u : Fin 84) : ℚ := T (ms u).1 (ms u).2.1 (ms u).2.2

lemma ev3_symT3 (c : Fin 84 → ℚ) (u : Fin 84) : ev3 (symT3 c) u = c u := by
  rw [ev3, symT3_apply, idx_ms]

lemma symT3_ev3 {T : T3} (hT : IsSym3 T) : symT3 (ev3 T) = T :=
  funext fun i => funext fun j => funext fun k => sym_perm hT i j k

lemma symT3_sym (c : Fin 84 → ℚ) : IsSym3 (symT3 c) :=
  ⟨fun i j k => by rw [symT3_apply, symT3_apply, (idx_sym i j k).1],
    fun i j k => by rw [symT3_apply, symT3_apply, (idx_sym i j k).2]⟩

lemma sym_ext {S T : T3} (hS : IsSym3 S) (hT : IsSym3 T) (h : ∀ u, ev3 S u = ev3 T u) : S = T := by
  rw [← symT3_ev3 hS, ← symT3_ev3 hT]
  congr 1
  exact funext h

/-! ### The strings of the 77 -/

/-- **The strings `l = 9, 7, 6, 5, 4, 3, 1` of the 77.** -/
def vT (k : Fin 77) : T3 := symT3 fun u => (c3Z k u : ℚ)

lemma vT_apply (k : Fin 77) (i j l : Fin 7) : vT k i j l = (symZ k i j l : ℚ) := rfl

lemma act_vT (X : Matrix (Fin 7) (Fin 7) ℤ) (k : Fin 77) (i j l : Fin 7) :
    actQ (q X) (vT k) i j l = (actZ X (symZ k) i j l : ℚ) := by
  simp only [actQ, actZ, vT_apply, RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast, Int.cast_sum,
    Int.cast_add, Int.cast_mul]

lemma vT_sym (k : Fin 77) : IsSym3 (vT k) := symT3_sym _

lemma ev3_vT (k : Fin 77) (u : Fin 84) : ev3 (vT k) u = c3Z k u := ev3_symT3 _ u

lemma lm_vT (k : Fin 77) : actQ (q Lm) (vT k) = (am k : ℚ) • vT (pm k) :=
  sym_ext (actQ_sym3 _ (vT_sym k)) (Sym3.smul_mem _ (vT_sym (pm k))) fun u => by
    rw [ev3, act_vT, S_lm]
    show _ = (am k : ℚ) * ev3 (vT (pm k)) u
    rw [ev3_vT]
    push_cast
    ring

lemma lp_vT {k : Fin 77} (h : am k ≠ 0) : actQ (q Lp) (vT (pm k)) = (bp k : ℚ) • vT k :=
  sym_ext (actQ_sym3 _ (vT_sym _)) (Sym3.smul_mem _ (vT_sym k)) fun u => by
    rw [ev3, act_vT, S_lp k u h]
    show _ = (bp k : ℚ) * ev3 (vT k) u
    rw [ev3_vT]
    push_cast
    ring

lemma lz_vT (k : Fin 77) : actQ (q Lz) (vT k) = (mz k : ℚ) • vT k :=
  sym_ext (actQ_sym3 _ (vT_sym k)) (Sym3.smul_mem _ (vT_sym k)) fun u => by
    rw [ev3, act_vT, S_lz]
    show _ = (mz k : ℚ) * ev3 (vT k) u
    rw [ev3_vT]
    push_cast
    ring

lemma vT_comb (c : Fin 77 → ℚ) : ∑ j, c j • vT j = symT3 (fun u => ∑ j, c j * c3Z j u) := by
  simp only [vT, ← map_smul, ← map_sum]
  rw [show (∑ j, c j • fun u => (c3Z j u : ℚ)) = fun u => ∑ j, c j * c3Z j u from
    funext fun u => by simp [Finset.sum_apply]]

lemma cross_dn_vT (c : Fin 6) :
    actQ (q (Yv (cY c))) (vT (ctop c)) = ∑ j, ((cAd c j : ℚ) / cdd c) • vT j := by
  rw [vT_comb]
  refine sym_ext (actQ_sym3 _ (vT_sym _)) (symT3_sym _) fun u => ?_
  rw [ev3, act_vT, ev3_symT3]
  have h : (cdd c : ℚ) * actZ (Yv (cY c)) (symZ (ctop c)) (ms u).1 (ms u).2.1 (ms u).2.2 =
      ∑ j, (cAd c j : ℚ) * c3Z j u := by exact_mod_cast cross_dn c u
  have hd : (cdd c : ℚ) ≠ 0 := by exact_mod_cast (cross_ne c).2.1
  have h' : (actZ (Yv (cY c)) (symZ (ctop c)) (ms u).1 (ms u).2.1 (ms u).2.2 : ℚ) =
      (∑ j, (cAd c j : ℚ) * c3Z j u) / cdd c := by
    rw [← h]
    field_simp
  rw [h', div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma cross_up_vT (c : Fin 6) :
    actQ (q (Yv (cY c))) (vT (cup c)) = ∑ j, ((cAu c j : ℚ) / cdu c) • vT j := by
  rw [vT_comb]
  refine sym_ext (actQ_sym3 _ (vT_sym _)) (symT3_sym _) fun u => ?_
  rw [ev3, act_vT, ev3_symT3]
  have h : (cdu c : ℚ) * actZ (Yv (cY c)) (symZ (cup c)) (ms u).1 (ms u).2.1 (ms u).2.2 =
      ∑ j, (cAu c j : ℚ) * c3Z j u := by exact_mod_cast cross_up c u
  have hd : (cdu c : ℚ) ≠ 0 := by exact_mod_cast (cross_ne c).2.2.2
  have h' : (actZ (Yv (cY c)) (symZ (cup c)) (ms u).1 (ms u).2.1 (ms u).2.2 : ℚ) =
      (∑ j, (cAu c j : ℚ) * c3Z j u) / cdu c := by
    rw [← h]
    field_simp
  rw [h', div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- `H = L₊·L₋· + L_z·L_z·` on 3-tensors. -/
def HL3 : T3 →ₗ[ℚ] T3 := actL (q Lp) ∘ₗ actL (q Lm) + actL (q Lz) ∘ₗ actL (q Lz)

/-- **`H v_k = hv3_k v_k`** (from the string relations). -/
lemma HL3_vT (k : Fin 77) : HL3 (vT k) = (hv3 k : ℚ) • vT k := by
  have e1 : actL (q Lm) (vT k) = (am k : ℚ) • vT (pm k) := lm_vT k
  have e2 : actL (q Lz) (vT k) = (mz k : ℚ) • vT k := lz_vT k
  show actL (q Lp) (actL (q Lm) (vT k)) + actL (q Lz) (actL (q Lz) (vT k)) = _
  rw [e1, e2, map_smul, map_smul, e2, smul_smul, hv3_eq]
  by_cases h : am k = 0
  · rw [h]
    simp
  · rw [show actL (q Lp) (vT (pm k)) = (bp k : ℚ) • vT k from lp_vT h, smul_smul, ← add_smul]
    congr 1
    push_cast
    ring

lemma hv3_inj' : Function.Injective fun k => (hv3 k : ℚ) :=
  fun a b e => hv3_inj a b (Int.cast_injective (α := ℚ) e)

theorem vT_li : LinearIndependent ℚ vT := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  by_contra hi
  have h0 := comp_mem (N := 76) hv3_inj' HL3_vT (W := ⊥) (fun x hx => by
    rw [mem_bot] at hx ⊢
    rw [hx, map_zero]) g (by rw [hg]; exact zero_mem _) hi
  rw [mem_bot] at h0
  obtain ⟨u, hu⟩ := S_nz i
  have := ev3_vT i u
  have e0 : ev3 (0 : T3) u = 0 := rfl
  rw [h0, e0] at this
  exact hu (by exact_mod_cast this.symm)

/-! ### The trace and the 7 -/

/-- **The `B`-trace** `tr(T)_l = Σ_ij B_ij T_ijl`. -/
def trL3 : T3 →ₗ[ℚ] (Fin 7 → ℚ) where
  toFun T l := ∑ i, ∑ j, q Bf i j * T i j l
  map_add' S T := by
    funext l
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c T := by
    funext l
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma trL3_apply (T : T3) (l : Fin 7) : trL3 T l = ∑ i, ∑ j, q Bf i j * T i j l := rfl

/-- The slice `(a, b) ↦ T b a l`. -/
def slice3 (T : T3) (l : Fin 7) : M7 := Matrix.of fun a b => T b a l

lemma trL3_tB (T : T3) (l : Fin 7) : trL3 T l = tB (slice3 T l) := by
  simp [trL3_apply, tB_apply, Matrix.trace, Matrix.mul_apply, slice3]

lemma slice3_act (X : M7) (T : T3) (l : Fin 7) :
    slice3 (actQ X T) l = actS X (slice3 T l) + ∑ c, X c l • slice3 T c := by
  ext a b
  simp only [slice3, Matrix.of_apply, actQ, actS_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => by ring

/-- **The trace is `g₂`-equivariant.** -/
theorem trL3_equiv {X : M7} (hX : X ∈ g2) (T : T3) : trL3 (actQ X T) = fun l => ∑ c, X c l * trL3 T c := by
  funext l
  rw [trL3_tB, slice3_act, map_add, tB_inv hX, zero_add, map_sum]
  simp only [map_smul, smul_eq_mul, trL3_tB]

/-- `P(w)_ijk = B_ij w_k + B_jk w_i + B_ki w_j`. -/
def Pc : (Fin 7 → ℚ) →ₗ[ℚ] T3 where
  toFun w i j k := q Bf i j * w k + q Bf j k * w i + q Bf k i * w j
  map_add' v w := by
    funext i j k
    simp only [Pi.add_apply]
    ring
  map_smul' c w := by
    funext i j k
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

lemma Pc_apply (w : Fin 7 → ℚ) (i j k : Fin 7) : Pc w i j k = q Bf i j * w k + q Bf j k * w i + q Bf k i * w j := rfl

lemma Bq_symm (a b : Fin 7) : q Bf a b = q Bf b a := by
  have := congrFun (congrFun Bf_symm a) b
  simp only [Matrix.transpose_apply] at this
  simp [this]

lemma Pc_sym (w : Fin 7 → ℚ) : IsSym3 (Pc w) := by
  constructor <;> intro i j k <;> simp only [Pc_apply]
  · rw [Bq_symm j i, Bq_symm k j, Bq_symm i k]
    ring
  · rw [Bq_symm i k, Bq_symm k j, Bq_symm j i]
    ring

theorem sumBB : ∑ i, ∑ j, Bf i j * Bf i j = 7 := by decide +kernel

/-- **`tr P(w) = 9 w`.** -/
theorem trL3_Pc (w : Fin 7 → ℚ) : trL3 (Pc w) = (9 : ℚ) • w := by
  funext l
  have hB : ∀ a b, (q Bf * q Bf) a b = if a = b then 1 else 0 := fun a b => by
    rw [BBq, Matrix.one_apply]
  have h7 : ∑ i, ∑ j, q Bf i j * q Bf i j = 7 := by
    have := congrArg (Int.cast : ℤ → ℚ) sumBB
    push_cast at this
    simpa using this
  have e1 : ∑ i, ∑ j, q Bf i j * (q Bf j l * w i) = w l := by
    have : ∀ i, ∑ j, q Bf i j * (q Bf j l * w i) = (q Bf * q Bf) i l * w i := fun i => by
      rw [Matrix.mul_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [this, hB, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have e2 : ∑ i, ∑ j, q Bf i j * (q Bf l i * w j) = w l := by
    rw [Finset.sum_comm]
    have : ∀ j, ∑ i, q Bf i j * (q Bf l i * w j) = (q Bf * q Bf) l j * w j := fun j => by
      rw [Matrix.mul_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [this, hB, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have e0 : ∑ i, ∑ j, q Bf i j * (q Bf i j * w l) = 7 * w l := by
    rw [← h7, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
  simp only [trL3_apply, Pc_apply, mul_add, Finset.sum_add_distrib, e0, e1, e2, Pi.smul_apply, smul_eq_mul]
  ring

/-- **`P` is `g₂`-equivariant** (covariant action `w ↦ Xᵀ w`). -/
theorem Pc_equiv {X : M7} (hX : X ∈ g2) (w : Fin 7 → ℚ) : actQ X (Pc w) = Pc (fun l => ∑ m, X m l * w m) := by
  have hE : ∀ a b, ∑ l, (X l a * q Bf l b + q Bf a l * X l b) = 0 := fun a b => by
    have := congrFun (congrFun (soB_mem hX) a) b
    simpa [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib] using this
  funext i j k
  have e : actQ X (Pc w) i j k - Pc (fun l => ∑ m, X m l * w m) i j k =
      w k * ∑ l, (X l i * q Bf l j + q Bf i l * X l j) + w j * ∑ l, (X l k * q Bf l i + q Bf k l * X l i) +
      w i * ∑ l, (X l j * q Bf l k + q Bf j l * X l k) := by
    simp only [actQ, Pc_apply, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [hE, hE, hE] at e
  linarith

/-- `P'(v) = P(B v)`, so that `X·P'(v) = -P'(X v)`. -/
def P3 : (Fin 7 → ℚ) →ₗ[ℚ] T3 := Pc ∘ₗ (q Bf).mulVecLin

lemma P3_apply (v : Fin 7 → ℚ) : P3 v = Pc (q Bf *ᵥ v) := rfl

theorem P3_equiv {X : M7} (hX : X ∈ g2) (v : Fin 7 → ℚ) : actQ X (P3 v) = -P3 (X *ᵥ v) := by
  have hX' : Xᵀ * q Bf = -(q Bf * X) := eq_neg_of_add_eq_zero_left (soB_mem hX)
  rw [P3_apply, Pc_equiv hX, P3_apply, ← map_neg]
  congr 1
  have : (fun l => ∑ m, X m l * (q Bf *ᵥ v) m) = Xᵀ *ᵥ (q Bf *ᵥ v) := by
    funext l
    simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [this, Matrix.mulVec_mulVec, hX', Matrix.neg_mulVec, Matrix.mulVec_mulVec]

lemma BBv (x : Fin 7 → ℚ) : q Bf *ᵥ (q Bf *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, BBq, Matrix.one_mulVec]

lemma trL3_P3 (v : Fin 7 → ℚ) : trL3 (P3 v) = (9 : ℚ) • (q Bf *ᵥ v) := by
  rw [P3_apply, trL3_Pc]

/-- **The 7 in `Sym³V₇`**: the image of `P'`. -/
def W7c : Submodule ℚ T3 := LinearMap.range P3

/-- **The 77**: the traceless symmetric 3-tensors. -/
def W77 : Submodule ℚ T3 := Sym3 ⊓ LinearMap.ker trL3

lemma P3_inj : Function.Injective P3 := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  have h0 : P3 v = 0 := hv
  have := trL3_P3 v
  rw [h0, map_zero] at this
  have hBv : q Bf *ᵥ v = 0 := by
    funext l
    have := congrFun this l
    simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [Pi.zero_apply]
    linarith
  rw [← BBv v, hBv, Matrix.mulVec_zero]

theorem finrank_W7c : Module.finrank ℚ W7c = 7 := by
  rw [W7c, LinearMap.finrank_range_of_inj P3_inj, Module.finrank_fin_fun]

lemma P3_mem (v : Fin 7 → ℚ) : P3 v ∈ Sym3 := Pc_sym _

theorem sym3_eq_sup : Sym3 = W7c ⊔ W77 := by
  refine le_antisymm (fun T hT => ?_) (sup_le ?_ inf_le_left)
  · set v := (1 / 9 : ℚ) • (q Bf *ᵥ trL3 T) with hv
    have hP : P3 v ∈ W7c := ⟨v, rfl⟩
    have hR : T - P3 v ∈ W77 := ⟨Sym3.sub_mem hT (P3_mem v), by
      show trL3 (T - P3 v) = 0
      rw [map_sub, trL3_P3, hv, Matrix.mulVec_smul, BBv, smul_smul]
      norm_num⟩
    rw [show T = P3 v + (T - P3 v) by abel]
    exact Submodule.add_mem_sup hP hR
  · rintro _ ⟨v, rfl⟩
    exact P3_mem v

theorem disjoint_W7c_W77 : Disjoint W7c W77 := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨v, rfl⟩ h
  have h0 : trL3 (P3 v) = 0 := h.2
  rw [trL3_P3] at h0
  have hBv : q Bf *ᵥ v = 0 := by
    funext l
    have := congrFun h0 l
    simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [Pi.zero_apply]
    linarith
  rw [P3_apply, hBv, map_zero]

lemma W77_stable {X : M7} (hX : X ∈ g2) {T : T3} (hT : T ∈ W77) : actQ X T ∈ W77 := by
  refine ⟨actQ_sym3 X hT.1, ?_⟩
  show trL3 (actQ X T) = 0
  have h0 : trL3 T = 0 := hT.2
  rw [trL3_equiv hX, h0]
  funext l
  simp

lemma W7c_stable {X : M7} (hX : X ∈ g2) {T : T3} (hT : T ∈ W7c) : actQ X T ∈ W7c := by
  obtain ⟨v, rfl⟩ := hT
  rw [P3_equiv hX]
  exact W7c.neg_mem ⟨_, rfl⟩

/-! ### Dimensions -/

/-- The sorted coordinates of a symmetric tensor. -/
def coord3 : Sym3 →ₗ[ℚ] (Fin 84 → ℚ) where
  toFun T u := ev3 T u
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma coord3_inj : Function.Injective coord3 := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro T hT
  have h0 : ev3 (T : T3) = 0 := hT
  have := symT3_ev3 T.2
  rw [h0, map_zero] at this
  exact Subtype.ext this.symm

lemma vT_mem (k : Fin 77) : vT k ∈ W77 := by
  refine ⟨vT_sym k, ?_⟩
  show trL3 (vT k) = 0
  funext l
  rw [trL3_apply, Pi.zero_apply]
  have := congrArg (Int.cast : ℤ → ℚ) (S3_tr k l)
  push_cast at this
  simpa [vT_apply, symZ] using this

theorem finrank_sym3_W77 : Module.finrank ℚ Sym3 = 84 ∧ Module.finrank ℚ W77 = 77 := by
  have hle : Module.finrank ℚ Sym3 ≤ 84 := by
    have := LinearMap.finrank_le_finrank_of_injective coord3_inj
    rwa [Module.finrank_fin_fun] at this
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq W7c W77
  rw [← sym3_eq_sup, disjoint_W7c_W77.eq_bot, finrank_bot, finrank_W7c] at hsum
  have hsp : span ℚ (Set.range vT) ≤ W77 := span_le.mpr (Set.range_subset_iff.mpr vT_mem)
  have h77 : Module.finrank ℚ (span ℚ (Set.range vT)) = 77 := by
    rw [finrank_span_eq_card vT_li, Fintype.card_fin]
  have := Submodule.finrank_mono hsp
  omega

theorem span_vT : span ℚ (Set.range vT) = W77 :=
  Submodule.eq_of_le_of_finrank_le (span_le.mpr (Set.range_subset_iff.mpr vT_mem))
    (by rw [finrank_sym3_W77.2, finrank_span_eq_card vT_li, Fintype.card_fin])

/-! ### Irreducibility -/

lemma smul_back {W : Submodule ℚ T3} {c : ℚ} (hc : c ≠ 0) {T : T3} (h : c • T ∈ W) : T ∈ W := by
  have := W.smul_mem c⁻¹ h
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this

section Stable

variable {W : Submodule ℚ T3} (hs : ∀ X ∈ g2, ∀ T ∈ W, actQ X T ∈ W)
include hs

lemma HL3_stable : ∀ x ∈ W, HL3 x ∈ W := fun x hx => by
  show actQ (q Lp) (actQ (q Lm) x) + actQ (q Lz) (actQ (q Lz) x) ∈ W
  exact W.add_mem (hs _ (bQ_mem (Sum.inl 0)) _ (hs _ (bQ_mem (Sum.inl 1)) _ hx))
    (hs _ (bQ_mem (Sum.inl 2)) _ (hs _ (bQ_mem (Sum.inl 2)) _ hx))

lemma reach3_zero : ∀ k, vT k ∈ W → vT 0 ∈ W := by
  suffices h : ∀ n, ∀ k : Fin 77, k.val = n → vT k ∈ W → vT 0 ∈ W from fun k => h _ k rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k hk hm
    by_cases h0 : k = 0
    · rwa [h0] at hm
    rcases str_shape k h0 with ⟨ha, -, hlt⟩ | ⟨c, rfl, hlt, -⟩
    · have h1 := hs _ (bQ_mem (Sum.inl 1)) _ hm
      rw [show bQ (Sum.inl 1) = q Lm from rfl, lm_vT] at h1
      exact ih _ (hk ▸ hlt) _ rfl (smul_back (by exact_mod_cast ha) h1)
    · have h1 := hs _ (bQ_mem (Sum.inr (cY c))) _ hm
      rw [show bQ (Sum.inr (cY c)) = q (Yv (cY c)) from rfl, cross_dn_vT] at h1
      exact ih _ (hk ▸ hlt) _ rfl (comp_mem (N := 76) hv3_inj' HL3_vT (HL3_stable hs) _ h1
        (div_ne_zero (by exact_mod_cast (cross_ne c).1) (by exact_mod_cast (cross_ne c).2.1)))

lemma reach3_all (h0 : vT 0 ∈ W) : ∀ k, vT k ∈ W := by
  suffices h : ∀ n, ∀ k : Fin 77, k.val = n → vT k ∈ W from fun k => h _ k rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k hk
    by_cases hk0 : k = 0
    · rwa [hk0]
    rcases str_shape k hk0 with ⟨ha, hb, hlt⟩ | ⟨c, rfl, -, hlt⟩
    · have h1 := hs _ (bQ_mem (Sum.inl 0)) _ (ih _ (hk ▸ hlt) (pm k) rfl)
      rw [show bQ (Sum.inl 0) = q Lp from rfl, lp_vT ha] at h1
      exact smul_back (by exact_mod_cast hb) h1
    · have h1 := hs _ (bQ_mem (Sum.inr (cY c))) _ (ih _ (hk ▸ hlt) (cup c) rfl)
      rw [show bQ (Sum.inr (cY c)) = q (Yv (cY c)) from rfl, cross_up_vT] at h1
      exact comp_mem (N := 76) hv3_inj' HL3_vT (HL3_stable hs) _ h1
        (div_ne_zero (by exact_mod_cast (cross_ne c).2.2.1) (by exact_mod_cast (cross_ne c).2.2.2))

end Stable

/-- **The 77 is irreducible under `g₂`.** -/
theorem W77_irr {W : Submodule ℚ T3} (hW : W ≤ W77) (hs : ∀ X ∈ g2, ∀ T ∈ W, actQ X T ∈ W) :
    W = ⊥ ∨ W = W77 := by
  by_cases hne : W = ⊥
  · exact Or.inl hne
  right
  obtain ⟨k, hk⟩ := exists_mem_of_ne (N := 76) hv3_inj' HL3_vT (span_vT ▸ hW) (HL3_stable hs) hne
  have hall := reach3_all hs (reach3_zero hs k hk)
  refine le_antisymm hW ?_
  rw [← span_vT, span_le]
  rintro _ ⟨j, rfl⟩
  exact hall j

/-- **The 7 in `Sym³V₇` is irreducible under `g₂`.** -/
theorem W7c_irr {W : Submodule ℚ T3} (hW : W ≤ W7c) (hs : ∀ X ∈ g2, ∀ T ∈ W, actQ X T ∈ W) :
    W = ⊥ ∨ W = W7c := by
  have hU := V7_irr_g2 (W := W.comap P3) fun X hX v hv => by
    have := W.neg_mem (hs X hX _ hv)
    rwa [P3_equiv hX, neg_neg] at this
  have e : W = (W.comap P3).map P3 := (Submodule.map_comap_eq_of_le hW).symm
  rcases hU with h | h
  · left
    rw [e, h, Submodule.map_bot]
  · right
    rw [e, h, Submodule.map_top]
    rfl

/-- **`Sym³V₇ = 7 ⊕ 77` under `G₂`** (Racah's `(300) → (10) + (30)`): `Sym3 = W7c ⊕ W77` of dimensions
`84 = 7 + 77`, with `P' : V₇ → W7c` injective and `X·P'(v) = -P'(Xv)`, `W77` (the traceless part) `g₂`-stable,
and both parts irreducible. -/
theorem sym3_branch : Sym3 = W7c ⊔ W77 ∧ Disjoint W7c W77 ∧ Module.finrank ℚ Sym3 = 84 ∧
    Module.finrank ℚ W7c = 7 ∧ Module.finrank ℚ W77 = 77 ∧
    (∀ X ∈ g2, ∀ v, actQ X (P3 v) = -P3 (X *ᵥ v)) ∧ (∀ X ∈ g2, ∀ T ∈ W77, actQ X T ∈ W77) ∧
    (∀ W : Submodule ℚ T3, W ≤ W7c → (∀ X ∈ g2, ∀ T ∈ W, actQ X T ∈ W) → W = ⊥ ∨ W = W7c) ∧
    (∀ W : Submodule ℚ T3, W ≤ W77 → (∀ X ∈ g2, ∀ T ∈ W, actQ X T ∈ W) → W = ⊥ ∨ W = W77) :=
  ⟨sym3_eq_sup, disjoint_W7c_W77, finrank_sym3_W77.1, finrank_W7c, finrank_sym3_W77.2,
    fun _ hX v => P3_equiv hX v, fun _ hX _ hT => W77_stable hX hT, fun _ hW hs => W7c_irr hW hs,
    fun _ hW hs => W77_irr hW hs⟩

end

end G2Phi
