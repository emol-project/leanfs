import LeanFS.HopSixJ
import LeanFS.StdBasis

/-!
# The recoupling of Clebsch–Gordan coefficients by a 6j symbol, all spins

Doubled angular momenta; `a = j₁ - m₁`, … as in `RacahGeneral.cg`.
* `std_expand` : a vector in the standard basis; `b_std` : the partner `coup.b` in the standard bases is `cg · μ`.
* `Tri` : the triangle condition, as a Boolean; `labOf` : its label.
* **`cg_recouple`** : `∑ ⟨e₁ e₂|π⟩ ⟨e₁ z₁|z⟩ ⟨e₂ z₀|z₁⟩` over the components of `e₁`, `e₂`, `z₁` is
  `(-1)^((e₁+e₂+z₀+z)/2) √((π+1)(z₁+1)) {e₁ e₂ π; z₀ z z₁} ⟨π z₀|z⟩`, and `0` when `π`, `z₀`, `z` make no triangle.
  It is `recW_sixj` in components: the factors `μ` of the couplings cancel.
-/

open TensorProduct Corep

namespace RacahGeneral

open Su2Coupling Su2Corep

/-- A vector in the standard basis. -/
lemma std_expand {n : ℕ} (w : V n) : w = ∑ m : Fin (n + 1), stdCo (m : ℕ) w • std n m := by
  conv_lhs => rw [mono_expand w]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hc : (0 : ℝ) < √(n.choose m : ℝ) :=
    Real.sqrt_pos.2 (by exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.1 m.2))
  have hc' : ((√(n.choose m : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  rw [std, stdCo, LinearMap.smul_apply, smul_smul, smul_eq_mul, mul_right_comm]
  rw [show ((1 / √(n.choose m : ℝ) : ℝ) : ℂ) * ((√(n.choose m : ℝ) : ℝ) : ℂ) = 1 by
    push_cast; exact one_div_mul_cancel hc', one_mul]
  rfl

variable {n₁ n₂ : ℕ}

/-- `cg / μ` by Racah's vectors. -/
lemma cg_div_mu {N : ℕ} (p : Lab n₁ n₂ N) {q : ℕ} (hq : q ≤ N) (a : Fin (n₁ + 1)) (b : Fin (n₂ + 1)) :
    cg n₁ n₂ p.1 a b q / mu n₁ n₂ p.1 = 1 / √(N.choose q : ℝ) * (√(n₁.choose a : ℝ) * √(n₂.choose b : ℝ) *
      ((racahV n₁ n₂ p.1 q (a, b) / (kf n₁ n₂ p.1 * normK n₁ n₂ p.1) : ℚ) : ℝ)) := by
  have h := coupA_std p hq a b
  rw [std, std, TensorProduct.smul_tmul_smul, map_smul, stdCo, LinearMap.smul_apply, map_smul, co_coup p hq,
    smul_eq_mul, smul_eq_mul] at h
  refine Complex.ofReal_injective (h.symm.trans ?_)
  push_cast
  ring

/-- **The partner of the coupling in the standard bases.** -/
theorem b_std {N : ℕ} (p : Lab n₁ n₂ N) (t : Fin (N + 1)) : (coup n₁ n₂).b N p (std N t) =
    ∑ a : Fin (n₁ + 1), ∑ b : Fin (n₂ + 1),
      ((cg n₁ n₂ p.1 a b t * mu n₁ n₂ p.1 : ℝ) : ℂ) • (std n₁ a ⊗ₜ[ℂ] std n₂ b) := by
  have ht : (t : ℕ) ≤ N := Nat.lt_succ_iff.1 t.2
  rw [std, map_smul, b_mono, smul_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [std, std, TensorProduct.smul_tmul_smul, smul_smul, smul_smul]
  congr 1
  have hm := mu_pos n₁ n₂ p.1
  have e := cg_div_mu p ht a b
  rw [div_eq_iff hm.ne'] at e
  have hK : (0 : ℝ) < (normK n₁ n₂ p.1 : ℝ) := by exact_mod_cast normK_pos n₁ n₂ p.1
  have hk : (0 : ℝ) < (kf n₁ n₂ p.1 : ℝ) := by exact_mod_cast kf_pos n₁ n₂ p.1
  have hN : (0 : ℝ) < N.choose t := by exact_mod_cast Nat.choose_pos ht
  have hsN : 0 < √(N.choose t : ℝ) := Real.sqrt_pos.2 hN
  have hA := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) (n₁.choose a))
  have hB := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) (n₂.choose b))
  have hNN := Real.mul_self_sqrt hN.le
  have hmm : mu n₁ n₂ p.1 * mu n₁ n₂ p.1 = (kf n₁ n₂ p.1 : ℝ) ^ 2 * normK n₁ n₂ p.1 := by
    rw [mu, mul_mul_mul_comm, Real.mul_self_sqrt hK.le]; ring
  have key : √(N.choose t : ℝ) * ((kf n₁ n₂ p.1 : ℝ) / N.choose t) *
      ((racahV n₁ n₂ p.1 t (a, b) : ℝ) * (n₁.choose a * n₂.choose b)) =
      cg n₁ n₂ p.1 a b t * mu n₁ n₂ p.1 * (√(n₁.choose a : ℝ) * √(n₂.choose b : ℝ)) := by
    rw [e, show ∀ x y : ℝ, x * mu n₁ n₂ p.1 * mu n₁ n₂ p.1 * y = x * (mu n₁ n₂ p.1 * mu n₁ n₂ p.1) * y from
      fun x y => by ring, hmm]
    push_cast
    generalize √(n₁.choose a : ℝ) = sa at hA ⊢
    generalize √(n₂.choose b : ℝ) = sb at hB ⊢
    generalize √(N.choose t : ℝ) = sN at hNN hsN ⊢
    rw [← hA, ← hB, ← hNN]
    field_simp
  have := congrArg (fun x : ℝ => (x : ℂ)) key
  push_cast at this ⊢
  linear_combination this

/-! ### Triangles -/

/-- The triangle condition for doubled angular momenta. -/
def Tri (a b c : ℕ) : Bool := Nat.ble c (a + b) && Nat.ble a (b + c) && Nat.ble b (a + c) && Nat.beq ((a + b + c) % 2) 0

lemma tri_iff {a b c : ℕ} : Tri a b c = true ↔ c ≤ a + b ∧ a ≤ b + c ∧ b ≤ a + c ∧ (a + b + c) % 2 = 0 := by
  simp only [Tri, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, and_assoc]

/-- The label of a triangle. -/
def labOf {a b c : ℕ} (h : Tri a b c = true) : Lab a b c :=
  ⟨⟨(a + b - c) / 2, by have := tri_iff.1 h; omega⟩, by
    have := tri_iff.1 h
    change a + b - 2 * ((a + b - c) / 2) = c
    omega⟩

lemma tri_of_lab {a b c : ℕ} (p : Lab a b c) : Tri a b c = true := by
  have := lab_le p
  rw [tri_iff]; omega

/-! ### The recoupling -/

variable {e₁ e₂ π z₀ z₁ z : ℕ}

/-- The tree `e₁ (e₂ z₀)` after the partner of `(e₁ e₂) → π`. -/
noncomputable def treeW (l : Lab e₁ e₂ π) (p' : Lab e₂ z₀ z₁) (p : Lab e₁ z₁ z) : V π ⊗[ℂ] V z₀ →ₗ[ℂ] V z :=
  (coup e₁ z₁).a z p ∘ₗ ((coup e₂ z₀).a z₁ p').lTensor (V e₁) ∘ₗ
    (TensorProduct.assoc ℂ _ _ _).toLinearMap ∘ₗ ((coup e₁ e₂).b π l).rTensor (V z₀)

lemma treeW_comm (l : Lab e₁ e₂ π) (p' : Lab e₂ z₀ z₁) (p : Lab e₁ z₁ z) :
    Comm ((spin π).tprod (spin z₀)) (spin z) (treeW l p' p) :=
  Comm.comp ((coup e₁ z₁).ha z p) (Comm.comp (comm_lTensor _ ((coup e₂ z₀).ha z₁ p'))
    (Comm.comp (comm_assoc _ _ _) (comm_rTensor _ ((coup e₁ e₂).hb π l))))

/-- The elements of the tree in the standard bases. -/
lemma treeW_std (l : Lab e₁ e₂ π) (p' : Lab e₂ z₀ z₁) (p : Lab e₁ z₁ z) (t : Fin (π + 1)) (k : Fin (z₀ + 1)) {c : ℕ}
    (hc : c ≤ z) : stdCo c (treeW l p' p (std π t ⊗ₜ std z₀ k)) =
      ((mu e₁ e₂ l.1 / (mu e₁ z₁ p.1 * mu e₂ z₀ p'.1) * ∑ a : Fin (e₁ + 1), ∑ b : Fin (e₂ + 1),
        cg e₁ e₂ l.1 a b t * ∑ m : Fin (z₁ + 1), cg e₁ z₁ p.1 a m c * cg e₂ z₀ p'.1 b k m : ℝ) : ℂ) := by
  change stdCo c ((coup e₁ z₁).a z p (((coup e₂ z₀).a z₁ p').lTensor (V e₁)
    (TensorProduct.assoc ℂ _ _ _ ((coup e₁ e₂).b π l (std π t) ⊗ₜ std z₀ k)))) = _
  rw [b_std]
  simp only [TensorProduct.sum_tmul, ← TensorProduct.smul_tmul', map_sum, map_smul, TensorProduct.assoc_tmul,
    LinearMap.lTensor_tmul]
  have e : ∀ (a : Fin (e₁ + 1)) (b : Fin (e₂ + 1)),
      stdCo c ((coup e₁ z₁).a z p (std e₁ a ⊗ₜ (coup e₂ z₀).a z₁ p' (std e₂ b ⊗ₜ std z₀ k))) =
      ((∑ m : Fin (z₁ + 1), cg e₂ z₀ p'.1 b k m / mu e₂ z₀ p'.1 * (cg e₁ z₁ p.1 a m c / mu e₁ z₁ p.1) : ℝ) : ℂ) := by
    intro a b
    rw [std_expand ((coup e₂ z₀).a z₁ p' (std e₂ b ⊗ₜ std z₀ k))]
    simp only [TensorProduct.tmul_sum, TensorProduct.tmul_smul, map_sum, map_smul, smul_eq_mul, coupA_std p hc]
    push_cast
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [coupA_std p' (Nat.lt_succ_iff.1 m.2)]
    push_cast
    ring
  simp only [e, smul_eq_mul]
  push_cast
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun m _ => ?_
  ring

/-- The factor of the recoupling: `(-1)^((e₁+e₂+z₀+z)/2) √((π+1)(z₁+1)) {e₁ e₂ π; z₀ z z₁}`. -/
noncomputable def recU (e₁ e₂ π z₀ z₁ z : ℕ) : ℝ :=
  (-1) ^ ((e₁ + e₂ + z₀ + z) / 2) * √(((π + 1) * (z₁ + 1) : ℕ) : ℝ) * sixj e₁ e₂ π z₀ z z₁

/-- **The recoupling of Clebsch–Gordan coefficients.** -/
theorem cg_recouple (h₁ : Tri e₁ e₂ π = true) (h₂ : Tri e₂ z₀ z₁ = true) (h₃ : Tri e₁ z₁ z = true) {t k c : ℕ}
    (ht : t ≤ π) (hk : k ≤ z₀) (hc : c ≤ z) :
    ∑ a : Fin (e₁ + 1), ∑ b : Fin (e₂ + 1), cg e₁ e₂ ((e₁ + e₂ - π) / 2) a b t *
      ∑ m : Fin (z₁ + 1), cg e₁ z₁ ((e₁ + z₁ - z) / 2) a m c * cg e₂ z₀ ((e₂ + z₀ - z₁) / 2) b k m =
    if Tri π z₀ z = true then recU e₁ e₂ π z₀ z₁ z * cg π z₀ ((π + z₀ - z) / 2) t k c else 0 := by
  have hT := treeW_std (labOf h₁) (labOf h₂) (labOf h₃) ⟨t, by omega⟩ ⟨k, by omega⟩ hc
  have m1 := mu_pos e₁ e₂ (labOf h₁).1
  have m2 := mu_pos e₂ z₀ (labOf h₂).1
  have m3 := mu_pos e₁ z₁ (labOf h₃).1
  split_ifs with h₄
  · obtain ⟨w, hw⟩ := sysSU2.exists_recW (labOf h₁) (labOf h₂) (labOf h₃) (labOf h₄)
    have e : treeW (labOf h₁) (labOf h₂) (labOf h₃) (std π ⟨t, by omega⟩ ⊗ₜ std z₀ ⟨k, by omega⟩) =
        (w : ℂ) • (coup π z₀).a z (labOf h₄) (std π ⟨t, by omega⟩ ⊗ₜ std z₀ ⟨k, by omega⟩) := hw _ _
    rw [e, map_smul, coupA_std _ hc, smul_eq_mul, ← Complex.ofReal_mul] at hT
    have hT' := Complex.ofReal_injective hT
    have m4 := mu_pos π z₀ (labOf h₄).1
    rw [recW_sixj hw] at hT'
    simp only [recU]
    change _ = _ * cg π z₀ (labOf h₄).1 t k c
    change ∑ a : Fin (e₁ + 1), ∑ b : Fin (e₂ + 1), cg e₁ e₂ (labOf h₁).1 a b t *
      ∑ m : Fin (z₁ + 1), cg e₁ z₁ (labOf h₃).1 a m c * cg e₂ z₀ (labOf h₂).1 b k m = _
    dsimp only at hT'
    generalize (∑ a : Fin (e₁ + 1), ∑ b : Fin (e₂ + 1), cg e₁ e₂ (labOf h₁).1 a b t *
      ∑ m : Fin (z₁ + 1), cg e₁ z₁ (labOf h₃).1 a m c * cg e₂ z₀ (labOf h₂).1 b k m) = Z at hT' ⊢
    field_simp at hT'
    linarith
  · have hf := (coup π z₀).expand distinct z _ (treeW_comm (labOf h₁) (labOf h₂) (labOf h₃))
      (std π ⟨t, by omega⟩ ⊗ₜ std z₀ ⟨k, by omega⟩)
    rw [hf] at hT
    have : IsEmpty (Lab π z₀ z) := ⟨fun r => h₄ (tri_of_lab r)⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty, map_zero] at hT
    have hT' := Complex.ofReal_injective (hT.symm.trans Complex.ofReal_zero.symm)
    exact (mul_eq_zero.1 hT').resolve_left (by positivity)

end RacahGeneral
