import LeanFS.Nu

/-!
# The norm `ν` of the coupling of `LS` terms

* `nu_LS` : `ν` is the product of the numbers of `L` and of `S`. `nuLS_pos` : positive.
-/

open TensorProduct exteriorPower Corep

namespace LS

open Su2Corep (V coup nuJ nuJ_pos nu_SU2 sysSU2 bl co unit_SU2)

/-- The form of a term. -/
noncomputable abbrev blLS (x : ℕ × ℕ) : Bil (T x) := sysLS.bil co₂ x

lemma bil_tv (x : ℕ × ℕ) (u u' : V x.1) (v v' : V x.2) :
    blLS x (tv x u v) (tv x u' v') = bl x.1 u u' * bl x.2 v v' := rfl

/-- Two orbital and two spin factors, as two terms. -/
noncomputable def four (x y : ℕ × ℕ) : (V x.1 ⊗[ℂ] V y.1) ⊗[ℂ] (V x.2 ⊗[ℂ] V y.2) →ₗ[ℂ] T x ⊗[ℂ] T y :=
  (TensorProduct.tensorTensorTensorComm ℂ (V x.1) (V x.2) (V y.1) (V y.2)).symm.toLinearMap

lemma form_four (x y : ℕ × ℕ) (s s' : V x.1 ⊗[ℂ] V y.1) (t t' : V x.2 ⊗[ℂ] V y.2) :
    tForm (blLS x) (blLS y) (four x y (s ⊗ₜ t)) (four x y (s' ⊗ₜ t'))
      = tForm (bl x.1) (bl y.1) s s' * tForm (bl x.2) (bl y.2) t t' := by
  induction s using TensorProduct.inductionOn with
  | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, LinearMap.add_apply, ha, hb, add_mul]
  | tmul u₁ u₂ =>
  induction s' using TensorProduct.inductionOn with
  | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb, add_mul]
  | tmul u₁' u₂' =>
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, ha, hb, mul_add]
  | tmul v₁ v₂ =>
  induction t' using TensorProduct.inductionOn with
  | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb, mul_add]
  | tmul v₁' v₂' => exact mul_mul_mul_comm (bl x.1 u₁ u₁') (bl x.2 v₁ v₁') (bl y.1 u₂ u₂') (bl y.2 v₂ v₂')

/-- The value of `ν` for terms. -/
noncomputable def nuLS {e x₀ x : ℕ × ℕ} (p : LabLS e x₀ x) : ℝ := nuJ p.1 * nuJ p.2

theorem nuLS_pos {e x₀ x : ℕ × ℕ} (p : LabLS e x₀ x) : 0 < nuLS p := mul_pos (nuJ_pos _) (nuJ_pos _)

/-- **`ν` of terms is the product of the numbers of `L` and of `S`.** -/
theorem nu_LS {e x₀ : ℕ × ℕ} {N : ∀ x, Matrix (LabLS e x₀ x) (LabLS e x₀ x) ℝ}
    (hN : sysLS.IsGram co₂ (tForm (blLS e) (blLS x₀)) (sysLS.coup e x₀) N) {x : ℕ × ℕ} (p : LabLS e x₀ x) :
    N x p p = nuLS p := by
  have hg : ∀ m J₀ J (q : Su2Corep.Lab m J₀ J) u w, tForm (bl m) (bl J₀) ((coup m J₀).b J q u) ((coup m J₀).b J q w)
      = nuJ q * bl J u w := fun m J₀ J q u w => by
    obtain ⟨A, hA⟩ := sysSU2.exists_gram unit_SU2
      (tForm_inv (sysSU2.bil_inv unit_SU2 m) (sysSU2.bil_inv unit_SU2 J₀)) (sysSU2.coup m J₀)
    exact nu_SU2 hA q ▸ hA.1 J q q u w
  have hne : ∀ J, ∃ u w, bl J u w ≠ 0 := fun J => by
    by_contra! h
    exact sysSU2.form_ne J fun z w => unit_SU2.2 _ (h z w)
  obtain ⟨u, w, h⟩ := hne x.1
  obtain ⟨u', w', h'⟩ := hne x.2
  have key : tForm (blLS e) (blLS x₀) (four e x₀ _) (four e x₀ _) = N x p p * blLS x (tv x u u') (tv x w w') :=
    hN.1 x p p (tv x u u') (tv x w w')
  have e1 : tForm (bl e.1) (bl x₀.1) ((coup e.1 x₀.1).b x.1 p.1 u) ((coup e.1 x₀.1).b x.1 p.1 w)
      * tForm (bl e.2) (bl x₀.2) ((coup e.2 x₀.2).b x.2 p.2 u') ((coup e.2 x₀.2).b x.2 p.2 w')
        = N x p p * blLS x (tv x u u') (tv x w w') := (form_four e x₀ _ _ _ _).symm.trans key
  rw [hg, hg, bil_tv] at e1
  have e2 := mul_right_cancel₀ (mul_ne_zero h h') (show (nuLS p : ℂ) * _ = N x p p * _ by
    rw [← e1, nuLS]; push_cast; ring)
  exact_mod_cast e2.symm

end LS
