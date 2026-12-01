import LeanFS.OrbProd
import LeanFS.SeniorityConv

/-!
# Annihilation orbital by orbital (stage D1, the rest)

The contraction `con β u` (`Star`) removes an electron: `u` is the orbital, `β` the form that pairs it with the
occupied ones (hexpr's `ã` through the bilinear form of the spin). On the orbitals `E × F` with the form `prodForm β γ`:
* `iw_mul` : the contraction is an antiderivation, `ι_u (x y) = (ι_u x) y + (-1)^k x (ι_u y)` for `x` of degree `k`.
* `con_inl`, `con_inr` : on states of `E` alone (`F` alone) it is the contraction with `β(u.1, ·)` (`γ(u.2, ·)`).
* `con_wed` : the contraction of `wed (x ⊗ z)`.
* `comm_conT` : with an invariant form the contraction is an intertwiner (`ã` is a tensor operator).
* `conT`, `aBlk` : the blocks of annihilation, `Y = E` the orbital, from `k + 1` to `k`.
* `ann_left_orb`, `ann_right_orb` : **annihilation in `E` is `orbProd 0 (ann) 1`, annihilation in `F` is
  `orbProd 1 1 (ann)`**, the sign `(-1)^k` for `F`, `k` the electrons in `E`; `con_add_vec` : a general orbital
  `(w₁, w₂)` is the sum of the two.
-/

open TensorProduct exteriorPower

namespace Corep

variable {E F M : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F] [AddCommGroup M] [Module ℂ M]

/-! ### The contraction is an antiderivation -/

/-- **`ι_u (x y) = (ι_u x) y + (-1)^k x (ι_u y)`** for `x` of degree `k`. -/
theorem iw_mul (β : Bil M) (u : M) (k : ℕ) (x : ⋀[ℂ]^k M) (y : ExteriorAlgebra ℂ M) :
    iw β u ((x : ExteriorAlgebra ℂ M) * y) =
      iw β u x * y + (-1 : ℂ) ^ k • ((x : ExteriorAlgebra ℂ M) * iw β u y) := by
  induction k generalizing y with
  | zero =>
    refine det_induction (P := fun x : ⋀[ℂ]^0 M => iw β u ((x : ExteriorAlgebra ℂ M) * y) =
      iw β u x * y + (-1 : ℂ) ^ 0 • ((x : ExteriorAlgebra ℂ M) * iw β u y)) (fun a => ?_)
      (fun x x' hx hx' => ?_) (fun c x hx => ?_) x
    · rw [ιMulti_apply_coe, ExteriorAlgebra.ιMulti_zero_apply, one_mul, one_mul, iw, CliffordAlgebra.contractLeft_one,
        zero_mul, pow_zero, one_smul, zero_add]
    · simp only [Submodule.coe_add, add_mul, map_add, hx, hx']
      module
    · simp only [Submodule.coe_smul, smul_mul_assoc, map_smul, hx]
      module
  | succ k ih =>
    refine det_induction (P := fun x : ⋀[ℂ]^(k + 1) M => iw β u ((x : ExteriorAlgebra ℂ M) * y) =
      iw β u x * y + (-1 : ℂ) ^ (k + 1) • ((x : ExteriorAlgebra ℂ M) * iw β u y)) (fun a => ?_)
      (fun x x' hx hx' => ?_) (fun c x hx => ?_) x
    · have e : ((ιMulti ℂ (k + 1) a : ⋀[ℂ]^(k + 1) M) : ExteriorAlgebra ℂ M) =
          ExteriorAlgebra.ι ℂ (a 0) * (ιMulti ℂ k (Matrix.vecTail a) : ExteriorAlgebra ℂ M) := by
        rw [ιMulti_apply_coe, ιMulti_apply_coe, ExteriorAlgebra.ιMulti_succ_apply]
      rw [e, mul_assoc, iw_ι_mul, ih, iw_ι_mul]
      simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc, pow_succ]
      module
    · simp only [Submodule.coe_add, add_mul, map_add, hx, hx']
      module
    · simp only [Submodule.coe_smul, smul_mul_assoc, map_smul, hx]
      module

lemma iw_deg0 (β : Bil M) (u : M) (x : ⋀[ℂ]^0 M) : iw β u (x : ExteriorAlgebra ℂ M) = 0 :=
  (iw_mem (β := β) u x.2).2 rfl

lemma con_zero_vec (β : Bil M) (n : ℕ) : con β 0 n = 0 := by
  simp [con]

lemma con_add_vec (β : Bil M) (u u' : M) (n : ℕ) : con β (u + u') n = con β u n + con β u' n := by
  simp [con, LinearMap.rTensor_add, LinearMap.comp_add, LinearMap.add_comp]

/-! ### The two kinds of orbitals -/

variable (β : Bil E) (γ : Bil F)

/-- On states of `E` alone the contraction is that of `E`. -/
lemma con_inl (u : E × F) (k : ℕ) (x : ⋀[ℂ]^(k + 1) E) :
    con (prodForm β γ) u k (exteriorPower.map (k + 1) (LinearMap.inl ℂ E F) x) =
      exteriorPower.map k (LinearMap.inl ℂ E F) (con β u.1 k x) := by
  refine det_induction (P := fun x => con (prodForm β γ) u k (exteriorPower.map (k + 1) (LinearMap.inl ℂ E F) x) =
      exteriorPower.map k (LinearMap.inl ℂ E F) (con β u.1 k x)) (fun a => ?_)
    (fun x x' hx hx' => by simp only [map_add, hx, hx']) (fun c x hx => by simp only [map_smul, hx]) x
  rw [map_apply_ιMulti, con_det, con_det, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_apply_ιMulti, prodForm_apply]
  simp
  rfl

/-- On states of `F` alone the contraction is that of `F`. -/
lemma con_inr (u : E × F) (l : ℕ) (z : ⋀[ℂ]^(l + 1) F) :
    con (prodForm β γ) u l (exteriorPower.map (l + 1) (LinearMap.inr ℂ E F) z) =
      exteriorPower.map l (LinearMap.inr ℂ E F) (con γ u.2 l z) := by
  refine det_induction (P := fun z => con (prodForm β γ) u l (exteriorPower.map (l + 1) (LinearMap.inr ℂ E F) z) =
      exteriorPower.map l (LinearMap.inr ℂ E F) (con γ u.2 l z)) (fun a => ?_)
    (fun x x' hx hx' => by simp only [map_add, hx, hx']) (fun c x hx => by simp only [map_smul, hx]) z
  rw [map_apply_ιMulti, con_det, con_det, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_apply_ιMulti, prodForm_apply]
  simp
  rfl

lemma iw_inl (u : E × F) (k : ℕ) (x : ⋀[ℂ]^(k + 1) E) :
    iw (prodForm β γ) u (exteriorPower.map (k + 1) (LinearMap.inl ℂ E F) x : ExteriorAlgebra ℂ (E × F)) =
      (exteriorPower.map k (LinearMap.inl ℂ E F) (con β u.1 k x) : ExteriorAlgebra ℂ (E × F)) := by
  rw [← con_coe, con_inl]

lemma iw_inr (u : E × F) (l : ℕ) (z : ⋀[ℂ]^(l + 1) F) :
    iw (prodForm β γ) u (exteriorPower.map (l + 1) (LinearMap.inr ℂ E F) z : ExteriorAlgebra ℂ (E × F)) =
      (exteriorPower.map l (LinearMap.inr ℂ E F) (con γ u.2 l z) : ExteriorAlgebra ℂ (E × F)) := by
  rw [← con_coe, con_inr]

lemma iw_inl_zero {u : E × F} (hu : u.1 = 0) (k : ℕ) (x : ⋀[ℂ]^k E) :
    iw (prodForm β γ) u (exteriorPower.map k (LinearMap.inl ℂ E F) x : ExteriorAlgebra ℂ (E × F)) = 0 := by
  cases k with
  | zero => exact iw_deg0 _ _ _
  | succ k => rw [iw_inl, hu, con_zero_vec, LinearMap.zero_apply, map_zero, ZeroMemClass.coe_zero]

lemma iw_inr_zero {u : E × F} (hu : u.2 = 0) (l : ℕ) (z : ⋀[ℂ]^l F) :
    iw (prodForm β γ) u (exteriorPower.map l (LinearMap.inr ℂ E F) z : ExteriorAlgebra ℂ (E × F)) = 0 := by
  cases l with
  | zero => exact iw_deg0 _ _ _
  | succ l => rw [iw_inr, hu, con_zero_vec, LinearMap.zero_apply, map_zero, ZeroMemClass.coe_zero]

/-- **The contraction of `wed (x ⊗ z)`**: `ι_u (x z) = (ι_u x) z + (-1)^k x (ι_u z)`. -/
lemma con_wed (u : E × F) {k l n : ℕ} (h : k + l = n + 1) (x : ⋀[ℂ]^k E) (z : ⋀[ℂ]^l F) :
    (con (prodForm β γ) u n (wed E F h (x ⊗ₜ z)) : ExteriorAlgebra ℂ (E × F)) =
      iw (prodForm β γ) u (exteriorPower.map k (LinearMap.inl ℂ E F) x) *
          (exteriorPower.map l (LinearMap.inr ℂ E F) z : ExteriorAlgebra ℂ (E × F)) +
        (-1 : ℂ) ^ k • ((exteriorPower.map k (LinearMap.inl ℂ E F) x : ExteriorAlgebra ℂ (E × F)) *
          iw (prodForm β γ) u (exteriorPower.map l (LinearMap.inr ℂ E F) z)) := by
  rw [con_coe, wed_tmul, Su2Corep.pair_coe, iw_mul]

lemma wed_coe {k l n : ℕ} (h : k + l = n) (x : ⋀[ℂ]^k E) (z : ⋀[ℂ]^l F) :
    (wed E F h (x ⊗ₜ z) : ExteriorAlgebra ℂ (E × F)) =
      (exteriorPower.map k (LinearMap.inl ℂ E F) x : ExteriorAlgebra ℂ (E × F)) *
        (exteriorPower.map l (LinearMap.inr ℂ E F) z : ExteriorAlgebra ℂ (E × F)) := by
  rw [wed_tmul, Su2Corep.pair_coe]

/-! ### The blocks of annihilation -/

variable {β} in
/-- `w ⊗ x ↦ ι_w x`, the contraction as a map of the orbital. -/
noncomputable def conT (β : Bil E) (n : ℕ) : E ⊗[ℂ] ⋀[ℂ]^(n + 1) E →ₗ[ℂ] ⋀[ℂ]^n E :=
  (TensorProduct.lid ℂ _).toLinearMap ∘ₗ (TensorProduct.lift β).rTensor _ ∘ₗ
    (TensorProduct.assoc ℂ E E _).symm.toLinearMap ∘ₗ (split E n).lTensor E

lemma conT_tmul (n : ℕ) (w : E) (x : ⋀[ℂ]^(n + 1) E) : conT β n (w ⊗ₜ x) = con β w n x := by
  change TensorProduct.lid ℂ _ ((TensorProduct.lift β).rTensor _
    ((TensorProduct.assoc ℂ E E _).symm (w ⊗ₜ split E n x))) = TensorProduct.lid ℂ _ ((β w).rTensor _ (split E n x))
  generalize split E n x = t
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [tmul_add, map_add, hs, ht]
  | tmul v y => simp

/-- The blocks of annihilation: `conT β k` from `k + 1` to `k`, zero otherwise. -/
noncomputable def aBlk (β : Bil E) : Blk E E := fun k k' =>
  if h : k' + 1 = k then h ▸ conT β k' else 0

lemma aBlk_pred (k : ℕ) : aBlk β (k + 1) k = conT β k := by simp [aBlk]

lemma aBlk_ne {k k' : ℕ} (h : k' + 1 ≠ k) : aBlk β k k' = 0 := by simp [aBlk, h]

omit γ in
/-- **The contraction with an invariant form is an intertwiner.** -/
lemma comm_conT {G : Type*} [Group G] {anti : G → Bool} {hg : IsGrading anti} {ρ : Cor anti E}
    (hβ : Inv ρ β) (k : ℕ) : Comm (ρ.tprod (extCor hg ρ (k + 1))) (extCor hg ρ k) (conT β k) :=
  comm_of_tmul fun g w x => by
    rw [conT_tmul, conT_tmul]
    simp only [con, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [comm_split]
    generalize split E k x = t
    induction t using TensorProduct.inductionOn with
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul u y =>
      rw [tprod_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, TensorProduct.lid_tmul,
        hβ, op_cj]

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

/-- **Annihilation in the orbitals `E` (on the left)**: no sign. -/
theorem ann_left_orb {n : ℕ} (w : E) (w' : ⋀[ℂ]^(n + 1) (E × F)) :
    con (prodForm β γ) (w, 0) n w' = orbProd 0 (aBlk β) (idBlk F) (n + 1) n ((w ⊗ₜ (1 : ℂ)) ⊗ₜ w') := by
  refine LinearMap.congr_fun (orbProd_ext (con (prodForm β γ) (w, 0) n)
    (orbProd 0 (aBlk β) (idBlk F) (n + 1) n ∘ₗ TensorProduct.mk ℂ _ _ (w ⊗ₜ (1 : ℂ))) fun i x z => ?_) w'
  simp only [LinearMap.comp_apply, TensorProduct.mk_apply]
  rw [orbProd_wed, zero_mul, pow_zero, one_smul]
  rcases i with ⟨⟨_ | k, l⟩, hi⟩
  · rw [Finset.sum_eq_zero fun j _ => by rw [aBlk_ne β (by dsimp only; omega)]; simp]
    apply Subtype.ext
    rw [con_wed, iw_deg0, iw_inr_zero β γ rfl]
    simp
  · have hkl : k + l = n := by have := Finset.mem_antidiagonal.mp hi; simp at this; omega
    let j₀ : Occ n := ⟨(k, l), Finset.mem_antidiagonal.mpr hkl⟩
    rw [Finset.sum_eq_single j₀]
    · have e1 : aBlk β (k + 1) j₀.1.1 = conT β k := aBlk_pred β k
      have e2 : idBlk F l j₀.1.2 (1 ⊗ₜ z) = z := idBlk_same _ z
      rw [e1, e2, conT_tmul]
      apply Subtype.ext
      rw [con_wed, iw_inr_zero β γ rfl, mul_zero, smul_zero, add_zero, iw_inl, wed_coe]
    · intro j _ hj
      have hk : j.1.1 + 1 ≠ k + 1 := fun e => hj (Subtype.ext (Prod.ext (by simp [j₀]; omega) (by
        have := j.h; simp [j₀]; omega)))
      rw [aBlk_ne β hk]
      simp
    · simp

/-- **Annihilation in the orbitals `F` (on the right)**: the sign `(-1)^k`, `k` the electrons in `E`. -/
theorem ann_right_orb {n : ℕ} (w : F) (w' : ⋀[ℂ]^(n + 1) (E × F)) :
    con (prodForm β γ) (0, w) n w' = orbProd 1 (idBlk E) (aBlk γ) (n + 1) n (((1 : ℂ) ⊗ₜ w) ⊗ₜ w') := by
  refine LinearMap.congr_fun (orbProd_ext (con (prodForm β γ) (0, w) n)
    (orbProd 1 (idBlk E) (aBlk γ) (n + 1) n ∘ₗ TensorProduct.mk ℂ _ _ ((1 : ℂ) ⊗ₜ w)) fun i x z => ?_) w'
  simp only [LinearMap.comp_apply, TensorProduct.mk_apply]
  rw [orbProd_wed, one_mul]
  rcases i with ⟨⟨k, _ | l⟩, hi⟩
  · rw [Finset.sum_eq_zero fun j _ => by rw [aBlk_ne γ (by dsimp only; omega)]; simp, smul_zero]
    apply Subtype.ext
    rw [con_wed, iw_deg0, iw_inl_zero β γ rfl]
    simp
  · have hkl : k + l = n := by have := Finset.mem_antidiagonal.mp hi; simp at this; omega
    let j₀ : Occ n := ⟨(k, l), Finset.mem_antidiagonal.mpr hkl⟩
    rw [Finset.sum_eq_single j₀]
    · have e1 : aBlk γ (l + 1) j₀.1.2 = conT γ l := aBlk_pred γ l
      have e2 : idBlk E k j₀.1.1 (1 ⊗ₜ x) = x := idBlk_same _ x
      rw [e1, e2, conT_tmul, ← Int.cast_smul_eq_zsmul ℂ]
      apply Subtype.ext
      rw [con_wed, iw_inl_zero β γ rfl, zero_mul, zero_add, iw_inr, Submodule.coe_smul, wed_coe]
      push_cast
      rfl
    · intro j _ hj
      have hk : j.1.2 + 1 ≠ l + 1 := fun e => hj (Subtype.ext (Prod.ext (by
        have := j.h; simp [j₀]; omega) (by simp [j₀]; omega)))
      rw [aBlk_ne γ hk]
      simp
    · simp

end Corep