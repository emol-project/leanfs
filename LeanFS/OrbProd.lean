import LeanFS.Transfer

/-!
# Operators orbital by orbital (stage D1)

`⋀ⁿ(E × F)` is the sum over the occupations `(k, l)` of `⋀ᵏE ⊗ ⋀ˡF` (`wed`, `wedPr`). An operator of the orbitals `E`
and one of the orbitals `F`, each given by its blocks between exterior powers (`Blk`, with an index space for the
components of a tensor operator), act together on `⋀(E × F)` with the fermion sign `(-1)^(p_B k)`: `p_B` the parity
of the operator of `F`, `k` the number of electrons in `E` before it acts (`orbProd`). This is the sign
`(-1)^(n(Θ_{k-1}) n(f_k))` of hexpr, the new orbital `E` on the left.
* `comm_tTTC`, `comm_orbProd` : it commutes with the group when the blocks do.
* `orbProd_wed` : its value on `wed (x ⊗ z)`; `orbProd_ext` : maps agree if they agree there.
* `cBlk`, `idBlk` : the blocks of creation and of the identity.
* `create_left_orb`, `create_right_orb` : **creation in `E` is `orbProd 0 (create) 1`, creation in `F` is
  `orbProd 1 1 (create)`**, the sign `(-1)^k` for `F` (from `create_inl`, `create_inr`).
-/

open TensorProduct exteriorPower

namespace Corep

variable {G : Type*} [Group G] {anti : G → Bool}
variable {E F YA YB : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
variable [AddCommGroup YA] [Module ℂ YA] [AddCommGroup YB] [Module ℂ YB]

/-- An operator on all exterior powers of `E`, by its blocks `Y ⊗ ⋀ᵏE → ⋀^k'E` (`Y` carries the components). -/
abbrev Blk (Y E : Type*) [AddCommGroup Y] [Module ℂ Y] [AddCommGroup E] [Module ℂ E] :=
  ∀ k k' : ℕ, Y ⊗[ℂ] ⋀[ℂ]^k E →ₗ[ℂ] ⋀[ℂ]^k' E

section Def

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

/-- **The operator of the orbitals `E` and `F` together**, with the fermion sign `(-1)^(p_B k)`. -/
noncomputable def orbProd (pB : ℕ) (A : Blk YA E) (B : Blk YB F) (n n' : ℕ) :
    (YA ⊗[ℂ] YB) ⊗[ℂ] ⋀[ℂ]^n (E × F) →ₗ[ℂ] ⋀[ℂ]^n' (E × F) :=
  ∑ i : Occ n, ∑ j : Occ n', ((-1 : ℤ) ^ (pB * i.1.1)) • (wed E F j.h ∘ₗ
    TensorProduct.map (A i.1.1 j.1.1) (B i.1.2 j.1.2) ∘ₗ
      (TensorProduct.tensorTensorTensorComm ℂ YA YB _ _).toLinearMap ∘ₗ (wedPr E F n i).lTensor (YA ⊗[ℂ] YB))

lemma orbProd_wed (pB : ℕ) (A : Blk YA E) (B : Blk YB F) {n : ℕ} (n' : ℕ) (i : Occ n) (ya : YA) (yb : YB)
    (x : ⋀[ℂ]^i.1.1 E) (z : ⋀[ℂ]^i.1.2 F) :
    orbProd pB A B n n' ((ya ⊗ₜ yb) ⊗ₜ wed E F i.h (x ⊗ₜ z))
      = ((-1 : ℤ) ^ (pB * i.1.1)) • ∑ j : Occ n', wed E F j.h (A i.1.1 j.1.1 (ya ⊗ₜ x) ⊗ₜ B i.1.2 j.1.2 (yb ⊗ₜ z)) := by
  simp only [orbProd, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.lTensor_tmul]
  rw [Finset.sum_eq_single i]
  · rw [wedPr_same, Finset.smul_sum]
    rfl
  · intro i' _ hi'
    rw [wedPr_ne hi']
    simp
  · simp

/-- Two maps that agree on all `wed (x ⊗ z)` are equal. -/
lemma orbProd_ext {W : Type*} [AddCommGroup W] [Module ℂ W] {n : ℕ} (f g : ⋀[ℂ]^n (E × F) →ₗ[ℂ] W)
    (h : ∀ (i : Occ n) (x : ⋀[ℂ]^i.1.1 E) (z : ⋀[ℂ]^i.1.2 F), f (wed E F i.h (x ⊗ₜ z)) = g (wed E F i.h (x ⊗ₜ z))) :
    f = g := by
  refine LinearMap.ext fun w => ?_
  rw [← wed_complete w, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  generalize wedPr E F n i w = t
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul x z => exact h i x z
end Def

/-! ### Intertwining -/

lemma tTTC_eq : (TensorProduct.tensorTensorTensorComm ℂ YA YB E F).toLinearMap
    = (TensorProduct.assoc ℂ YA E (YB ⊗[ℂ] F)).symm.toLinearMap ∘ₗ
      (TensorProduct.leftComm ℂ YB E F).toLinearMap.lTensor YA ∘ₗ
        (TensorProduct.assoc ℂ YA YB (E ⊗[ℂ] F)).toLinearMap := by
  refine TensorProduct.ext_fourfold' fun a b c d => ?_
  simp

lemma comm_tTTC {υA : Cor anti YA} {υB : Cor anti YB} {ωE : Cor anti E} {ωF : Cor anti F} :
    Comm ((υA.tprod υB).tprod (ωE.tprod ωF)) ((υA.tprod ωE).tprod (υB.tprod ωF))
      (TensorProduct.tensorTensorTensorComm ℂ YA YB E F).toLinearMap := by
  rw [tTTC_eq]
  exact Comm.comp (Comm.symm (comm_assoc υA ωE (υB.tprod ωF)))
    (Comm.comp (comm_lTensor υA (Su2Corep.comm_leftComm υB ωE ωF)) (comm_assoc υA υB (ωE.tprod ωF)))

/-- **`orbProd` is an intertwiner** when the blocks are. -/
theorem comm_orbProd [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] (hg : IsGrading anti) {ρ : Cor anti E}
    {σ : Cor anti F} {υA : Cor anti YA} {υB : Cor anti YB} (pB : ℕ) {A : Blk YA E} {B : Blk YB F}
    (hA : ∀ k k', Comm (υA.tprod (extCor hg ρ k)) (extCor hg ρ k') (A k k'))
    (hB : ∀ l l', Comm (υB.tprod (extCor hg σ l)) (extCor hg σ l') (B l l')) (n n' : ℕ) :
    Comm ((υA.tprod υB).tprod (extCor hg (sumCor ρ σ) n)) (extCor hg (sumCor ρ σ) n') (orbProd pB A B n n') :=
  show orbProd pB A B n n' ∈ Hom _ _ from
  Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => by
    rw [← Int.cast_smul_eq_zsmul ℝ]
    exact Submodule.smul_mem _ _ (Comm.comp (comm_wed hg ρ σ j.h) (Comm.comp (comm_map (hA _ _) (hB _ _))
      (Comm.comp comm_tTTC (comm_lTensor (υA.tprod υB) (comm_wedPr hg ρ σ i)))))

/-! ### Creation -/

/-- The blocks of creation: `create E k` from `k` to `k + 1`, zero otherwise. -/
noncomputable def cBlk (E : Type*) [AddCommGroup E] [Module ℂ E] : Blk E E := fun k k' =>
  if h : k + 1 = k' then h ▸ create E k else 0

/-- The blocks of the identity, with the trivial index `ℂ`. -/
noncomputable def idBlk (E : Type*) [AddCommGroup E] [Module ℂ E] : Blk ℂ E := fun k k' =>
  if h : k = k' then h ▸ (TensorProduct.lid ℂ (⋀[ℂ]^k E)).toLinearMap else 0

lemma cBlk_succ (k : ℕ) : cBlk E k (k + 1) = create E k := by simp [cBlk]

lemma cBlk_ne {k k' : ℕ} (h : k + 1 ≠ k') : cBlk E k k' = 0 := by simp [cBlk, h]

lemma idBlk_same (k : ℕ) (x : ⋀[ℂ]^k E) : idBlk E k k (1 ⊗ₜ x) = x := by simp [idBlk]

lemma idBlk_ne {k k' : ℕ} (h : k ≠ k') : idBlk E k k' = 0 := by simp [idBlk, h]

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

/-- **Creation in the orbitals `E` (on the left)**: no sign. -/
theorem create_left_orb {n : ℕ} (v : E) (w : ⋀[ℂ]^n (E × F)) :
    create (E × F) n ((v, 0) ⊗ₜ w) = orbProd 0 (cBlk E) (idBlk F) n (n + 1) ((v ⊗ₜ (1 : ℂ)) ⊗ₜ w) := by
  refine LinearMap.congr_fun (orbProd_ext (create (E × F) n ∘ₗ TensorProduct.mk ℂ _ _ (v, 0))
    (orbProd 0 (cBlk E) (idBlk F) n (n + 1) ∘ₗ TensorProduct.mk ℂ _ _ (v ⊗ₜ (1 : ℂ))) fun i x z => ?_) w
  simp only [LinearMap.comp_apply, TensorProduct.mk_apply]
  rw [create_inl i.h (Sys.succL i).h, orbProd_wed, Finset.sum_eq_single (Sys.succL i)]
  · have e1 : cBlk E i.1.1 (Sys.succL i).1.1 = create E i.1.1 := cBlk_succ _
    have e2 : idBlk F i.1.2 (Sys.succL i).1.2 (1 ⊗ₜ z) = z := idBlk_same _ z
    rw [e1, e2, zero_mul, pow_zero, one_smul]
    rfl
  · intro j _ hj
    have hk : i.1.1 + 1 ≠ j.1.1 := fun e => hj (Subtype.ext (Prod.ext e.symm (by
      have := i.h; have := j.h; simp only [Sys.succL]; omega)))
    rw [cBlk_ne hk]
    simp
  · simp

/-- **Creation in the orbitals `F` (on the right)**: the sign `(-1)^k`, `k` the electrons in `E`. -/
theorem create_right_orb {n : ℕ} (v : F) (w : ⋀[ℂ]^n (E × F)) :
    create (E × F) n ((0, v) ⊗ₜ w) = orbProd 1 (idBlk E) (cBlk F) n (n + 1) (((1 : ℂ) ⊗ₜ v) ⊗ₜ w) := by
  refine LinearMap.congr_fun (orbProd_ext (create (E × F) n ∘ₗ TensorProduct.mk ℂ _ _ (0, v))
    (orbProd 1 (idBlk E) (cBlk F) n (n + 1) ∘ₗ TensorProduct.mk ℂ _ _ ((1 : ℂ) ⊗ₜ v)) fun i x z => ?_) w
  simp only [LinearMap.comp_apply, TensorProduct.mk_apply]
  rw [create_inr i.h (Sys.succR i).h, orbProd_wed, Finset.sum_eq_single (Sys.succR i)]
  · have e1 : cBlk F i.1.2 (Sys.succR i).1.2 = create F i.1.2 := cBlk_succ _
    have e2 : idBlk E i.1.1 (Sys.succR i).1.1 (1 ⊗ₜ x) = x := idBlk_same _ x
    rw [e1, e2, one_mul, ← Int.cast_smul_eq_zsmul ℂ]
    push_cast
    rfl
  · intro j _ hj
    have hk : i.1.1 ≠ j.1.1 := fun e => hj (Subtype.ext (Prod.ext e.symm (by
      have := i.h; have := j.h; simp only [Sys.succR]; omega)))
    rw [idBlk_ne hk]
    simp
  · simp

end Corep