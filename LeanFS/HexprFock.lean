import LeanFS.HexprTable

/-!
# The left side of hexpr's table is the product of creation and annihilation operators (stage H6)

The rows of the table (`Row.sound`, `hexpr_rows`) are about `tgtBlk`, a product of four operators `embAt` that are
built orbital by orbital with their fermion signs. Here these are the creation and annihilation operators of the
Fock space of the `m + 1` orbitals.
* `inS` : the orbital `p` among `m + 1` orbitals, `V 1 → Sp (V 1) m`.
* `embAt_cBlk` : **`embAt Cb 1 p m` is creation**, `create (inS p m v)`.
* `embAt_aBlk` : **`embAt At 1 p m` is annihilation**, twice the contraction with the form `βS m` (`2 βS m` is the form
  `βt` of the physical Hermitian form, `βt_S`), `ã`.
* `U4_fock`, `U4_zero` : **the product of the four is `a†_i a†_k ã_l ã_j`** on the states of `n + 2` electrons, and
  zero between different electron numbers and below two electrons.
* `tgtBlk_apply` : `tgtBlk` is this product after the couplings `(i j) → k₁`, `(k l) → k₂`, `(k₁ k₂) → K`.
-/

open TensorProduct exteriorPower Corep

namespace Hexpr

open Su2Corep Su2Coupling RacahGeneral

/-! ### `orbProd` on pure tensors -/

section Gen

variable {E F YA YB YB' : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
variable [AddCommGroup YA] [Module ℂ YA] [AddCommGroup YB] [Module ℂ YB] [AddCommGroup YB'] [Module ℂ YB']
variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

/-- A map of the index space of the second operator. -/
lemma orbProd_pre_right (pB : ℕ) (A : Blk YA E) (B : Blk YB' F) (ι : YB →ₗ[ℂ] YB') {n : ℕ} (n' : ℕ) (ya : YA)
    (yb : YB) (w : ⋀[ℂ]^n (E × F)) :
    orbProd pB A (fun l l' => B l l' ∘ₗ ι.rTensor _) n n' ((ya ⊗ₜ yb) ⊗ₜ w)
      = orbProd pB A B n n' ((ya ⊗ₜ ι yb) ⊗ₜ w) := by
  refine LinearMap.congr_fun (orbProd_ext
    (orbProd pB A (fun l l' => B l l' ∘ₗ ι.rTensor _) n n' ∘ₗ TensorProduct.mk ℂ _ _ (ya ⊗ₜ yb))
    (orbProd pB A B n n' ∘ₗ TensorProduct.mk ℂ _ _ (ya ⊗ₜ ι yb)) fun i x z => ?_) w
  simp only [LinearMap.comp_apply, TensorProduct.mk_apply]
  rw [orbProd_wed, orbProd_wed]
  rfl

lemma orbProd_smul_left (pB : ℕ) (A : Blk YA E) (B : Blk YB F) (c : ℂ) {n : ℕ} (n' : ℕ) (ya : YA) (yb : YB)
    (w : ⋀[ℂ]^n (E × F)) :
    orbProd pB (fun k k' => c • A k k') B n n' ((ya ⊗ₜ yb) ⊗ₜ w) = c • orbProd pB A B n n' ((ya ⊗ₜ yb) ⊗ₜ w) := by
  refine LinearMap.congr_fun (orbProd_ext
    (orbProd pB (fun k k' => c • A k k') B n n' ∘ₗ TensorProduct.mk ℂ _ _ (ya ⊗ₜ yb))
    (c • (orbProd pB A B n n' ∘ₗ TensorProduct.mk ℂ _ _ (ya ⊗ₜ yb))) fun i x z => ?_) w
  simp only [LinearMap.comp_apply, TensorProduct.mk_apply, LinearMap.smul_apply]
  rw [orbProd_wed, orbProd_wed]
  simp only [LinearMap.smul_apply, ← smul_tmul', map_smul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

lemma orbProd_smul_right (pB : ℕ) (A : Blk YA E) (B : Blk YB F) (c : ℂ) {n : ℕ} (n' : ℕ) (ya : YA) (yb : YB)
    (w : ⋀[ℂ]^n (E × F)) :
    orbProd pB A (fun k k' => c • B k k') n n' ((ya ⊗ₜ yb) ⊗ₜ w) = c • orbProd pB A B n n' ((ya ⊗ₜ yb) ⊗ₜ w) := by
  refine LinearMap.congr_fun (orbProd_ext
    (orbProd pB A (fun k k' => c • B k k') n n' ∘ₗ TensorProduct.mk ℂ _ _ (ya ⊗ₜ yb))
    (c • (orbProd pB A B n n' ∘ₗ TensorProduct.mk ℂ _ _ (ya ⊗ₜ yb))) fun i x z => ?_) w
  simp only [LinearMap.comp_apply, TensorProduct.mk_apply, LinearMap.smul_apply]
  rw [orbProd_wed, orbProd_wed]
  simp only [LinearMap.smul_apply, tmul_smul, map_smul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

/-- No pair of occupations has both blocks nonzero: the product is zero. -/
lemma orbProd_none (pB : ℕ) (A : Blk YA E) (B : Blk YB F) {n n' : ℕ}
    (h : ∀ (i : Occ n) (j : Occ n'), A i.1.1 j.1.1 = 0 ∨ B i.1.2 j.1.2 = 0) (ya : YA) (yb : YB)
    (w : ⋀[ℂ]^n (E × F)) : orbProd pB A B n n' ((ya ⊗ₜ yb) ⊗ₜ w) = 0 := by
  refine LinearMap.congr_fun (orbProd_ext (orbProd pB A B n n' ∘ₗ TensorProduct.mk ℂ _ _ (ya ⊗ₜ yb)) 0
    fun i x z => ?_) w
  simp only [LinearMap.comp_apply, TensorProduct.mk_apply, LinearMap.zero_apply]
  rw [orbProd_wed, Finset.sum_eq_zero, smul_zero]
  intro j _
  rcases h i j with h0 | h0 <;> simp [h0]

end Gen

/-! ### Creation and annihilation in one of two sets of orbitals -/

section Two

variable {E F : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

lemma embT_cBlk (v : E) {n : ℕ} (w : ⋀[ℂ]^n (E × F)) (n' : ℕ) :
    embT (F := F) (cBlk E) n n' (v ⊗ₜ w) = cBlk (E × F) n n' (LinearMap.inl ℂ E F v ⊗ₜ w) := by
  have h0 : embT (F := F) (cBlk E) n n' (v ⊗ₜ w) = orbProd 0 (cBlk E) (idBlk F) n n' ((v ⊗ₜ (1 : ℂ)) ⊗ₜ w) := rfl
  rw [h0]
  by_cases h : n + 1 = n'
  · subst h
    rw [← create_left_orb, cBlk_succ]
    rfl
  · rw [cBlk_ne h, LinearMap.zero_apply]
    refine orbProd_none 0 _ _ (fun i j => ?_) _ _ w
    by_cases hk : i.1.1 + 1 = j.1.1
    · have h1 := Finset.mem_antidiagonal.mp i.2
      have h2 := Finset.mem_antidiagonal.mp j.2
      exact Or.inr (idBlk_ne (by omega))
    · exact Or.inl (cBlk_ne hk)

lemma embL_cBlk {Y : Type} [AddCommGroup Y] [Module ℂ Y] (ι : Y →ₗ[ℂ] F) (v : Y) {n : ℕ} (w : ⋀[ℂ]^n (E × F))
    (n' : ℕ) :
    embL (E := E) 1 (fun k k' => cBlk F k k' ∘ₗ ι.rTensor _) n n' (v ⊗ₜ w)
      = cBlk (E × F) n n' (LinearMap.inr ℂ E F (ι v) ⊗ₜ w) := by
  have h0 : embL (E := E) 1 (fun k k' => cBlk F k k' ∘ₗ ι.rTensor _) n n' (v ⊗ₜ w)
      = orbProd 1 (idBlk E) (fun k k' => cBlk F k k' ∘ₗ ι.rTensor _) n n' (((1 : ℂ) ⊗ₜ v) ⊗ₜ w) := rfl
  rw [h0, orbProd_pre_right]
  by_cases h : n + 1 = n'
  · subst h
    rw [← create_right_orb, cBlk_succ]
    rfl
  · rw [cBlk_ne h, LinearMap.zero_apply]
    refine orbProd_none 1 _ _ (fun i j => ?_) _ _ w
    by_cases hk : i.1.2 + 1 = j.1.2
    · have h1 := Finset.mem_antidiagonal.mp i.2
      have h2 := Finset.mem_antidiagonal.mp j.2
      exact Or.inl (idBlk_ne (by omega))
    · exact Or.inr (cBlk_ne hk)

lemma embT_aBlk (β : Bil E) (γ : Bil F) (c : ℂ) (v : E) {n : ℕ} (w : ⋀[ℂ]^n (E × F)) (n' : ℕ) :
    embT (F := F) (fun k k' => c • aBlk β k k') n n' (v ⊗ₜ w)
      = c • aBlk (prodForm β γ) n n' (LinearMap.inl ℂ E F v ⊗ₜ w) := by
  have h0 : embT (F := F) (fun k k' => c • aBlk β k k') n n' (v ⊗ₜ w)
      = orbProd 0 (fun k k' => c • aBlk β k k') (idBlk F) n n' ((v ⊗ₜ (1 : ℂ)) ⊗ₜ w) := rfl
  rw [h0, orbProd_smul_left]
  congr 1
  by_cases h : n' + 1 = n
  · subst h
    rw [aBlk_pred, conT_tmul]
    exact (ann_left_orb β γ v w).symm
  · rw [aBlk_ne _ h, LinearMap.zero_apply]
    refine orbProd_none 0 _ _ (fun i j => ?_) _ _ w
    by_cases hk : j.1.1 + 1 = i.1.1
    · have h1 := Finset.mem_antidiagonal.mp i.2
      have h2 := Finset.mem_antidiagonal.mp j.2
      exact Or.inr (idBlk_ne (by omega))
    · exact Or.inl (aBlk_ne _ hk)

lemma embL_aBlk {Y : Type} [AddCommGroup Y] [Module ℂ Y] (β : Bil E) (γ : Bil F) (c : ℂ) (ι : Y →ₗ[ℂ] F) (v : Y)
    {n : ℕ} (w : ⋀[ℂ]^n (E × F)) (n' : ℕ) :
    embL (E := E) 1 (fun k k' => c • (aBlk γ k k' ∘ₗ ι.rTensor _)) n n' (v ⊗ₜ w)
      = c • aBlk (prodForm β γ) n n' (LinearMap.inr ℂ E F (ι v) ⊗ₜ w) := by
  have h0 : embL (E := E) 1 (fun k k' => c • (aBlk γ k k' ∘ₗ ι.rTensor _)) n n' (v ⊗ₜ w)
      = orbProd 1 (idBlk E) (fun k k' => c • (aBlk γ k k' ∘ₗ ι.rTensor _)) n n' (((1 : ℂ) ⊗ₜ v) ⊗ₜ w) := rfl
  refine h0.trans ((orbProd_smul_right 1 (idBlk E) (fun k k' => aBlk γ k k' ∘ₗ ι.rTensor _) c n' (1 : ℂ) v w).trans ?_)
  congr 1
  rw [orbProd_pre_right]
  by_cases h : n' + 1 = n
  · subst h
    rw [aBlk_pred, conT_tmul]
    exact (ann_right_orb β γ (ι v) w).symm
  · rw [aBlk_ne _ h, LinearMap.zero_apply]
    refine orbProd_none 1 _ _ (fun i j => ?_) _ _ w
    by_cases hk : j.1.2 + 1 = i.1.2
    · have h1 := Finset.mem_antidiagonal.mp i.2
      have h2 := Finset.mem_antidiagonal.mp j.2
      exact Or.inl (idBlk_ne (by omega))
    · exact Or.inr (aBlk_ne _ hk)

end Two

/-! ### The orbital `p` among `m + 1` orbitals -/

/-- The orbital `p` among the orbitals `0, …, m` (as `embAt`: the lowest orbital for `p` out of range). -/
noncomputable def inS (p : ℕ) : ∀ m, V 1 →ₗ[ℂ] Sys.Sp (V 1) m
  | 0 => LinearMap.id
  | m + 1 => if p = m + 1 then LinearMap.inl ℂ (V 1) (Sys.Sp (V 1) m)
    else LinearMap.inr ℂ (V 1) (Sys.Sp (V 1) m) ∘ₗ inS p m

/-- **`embAt Cb 1 p m` is the creation operator of the orbital `p`** on the Fock space of the `m + 1` orbitals. -/
theorem embAt_cBlk (p : ℕ) : ∀ (m n n' : ℕ) (v : V 1) (w : ⋀[ℂ]^n (Sys.Sp (V 1) m)),
    embAt Cb 1 p m n n' (v ⊗ₜ w) = cBlk (Sys.Sp (V 1) m) n n' (inS p m v ⊗ₜ w)
  | 0, n, n', v, w => rfl
  | m + 1, n, n', v, w => by
    by_cases hp : p = m + 1
    · subst hp
      simp only [embAt, inS, ↓reduceIte]
      exact embT_cBlk v w n'
    · simp only [embAt, inS, hp, ↓reduceIte]
      have ih : embAt Cb 1 p m = fun k k' => cBlk (Sys.Sp (V 1) m) k k' ∘ₗ (inS p m).rTensor _ := by
        funext k k'
        exact TensorProduct.ext' fun v w => embAt_cBlk p m k k' v w
      rw [ih]
      exact embL_cBlk (inS p m) v w n'

theorem embAt_create (p m n : ℕ) (v : V 1) (w : ⋀[ℂ]^n (Sys.Sp (V 1) m)) :
    embAt Cb 1 p m n (n + 1) (v ⊗ₜ w) = create (Sys.Sp (V 1) m) n (inS p m v ⊗ₜ w) := by
  rw [embAt_cBlk, cBlk_succ]

/-- **`embAt At 1 p m` is the annihilation operator `ã` of the orbital `p`**: twice the contraction with `βS m`. -/
theorem embAt_aBlk (p : ℕ) : ∀ (m n n' : ℕ) (v : V 1) (w : ⋀[ℂ]^n (Sys.Sp (V 1) m)),
    embAt At 1 p m n n' (v ⊗ₜ w) = ((2 : ℝ) : ℂ) • aBlk (βS m) n n' (inS p m v ⊗ₜ w)
  | 0, n, n', v, w => rfl
  | m + 1, n, n', v, w => by
    by_cases hp : p = m + 1
    · subst hp
      simp only [embAt, inS, ↓reduceIte]
      exact embT_aBlk (bl 1) (βS m) _ v w n'
    · simp only [embAt, inS, hp, ↓reduceIte]
      have ih : embAt At 1 p m = fun k k' => ((2 : ℝ) : ℂ) • (aBlk (βS m) k k' ∘ₗ (inS p m).rTensor _) := by
        funext k k'
        exact TensorProduct.ext' fun v w => embAt_aBlk p m k k' v w
      rw [ih]
      exact embL_aBlk (bl 1) (βS m) _ (inS p m) v w n'

theorem embAt_ann (p m n : ℕ) (v : V 1) (w : ⋀[ℂ]^(n + 1) (Sys.Sp (V 1) m)) :
    embAt At 1 p m (n + 1) n (v ⊗ₜ w) = (2 : ℂ) • con (βS m) (inS p m v) n w := by
  rw [embAt_aBlk, aBlk_pred, conT_tmul]
  norm_num

/-! ### The product of the four -/

lemma U4_aux (m i j k l n : ℕ) (a c d b : V 1) (w : ⋀[ℂ]^(n + 2) (Sys.Sp (V 1) m)) (k1 k2 k3 : ℕ) (h1 : k1 = n + 1)
    (h2 : k2 = n) (h3 : k3 = n + 1) :
    embAt Cb 1 i m k1 (n + 2) (a ⊗ₜ embAt Cb 1 k m k2 k1 (c ⊗ₜ embAt At 1 l m k3 k2 (d ⊗ₜ
      embAt At 1 j m (n + 2) k3 (b ⊗ₜ w))))
      = (4 : ℂ) • create (Sys.Sp (V 1) m) (n + 1) (inS i m a ⊗ₜ create (Sys.Sp (V 1) m) n (inS k m c ⊗ₜ
          con (βS m) (inS l m d) n (con (βS m) (inS j m b) (n + 1) w))) := by
  subst h1 h2 h3
  rw [embAt_create, embAt_create, embAt_ann, embAt_ann]
  simp only [tmul_smul, map_smul, smul_smul]
  norm_num

/-- **The product of the four operators is `a†_i a†_k ã_l ã_j`** on the states of `n + 2` electrons of the `m + 1`
orbitals: `a` the component of `a†_i`, `c` of `a†_k`, `d` of `ã_l`, `b` of `ã_j`. -/
theorem U4_fock (m i j k l n : ℕ) (a c d b : V 1) (w : ⋀[ℂ]^(n + 2) (Sys.Sp (V 1) m)) :
    U4 (embAt Cb 1 i m) (embAt Cb 1 k m) (embAt At 1 l m) (embAt At 1 j m) (n + 2) (n + 2)
        ((a ⊗ₜ (c ⊗ₜ (d ⊗ₜ b))) ⊗ₜ w)
      = (4 : ℂ) • create (Sys.Sp (V 1) m) (n + 1) (inS i m a ⊗ₜ create (Sys.Sp (V 1) m) n (inS k m c ⊗ₜ
          con (βS m) (inS l m d) n (con (βS m) (inS j m b) (n + 1) w))) := by
  rw [U4, compBlk_tmul, compBlk_tmul, compBlk_tmul]
  exact U4_aux m i j k l n a c d b w _ _ _ (by omega) (by omega) (by omega)

lemma U4_aux0 (m i j k l n n' : ℕ) (a c d b : V 1) (w : ⋀[ℂ]^n (Sys.Sp (V 1) m)) (k1 k2 k3 : ℕ)
    (h : ¬(k3 + 1 = n ∧ k2 + 1 = k3 ∧ k2 + 1 = k1 ∧ k1 + 1 = n')) :
    embAt Cb 1 i m k1 n' (a ⊗ₜ embAt Cb 1 k m k2 k1 (c ⊗ₜ embAt At 1 l m k3 k2 (d ⊗ₜ
      embAt At 1 j m n k3 (b ⊗ₜ w)))) = 0 := by
  rw [embAt_cBlk, embAt_cBlk, embAt_aBlk, embAt_aBlk]
  by_cases e1 : k3 + 1 = n
  · by_cases e2 : k2 + 1 = k3
    · by_cases e3 : k2 + 1 = k1
      · have e4 : k1 + 1 ≠ n' := fun e => h ⟨e1, e2, e3, e⟩
        rw [cBlk_ne e4]
        rfl
      · rw [cBlk_ne e3]
        simp
    · rw [aBlk_ne _ e2]
      simp
  · rw [aBlk_ne _ e1]
    simp

/-- The product is zero between different numbers of electrons, and on fewer than two. -/
theorem U4_zero (m i j k l n n' : ℕ) (h : n' ≠ n ∨ n < 2) (a c d b : V 1) (w : ⋀[ℂ]^n (Sys.Sp (V 1) m)) :
    U4 (embAt Cb 1 i m) (embAt Cb 1 k m) (embAt At 1 l m) (embAt At 1 j m) n n'
        ((a ⊗ₜ (c ⊗ₜ (d ⊗ₜ b))) ⊗ₜ w) = 0 := by
  rw [U4, compBlk_tmul, compBlk_tmul, compBlk_tmul]
  exact U4_aux0 m i j k l n n' a c d b w _ _ _ (by omega)

/-- **`tgtBlk` is the product of the four after the couplings.** -/
theorem tgtBlk_apply {m k1 k2 K : ℕ} (i j k l : ℕ) (h1 : IsTri 1 1 k1) (h2 : IsTri 1 1 k2) (hK : IsTri k1 k2 K)
    (n n' : ℕ) (e : V K) (w : ⋀[ℂ]^n (Sys.Sp (V 1) m)) :
    tgtBlk m k1 k2 K i j k l n n' (e ⊗ₜ w) =
      U4 (embAt Cb 1 i m) (embAt Cb 1 k m) (embAt At 1 l m) (embAt At 1 j m) n n'
        (shuf (TensorProduct.map ((sysU.coup 1 1).b k1 (labOfIsTri h1)) ((sysU.coup 1 1).b k2 (labOfIsTri h2))
          ((sysU.coup k1 k2).b K (labOfIsTri hK) e)) ⊗ₜ w) := by
  rw [tgtBlk, dite_eq_left ⟨h1, h2, hK⟩]
  rfl

end Hexpr
