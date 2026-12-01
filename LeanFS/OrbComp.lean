import LeanFS.OrbAnn

/-!
# The product of two operators orbital by orbital (stage D1, the rest)

Blocks that change the number of electrons by a fixed `d` (`IsShift`: creation `1`, annihilation `-1`, the identity
`0`) compose blockwise (`compBlk`). For two operators of the orbitals `E` and `F` together:
* `orbProd_comp` : **`orbProd p_B A B ∘ orbProd p_B' A' B' = (-1)^(p_B p_A') orbProd (p_B + p_B') (A A') (B B')`**,
  with `d_A' + p_A'` even (`p_A'` the parity of `A'`): moving `B` past `A'` gives the sign. This is the rule by which
  hexpr multiplies the operators of one orbital in the product over the orbitals.
-/

open TensorProduct exteriorPower

namespace Corep

variable {E F YA YA' YB YB' : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
variable [AddCommGroup YA] [Module ℂ YA] [AddCommGroup YA'] [Module ℂ YA']
variable [AddCommGroup YB] [Module ℂ YB] [AddCommGroup YB'] [Module ℂ YB']

/-- The blocks change the number of electrons by `d`. -/
def IsShift {Y : Type*} [AddCommGroup Y] [Module ℂ Y] (A : Blk Y E) (d : ℤ) : Prop :=
  ∀ k k' : ℕ, (k' : ℤ) ≠ k + d → A k k' = 0

lemma isShift_cBlk : IsShift (cBlk E) 1 := fun k k' h => cBlk_ne (by omega)

lemma isShift_idBlk : IsShift (idBlk E) 0 := fun k k' h => idBlk_ne (by omega)

lemma isShift_aBlk (β : Bil E) : IsShift (aBlk β) (-1) := fun k k' h => aBlk_ne β (by omega)

/-- **The blocks of a product**, `A` after `A'`, through the degree `k + d` in between. -/
noncomputable def compBlk (A : Blk YA E) (A' : Blk YA' E) (d : ℤ) : Blk (YA ⊗[ℂ] YA') E := fun k k'' =>
  A ((k : ℤ) + d).toNat k'' ∘ₗ (A' k ((k : ℤ) + d).toNat).lTensor YA ∘ₗ (TensorProduct.assoc ℂ YA YA' _).toLinearMap

lemma compBlk_tmul (A : Blk YA E) (A' : Blk YA' E) (d : ℤ) (k k'' : ℕ) (ya : YA) (ya' : YA') (x : ⋀[ℂ]^k E) :
    compBlk A A' d k k'' ((ya ⊗ₜ ya') ⊗ₜ x) = A ((k : ℤ) + d).toNat k'' (ya ⊗ₜ A' k ((k : ℤ) + d).toNat (ya' ⊗ₜ x)) :=
  rfl

lemma compBlk_zero {A : Blk YA E} {A' : Blk YA' E} {d : ℤ} (hA' : IsShift A' d) {k : ℕ} (hk : (k : ℤ) + d < 0)
    (k'' : ℕ) : compBlk A A' d k k'' = 0 := by
  unfold compBlk
  rw [hA' k _ (by omega)]
  simp

/-- The blocks of a product of intertwiners are intertwiners. -/
lemma comm_compBlk {G : Type*} [Group G] {anti : G → Bool} {hg : IsGrading anti} {ρ : Cor anti E}
    {υA : Cor anti YA} {υA' : Cor anti YA'} {A : Blk YA E} {A' : Blk YA' E}
    (hA : ∀ k k', Comm (υA.tprod (extCor hg ρ k)) (extCor hg ρ k') (A k k'))
    (hA' : ∀ k k', Comm (υA'.tprod (extCor hg ρ k)) (extCor hg ρ k') (A' k k')) (d : ℤ) (k k' : ℕ) :
    Comm ((υA.tprod υA').tprod (extCor hg ρ k)) (extCor hg ρ k') (compBlk A A' d k k') :=
  Comm.comp (hA _ _) (Comm.comp (comm_lTensor _ (hA' _ _)) (comm_assoc _ _ _))

/-- The coupled product of intertwiners is an intertwiner. -/
lemma comm_cplG {G : Type*} [Group G] {anti : G → Bool} {hg : IsGrading anti} {ρ : Cor anti E}
    {υA : Cor anti YA} {υA' : Cor anti YA'} {A : Blk YA E} {A' : Blk YA' E} {C : Type*} {X : C → Type*}
    [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)} {R : C → Type*}
    [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)] (K : Decomp (υA.tprod υA') τ R) (z : C)
    (p : R z) (hA : ∀ k k', Comm (υA.tprod (extCor hg ρ k)) (extCor hg ρ k') (A k k'))
    (hA' : ∀ k k', Comm (υA'.tprod (extCor hg ρ k)) (extCor hg ρ k') (A' k k')) (d : ℤ) (k k' : ℕ) :
    Comm ((τ z).tprod (extCor hg ρ k)) (extCor hg ρ k') (compBlk A A' d k k' ∘ₗ (K.b z p).rTensor _) :=
  Comm.comp (comm_compBlk hA hA' d k k') (comm_rTensor _ (K.hb z p))

/-- The sign of moving `B` past `A'`. -/
lemma sign_comp {pB pB' pA' k j : ℕ} {d : ℤ} (hp : Even (d + pA')) (hj : (j : ℤ) = k + d) :
    (-1 : ℤ) ^ (pB' * k) * (-1) ^ (pB * j) = (-1) ^ (pB * pA') * (-1) ^ ((pB + pB') * k) := by
  obtain ⟨t, ht⟩ := hp
  have hm : j % 2 = (k + pA') % 2 := by omega
  have e : (-1 : ℤ) ^ (pB * j) = (-1) ^ (pB * (k + pA')) := by
    rw [mul_comm, pow_mul, neg_one_pow_eq_pow_mod_two, hm, ← neg_one_pow_eq_pow_mod_two, ← pow_mul, mul_comm]
  rw [e]
  ring

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

/-- **The product of two operators orbital by orbital**: `orbProd p_B A B ∘ orbProd p_B' A' B'` is
`(-1)^(p_B p_A') orbProd (p_B + p_B') (A A') (B B')`, for `A'`, `B'` of shifts `d_A`, `d_B` and `d_A + p_A'` even. -/
theorem orbProd_comp {pB pB' pA' : ℕ} {dA dB : ℤ} {A : Blk YA E} {A' : Blk YA' E} {B : Blk YB F} {B' : Blk YB' F}
    (hA' : IsShift A' dA) (hB' : IsShift B' dB) (hp : Even (dA + pA')) {n n' n'' : ℕ}
    (hn : (n' : ℤ) = n + dA + dB) (ya : YA) (ya' : YA') (yb : YB) (yb' : YB') (w : ⋀[ℂ]^n (E × F)) :
    orbProd pB A B n' n'' ((ya ⊗ₜ yb) ⊗ₜ orbProd pB' A' B' n n' ((ya' ⊗ₜ yb') ⊗ₜ w)) =
      ((-1 : ℤ) ^ (pB * pA')) • orbProd (pB + pB') (compBlk A A' dA) (compBlk B B' dB) n n''
        (((ya ⊗ₜ ya') ⊗ₜ (yb ⊗ₜ yb')) ⊗ₜ w) := by
  refine LinearMap.congr_fun (orbProd_ext
    (orbProd pB A B n' n'' ∘ₗ TensorProduct.mk ℂ _ _ (ya ⊗ₜ yb) ∘ₗ orbProd pB' A' B' n n' ∘ₗ
      TensorProduct.mk ℂ _ _ (ya' ⊗ₜ yb'))
    (((-1 : ℤ) ^ (pB * pA')) • (orbProd (pB + pB') (compBlk A A' dA) (compBlk B B' dB) n n'' ∘ₗ
      TensorProduct.mk ℂ _ _ ((ya ⊗ₜ ya') ⊗ₜ (yb ⊗ₜ yb')))) fun i x z => ?_) w
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, TensorProduct.mk_apply]
  rw [orbProd_wed, orbProd_wed]
  by_cases hpos : 0 ≤ (i.1.1 : ℤ) + dA ∧ 0 ≤ (i.1.2 : ℤ) + dB
  · let j₀ : Occ n' := ⟨(((i.1.1 : ℤ) + dA).toNat, ((i.1.2 : ℤ) + dB).toNat),
      Finset.mem_antidiagonal.mpr (by have := i.h; omega)⟩
    rw [Finset.sum_eq_single j₀, tmul_smul, LinearMap.map_smul_of_tower, orbProd_wed, smul_smul]
    · simp only [compBlk_tmul, smul_smul]
      congr 1
      exact sign_comp hp (show ((j₀.1.1 : ℕ) : ℤ) = i.1.1 + dA by simp [j₀]; omega)
    · intro j _ hj
      by_cases h1 : (j.1.1 : ℤ) = i.1.1 + dA
      · have h2 : (j.1.2 : ℤ) ≠ i.1.2 + dB := fun h2 => hj (Subtype.ext (Prod.ext (by simp [j₀]; omega)
          (by simp [j₀]; omega)))
        rw [hB' _ _ h2]
        simp
      · rw [hA' _ _ h1]
        simp
    · simp
  · rcases not_and_or.mp hpos with h | h
    · rw [Finset.sum_eq_zero fun j _ => by rw [hA' _ _ (by omega)]; simp,
        Finset.sum_eq_zero fun j _ => by rw [compBlk_zero hA' (by omega)]; simp]
      simp
    · rw [Finset.sum_eq_zero fun j _ => by rw [hB' _ _ (by omega)]; simp,
        Finset.sum_eq_zero fun j _ => by rw [compBlk_zero hB' (by omega)]; simp]
      simp

end Corep
