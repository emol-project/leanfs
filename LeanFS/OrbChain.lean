import LeanFS.OrbStep

/-!
# Sasaki's recursion as an induction over the orbitals (stage D, the rest)

The operator built orbital by orbital is again an operator of blocks (`orbBlk`), so the step `orb_step` can be
repeated, one orbital at a time. Here the step is stated so that it **preserves the statement "the reduced
elements are given by `v`"** (`RedIs`):
* `orb_reduce` : the reduced element of `orbOp` through the reduced blocks of `A` and `B` (the first half of
  `orb_step`), and `orb_zero` : zero when `a ⊗ f → g` or `b ⊗ Φ → Ψ'` has no coupling.
* `nineR` : the real value of an entry of the 9-Γ (`nine_real`).
* `stepVal` : `(-1)^(p_B k) ∑ r_A r_B (9-Γ)`, the sums over the (at most one) couplings.
* `red_step` : **if the reduced elements of `A` (one orbital) and of `B` (the orbitals below) are `v_A`, `v_B`, then
  those of `orbBlk A B` between the CSFs with one more orbital are `stepVal v_A v_B`.** By induction over the
  orbitals, the reduced element between CSFs of `m` orbitals is the product of the `m` factors of the steps: hexpr's
  `⟨Ψ‖Θ‖Φ⟩ = ∏ L_j` (with the normalization of `orb_step_su2`, checked in `check_hexpr_lj.py`).
-/

open TensorProduct exteriorPower Corep

namespace Sys

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} [DecidableEq C] {X : C → Type*}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {L : C → C → C → Type*} [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)]
variable [∀ x y, Fintype (Σ z, L x y z)] (S : Sys τ L)
variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
variable {hg : IsGrading anti} {ρ : Cor anti E} {σ : Cor anti F}
variable {RE RF : ℕ → C → Type*} [∀ k x, Fintype (RE k x)] [∀ k x, DecidableEq (RE k x)]
variable [∀ k, Fintype (Σ x, RE k x)] [∀ k x, Fintype (RF k x)] [∀ k x, DecidableEq (RF k x)]
variable [∀ k, Fintype (Σ x, RF k x)]
variable {DE : ∀ k, Decomp (extCor hg ρ k) τ (RE k)} {DF : ∀ l, Decomp (extCor hg σ l) τ (RF l)}
variable {a b : C} {A : Blk (X a) E} {B : Blk (X b) F}
variable (hA : ∀ k k', Comm ((τ a).tprod (extCor hg ρ k)) (extCor hg ρ k') (A k k'))
variable (hB : ∀ l l', Comm ((τ b).tprod (extCor hg σ l)) (extCor hg σ l') (B l l'))

/-- The reduced element of `orbOp` through the reduced blocks of `A` and `B`. -/
lemma orb_reduce {θ f Φ g Ψ' Φk Ψk : C} {n n' : ℕ} (pB : ℕ) (i : Occ n) (j : Occ n') (s : L a b θ)
    (tk : L f Φ Φk) (top : L θ Φk Ψk) (t' : L g Ψ' Ψk) (s₀ : RE i.1.1 f) (s₂ : RF i.1.2 Φ) (r' : RE j.1.1 g)
    (s' : RF j.1.2 Ψ') (v : X Ψk) :
    (rmat ((S.csf DE DF n).rtree S.distinct fun x => S.coup θ x) (S.csf DE DF n') (S.orbOp hA hB θ s pB n n') Ψk
      ⟨j, g, r', Ψ', s', t'⟩ ⟨Φk, ⟨i, f, s₀, Φ, s₂, tk⟩, top⟩).1 v
      = ((-1 : ℤ) ^ (pB * i.1.1)) • (S.coup g Ψ').a Ψk t' (TensorProduct.map
          ((DE j.1.1).a g r' ∘ₗ A i.1.1 j.1.1 ∘ₗ ((DE i.1.1).b f s₀).lTensor (X a))
          ((DF j.1.2).a Ψ' s' ∘ₗ B i.1.2 j.1.2 ∘ₗ ((DF i.1.2).b Φ s₂).lTensor (X b))
          (TensorProduct.tensorTensorTensorComm ℂ (X a) (X b) (X f) (X Φ)
            (TensorProduct.map ((S.coup a b).b θ s) ((S.coup f Φ).b Φk tk) ((S.coup θ Φk).b Ψk top v)))) := by
  have h1 : ∀ z : X θ ⊗[ℂ] X Φk, (S.csf DE DF n').a Ψk ⟨j, g, r', Ψ', s', t'⟩ (orbProd pB A B n n'
      (((S.coup a b).b θ s).rTensor _ (((S.csf DE DF n).b Φk ⟨i, f, s₀, Φ, s₂, tk⟩).lTensor (X θ) z)))
      = ((-1 : ℤ) ^ (pB * i.1.1)) • (S.coup g Ψ').a Ψk t' (TensorProduct.map
          ((DE j.1.1).a g r' ∘ₗ A i.1.1 j.1.1 ∘ₗ ((DE i.1.1).b f s₀).lTensor (X a))
          ((DF j.1.2).a Ψ' s' ∘ₗ B i.1.2 j.1.2 ∘ₗ ((DF i.1.2).b Φ s₂).lTensor (X b))
          (TensorProduct.tensorTensorTensorComm ℂ (X a) (X b) (X f) (X Φ)
            (TensorProduct.map ((S.coup a b).b θ s) ((S.coup f Φ).b Φk tk) z))) := fun z => by
    induction z using TensorProduct.inductionOn with
    | add z z' h h' => simp only [map_add, h, h', smul_add]
    | tmul x y =>
      have hb : (S.csf DE DF n).b Φk ⟨i, f, s₀, Φ, s₂, tk⟩ y = wed E F i.h (TensorProduct.map ((DE i.1.1).b f s₀)
          ((DF i.1.2).b Φ s₂) ((S.coup f Φ).b Φk tk y)) :=
        congrArg (wed E F i.h) (S.mul_b _ _ Φk s₀ s₂ tk y)
      rw [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, hb, orbProd_wed', map_zsmul]
      congr 1
      change (S.mul (DE j.1.1) (DF j.1.2)).a Ψk ⟨g, r', Ψ', s', t'⟩ (wedPr E F n' j _) = _
      rw [map_sum, Finset.sum_eq_single j (fun j' _ hj' => wedPr_ne (Ne.symm hj') _) (by simp), wedPr_same,
        S.mul_a, ← tTTC_nat]
      rfl
  exact h1 _

include S in
/-- Without a coupling `a ⊗ f → g` the reduced block of `A` is zero. -/
lemma red_zero {ωU ωU' : Type*} [AddCommGroup ωU] [Module ℂ ωU] [AddCommGroup ωU'] [Module ℂ ωU']
    {ρU : Cor anti ωU} {ρU' : Cor anti ωU'} {RU RU' : C → Type*} [∀ x, Fintype (RU x)] [∀ x, DecidableEq (RU x)]
    [Fintype (Σ x, RU x)] [∀ x, Fintype (RU' x)] [∀ x, DecidableEq (RU' x)] [Fintype (Σ x, RU' x)]
    {a f g : C} {D : Decomp ρU τ RU} {D' : Decomp ρU' τ RU'} (T : TOp τ a ρU ρU') (r' : RU' g) (s : RU f)
    (h : IsEmpty (L a f g)) : D'.a g r' ∘ₗ T.1 ∘ₗ (D.b f s).lTensor (X a) = 0 :=
  TensorProduct.ext' fun x u => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.lTensor_tmul,
      wigner_eckart_left S.distinct D D' (fun x => S.coup a x) T g r' f s x u, Finset.univ_eq_empty, Finset.sum_empty]
    rfl

/-- The real value of an entry of the 9-Γ. -/
noncomputable def nineR (a b f Φ u g : C) (ta : L a f g) (Ψ' : C) (tb : L b Φ Ψ') (t' : L g Ψ' u) (θ : C) (s : L a b θ)
    (Φk : C) (tk : L f Φ Φk) (top : L θ Φk u) : ℝ :=
  Classical.choose (S.nine_real (S.data9 a b f Φ) u ⟨g, ta, Ψ', tb, t'⟩ ⟨θ, s, Φk, tk, top⟩)

lemma nineR_spec (a b f Φ u g : C) (ta : L a f g) (Ψ' : C) (tb : L b Φ Ψ') (t' : L g Ψ' u) (θ : C) (s : L a b θ)
    (Φk : C) (tk : L f Φ Φk) (top : L θ Φk u) (v : X u) :
    (nine S.distinct (S.data9 a b f Φ) u ⟨g, ta, Ψ', tb, t'⟩ ⟨θ, s, Φk, tk, top⟩).1 v
      = (S.nineR a b f Φ u g ta Ψ' tb t' θ s Φk tk top : ℂ) • v :=
  Classical.choose_spec (S.nine_real (S.data9 a b f Φ) u ⟨g, ta, Ψ', tb, t'⟩ ⟨θ, s, Φk, tk, top⟩) v

/-- The reduced elements of blocks between conventions are given by `v`. -/
def RedIs {F : Type*} [AddCommGroup F] [Module ℂ F] {σ : Cor anti F} {RF : ℕ → C → Type*} [∀ k x, Fintype (RF k x)]
    [∀ k x, DecidableEq (RF k x)] [∀ k, Fintype (Σ x, RF k x)] (DF : ∀ l, Decomp (extCor hg σ l) τ (RF l)) {b : C}
    {B : Blk (X b) F} (hB : ∀ l l', Comm ((τ b).tprod (extCor hg σ l)) (extCor hg σ l') (B l l'))
    (v : ∀ l l' (y : C), RF l' y → ∀ x, RF l x → L b x y → ℝ) : Prop :=
  ∀ l l' y (r' : RF l' y) x (s : RF l x) (t : L b x y) (w : X y),
    (rmat ((DF l).rtree S.distinct fun x => S.coup b x) (DF l') ⟨B l l', hB l l'⟩ y r' ⟨x, s, t⟩).1 w =
      (v l l' y r' x s t : ℂ) • w

/-- **The operator built orbital by orbital as blocks**, so that it can be the `B` of the next orbital. -/
noncomputable def orbBlk (θ : C) (s : L a b θ) (pB : ℕ) : Blk (X θ) (E × F) := fun n n' =>
  (S.orbOp hA hB θ s pB n n').1

lemma comm_orbBlk (θ : C) (s : L a b θ) (pB : ℕ) (n n' : ℕ) :
    Comm ((τ θ).tprod (extCor hg (sumCor ρ σ) n)) (extCor hg (sumCor ρ σ) n') (S.orbBlk hA hB θ s pB n n') :=
  (S.orbOp hA hB θ s pB n n').2

/-- **The factor of one step**: `(-1)^(p_B k) ∑ r_A r_B (9-Γ)`, the sums over the couplings `a ⊗ f → g`,
`b ⊗ Φ → Ψ'`. -/
noncomputable def stepVal {θ : C} (s : L a b θ) (pB : ℕ) (vA : ∀ k k' (y : C), RE k' y → ∀ x, RE k x → L a x y → ℝ)
    (vB : ∀ l l' (y : C), RF l' y → ∀ x, RF l x → L b x y → ℝ) :
    ∀ n n' (Ψk : C), Sys.CsfLab L RE RF n' Ψk → ∀ Φk, Sys.CsfLab L RE RF n Φk → L θ Φk Ψk → ℝ
  | _, _, Ψk, ⟨_j, g, r', Ψ', s', t'⟩, Φk, ⟨i, f, s₀, Φ, s₂, tk⟩, top =>
    (-1) ^ (pB * i.1.1) * ∑ ta : L a f g, ∑ tb : L b Φ Ψ',
      vA _ _ g r' f s₀ ta * vB _ _ Ψ' s' Φ s₂ tb * S.nineR a b f Φ Ψk g ta Ψ' tb t' θ s Φk tk top

/-- **The step of the induction over the orbitals**: if the reduced elements of `A` and `B` are `v_A`, `v_B`, those of
`orbBlk A B` between the CSFs with one more orbital are `stepVal v_A v_B`. -/
theorem red_step {θ : C} (s : L a b θ) (pB : ℕ) {vA : ∀ k k' (y : C), RE k' y → ∀ x, RE k x → L a x y → ℝ}
    {vB : ∀ l l' (y : C), RF l' y → ∀ x, RF l x → L b x y → ℝ} (hvA : S.RedIs DE hA vA) (hvB : S.RedIs DF hB vB) :
    S.RedIs (S.csf DE DF) (S.comm_orbBlk hA hB θ s pB) (S.stepVal s pB vA vB) := by
  rintro n n' Ψk ⟨j, g, r', Ψ', s', t'⟩ Φk ⟨i, f, s₀, Φ, s₂, tk⟩ top w
  change (rmat ((S.csf DE DF n).rtree S.distinct fun x => S.coup θ x) (S.csf DE DF n') (S.orbOp hA hB θ s pB n n')
    Ψk ⟨j, g, r', Ψ', s', t'⟩ ⟨Φk, ⟨i, f, s₀, Φ, s₂, tk⟩, top⟩).1 w = _
  simp only [stepVal]
  rcases isEmpty_or_nonempty (L a f g) with ha | hta
  · rw [orb_reduce, red_zero S ⟨A i.1.1 j.1.1, hA _ _⟩ r' s₀ ha, TensorProduct.map_zero_left]
    simp
  rcases isEmpty_or_nonempty (L b Φ Ψ') with hb | htb
  · rw [orb_reduce, red_zero S ⟨B i.1.2 j.1.2, hB _ _⟩ s' s₂ hb, TensorProduct.map_zero_right]
    simp
  obtain ⟨ta⟩ := hta
  obtain ⟨tb⟩ := htb
  rw [S.orb_step hA hB pB i j s ta tb tk top t' s₀ s₂ r' s' (hvA _ _ g r' f s₀ ta) (hvB _ _ Ψ' s' Φ s₂ tb) w,
    nineR_spec, Fintype.sum_eq_single ta fun x hx => absurd (S.uniq x ta) hx,
    Fintype.sum_eq_single tb fun x hx => absurd (S.uniq x tb) hx, smul_smul]
  push_cast
  ring_nf

end Sys
