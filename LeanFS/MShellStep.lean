import LeanFS.ShellTower
import LeanFS.CNine

/-!
# The factor of one step and the chain with multiplicity and complex numbers (relativistic stage, step 3)

`Sys` assumes that every product `x ⊗ y` contains `z` at most once (`uniq`) and that the self-intertwiners are real.
Its theorems on one step (`orb_step`, `red_step`) and on chains of shells (`shell_tower_red`) use `uniq` in two places
only: Wigner–Eckart (`red_coup`) and the step of the induction (`red_step`), where the sums over the couplings
`a ⊗ f → g` and `b ⊗ Φ → Ψ'` of the factor of one step (`stepVal`) have one term. Here the same theorems for a
`CMSys`: couplings **with multiplicity** and **complex** self-intertwiners (`D = ℂ`, no time reversal needed). The
sums run over all copy labels and the numbers are complex. `MShellReal` derives the real form for an `MSys`.

* `CMSys.mul`, `CMSys.csf` : the convention of a product, the CSFs of two shells (as `Sys.mul`, `Sys.csf`);
* `CMSys.red_coup` : **Wigner–Eckart with multiplicity**: `D'.a ∘ A ∘ (1 ⊗ D.b) = Σ_t r_t • coup.a t`;
* `CMSys.nineC` : the complex entry of the 9-Γ;
* `CMSys.orb_step` : **one step**: `(-1)^(p_B k) Σ_{ta, tb} r_A(ta) r_B(tb) · 9-Γ(ta, tb)`;
* `CMSys.stepVal`, `CMSys.red_step` : the factor of one step and the step of the induction;
* **`CMSys.shell_tower_red`** : the reduced elements between CSFs of any sequence of shells are the products of the
  factors of the steps (SE section 4 and 6 with copy labels; `Sys.shell_tower_red` with `uniq`). With one space for
  all shells it is the analogue of `tower_red`.
-/

open TensorProduct exteriorPower Corep

namespace CMSys

universe uG uX uE

variable {G : Type uG} [Group G] {anti : G → Bool} {C : Type} [DecidableEq C] {X : C → Type uX}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {L : C → C → C → Type} [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)]
variable [∀ x y, Fintype (Σ z, L x y z)] (S : CMSys τ L)

section Mul

variable {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W'] {ω : Cor anti W}
    {ω' : Cor anti W'}
variable {R R' : C → Type*} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]
variable [∀ x, Fintype (R' x)] [∀ x, DecidableEq (R' x)] [Fintype (Σ x, R' x)]

/-- **The convention of a product.** -/
noncomputable def mul (A : Decomp ω τ R) (B : Decomp ω' τ R') :
    Decomp (ω.tprod ω') τ (fun z => Σ x, R x × Σ y, R' y × L x y z) :=
  A.tree S.distinct fun x => B.rtree S.distinct fun y => S.coup x y

lemma mul_b (A : Decomp ω τ R) (B : Decomp ω' τ R') (z : C) {x y : C} (r : R x) (s : R' y) (p : L x y z) (u : X z) :
    (S.mul A B).b z ⟨x, r, y, s, p⟩ u = TensorProduct.map (A.b x r) (B.b y s) ((S.coup x y).b z p u) := by
  rw [← LinearMap.rTensor_comp_lTensor]; rfl

lemma mul_a (A : Decomp ω τ R) (B : Decomp ω' τ R') (z : C) {x y : C} (r : R x) (s : R' y) (p : L x y z)
    (t : W ⊗[ℂ] W') :
    (S.mul A B).a z ⟨x, r, y, s, p⟩ t = (S.coup x y).a z p (TensorProduct.map (A.a x r) (B.a y s) t) := by
  rw [← LinearMap.lTensor_comp_rTensor]; rfl

end Mul

section Csf

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] [AddCommGroup F] [Module ℂ F]
variable [FiniteDimensional ℂ F] {hg : IsGrading anti} {ρ : Cor anti E} {σ : Cor anti F}
variable {RE RF : ℕ → C → Type*} [∀ k x, Fintype (RE k x)] [∀ k x, DecidableEq (RE k x)] [∀ k, Fintype (Σ x, RE k x)]
variable [∀ k x, Fintype (RF k x)] [∀ k x, DecidableEq (RF k x)] [∀ k, Fintype (Σ x, RF k x)]

/-- **The CSFs of `n` electrons in two shells**, with the labels of `Sys.csf`. -/
noncomputable def csf (DE : ∀ k, Decomp (extCor hg ρ k) τ (RE k)) (DF : ∀ l, Decomp (extCor hg σ l) τ (RF l)) (n : ℕ) :
    Decomp (extCor hg (sumCor ρ σ) n) τ (Sys.CsfLab L RE RF n) :=
  Decomp.sumOf (fun i : Occ n => S.mul (DE i.1.1) (DF i.1.2)) (fun i => wed E F i.h) (wedPr E F n)
    (fun i => comm_wed hg ρ σ i.h) (comm_wedPr hg ρ σ) wed_complete wedPr_same fun _ _ h => wedPr_ne h

end Csf

section Step

variable {U U' V V' : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup U'] [Module ℂ U']
variable {ωU : Cor anti U} {ωU' : Cor anti U'}
variable {RU RU' : C → Type*}
variable [∀ x, Fintype (RU x)] [∀ x, DecidableEq (RU x)] [Fintype (Σ x, RU x)]
variable [∀ x, Fintype (RU' x)] [∀ x, DecidableEq (RU' x)] [Fintype (Σ x, RU' x)]

variable {S} in
/-- **Wigner–Eckart with multiplicity**: an operator between two conventions is the sum over the copies of the
coupling, each times its reduced element. -/
lemma red_coup {a f g : C} {D : Decomp ωU τ RU} {D' : Decomp ωU' τ RU'} {A : TOp τ a ωU ωU'} {r' : RU' g}
    {s : RU f} {rA : L a f g → ℂ}
    (hA : ∀ t w, (rmat (D.rtree S.distinct fun x => S.coup a x) D' A g r' ⟨f, s, t⟩).1 w = rA t • w) :
    D'.a g r' ∘ₗ A.1 ∘ₗ (D.b f s).lTensor (X a) = ∑ t, rA t • (S.coup a f).a g t :=
  TensorProduct.ext' fun x u => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.lTensor_tmul,
      wigner_eckart_left S.distinct D D' (fun x => S.coup a x) A g r' f s x u, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun t _ => by rw [hA]; rfl

/-- The complex value of an entry of the 9-Γ. -/
noncomputable def nineC (a b f Φ u g : C) (ta : L a f g) (Ψ' : C) (tb : L b Φ Ψ') (t' : L g Ψ' u) (θ : C)
    (s : L a b θ) (Φk : C) (tk : L f Φ Φk) (top : L θ Φk u) : ℂ :=
  Classical.choose (S.scal (nine S.distinct (S.data9 a b f Φ) u ⟨g, ta, Ψ', tb, t'⟩ ⟨θ, s, Φk, tk, top⟩).2)

lemma nineC_spec (a b f Φ u g : C) (ta : L a f g) (Ψ' : C) (tb : L b Φ Ψ') (t' : L g Ψ' u) (θ : C) (s : L a b θ)
    (Φk : C) (tk : L f Φ Φk) (top : L θ Φk u) (v : X u) :
    (nine S.distinct (S.data9 a b f Φ) u ⟨g, ta, Ψ', tb, t'⟩ ⟨θ, s, Φk, tk, top⟩).1 v
      = S.nineC a b f Φ u g ta Ψ' tb t' θ s Φk tk top • v :=
  Classical.choose_spec (S.scal (nine S.distinct (S.data9 a b f Φ) u ⟨g, ta, Ψ', tb, t'⟩ ⟨θ, s, Φk, tk, top⟩).2) v

/-- The 9-Γ from the reduced elements of one pair of copies. -/
lemma nine_core {a b f Φ g Ψ' θ Φk Ψk : C} (s : L a b θ) (ta : L a f g) (tb : L b Φ Ψ') (tk : L f Φ Φk)
    (top : L θ Φk Ψk) (t' : L g Ψ' Ψk) (v : X Ψk) :
    (S.coup g Ψ').a Ψk t' (TensorProduct.map ((S.coup a f).a g ta) ((S.coup b Φ).a Ψ' tb)
      (TensorProduct.tensorTensorTensorComm ℂ (X a) (X b) (X f) (X Φ)
        (TensorProduct.map ((S.coup a b).b θ s) ((S.coup f Φ).b Φk tk) ((S.coup θ Φk).b Ψk top v))))
      = S.nineC a b f Φ Ψk g ta Ψ' tb t' θ s Φk tk top • v := by
  rw [← nineC_spec, nine_apply, tTTC_midSwap]
  rfl

/-- The 9-Γ from the reduced elements: the sums over the copies of `a ⊗ f → g` and `b ⊗ Φ → Ψ'`. -/
lemma nine_core_sum {a b f Φ g Ψ' θ Φk Ψk : C} (s : L a b θ) (tk : L f Φ Φk) (top : L θ Φk Ψk) (t' : L g Ψ' Ψk)
    (rA : L a f g → ℂ) (rB : L b Φ Ψ' → ℂ) (v : X Ψk) :
    (S.coup g Ψ').a Ψk t' (TensorProduct.map (∑ ta, rA ta • (S.coup a f).a g ta) (∑ tb, rB tb • (S.coup b Φ).a Ψ' tb)
      (TensorProduct.tensorTensorTensorComm ℂ (X a) (X b) (X f) (X Φ)
        (TensorProduct.map ((S.coup a b).b θ s) ((S.coup f Φ).b Φk tk) ((S.coup θ Φk).b Ψk top v))))
      = (∑ ta, ∑ tb, rA ta * rB tb * S.nineC a b f Φ Ψk g ta Ψ' tb t' θ s Φk tk top) • v := by
  have e : TensorProduct.map (∑ ta, rA ta • (S.coup a f).a g ta) (∑ tb, rB tb • (S.coup b Φ).a Ψ' tb)
      = ∑ ta, ∑ tb, (rA ta * rB tb) • TensorProduct.map ((S.coup a f).a g ta) ((S.coup b Φ).a Ψ' tb) := by
    rw [← TensorProduct.mapBilinear_apply]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, TensorProduct.mapBilinear_apply,
      smul_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
  rw [e]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, nine_core, Finset.sum_smul, smul_smul]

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

/-- **The operator `(A B)^θ` built orbital by orbital**, with the fermion sign `(-1)^(p_B k)`. -/
noncomputable def orbOp (θ : C) (s : L a b θ) (pB n n' : ℕ) :
    TOp τ θ (extCor hg (sumCor ρ σ) n) (extCor hg (sumCor ρ σ) n') :=
  ⟨orbProd pB A B n n' ∘ₗ ((S.coup a b).b θ s).rTensor _,
    Comm.comp (comm_orbProd hg pB hA hB n n') (comm_rTensor _ ((S.coup a b).hb θ s))⟩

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

/-- **One step of Sasaki's recursion with multiplicity**: between CSFs with one more shell, the reduced element of
`(A B)^θ` is `(-1)^(p_B k) Σ_{ta, tb} r_A(ta) r_B(tb)` times the entry of the 9-Γ of `a, b, f, Φ` with the copies
`ta`, `tb`. -/
theorem orb_step {θ f Φ g Ψ' Φk Ψk : C} {n n' : ℕ} (pB : ℕ) (i : Occ n) (j : Occ n') (s : L a b θ)
    (tk : L f Φ Φk) (top : L θ Φk Ψk) (t' : L g Ψ' Ψk)
    (s₀ : RE i.1.1 f) (s₂ : RF i.1.2 Φ) (r' : RE j.1.1 g) (s' : RF j.1.2 Ψ') {rA : L a f g → ℂ}
    {rB : L b Φ Ψ' → ℂ}
    (hrA : ∀ ta w, (rmat ((DE i.1.1).rtree S.distinct fun x => S.coup a x) (DE j.1.1) ⟨A i.1.1 j.1.1, hA _ _⟩ g r'
      ⟨f, s₀, ta⟩).1 w = rA ta • w)
    (hrB : ∀ tb w, (rmat ((DF i.1.2).rtree S.distinct fun x => S.coup b x) (DF j.1.2) ⟨B i.1.2 j.1.2, hB _ _⟩ Ψ' s'
      ⟨Φ, s₂, tb⟩).1 w = rB tb • w) (v : X Ψk) :
    (rmat ((S.csf DE DF n).rtree S.distinct fun x => S.coup θ x) (S.csf DE DF n') (S.orbOp hA hB θ s pB n n') Ψk
      ⟨j, g, r', Ψ', s', t'⟩ ⟨Φk, ⟨i, f, s₀, Φ, s₂, tk⟩, top⟩).1 v
      = (((-1 : ℂ) ^ (pB * i.1.1)) *
          ∑ ta, ∑ tb, rA ta * rB tb * S.nineC a b f Φ Ψk g ta Ψ' tb t' θ s Φk tk top) • v := by
  rw [S.orb_reduce hA hB pB i j s tk top t' s₀ s₂ r' s' v, red_coup hrA, red_coup hrB, nine_core_sum,
    ← Int.cast_smul_eq_zsmul ℂ, smul_smul]
  push_cast
  rfl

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

/-- The reduced elements of blocks between conventions are given by `v` (complex numbers). -/
def RedIs {F : Type*} [AddCommGroup F] [Module ℂ F] {σ : Cor anti F} {RF : ℕ → C → Type*} [∀ k x, Fintype (RF k x)]
    [∀ k x, DecidableEq (RF k x)] [∀ k, Fintype (Σ x, RF k x)] (DF : ∀ l, Decomp (extCor hg σ l) τ (RF l)) {b : C}
    {B : Blk (X b) F} (hB : ∀ l l', Comm ((τ b).tprod (extCor hg σ l)) (extCor hg σ l') (B l l'))
    (v : ∀ l l' (y : C), RF l' y → ∀ x, RF l x → L b x y → ℂ) : Prop :=
  ∀ l l' y (r' : RF l' y) x (s : RF l x) (t : L b x y) (w : X y),
    (rmat ((DF l).rtree S.distinct fun x => S.coup b x) (DF l') ⟨B l l', hB l l'⟩ y r' ⟨x, s, t⟩).1 w = v l l' y r' x s t • w

/-- **The operator built shell by shell as blocks**, so that it can be the `B` of the next shell. -/
noncomputable def orbBlk (θ : C) (s : L a b θ) (pB : ℕ) : Blk (X θ) (E × F) := fun n n' =>
  (S.orbOp hA hB θ s pB n n').1

lemma comm_orbBlk (θ : C) (s : L a b θ) (pB : ℕ) (n n' : ℕ) :
    Comm ((τ θ).tprod (extCor hg (sumCor ρ σ) n)) (extCor hg (sumCor ρ σ) n') (S.orbBlk hA hB θ s pB n n') :=
  (S.orbOp hA hB θ s pB n n').2

/-- **The factor of one step with multiplicity**: `(-1)^(p_B k) Σ_{ta, tb} r_A r_B (9-Γ)`, the sums over **all
copies** of `a ⊗ f → g` and `b ⊗ Φ → Ψ'`. -/
noncomputable def stepVal {θ : C} (s : L a b θ) (pB : ℕ) (vA : ∀ k k' (y : C), RE k' y → ∀ x, RE k x → L a x y → ℂ)
    (vB : ∀ l l' (y : C), RF l' y → ∀ x, RF l x → L b x y → ℂ) :
    ∀ n n' (Ψk : C), Sys.CsfLab L RE RF n' Ψk → ∀ Φk, Sys.CsfLab L RE RF n Φk → L θ Φk Ψk → ℂ
  | _, _, Ψk, ⟨_j, g, r', Ψ', s', t'⟩, Φk, ⟨i, f, s₀, Φ, s₂, tk⟩, top =>
    (-1) ^ (pB * i.1.1) * ∑ ta : L a f g, ∑ tb : L b Φ Ψ',
      vA _ _ g r' f s₀ ta * vB _ _ Ψ' s' Φ s₂ tb * S.nineC a b f Φ Ψk g ta Ψ' tb t' θ s Φk tk top

/-- **The step of the induction over the shells, with multiplicity**: if the reduced elements of `A` and `B` are
`v_A`, `v_B`, those of `orbBlk A B` between the CSFs with one more shell are `stepVal v_A v_B`. -/
theorem red_step {θ : C} (s : L a b θ) (pB : ℕ) {vA : ∀ k k' (y : C), RE k' y → ∀ x, RE k x → L a x y → ℂ}
    {vB : ∀ l l' (y : C), RF l' y → ∀ x, RF l x → L b x y → ℂ} (hvA : S.RedIs DE hA vA) (hvB : S.RedIs DF hB vB) :
    S.RedIs (S.csf DE DF) (S.comm_orbBlk hA hB θ s pB) (S.stepVal s pB vA vB) := by
  rintro n n' Ψk ⟨j, g, r', Ψ', s', t'⟩ Φk ⟨i, f, s₀, Φ, s₂, tk⟩ top w
  exact S.orb_step hA hB pB i j s tk top t' s₀ s₂ r' s' (hvA _ _ g r' f s₀) (hvB _ _ Ψ' s' Φ s₂) w

end Step

/-! ### Chains of shells -/

section Tower

variable {E : ℕ → Type uE} [∀ j, AddCommGroup (E j)] [∀ j, Module ℂ (E j)] [∀ j, FiniteDimensional ℂ (E j)]
variable {hg : IsGrading anti} {ρ : ∀ j, Cor anti (E j)}
variable {RE : ℕ → ℕ → C → Type}
variable [∀ j k x, Fintype (RE j k x)] [∀ j k x, DecidableEq (RE j k x)] [∀ j k, Fintype (Σ x, RE j k x)]
variable (DE : ∀ j k, Decomp (extCor hg (ρ j) k) τ (RE j k))

/-- **The CSFs of the shells `0 … m`**: shell `m` over the CSFs of the shells below (labels `Sys.RH`). -/
noncomputable def DH : ∀ m l, Decomp (extCor hg (Sys.corH ρ m) l) τ (Sys.RH (L := L) RE m l)
  | 0 => DE 0
  | m + 1 => S.csf (DE (m + 1)) (DH m)

variable {a : ℕ → C} {A : ∀ j, Blk (X (a j)) (E j)}
variable (hA : ∀ j k k', Comm ((τ (a j)).tprod (extCor hg (ρ j) k)) (extCor hg (ρ j) k') (A j k k'))
variable {θ : ℕ → C} {B₀ : Blk (X (θ 0)) (E 0)}
variable (hB₀ : ∀ k k', Comm ((τ (θ 0)).tprod (extCor hg (ρ 0) k)) (extCor hg (ρ 0) k') (B₀ k k'))
variable (s : ∀ m, L (a (m + 1)) (θ m) (θ (m + 1))) (pB : ℕ → ℕ)

/-- **The operator on the shells `0 … m`**: `B₀` on shell `0`, then `A j` on shell `j`, coupled by `s (j - 1)`. -/
noncomputable def hTowerOp : ∀ m, {B : Blk (X (θ m)) (Sys.SpH E m) //
    ∀ l l', Comm ((τ (θ m)).tprod (extCor hg (Sys.corH ρ m) l)) (extCor hg (Sys.corH ρ m) l') (B l l')}
  | 0 => ⟨B₀, hB₀⟩
  | m + 1 => ⟨S.orbBlk (hA (m + 1)) (hTowerOp m).2 (θ (m + 1)) (s m) (pB m),
      S.comm_orbBlk (hA (m + 1)) (hTowerOp m).2 (θ (m + 1)) (s m) (pB m)⟩

variable (vA : ∀ j k k' (y : C), RE j k' y → ∀ x, RE j k x → L (a j) x y → ℂ)
variable (vB₀ : ∀ k k' (y : C), RE 0 k' y → ∀ x, RE 0 k x → L (θ 0) x y → ℂ)

/-- **The product of the factors of the steps**, from the reduced elements of the operators of each shell. -/
noncomputable def hTowerVal :
    ∀ m, (∀ l l' (y : C), Sys.RH (L := L) RE m l' y → ∀ x, Sys.RH (L := L) RE m l x → L (θ m) x y → ℂ)
  | 0 => vB₀
  | m + 1 => S.stepVal (s m) (pB m) (vA (m + 1)) (hTowerVal m)

/-- **The product over the shells, with multiplicity and complex numbers** (SE sections 4 and 6 with copy labels):
between the CSFs of the shells `0 … m` the reduced elements of the operator built shell by shell are the products
`hTowerVal m` of the factors of the steps, if those of the operators of each shell are `vA j` and `vB₀`. -/
theorem shell_tower_red {vA} {vB₀} (hvA : ∀ j, S.RedIs (DE j) (hA j) (vA j)) (hvB₀ : S.RedIs (DE 0) hB₀ vB₀) :
    ∀ m, S.RedIs (S.DH DE m) (S.hTowerOp hA hB₀ s pB m).2 (S.hTowerVal s pB vA vB₀ m)
  | 0 => hvB₀
  | m + 1 => S.red_step (hA (m + 1)) (S.hTowerOp hA hB₀ s pB m).2 (s m) (pB m) (hvA (m + 1))
      (shell_tower_red hvA hvB₀ m)

end Tower

end CMSys
