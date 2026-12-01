import LeanFS.NineOp
import LeanFS.OrbProd
import LeanFS.NineSU2

/-!
# One step of Sasaki's recursion (stage D3)

CSFs with one more orbital `E` (on the left) over the CSFs of the orbitals `F` (`Sys.csf`), and an operator built
orbital by orbital, `A` on `E` and `B` on `F`, coupled to `θ` with the fermion sign (`orbOp`). Between such CSFs its
reduced matrix element is **`(-1)^(p_B k) r_A r_B` times the entry of the 9-Γ**, with `r_A`, `r_B` the reduced
elements of the blocks of `A` and `B` between the occupations of the ket and the bra, `k` the electrons in `E` in the
ket: the recursion of hexpr, `⟨Ψ̃_k Θ_k Φ_k⟩ = (-1)^(n(Θ_{k-1}) n(f_k)) (9-Γ) ⟨g̃ h f⟩ ⟨Ψ̃_{k-1} Θ_{k-1} Φ_{k-1}⟩`,
in the Lean normalization of the couplings.
* `orbProd_wed'`, `tTTC_nat` : the value on `wed t`, and naturality of the exchange.
* `orbOp` : the coupled operator; `Sys.nine_core` : the 9-Γ from the reduced elements.
* `Sys.orb_step` : **one step of the recursion.**
* `orb_step_su2` : for SU(2), the 9-Γ by `nine_sixj`: the ratio of the norms `μ`, `√((θ+1)(Φ_k+1)(g+1)(Ψ'+1))` and the
  double sum of four 6j symbols (= the 9j, `check_ninej.py`). With the unitary couplings (`coup.b = μ CG`) the `μ` go
  into the reduced elements and this is hexpr's `L_j` (checked numerically in `check_hexpr_lj.py`).
-/

open TensorProduct exteriorPower Corep

namespace Corep

variable {G : Type*} [Group G] {anti : G → Bool}
variable {E F YA YB : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
variable [AddCommGroup YA] [Module ℂ YA] [AddCommGroup YB] [Module ℂ YB]

lemma orbProd_wed' [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] (pB : ℕ) (A : Blk YA E) (B : Blk YB F)
    {n : ℕ} (n' : ℕ) (i : Occ n) (y : YA ⊗[ℂ] YB) (t : ⋀[ℂ]^i.1.1 E ⊗[ℂ] ⋀[ℂ]^i.1.2 F) :
    orbProd pB A B n n' (y ⊗ₜ wed E F i.h t)
      = ((-1 : ℤ) ^ (pB * i.1.1)) • ∑ j : Occ n', wed E F j.h (TensorProduct.map (A i.1.1 j.1.1) (B i.1.2 j.1.2)
          (TensorProduct.tensorTensorTensorComm ℂ YA YB _ _ (y ⊗ₜ t))) := by
  simp only [orbProd, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.lTensor_tmul]
  rw [Finset.sum_eq_single i]
  · rw [wedPr_same, Finset.smul_sum]
    rfl
  · intro i' _ hi'
    rw [wedPr_ne hi']
    simp
  · simp

/-- Naturality of `tensorTensorTensorComm` with respect to maps of the last two factors. -/
lemma tTTC_nat {P Q U V U' V' P' Q' : Type*} [AddCommGroup P] [Module ℂ P] [AddCommGroup Q] [Module ℂ Q]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V] [AddCommGroup U'] [Module ℂ U']
    [AddCommGroup V'] [Module ℂ V'] [AddCommGroup P'] [Module ℂ P'] [AddCommGroup Q'] [Module ℂ Q']
    (A : YA ⊗[ℂ] U →ₗ[ℂ] U') (B : YB ⊗[ℂ] V →ₗ[ℂ] V') (Pb : P →ₗ[ℂ] U) (Qb : Q →ₗ[ℂ] V)
    (Pa : U' →ₗ[ℂ] P') (Qa : V' →ₗ[ℂ] Q') (y : (YA ⊗[ℂ] YB) ⊗[ℂ] (P ⊗[ℂ] Q)) :
    TensorProduct.map Pa Qa (TensorProduct.map A B (TensorProduct.tensorTensorTensorComm ℂ YA YB U V
      ((TensorProduct.map Pb Qb).lTensor (YA ⊗[ℂ] YB) y)))
      = TensorProduct.map (Pa ∘ₗ A ∘ₗ Pb.lTensor YA) (Qa ∘ₗ B ∘ₗ Qb.lTensor YB)
          (TensorProduct.tensorTensorTensorComm ℂ YA YB P Q y) := by
  have h : TensorProduct.map Pa Qa ∘ₗ TensorProduct.map A B ∘ₗ
      (TensorProduct.tensorTensorTensorComm ℂ YA YB U V).toLinearMap ∘ₗ (TensorProduct.map Pb Qb).lTensor _
      = TensorProduct.map (Pa ∘ₗ A ∘ₗ Pb.lTensor YA) (Qa ∘ₗ B ∘ₗ Qb.lTensor YB) ∘ₗ
          (TensorProduct.tensorTensorTensorComm ℂ YA YB P Q).toLinearMap :=
    TensorProduct.ext_fourfold' fun a b p q => by simp
  exact LinearMap.congr_fun h y

end Corep

namespace Sys

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} [DecidableEq C] {X : C → Type*}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {L : C → C → C → Type*} [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)]
variable [∀ x y, Fintype (Σ z, L x y z)] (S : Sys τ L)

/-- The 9-Γ from the reduced elements: `(r_A coup.a) ⊗ (r_B coup.a)` after the exchange. -/
lemma nine_core {a b f Φ g Ψ' θ Φk Ψk : C} (s : L a b θ) (ta : L a f g) (tb : L b Φ Ψ') (tk : L f Φ Φk)
    (top : L θ Φk Ψk) (t' : L g Ψ' Ψk) (rA rB : ℝ) (v : X Ψk) :
    (S.coup g Ψ').a Ψk t' (TensorProduct.map ((rA : ℂ) • (S.coup a f).a g ta) ((rB : ℂ) • (S.coup b Φ).a Ψ' tb)
      (TensorProduct.tensorTensorTensorComm ℂ (X a) (X b) (X f) (X Φ)
        (TensorProduct.map ((S.coup a b).b θ s) ((S.coup f Φ).b Φk tk) ((S.coup θ Φk).b Ψk top v))))
      = ((rA * rB : ℝ) : ℂ) • (nine S.distinct (S.data9 a b f Φ) Ψk ⟨g, ta, Ψ', tb, t'⟩ ⟨θ, s, Φk, tk, top⟩).1 v := by
  rw [TensorProduct.map_smul_left, TensorProduct.map_smul_right, smul_smul, LinearMap.smul_apply, map_smul,
    nine_apply, tTTC_midSwap, Complex.ofReal_mul]
  rfl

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

/-- **One step of Sasaki's recursion**: between CSFs with one more orbital, the reduced element of `(A B)^θ` is
`(-1)^(p_B k) r_A r_B` times the entry of the 9-Γ of `a, b, f, Φ`. -/
theorem orb_step {θ f Φ g Ψ' Φk Ψk : C} {n n' : ℕ} (pB : ℕ) (i : Occ n) (j : Occ n') (s : L a b θ)
    (ta : L a f g) (tb : L b Φ Ψ') (tk : L f Φ Φk) (top : L θ Φk Ψk) (t' : L g Ψ' Ψk)
    (s₀ : RE i.1.1 f) (s₂ : RF i.1.2 Φ) (r' : RE j.1.1 g) (s' : RF j.1.2 Ψ') {rA rB : ℝ}
    (hrA : ∀ w, (rmat ((DE i.1.1).rtree S.distinct fun x => S.coup a x) (DE j.1.1) ⟨A i.1.1 j.1.1, hA _ _⟩ g r'
      ⟨f, s₀, ta⟩).1 w = (rA : ℂ) • w)
    (hrB : ∀ w, (rmat ((DF i.1.2).rtree S.distinct fun x => S.coup b x) (DF j.1.2) ⟨B i.1.2 j.1.2, hB _ _⟩ Ψ' s'
      ⟨Φ, s₂, tb⟩).1 w = (rB : ℂ) • w) (v : X Ψk) :
    (rmat ((S.csf DE DF n).rtree S.distinct fun x => S.coup θ x) (S.csf DE DF n') (S.orbOp hA hB θ s pB n n') Ψk
      ⟨j, g, r', Ψ', s', t'⟩ ⟨Φk, ⟨i, f, s₀, Φ, s₂, tk⟩, top⟩).1 v
      = ((((-1 : ℤ) ^ (pB * i.1.1) : ℤ) : ℂ) * ((rA * rB : ℝ) : ℂ)) •
          (nine S.distinct (S.data9 a b f Φ) Ψk ⟨g, ta, Ψ', tb, t'⟩ ⟨θ, s, Φk, tk, top⟩).1 v := by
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
  change (S.csf DE DF n').a Ψk ⟨j, g, r', Ψ', s', t'⟩ (orbProd pB A B n n'
      (((S.coup a b).b θ s).rTensor _ (((S.csf DE DF n).b Φk ⟨i, f, s₀, Φ, s₂, tk⟩).lTensor (X θ)
        ((S.coup θ Φk).b Ψk top v)))) = _
  rw [h1, red_coup hrA, red_coup hrB, nine_core, ← Int.cast_smul_eq_zsmul ℂ, smul_smul]

end Sys

namespace RacahGeneral

open Su2Corep Su2Coupling

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
variable {hg : IsGrading anti} {ρ : Cor anti E} {σ : Cor anti F}
variable {RE RF : ℕ → ℕ → Type*} [∀ k x, Fintype (RE k x)] [∀ k x, DecidableEq (RE k x)]
variable [∀ k, Fintype (Σ x, RE k x)] [∀ k x, Fintype (RF k x)] [∀ k x, DecidableEq (RF k x)]
variable [∀ k, Fintype (Σ x, RF k x)]
variable {DE : ∀ k, Decomp (extCor hg ρ k) spin (RE k)} {DF : ∀ l, Decomp (extCor hg σ l) spin (RF l)}
variable {a b : ℕ} {A : Blk (V a) E} {B : Blk (V b) F}
variable (hA : ∀ k k', Comm ((spin a).tprod (extCor hg ρ k)) (extCor hg ρ k') (A k k'))
variable (hB : ∀ l l', Comm ((spin b).tprod (extCor hg σ l)) (extCor hg σ l') (B l l'))

/-- **One step of Sasaki's recursion for SU(2)**: the sign, the reduced elements, the norms `μ`, and the 9j as the
double sum of four 6j symbols. -/
theorem orb_step_su2 {θ f Φ g Ψ' Φk Ψk : ℕ} {n n' : ℕ} (pB : ℕ) (i : Occ n) (j : Occ n') (s : Lab a b θ)
    (ta : Lab a f g) (tb : Lab b Φ Ψ') (tk : Lab f Φ Φk) (top : Lab θ Φk Ψk) (t' : Lab g Ψ' Ψk)
    (s₀ : RE i.1.1 f) (s₂ : RF i.1.2 Φ) (r' : RE j.1.1 g) (s' : RF j.1.2 Ψ') {rA rB : ℝ}
    (hrA : ∀ w, (rmat ((DE i.1.1).rtree sysSU2.distinct fun x => sysSU2.coup a x) (DE j.1.1) ⟨A i.1.1 j.1.1, hA _ _⟩
      g r' ⟨f, s₀, ta⟩).1 w = (rA : ℂ) • w)
    (hrB : ∀ w, (rmat ((DF i.1.2).rtree sysSU2.distinct fun x => sysSU2.coup b x) (DF j.1.2) ⟨B i.1.2 j.1.2, hB _ _⟩
      Ψ' s' ⟨Φ, s₂, tb⟩).1 w = (rB : ℂ) • w) (v : V Ψk) :
    (rmat ((sysSU2.csf DE DF n).rtree sysSU2.distinct fun x => sysSU2.coup θ x) (sysSU2.csf DE DF n')
      (sysSU2.orbOp hA hB θ s pB n n') Ψk ⟨j, g, r', Ψ', s', t'⟩ ⟨Φk, ⟨i, f, s₀, Φ, s₂, tk⟩, top⟩).1 v
      = ((((-1 : ℤ) ^ (pB * i.1.1) : ℤ) : ℂ) * ((rA * rB : ℝ) : ℂ)) •
        ((mu a b s.1 * mu f Φ tk.1 * mu θ Φk top.1 / (mu a f ta.1 * mu b Φ tb.1 * mu g Ψ' t'.1) *
          √(((θ + 1) * (Φk + 1) * (g + 1) * (Ψ' + 1) : ℕ) : ℝ) *
          ∑ yy : Σ y, Lab g b y, ∑ _p : Lab yy.1 Φ Ψk, ∑ _q : Lab θ f yy.1, ∑ ww : Σ w, Lab b f w,
            ∑ _m : Lab a ww.1 yy.1, ∑ _l : Lab f b ww.1,
              (-1) ^ ((θ + f + Φ + Ψk) / 2 + (g + b + Φ + Ψk) / 2 + (ww.2.1 : ℕ)) * ((yy.1 + 1 : ℕ) : ℝ) *
                ((ww.1 + 1 : ℕ) : ℝ) * sixj θ f yy.1 Φ Ψk Φk * sixj a b θ f yy.1 ww.1 *
                  sixj a f g b yy.1 ww.1 * sixj g b yy.1 Φ Ψk Ψ' : ℝ) : ℂ) • v := by
  rw [sysSU2.orb_step hA hB pB i j s ta tb tk top t' s₀ s₂ r' s' hrA hrB v, nine_sixj]

end RacahGeneral