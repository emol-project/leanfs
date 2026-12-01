import LeanFS.NinePath
import LeanFS.TensorMany

/-!
# Products of operators on two parts, between coupled states (stage D2)

Two parts `U` (the new orbital) and `V` (the orbitals below), operators `A` of the channel `a` on `U` and `B` of the
channel `b` on `V`, their product `A ⊗ B` coupled to `θ` (`cprod` of `liftTH A`, `liftTR B`). Between the coupled
states `((f Φ) Φ_k)` and `((g Ψ') Ψ_k)`, with the operator coupled to the ket, its reduced matrix element is
**the product of the reduced matrix elements of `A` and `B` times the 9-Γ** of `a, b, f, Φ` (the 9j of Sasaki's
recursion): the operator and the ket are recoupled from `(a b)(f Φ)` to `(a f)(b Φ)`.
* `tTTC_midSwap` : the exchange `(12)(34) → (13)(24)` is `tensorTensorTensorComm`.
* `uprod_lift` : `A ⊗ B` from `liftTH` and `liftTR`.
* `Sys.red_coup` : Wigner–Eckart for `Sys`: `D'.a ∘ A ∘ (1 ⊗ D.b) = r • coup.a`.
* `Sys.nine_op` : **the reduced matrix element of `(A ⊗ B)^θ` is `r_A r_B` times the entry of the 9-Γ.**
-/

open TensorProduct Corep

namespace Corep

variable {V₁ V₂ V₃ V₄ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
variable [AddCommGroup V₃] [Module ℂ V₃] [AddCommGroup V₄] [Module ℂ V₄]

/-- The middle exchange between `(12)(34)` and `(13)(24)` is `tensorTensorTensorComm`. -/
lemma tTTC_midSwap (x : (V₁ ⊗[ℂ] V₂) ⊗[ℂ] (V₃ ⊗[ℂ] V₄)) :
    TensorProduct.assoc ℂ (V₁ ⊗[ℂ] V₃) V₂ V₄ (midSwap V₁ V₂ V₃ V₄ ((TensorProduct.assoc ℂ (V₁ ⊗[ℂ] V₂) V₃ V₄).symm x))
      = TensorProduct.tensorTensorTensorComm ℂ V₁ V₂ V₃ V₄ x := by
  have h : (TensorProduct.assoc ℂ (V₁ ⊗[ℂ] V₃) V₂ V₄).toLinearMap ∘ₗ (midSwap V₁ V₂ V₃ V₄).toLinearMap ∘ₗ
      (TensorProduct.assoc ℂ (V₁ ⊗[ℂ] V₂) V₃ V₄).symm.toLinearMap
      = (TensorProduct.tensorTensorTensorComm ℂ V₁ V₂ V₃ V₄).toLinearMap :=
    TensorProduct.ext_fourfold' fun a b c d => by simp [midSwap_tmul]
  exact LinearMap.congr_fun h x

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} {X : C → Type*}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {U U' V V' : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup U'] [Module ℂ U']
variable [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
variable {ωU : Cor anti U} {ωU' : Cor anti U'} {ωV : Cor anti V} {ωV' : Cor anti V'} {a b : C}

/-- `A ⊗ B` as the uncoupled product of `liftTH A` and `liftTR B`. -/
lemma uprod_lift (A : TOp τ a ωU ωU') (B : TOp τ b ωV ωV') (y : (X a ⊗[ℂ] X b) ⊗[ℂ] (U ⊗[ℂ] V)) :
    uprod (liftTH A ωV') (liftTR B ωU) y
      = TensorProduct.map A.1 B.1 (TensorProduct.tensorTensorTensorComm ℂ (X a) (X b) U V y) := by
  have h : uprod (liftTH A ωV') (liftTR B ωU)
      = TensorProduct.map A.1 B.1 ∘ₗ (TensorProduct.tensorTensorTensorComm ℂ (X a) (X b) U V).toLinearMap :=
    TensorProduct.ext_fourfold' fun xa xb u w => by
      simp [uprod, liftTH, liftTR, liftT]
  exact LinearMap.congr_fun h y

end Corep

namespace Sys

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} [DecidableEq C] {X : C → Type*}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {L : C → C → C → Type*} [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)]
variable [∀ x y, Fintype (Σ z, L x y z)] (S : Sys τ L)
variable {U U' V V' : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup U'] [Module ℂ U']
variable [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
variable {ωU : Cor anti U} {ωU' : Cor anti U'} {ωV : Cor anti V} {ωV' : Cor anti V'}
variable {RU RU' RV RV' : C → Type*}
variable [∀ x, Fintype (RU x)] [∀ x, DecidableEq (RU x)] [Fintype (Σ x, RU x)]
variable [∀ x, Fintype (RU' x)] [∀ x, DecidableEq (RU' x)] [Fintype (Σ x, RU' x)]
variable [∀ x, Fintype (RV x)] [∀ x, DecidableEq (RV x)] [Fintype (Σ x, RV x)]
variable [∀ x, Fintype (RV' x)] [∀ x, DecidableEq (RV' x)] [Fintype (Σ x, RV' x)]

variable {S} in
/-- **Wigner–Eckart for `Sys`**: an operator between two conventions is its reduced element times the coupling. -/
lemma red_coup {a f g : C} {D : Decomp ωU τ RU} {D' : Decomp ωU' τ RU'} {A : TOp τ a ωU ωU'} {r' : RU' g}
    {s : RU f} {t : L a f g} {rA : ℝ}
    (hA : ∀ w, (rmat (D.rtree S.distinct fun x => S.coup a x) D' A g r' ⟨f, s, t⟩).1 w = (rA : ℂ) • w) :
    D'.a g r' ∘ₗ A.1 ∘ₗ (D.b f s).lTensor (X a) = (rA : ℂ) • (S.coup a f).a g t :=
  TensorProduct.ext' fun x u => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.lTensor_tmul,
      wigner_eckart_left S.distinct D D' (fun x => S.coup a x) A g r' f s x u,
      Finset.sum_eq_single t (fun b _ hb => absurd (S.uniq b t) hb) (by simp), hA]
    rfl

/-- **The product of operators on two parts, between coupled states**: `r_A r_B` times the 9-Γ. -/
theorem nine_op {a b f Φ g Ψ' θ Φk Ψk : C} (DU : Decomp ωU τ RU) (DU' : Decomp ωU' τ RU')
    (DV : Decomp ωV τ RV) (DV' : Decomp ωV' τ RV') (A : TOp τ a ωU ωU') (B : TOp τ b ωV ωV')
    (s : L a b θ) (ta : L a f g) (tb : L b Φ Ψ') (tk : L f Φ Φk) (top : L θ Φk Ψk) (t' : L g Ψ' Ψk)
    (s₀ : RU f) (s₂ : RV Φ) (r' : RU' g) (s' : RV' Ψ') {rA rB : ℝ}
    (hA : ∀ w, (rmat (DU.rtree S.distinct fun x => S.coup a x) DU' A g r' ⟨f, s₀, ta⟩).1 w = (rA : ℂ) • w)
    (hB : ∀ w, (rmat (DV.rtree S.distinct fun x => S.coup b x) DV' B Ψ' s' ⟨Φ, s₂, tb⟩).1 w = (rB : ℂ) • w)
    (v : X Ψk) :
    (rmat ((DU.tree S.distinct fun f => DV.rtree S.distinct fun Φ => S.coup f Φ).rtree S.distinct
        fun x => S.coup θ x) (DU'.tree S.distinct fun g => DV'.rtree S.distinct fun Ψ => S.coup g Ψ)
        (cprod (S.coup a b) θ s (liftTH A ωV') (liftTR B ωU)) Ψk ⟨g, r', Ψ', s', t'⟩
          ⟨Φk, ⟨f, s₀, Φ, s₂, tk⟩, top⟩).1 v
      = ((rA * rB : ℝ) : ℂ) • (nine S.distinct (S.data9 a b f Φ) Ψk ⟨g, ta, Ψ', tb, t'⟩
          ⟨θ, s, Φk, tk, top⟩).1 v := by
  have key : (rmat ((DU.tree S.distinct fun f => DV.rtree S.distinct fun Φ => S.coup f Φ).rtree S.distinct
        fun x => S.coup θ x) (DU'.tree S.distinct fun g => DV'.rtree S.distinct fun Ψ => S.coup g Ψ)
        (cprod (S.coup a b) θ s (liftTH A ωV') (liftTR B ωU)) Ψk ⟨g, r', Ψ', s', t'⟩
          ⟨Φk, ⟨f, s₀, Φ, s₂, tk⟩, top⟩).1 v
      = (S.coup g Ψ').a Ψk t' (TensorProduct.map (DU'.a g r' ∘ₗ A.1 ∘ₗ (DU.b f s₀).lTensor (X a))
          (DV'.a Ψ' s' ∘ₗ B.1 ∘ₗ (DV.b Φ s₂).lTensor (X b))
          (TensorProduct.tensorTensorTensorComm ℂ (X a) (X b) (X f) (X Φ)
            (TensorProduct.map ((S.coup a b).b θ s) ((S.coup f Φ).b Φk tk) ((S.coup θ Φk).b Ψk top v)))) := by
    change (S.coup g Ψ').a Ψk t' (((DV'.a Ψ' s').lTensor (X g)) (((DU'.a g r').rTensor V')
      (uprod (liftTH A ωV') (liftTR B ωU) (((S.coup a b).b θ s).rTensor (U ⊗[ℂ] V)
        ((((DU.b f s₀).rTensor V ∘ₗ (DV.b Φ s₂).lTensor (X f)) ∘ₗ (S.coup f Φ).b Φk tk).lTensor (X θ)
          ((S.coup θ Φk).b Ψk top v)))))) = _
    congr 1
    generalize (S.coup θ Φk).b Ψk top v = z
    induction z using TensorProduct.inductionOn with
    | add z z' h h' => simp only [map_add, h, h']
    | tmul x y =>
      simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearMap.comp_apply, TensorProduct.map_tmul,
        uprod_lift]
      generalize (S.coup a b).b θ s x = P
      generalize (S.coup f Φ).b Φk tk y = Q
      induction P using TensorProduct.inductionOn with
      | add P P' h h' => simp only [TensorProduct.add_tmul, map_add, h, h']
      | tmul xa xb =>
        induction Q using TensorProduct.inductionOn with
        | add Q Q' h h' => simp only [TensorProduct.tmul_add, map_add, h, h']
        | tmul xf xφ => simp
  rw [key, red_coup hA, red_coup hB, TensorProduct.map_smul_left, TensorProduct.map_smul_right, smul_smul,
    LinearMap.smul_apply, map_smul, nine_apply, tTTC_midSwap, Complex.ofReal_mul]
  rfl

end Sys
