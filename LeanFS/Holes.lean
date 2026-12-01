import LeanFS.Electrons
import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing
import Mathlib.LinearAlgebra.Trace

/-!
# Particles and holes, without phases

`dG h` is `∑ h(i)`. The wedge product `⋀ᵏ × ⋀ˡ → ⋀ᴺ`, `k + l = N = dim E`, replaces a choice of phases
for the hole states: it is perfect (`wedge_nondegenerate`), and an intertwiner (`comm_wedge`).

* `hole_one` : `h` on `k` electrons is the transpose of `tr h - h` on `N - k` electrons.
* `hole_two` : the same for `∑_{i ≠ j} h(i) k(j)`, with the one-body and constant terms.
-/

open TensorProduct exteriorPower

namespace Corep

variable {G : Type*} [Group G] {anti : G → Bool}
variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- `∑ h(i)` on `n` electrons, `n = 0` included. -/
noncomputable def dG (h : E →ₗ[ℂ] E) : ∀ n, ⋀[ℂ]^n E →ₗ[ℂ] ⋀[ℂ]^n E
  | 0 => 0
  | n + 1 => oneBody n h

lemma dG_det (h : E →ₗ[ℂ] E) (n : ℕ) (v : Fin n → E) :
    dG h n (ιMulti ℂ n v) = ∑ i, ιMulti ℂ n (Function.update v i (h (v i))) := by
  cases n with
  | zero => simp [dG]
  | succ n => exact oneBody_det n h v

lemma wedge_det {k l : ℕ} (a : Fin k → E) (b : Fin l → E) :
    wedge ℂ E k l (ιMulti ℂ k a) (ιMulti ℂ l b) = ιMulti ℂ (k + l) (Fin.append a b) := by
  apply Subtype.ext
  change ExteriorAlgebra.ιMulti ℂ k a * ExteriorAlgebra.ιMulti ℂ l b = ExteriorAlgebra.ιMulti ℂ _ _
  rw [ExteriorAlgebra.ιMulti_apply, ExteriorAlgebra.ιMulti_apply, ExteriorAlgebra.ιMulti_apply,
    ← List.prod_append, ← List.ofFn_fin_append]
  congr 2
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

omit [AddCommGroup E] [Module ℂ E] in
lemma update_left {k l : ℕ} (a : Fin k → E) (b : Fin l → E) (i : Fin k) (x : E) :
    Function.update (Fin.append a b) (Fin.castAdd l i) x = Fin.append (Function.update a i x) b := by
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · by_cases h : j = i
    · subst h; simp
    · have h' : Fin.castAdd l j ≠ Fin.castAdd l i := fun q => h (Fin.castAdd_injective k l q)
      simp [h, h']
  · have h' : Fin.natAdd k j ≠ Fin.castAdd l i := fun q => by
      have := congrArg Fin.val q; simp at this; omega
    simp [h']

omit [AddCommGroup E] [Module ℂ E] in
lemma update_right {k l : ℕ} (a : Fin k → E) (b : Fin l → E) (i : Fin l) (x : E) :
    Function.update (Fin.append a b) (Fin.natAdd k i) x = Fin.append a (Function.update b i x) := by
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · have h' : Fin.castAdd l j ≠ Fin.natAdd k i := fun q => by
      have := congrArg Fin.val q; simp at this; omega
    simp [h']
  · by_cases h : j = i
    · subst h; simp
    · have h' : Fin.natAdd k j ≠ Fin.natAdd k i := fun q => h (Fin.natAdd_injective l k q)
      simp [h, h']

/-- Bilinear statements may be checked on determinants. -/
lemma det_ext₂ {k l : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
    {f g : ⋀[ℂ]^k E →ₗ[ℂ] ⋀[ℂ]^l E →ₗ[ℂ] W}
    (h : ∀ a b, f (ιMulti ℂ k a) (ιMulti ℂ l b) = g (ιMulti ℂ k a) (ιMulti ℂ l b)) : f = g :=
  linearMap_ext (AlternatingMap.ext fun a => linearMap_ext (AlternatingMap.ext fun b => h a b))

/-- `h` acts on a product by the Leibniz rule. -/
theorem dG_wedge (h : E →ₗ[ℂ] E) {k l : ℕ} (x : ⋀[ℂ]^k E) (y : ⋀[ℂ]^l E) :
    dG h (k + l) (wedge ℂ E k l x y) = wedge ℂ E k l (dG h k x) y + wedge ℂ E k l x (dG h l y) := by
  have e : (wedge ℂ E k l).compr₂ (dG h (k + l))
      = wedge ℂ E k l ∘ₗ dG h k + (wedge ℂ E k l).compl₂ (dG h l) := det_ext₂ fun a b => by
    change dG h (k + l) (wedge ℂ E k l _ _) = wedge ℂ E k l (dG h k _) _ + wedge ℂ E k l _ (dG h l _)
    rw [wedge_det, dG_det, dG_det, dG_det, Fin.sum_univ_add, map_sum, map_sum, LinearMap.sum_apply]
    refine congrArg₂ _ (Finset.sum_congr rfl fun i _ => ?_) (Finset.sum_congr rfl fun i _ => ?_)
    · rw [wedge_det, Fin.append_left, update_left]
    · rw [wedge_det, Fin.append_right, update_right]
  exact LinearMap.congr_fun (LinearMap.congr_fun e x) y

/-- **The closed shell**: `h` is `tr h`. -/
theorem dG_top {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (h : E →ₗ[ℂ] E) (w : ⋀[ℂ]^n E) :
    dG h n w = LinearMap.trace ℂ E h • w := by
  have e : dG h n = LinearMap.trace ℂ E h • LinearMap.id := by
    refine linearMap_ext (Module.Basis.ext_alternating (R' := ℂ) (N₂ := ⋀[ℂ]^n E) b fun v hv => ?_)
    change dG h n (ιMulti ℂ n fun i => b (v i)) = LinearMap.trace ℂ E h • ιMulti ℂ n fun i => b (v i)
    rw [dG_det, LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
    have hb : Function.Bijective v := Finite.injective_iff_bijective.mp hv
    rw [← hb.sum_comp (fun j => (LinearMap.toMatrix b b h).diag j), Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
    conv_lhs => rw [← b.sum_repr (h (b (v i))), (ιMulti ℂ n).map_update_sum]
    rw [Finset.sum_eq_single (v i)]
    · rw [(ιMulti ℂ n).map_update_smul]
      congr 2
      exact Function.update_eq_self i (fun j => b (v j))
    · intro j _ hj
      obtain ⟨m, rfl⟩ := hb.2 j
      have hm : m ≠ i := fun q => hj (by rw [q])
      rw [(ιMulti ℂ n).map_update_smul, (ιMulti ℂ n).map_eq_zero_of_eq _ (i := i) (j := m) ?_ hm.symm,
        smul_zero]
      rw [Function.update_self, Function.update_of_ne hm]
    · simp
  rw [e]; rfl

section Full

variable {k l : ℕ} (b : Module.Basis (Fin (k + l)) ℂ E)
include b

/-- **One-body operators on holes.** -/
theorem hole_one (h : E →ₗ[ℂ] E) (x : ⋀[ℂ]^k E) (y : ⋀[ℂ]^l E) : wedge ℂ E k l (dG h k x) y
    = wedge ℂ E k l x (LinearMap.trace ℂ E h • y - dG h l y) := by
  have e := dG_wedge h x y
  rw [dG_top b] at e
  rw [map_sub, map_smul, e, add_sub_cancel_right]

/-- **Two-body operators on holes** (`dG h dG k - dG (h k)` is `∑_{i ≠ j} h(i) k(j)`, `twoBody_det`). -/
theorem hole_two (h g : E →ₗ[ℂ] E) (x : ⋀[ℂ]^k E) (y : ⋀[ℂ]^l E) :
    wedge ℂ E k l (dG h k (dG g k x) - dG (h ∘ₗ g) k x) y
      = wedge ℂ E k l x ((dG g l (dG h l y) - dG (g ∘ₗ h) l y)
        + dG (h ∘ₗ g) l y + dG (g ∘ₗ h) l y
        - LinearMap.trace ℂ E g • dG h l y - LinearMap.trace ℂ E h • dG g l y
        + (LinearMap.trace ℂ E h * LinearMap.trace ℂ E g - LinearMap.trace ℂ E (h ∘ₗ g)) • y) := by
  rw [map_sub, LinearMap.sub_apply, hole_one b, hole_one b, hole_one b, ← map_sub]
  congr 1
  rw [map_sub, map_smul]
  module

/-- The wedge product is perfect: a `k`-electron state is determined by its products with the
`(N-k)`-electron states. -/
theorem wedge_nondegenerate (x : ⋀[ℂ]^k E) (h : ∀ y : ⋀[ℂ]^l E, wedge ℂ E k l x y = 0) : x = 0 := by
  have : Module.Finite ℂ E := Module.Finite.of_basis b
  have hf : Module.finrank ℂ E = k + l := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have h1 : Module.finrank ℂ (⋀[ℂ]^(Module.finrank ℂ E) E) = 1 := by
    rw [exteriorPower.finrank_eq, Nat.choose_self]
  let vol : ⋀[ℂ]^(Module.finrank ℂ E) E ≃ₗ[ℂ] ℂ :=
    LinearEquiv.ofFinrankEq _ _ (by rw [h1, Module.finrank_self])
  have hp := (instIsPerfPairWedgePairing vol hf.symm).bijective_left
  refine hp.1 (Eq.trans (LinearMap.ext fun y => ?_) (map_zero _).symm)
  rw [wedgePairing, LinearMap.compr₂_apply, h y, map_zero, LinearMap.zero_apply]

end Full

/-- The wedge product commutes with the group, linear and antilinear elements. -/
theorem comm_wedge {hg : IsGrading anti} {ρ : Cor anti E} (k l : ℕ) (g : G) (x : ⋀[ℂ]^k E)
    (y : ⋀[ℂ]^l E) : wedge ℂ E k l ((extCor hg ρ k).op g x) ((extCor hg ρ l).op g y)
      = (extCor hg ρ (k + l)).op g (wedge ℂ E k l x y) := by
  refine det_induction (P := fun x => wedge ℂ E k l ((extCor hg ρ k).op g x) ((extCor hg ρ l).op g y)
      = (extCor hg ρ (k + l)).op g (wedge ℂ E k l x y)) (fun a => ?_) (fun u v hu hv => ?_)
    (fun c u hu => ?_) x
  · refine det_induction (P := fun y => wedge ℂ E k l ((extCor hg ρ k).op g (ιMulti ℂ k a))
      ((extCor hg ρ l).op g y) = (extCor hg ρ (k + l)).op g (wedge ℂ E k l (ιMulti ℂ k a) y))
      (fun b => ?_) (fun u v hu hv => ?_) (fun c u hu => ?_) y
    · rw [ext_det, ext_det, wedge_det, wedge_det, ext_det]
      congr 1
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
    · rw [map_add, map_add, hu, hv, map_add, map_add]
    · rw [op_cj, map_smul, hu, map_smul, op_cj]
  · rw [map_add, map_add, LinearMap.add_apply, hu, hv, map_add, LinearMap.add_apply, map_add]
  · rw [op_cj, map_smul, LinearMap.smul_apply, hu, map_smul, LinearMap.smul_apply, op_cj]

end Corep
