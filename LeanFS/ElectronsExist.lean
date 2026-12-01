import LeanFS.Electrons
import LeanFS.Su2Real
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# Complete sets of `n`-electron couplings exist

* `exists_sub` : a space embedded in a space with complete couplings has complete couplings.
* `exists_ext` : hence `⋀ⁿ E` has them, for every `n ≥ 1`, when they exist for `E ⊗ X x`.
* `shell_exists`, `shell_gauge_real` : the shell `jⁿ` of SU(2) with
  time reversal: couplings exist, any two conventions differ by a **real** matrix in every `J`.
  (`oneBody_any`, `twoBody_any` apply with `distinct`.)
-/

open TensorProduct exteriorPower

namespace Corep

variable {G : Type*} [Group G] {anti : G → Bool}
variable {E F W W' : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
variable [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
variable {C : Type*}
variable {X : C → Type*} [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)]
variable {τ : ∀ x, Cor anti (X x)} {ω : Cor anti W} {ω' : Cor anti W'}
variable {R : C → Type*} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]

/-- An intertwiner as a module map. -/
noncomputable def ofComm {ρ : Cor anti E} {σ : Cor anti F} (f : E →ₗ[ℂ] F) (hf : Comm ρ σ f) :
    Mod ρ →ₗ[Alg G] Mod σ where
  toFun v := toM σ (f (ofM ρ v))
  map_add' v w := map_add f (ofM ρ v) (ofM ρ w)
  map_smul' a := by
    change ∀ v : Mod ρ, f (ofM ρ (a • v)) = ofM σ (a • toM σ (f (ofM ρ v)))
    induction a using FreeAlgebra.induction with
    | grade0 r => intro v; rw [mod_real, mod_real, map_smul]; rfl
    | grade1 o =>
      intro v
      cases o with
      | none => rw [mod_I, mod_I, map_smul]; rfl
      | some g => rw [mod_op, mod_op, hf]; rfl
    | mul a b ha hb => intro v; rw [mul_smul, mul_smul, ha, hb]; rfl
    | add a b ha hb =>
      intro v
      rw [add_smul, add_smul]
      exact (map_add f (ofM ρ (a • v)) (ofM ρ (b • v))).trans (congrArg₂ _ (ha v) (hb v))

lemma simple_of_irreducible {ρ : Cor anti E} (h : Irreducible ρ) : IsSimpleModule (Alg G) (Mod ρ) := by
  have : Nontrivial (Mod ρ) := h.1
  rw [isSimpleModule_iff]
  refine { exists_pair_ne := ⟨⊥, ⊤, bot_ne_top⟩, eq_bot_or_eq_top := fun q => ?_ }
  refine (h.2 (ofSub q) (ofSub_inv q)).imp (fun hq => ?_) (fun hq => ?_)
  · refine (Submodule.eq_bot_iff _).mpr fun v hv => ?_
    have hv' : ofM ρ v ∈ ofSub q := hv
    rw [hq] at hv'
    have h0 : ofM ρ v = 0 := (Submodule.mem_bot ℂ).mp hv'
    exact h0
  · refine Submodule.eq_top_iff'.mpr fun v => ?_
    have hv' : ofM ρ v ∈ ofSub q := by rw [hq]; exact Submodule.mem_top
    exact hv'

/-- A space with complete couplings is completely reducible. -/
theorem Decomp.semisimple (D : Decomp ω τ R) (hτ : Distinct τ) :
    IsSemisimpleModule (Alg G) (Mod ω) := by
  refine isSemisimpleModule_of_isSemisimpleModule_submodule'
    (p := fun i : Σ x, R x => LinearMap.range (ofComm (D.b i.1 i.2) (D.hb i.1 i.2))) (fun i => ?_) ?_
  · have := simple_of_irreducible (hτ.1 i.1)
    exact IsSemisimpleModule.range (ofComm (D.b i.1 i.2) (D.hb i.1 i.2))
  · refine Submodule.eq_top_iff'.mpr fun w => ?_
    have h : w = ∑ i : Σ x, R x, ofComm (D.b i.1 i.2) (D.hb i.1 i.2)
        (ofComm (D.a i.1 i.2) (D.ha i.1 i.2) w) := (D.complete w).symm
    rw [h]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.mem_iSup_of_mem i (LinearMap.mem_range_self _ _)

/-- **Couplings exist on every space embedded in a space that has them.** -/
theorem exists_sub [DecidableEq C] [FiniteDimensional ℂ W] (D : Decomp ω' τ R) (hτ : Distinct τ)
    (f : W →ₗ[ℂ] W') (hf : Comm ω ω' f) (hi : Function.Injective f) :
    ∃ (n : ℕ) (cls : Fin n → C), Nonempty (Decomp ω τ (fun x => {i : Fin n // cls i = x})) := by
  have hs := D.semisimple hτ
  refine exists_decomp_of_semisimple
    (IsSemisimpleModule.of_injective (ofComm f hf) hi) fun m hm => ?_
  have hnt := IsSimpleModule.nontrivial (Alg G) m
  have hn : ∃ v : m, v ≠ 0 := exists_ne 0
  obtain ⟨v, hv⟩ := hn
  let g : ∀ i : Σ x, R x, m →ₗ[Alg G] Mod (τ i.1) := fun i =>
    ofComm (D.a i.1 i.2) (D.ha i.1 i.2) ∘ₗ ofComm f hf ∘ₗ m.subtype
  have hex : ∃ i, g i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h0 : f (ofM ω v.1) = 0 := by
      rw [← D.complete (f (ofM ω v.1))]
      refine Finset.sum_eq_zero fun i _ => ?_
      have : D.a i.1 i.2 (f (ofM ω v.1)) = 0 := LinearMap.congr_fun (hcon i) v
      rw [this, map_zero]
    exact hv (Subtype.ext (hi (h0.trans (map_zero f).symm)))
  obtain ⟨i, hg⟩ := hex
  have := simple_of_irreducible (hτ.1 i.1)
  exact ⟨i.1, ⟨LinearEquiv.ofBijective (g i) (LinearMap.bijective_of_ne_zero hg)⟩⟩

lemma split_injective (n : ℕ) : Function.Injective (split E n) := fun v w h => by
  have hv := create_split n v
  rw [h, create_split] at hv
  have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  exact (smul_right_injective _ hn hv).symm

/-- One electron. -/
lemma comm_one (hg : IsGrading anti) (ρ : Cor anti E) :
    Comm (extCor hg ρ 1) ρ (oneEquiv ℂ E).toLinearMap :=
  comm_of_det fun g v => by
    rw [ext_det]
    change oneEquiv ℂ E _ = ρ.op g (oneEquiv ℂ E _)
    rw [oneEquiv_ιMulti, oneEquiv_ιMulti]

/-- **Couplings of `n` electrons exist**, for every `n ≥ 1`. -/
theorem exists_ext [DecidableEq C] [FiniteDimensional ℂ E] (hg : IsGrading anti) {ρ : Cor anti E}
    (hτ : Distinct τ) (D₁ : Decomp ρ τ R) {S : C → C → Type*} [∀ x y, Fintype (S x y)]
    [∀ x y, DecidableEq (S x y)] [∀ x, Fintype (Σ y, S x y)]
    (B : ∀ x, Decomp (ρ.tprod (τ x)) τ (S x)) (n : ℕ) :
    ∃ (m : ℕ) (cls : Fin m → C),
      Nonempty (Decomp (extCor hg ρ (n + 1)) τ (fun x => {i : Fin m // cls i = x})) := by
  induction n with
  | zero =>
    exact exists_sub D₁ hτ (oneEquiv ℂ E).toLinearMap (comm_one hg ρ) (oneEquiv ℂ E).injective
  | succ n ih =>
    obtain ⟨m, cls, ⟨A⟩⟩ := ih
    exact exists_sub (A.rtree hτ B) hτ (split E (n + 1)) (comm_split (n + 1)) (split_injective _)

end Corep

namespace Su2Corep

open Corep

/-- The trivial coupling of one spin. -/
noncomputable def self (k : ℕ) : Decomp (spin k) spin (fun x => {_i : Unit // k = x}) :=
  decompOf (c := fun _ : Unit => k) (fun _ _ _ => rfl) (fun _ => LinearMap.id) (fun _ => Comm.id) (by
    constructor
    · intro f g h
      rw [total_apply, total_apply] at h
      funext i
      simpa using h
    · intro v
      exact ⟨fun _ => v, by rw [total_apply]; simp⟩)

/-- **The shell `jⁿ`** (`j = k/2`), `n ≥ 1`: complete couplings that commute with SU(2) and `T`. -/
theorem shell_exists (k n : ℕ) : ∃ (m : ℕ) (cls : Fin m → ℕ),
    Nonempty (Decomp (extCor grading (spin k) (n + 1)) spin (fun x => {i : Fin m // cls i = x})) :=
  exists_ext grading distinct (self k) (fun x => coup k x) n

section Shell

variable {k n : ℕ} {R R₂ P : ℕ → Type*}
variable [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]
variable [∀ x, Fintype (R₂ x)] [∀ x, DecidableEq (R₂ x)] [Fintype (Σ x, R₂ x)]
variable [∀ x, Fintype (P x)] [∀ x, DecidableEq (P x)] [Fintype (Σ x, P x)]

/-- Matrices over the division algebra of a spin are real matrices. -/
theorem entries_real {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
    {ω : Cor anti W} {ω' : Cor anti W'} (D : Decomp ω spin R) (D' : Decomp ω' spin R₂)
    (f : Hom ω ω') (J : ℕ) :
    ∃ M : Matrix (R₂ J) (R J) ℝ, ∀ r s v, (rmat D D' f J r s).1 v = (M r s : ℂ) • v := by
  choose M hM using fun r s => endo_real (rmat D D' f J r s).2
  exact ⟨M, hM⟩

/-- A product of matrices over the division algebra, as real matrices. -/
lemma real_inv {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] {J : ℕ}
    {p : Matrix A B ℝ} {q : Matrix B A ℝ} {P : Matrix A B (endo (spin J))}
    {Q : Matrix B A (endo (spin J))} (hp : ∀ r s v, (P r s).1 v = (p r s : ℂ) • v)
    (hq : ∀ r s v, (Q r s).1 v = (q r s : ℂ) • v) (h : P * Q = 1) : p * q = 1 := by
  ext r s
  have e := LinearMap.congr_fun (congrArg Subtype.val (congrFun (congrFun h r) s)) (mono J 0)
  rw [Matrix.mul_apply, Matrix.one_apply] at e
  simp only [AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply] at e
  have e2 : ∀ j, (P r j * Q j s).1 (mono J 0) = ((p r j * q j s : ℝ) : ℂ) • mono J 0 := fun j => by
    change (P r j).1 ((Q j s).1 (mono J 0)) = _
    rw [hq, hp, smul_smul, Complex.ofReal_mul]
  simp only [e2] at e
  rw [← Finset.sum_smul, ← Complex.ofReal_sum, ← Matrix.mul_apply] at e
  have e3 : ((if r = s then 1 else 0 : endo (spin J))).1 (mono J 0)
      = (((1 : Matrix A A ℝ) r s : ℝ) : ℂ) • mono J 0 := by
    rw [Matrix.one_apply]
    split_ifs
    · rw [Complex.ofReal_one, one_smul]; rfl
    · rw [Complex.ofReal_zero, zero_smul]; rfl
  rw [e3] at e
  exact_mod_cast smul_left_injective ℂ (mono_ne J 0) e

/-- **Any two conventions of `jⁿ` differ by a real invertible matrix in every `J`**, also when `J` occurs
more than once. -/
theorem shell_gauge_real (D : Decomp (extCor grading (spin k) (n + 1)) spin R)
    (D₂ : Decomp (extCor grading (spin k) (n + 1)) spin R₂) (J : ℕ) :
    ∃ (U : Matrix (R₂ J) (R J) ℝ) (U' : Matrix (R J) (R₂ J) ℝ), U * U' = 1 ∧ U' * U = 1 ∧
      ∀ r w, D₂.a J r w = ∑ s, (U r s : ℂ) • D.a J s w := by
  obtain ⟨U, hU⟩ := entries_real D D₂ (Hom.one _) J
  obtain ⟨U', hU'⟩ := entries_real D₂ D (Hom.one _) J
  obtain ⟨h1, h2, h3⟩ := any_convention D D₂ distinct J
  refine ⟨U, U', real_inv hU hU' h2, real_inv hU' hU h3, fun r w => ?_⟩
  rw [h1]
  exact Finset.sum_congr rfl fun s _ => hU r s _

end Shell

end Su2Corep
