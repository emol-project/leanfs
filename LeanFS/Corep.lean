import LeanFS.Kramers
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# Corepresentations: groups with time reversal

Group elements act linearly or antilinearly (`anti g`). Intertwiners are complex linear maps
that commute with all of them. Schur's lemma then says: an intertwiner between irreducible
corepresentations is zero or invertible; the self-intertwiners form a real division algebra
`D`, which need not be `ℂ`. The gauge of the couplings is an invertible matrix **over `D`**
(`any_convention`), not over `ℂ`.

The three possible kinds are shown by examples: `ℝ` (`kind_real`), `ℂ` (`kind_complex`),
`ℍ` (`kind_quaternion`, the Kramers pair). That there are no others is Frobenius' theorem
(`Frobenius.finrank_eq`, `Corep.endo_finrank`).
-/

open ComplexConjugate

namespace Corep

/-- A corepresentation of `G`: elements with `anti g` act antilinearly. The function `anti` is
the same for all corepresentations of the group. -/
structure Cor {G : Type*} [Group G] (anti : G → Bool) (E : Type*) [AddCommGroup E]
    [Module ℂ E] where
  op : G →* Module.End ℝ E
  semilinear : ∀ g (c : ℂ) v, op g (c • v) = (if anti g then conj c else c) • op g v

variable {G : Type*} [Group G] {anti : G → Bool}
variable {E F W : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
variable [AddCommGroup W] [Module ℂ W]

/-- `f` commutes with all elements, linear and antilinear. -/
def Comm (ρ : Cor anti E) (σ : Cor anti F) (f : E →ₗ[ℂ] F) : Prop :=
  ∀ g v, f (ρ.op g v) = σ.op g (f v)

namespace Comm

variable {ρ : Cor anti E} {σ : Cor anti F} {ω : Cor anti W}

theorem comp {f : F →ₗ[ℂ] W} {g : E →ₗ[ℂ] F} (hf : Comm σ ω f) (hg : Comm ρ σ g) :
    Comm ρ ω (f ∘ₗ g) := fun x v => by
  rw [LinearMap.comp_apply, hg, hf, LinearMap.comp_apply]

theorem id : Comm ρ ρ LinearMap.id := fun _ _ => rfl
theorem zero : Comm ρ σ 0 := fun g v => by simp
theorem add {f g : E →ₗ[ℂ] F} (hf : Comm ρ σ f) (hg : Comm ρ σ g) : Comm ρ σ (f + g) :=
  fun x v => by simp [hf x v, hg x v]
theorem neg {f : E →ₗ[ℂ] F} (hf : Comm ρ σ f) : Comm ρ σ (-f) :=
  fun x v => by simp [hf x v]

/-- Only **real** multiples of an intertwiner are intertwiners in general. -/
theorem real_smul (c : ℝ) {f : E →ₗ[ℂ] F} (hf : Comm ρ σ f) : Comm ρ σ ((c : ℂ) • f) :=
  fun x v => by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, hf, σ.semilinear]
    split_ifs
    · rw [Complex.conj_ofReal]
    · rfl

theorem symm {f : E ≃ₗ[ℂ] F} (hf : Comm ρ σ f.toLinearMap) : Comm σ ρ f.symm.toLinearMap :=
  fun x v => by
    apply f.injective
    have := hf x (f.symm v)
    simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this ⊢
    exact this.symm

end Comm

/-- No invariant complex subspace other than `0` and everything. -/
def Irreducible (ρ : Cor anti E) : Prop :=
  Nontrivial E ∧ ∀ p : Submodule ℂ E, (∀ g, ∀ v ∈ p, ρ.op g v ∈ p) → p = ⊥ ∨ p = ⊤

/-- **Schur's lemma for corepresentations.** -/
theorem schur {ρ : Cor anti E} {σ : Cor anti F} (hρ : Irreducible ρ) (hσ : Irreducible σ)
    (f : E →ₗ[ℂ] F) (hf : Comm ρ σ f) : f = 0 ∨ Function.Bijective f := by
  have hk := hρ.2 (LinearMap.ker f) (fun g v hv => by
    rw [LinearMap.mem_ker] at hv ⊢
    rw [hf, hv, map_zero])
  have hr := hσ.2 (LinearMap.range f) (fun g w hw => by
    obtain ⟨v, rfl⟩ := hw
    exact ⟨ρ.op g v, hf g v⟩)
  rcases hk with hk | hk
  · rcases hr with hr | hr
    · left
      exact LinearMap.range_eq_bot.mp hr
    · right
      exact ⟨LinearMap.ker_eq_bot.mp hk, LinearMap.range_eq_top.mp hr⟩
  · left
    exact LinearMap.ker_eq_top.mp hk

/-- The self-intertwiners: an algebra over `ℝ`. -/
def endo (ρ : Cor anti E) : Subalgebra ℝ (Module.End ℂ E) where
  carrier := {f | Comm ρ ρ f}
  mul_mem' hf hg := Comm.comp hf hg
  add_mem' hf hg := Comm.add hf hg
  algebraMap_mem' c := by
    have h := Comm.real_smul c (Comm.id (ρ := ρ))
    intro g v
    exact h g v

/-- Every nonzero element of `endo ρ` is invertible in `endo ρ`: a division algebra. -/
theorem endo_division {ρ : Cor anti E} (hρ : Irreducible ρ) (f : endo ρ) (hf : f ≠ 0) :
    ∃ f' : endo ρ, f' * f = 1 ∧ f * f' = 1 := by
  have hb := (schur hρ hρ f.1 f.2).resolve_left (fun h => hf (Subtype.ext h))
  let e := LinearEquiv.ofBijective f.1 hb
  have he : Comm ρ ρ e.toLinearMap := f.2
  refine ⟨⟨e.symm.toLinearMap, Comm.symm he⟩, ?_, ?_⟩
  · apply Subtype.ext
    refine LinearMap.ext fun v => ?_
    exact e.symm_apply_apply v
  · apply Subtype.ext
    refine LinearMap.ext fun v => ?_
    exact e.apply_symm_apply v

/-! ## Couplings and their gauge -/

section Gauge

variable {C : Type*}
variable {X : C → Type*} [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)]
variable {ω : Cor anti W} {τ : ∀ x, Cor anti (X x)}

/-! The list `C` of channels may be infinite (e.g. all spins of SU(2)); the labels `(x, r)` that
occur in one decomposition are finite in number. -/

/-- A sum over all labels that vanishes outside the channel `x`. -/
lemma sum_channel {R : C → Type*} [∀ x, Fintype (R x)] [Fintype (Σ x, R x)] {M : Type*}
    [AddCommMonoid M] (x : C) (f : (Σ x, R x) → M) (h : ∀ i, i.1 ≠ x → f i = 0) :
    ∑ i, f i = ∑ r : R x, f ⟨x, r⟩ := by
  symm
  refine Finset.sum_of_injOn (fun r => (⟨x, r⟩ : Σ x, R x)) (fun a _ b _ q => by simpa using q)
    (by simp) ?_ (by simp)
  rintro ⟨y, r⟩ _ hi
  refine h _ fun q => hi ?_
  subst q
  exact ⟨r, by simp⟩

/-- A complete set of couplings `W → X x`. -/
structure Decomp (ω : Cor anti W) (τ : ∀ x, Cor anti (X x)) (R : C → Type*) [∀ x, Fintype (R x)]
    [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)] where
  a : ∀ x, R x → (W →ₗ[ℂ] X x)
  b : ∀ x, R x → (X x →ₗ[ℂ] W)
  ha : ∀ x r, Comm ω (τ x) (a x r)
  hb : ∀ x r, Comm (τ x) ω (b x r)
  complete : ∀ w, ∑ i : Σ x, R x, b i.1 i.2 (a i.1 i.2 w) = w
  orth : ∀ x r s v, a x r (b x s v) = if r = s then v else 0

variable {R R' : C → Type*} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)]
variable [∀ x, Fintype (R' x)] [∀ x, DecidableEq (R' x)]
variable [Fintype (Σ x, R x)] [Fintype (Σ x, R' x)]

/-- Channels are irreducible and pairwise inequivalent. -/
def Distinct (τ : ∀ x, Cor anti (X x)) : Prop :=
  (∀ x, Irreducible (τ x)) ∧
    ∀ x y, x ≠ y → ∀ f : X x →ₗ[ℂ] X y, Comm (τ x) (τ y) f → ¬ Function.Bijective f

/-- Any coupling to `X x` is a combination of the couplings of the set, with coefficients in
the division algebra `endo (τ x)`. -/
theorem Decomp.expand (D : Decomp ω τ R) (hτ : Distinct τ) (x : C) (f : W →ₗ[ℂ] X x)
    (hf : Comm ω (τ x) f) (w : W) :
    f w = ∑ r, (f ∘ₗ D.b x r) (D.a x r w) := by
  conv_lhs => rw [← D.complete w]
  simp only [map_sum]
  rw [sum_channel x]
  · rfl
  · rintro ⟨y, r⟩ hy
    have hc : Comm (τ y) (τ x) (f ∘ₗ D.b y r) := Comm.comp hf (D.hb y r)
    have h0 := (schur (hτ.1 y) (hτ.1 x) _ hc).resolve_right (hτ.2 y x hy _ hc)
    exact LinearMap.congr_fun h0 (D.a y r w)

/-- The gauge matrix between two conventions, with entries in `endo (τ x)`. -/
def gaugeMat (D : Decomp ω τ R) (D' : Decomp ω τ R') (x : C) :
    Matrix (R' x) (R x) (endo (τ x)) := fun r s =>
  ⟨D'.a x r ∘ₗ D.b x s, Comm.comp (D'.ha x r) (D.hb x s)⟩

/-- **Every convention is a gauge over the division algebra**: two complete sets of couplings are
related by matrices over `endo (τ x)` that are inverse to each other. -/
theorem any_convention (D : Decomp ω τ R) (D' : Decomp ω τ R') (hτ : Distinct τ) (x : C) :
    (∀ r w, D'.a x r w = ∑ s, (gaugeMat D D' x r s : Module.End ℂ (X x)) (D.a x s w)) ∧
    gaugeMat D D' x * gaugeMat D' D x = 1 ∧ gaugeMat D' D x * gaugeMat D D' x = 1 := by
  refine ⟨fun r w => D.expand hτ x (D'.a x r) (D'.ha x r) w, ?_, ?_⟩
  · ext1 r t
    apply Subtype.ext
    refine LinearMap.ext fun v => ?_
    have h := D.expand hτ x (D'.a x r) (D'.ha x r) (D'.b x t v)
    rw [D'.orth] at h
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply]
    refine Eq.trans h.symm ?_
    split_ifs <;> rfl
  · ext1 r t
    apply Subtype.ext
    refine LinearMap.ext fun v => ?_
    have h := D'.expand hτ x (D.a x r) (D.ha x r) (D.b x t v)
    rw [D.orth] at h
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply]
    refine Eq.trans h.symm ?_
    split_ifs <;> rfl

end Gauge

/-! ## The three kinds -/

/-- Kind `ℝ`: `T = ` complex conjugation on `ℂ`. Self-intertwiners are real numbers. -/
theorem kind_real (a : ℂ) : (∀ z : ℂ, a * conj z = conj (a * z)) ↔ conj a = a := by
  constructor
  · intro h
    have := h 1
    simpa using this.symm
  · intro h z
    rw [map_mul, h]

/-- Time reversal of the Kramers pair: `T (x, y) = (-conj y, conj x)`, `T² = -1`. -/
def T (v : ℂ × ℂ) : ℂ × ℂ := (-conj v.2, conj v.1)

theorem T_sq (v : ℂ × ℂ) : T (T v) = -v := by
  ext <;> simp [T]

/-- The matrix `(a b; c d)` on `ℂ²`. -/
def mat (a b c d : ℂ) (v : ℂ × ℂ) : ℂ × ℂ := (a * v.1 + b * v.2, c * v.1 + d * v.2)

/-- Kind `ℍ`: self-intertwiners of the Kramers pair are the matrices `(a b; -b̄ ā)`, i.e. the
quaternions: real dimension 4. -/
theorem kind_quaternion (a b c d : ℂ) :
    (∀ v, mat a b c d (T v) = T (mat a b c d v)) ↔ c = -conj b ∧ d = conj a := by
  constructor
  · intro h
    have h1 := h (1, 0)
    have h2 := h (0, 1)
    simp only [mat, T, map_zero, map_one, neg_zero, mul_zero, mul_one, zero_add, add_zero,
      Prod.mk.injEq] at h1 h2
    refine ⟨?_, h1.2⟩
    have := h1.1
    rw [this]; simp
  · rintro ⟨rfl, rfl⟩ v
    ext <;> simp [mat, T]
    ring

/-- Kind `ℂ`: the Kramers pair with rotations `diag (z, z̄)`, `|z| = 1` (axial symmetry, written for
`z = i`). Self-intertwiners are `diag (a, ā)`: one complex number. -/
theorem kind_complex (a b c d : ℂ) :
    ((∀ v, mat a b c d (T v) = T (mat a b c d v)) ∧
      ∀ v, mat a b c d (mat Complex.I 0 0 (-Complex.I) v)
        = mat Complex.I 0 0 (-Complex.I) (mat a b c d v)) ↔ b = 0 ∧ c = 0 ∧ d = conj a := by
  rw [kind_quaternion]
  constructor
  · rintro ⟨⟨hc, hd⟩, h⟩
    have h2 := congrArg Prod.fst (h (0, 1))
    simp [mat] at h2
    have hb : b = 0 := by
      have : (2 * Complex.I) * b = 0 := by linear_combination -h2
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    exact ⟨hb, by rw [hc, hb]; simp, hd⟩
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨⟨by simp, rfl⟩, fun v => ?_⟩
    ext <;> simp [mat] <;> ring

end Corep
