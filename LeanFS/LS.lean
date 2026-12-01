import LeanFS.Su2Real
import LeanFS.CorepSixJ
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# `LS` terms: SU(2) × SU(2) with time reversal

`term l s` is the space with `2L = l`, `2S = s`; time reversal acts on both factors.
* `irreducible` (without use of `T`: `irreducible_lin`), `inequivalent`, `distinct`.
* `endo_real` : the division algebra is `ℝ`.
-/

open ComplexConjugate TensorProduct Corep

namespace LS

open Su2Corep (SU2 Gr spin V mono mono_ne mono_span tor tor_mono ev ev_inj finrank_V
  irreducible_su2)

/-! ### The group and the terms -/

/-- `(g_L, g_S, power of T)`. -/
abbrev GrLS := SU2 × SU2 × Multiplicative (ZMod 4)

def πL : GrLS →* Gr := (MonoidHom.fst _ _).prod ((MonoidHom.snd _ _).comp (MonoidHom.snd _ _))
def πS : GrLS →* Gr := MonoidHom.snd _ _

/-- The antilinear elements; the same seen through `L` and through `S`. -/
def anti (g : GrLS) : Bool := Su2Corep.anti (πS g)

theorem grading : IsGrading anti := fun g h => by
  rw [anti, map_mul]; exact Su2Corep.grading _ _

/-- A corepresentation through a homomorphism of groups. -/
def pull {G G' : Type*} [Group G] [Group G'] {a : G → Bool} {a' : G' → Bool} {E : Type*}
    [AddCommGroup E] [Module ℂ E] (f : G' →* G) (h : ∀ g, a (f g) = a' g) (ρ : Cor a E) :
    Cor a' E where
  op := ρ.op.comp f
  semilinear g c v := by rw [← h]; exact ρ.semilinear (f g) c v

/-- The spaces `L` and `S`. -/
noncomputable def orb (l : ℕ) : Cor anti (V l) := pull πL (fun _ => rfl) (spin l)
noncomputable def spn (s : ℕ) : Cor anti (V s) := pull πS (fun _ => rfl) (spin s)

/-- **The term** `(l/2, s/2)`. -/
noncomputable def term (l s : ℕ) : Cor anti (V l ⊗[ℂ] V s) := (orb l).tprod (spn s)

def inL (g : SU2) : GrLS := (g, 1, 1)
def inS (g : SU2) : GrLS := (1, g, 1)

lemma op_one (n : ℕ) (v : V n) : (spin n).op (1, 1) v = v :=
  LinearMap.congr_fun (map_one (spin n).op) v

lemma term_L (l s : ℕ) (g : SU2) (u : V l) (w : V s) :
    (term l s).op (inL g) (u ⊗ₜ w) = (spin l).op (g, 1) u ⊗ₜ w :=
  (tprod_tmul (orb l) (spn s) (inL g) u w).trans (congrArg _ (op_one s w))

lemma term_S (l s : ℕ) (g : SU2) (u : V l) (w : V s) :
    (term l s).op (inS g) (u ⊗ₜ w) = u ⊗ₜ (spin s).op (g, 1) w :=
  (tprod_tmul (orb l) (spn s) (inS g) u w).trans
    (congrArg (· ⊗ₜ[ℂ] (spin s).op (g, 1) w) (op_one l u))

lemma smul_lin {l s : ℕ} {g : GrLS} (hg : anti g = false) (c : ℂ) (x : V l ⊗[ℂ] V s) :
    (term l s).op g (c • x) = c • (term l s).op g x := by
  rw [(term l s).semilinear, hg]; rfl

/-! ### Irreducibility -/

lemma op_sum {G E ι : Type*} [Group G] {a : G → Bool} [AddCommGroup E] [Module ℂ E] (ρ : Cor a E)
    (g : G) (t : Finset ι) (x : ι → E) : ρ.op g (∑ i ∈ t, x i) = ∑ i ∈ t, ρ.op g (x i) := map_sum _ _ _

/-- Components with different eigenvalues lie in an invariant subspace. -/
lemma extract {M ι : Type*} [AddCommGroup M] [Module ℂ M] [DecidableEq ι] (p : Submodule ℂ M)
    (A : M → M) (hA : ∀ v ∈ p, A v ∈ p) (hadd : ∀ (t : Finset ι) (x : ι → M), A (∑ i ∈ t, x i) = ∑ i ∈ t, A (x i))
    {lam : ι → ℂ} (hl : Function.Injective lam) (t : Finset ι) : ∀ x : ι → M,
    (∀ i c, A (c • x i) = (c * lam i) • x i) → ∑ i ∈ t, x i ∈ p → ∀ i ∈ t, x i ∈ p := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    intro x hx hp
    have hx1 : ∀ i, A (x i) = lam i • x i := fun i => by simpa using hx i 1
    have h1 := p.sub_mem (hA _ hp) (p.smul_mem (lam a) hp)
    rw [hadd, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.sum_insert ha, hx1, sub_self,
      zero_add] at h1
    have h2 : ∀ i ∈ t, x i ∈ p := fun i hi => by
      have h3 := ih (fun i => (lam i - lam a) • x i)
        (fun i c => by rw [smul_smul, hx, smul_smul]; congr 1; ring)
        (by simpa only [hx1, ← sub_smul] using h1) i hi
      have hne : lam i - lam a ≠ 0 := sub_ne_zero.mpr fun q => ha (hl q ▸ hi)
      have h4 := p.smul_mem (lam i - lam a)⁻¹ h3
      rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at h4
    rw [Finset.sum_insert ha] at hp
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · simpa using p.sub_mem hp (p.sum_mem h2)
    · exact h2 i hi

/-- Expansion in the monomials of `L`. -/
lemma expand {l s : ℕ} (x : V l ⊗[ℂ] V s) : ∃ w : Fin (l + 1) → V s, x = ∑ i, mono l i ⊗ₜ w i := by
  induction x using TensorProduct.inductionOn with
  | tmul u w =>
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (mono_span l u)
    exact ⟨fun i => c i • w, by simp only [TensorProduct.sum_tmul, TensorProduct.smul_tmul]⟩
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨fun i => a i + b i, by simp only [TensorProduct.tmul_add, Finset.sum_add_distrib]⟩

/-- **Irreducible already under the rotations** of `L` and `S`. -/
theorem irreducible_lin (l s : ℕ) (p : Submodule ℂ (V l ⊗[ℂ] V s))
    (hL : ∀ g, ∀ x ∈ p, (term l s).op (inL g) x ∈ p) (hS : ∀ g, ∀ x ∈ p, (term l s).op (inS g) x ∈ p) :
    p = ⊥ ∨ p = ⊤ := by
  refine or_iff_not_imp_left.mpr fun hbot => ?_
  obtain ⟨x, hx, hx0⟩ := p.ne_bot_iff.mp hbot
  obtain ⟨w, rfl⟩ := expand x
  obtain ⟨i, hi⟩ : ∃ i, mono l i ⊗ₜ[ℂ] w i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hx0 (Finset.sum_eq_zero fun i _ => hall i)
  have hw : w i ≠ 0 := fun h => hi (by rw [h, TensorProduct.tmul_zero])
  have h1 : mono l i ⊗ₜ[ℂ] w i ∈ p := extract p ((term l s).op (inL (tor l).1)) (hL _)
    (op_sum _ _) (ev_inj l) Finset.univ (fun i => mono l i ⊗ₜ[ℂ] w i) (fun i c => by
      rw [smul_lin rfl, term_L, show (spin l).op ((tor l).1, 1) (mono l i) = ev l i • mono l i from
        tor_mono l i, ← TensorProduct.smul_tmul', smul_smul]) hx i (Finset.mem_univ i)
  have h2 : ∀ u, u ⊗ₜ[ℂ] w i ∈ p := fun u => by
    rcases irreducible_su2 l (p.comap ((TensorProduct.mk ℂ (V l) (V s)).flip (w i)))
      (fun g v hv => by
        have := hL g _ hv
        rwa [show ((TensorProduct.mk ℂ (V l) (V s)).flip (w i)) v = v ⊗ₜ w i from rfl, term_L] at this)
      with h | h
    · exact absurd ((Submodule.mem_bot ℂ).mp (h ▸ (show mono l i ∈ p.comap
        ((TensorProduct.mk ℂ (V l) (V s)).flip (w i)) from h1))) (mono_ne l i)
    · exact (show u ∈ p.comap ((TensorProduct.mk ℂ (V l) (V s)).flip (w i)) from
        h ▸ Submodule.mem_top)
  have h3 : ∀ u v, u ⊗ₜ[ℂ] v ∈ p := fun u v => by
    rcases irreducible_su2 s (p.comap (TensorProduct.mk ℂ (V l) (V s) u)) (fun g v hv => by
        have := hS g _ hv
        rwa [TensorProduct.mk_apply, term_S] at this) with h | h
    · exact absurd ((Submodule.mem_bot ℂ).mp (h ▸ (show w i ∈ p.comap
        (TensorProduct.mk ℂ (V l) (V s) u) from h2 u))) hw
    · exact (show v ∈ p.comap (TensorProduct.mk ℂ (V l) (V s) u) from h ▸ Submodule.mem_top)
  refine Submodule.eq_top_iff'.mpr fun t => ?_
  induction t using TensorProduct.inductionOn with
  | tmul u v => exact h3 u v
  | add x y hx hy => exact p.add_mem hx hy

lemma finrank_term (l s : ℕ) : Module.finrank ℂ (V l ⊗[ℂ] V s) = (l + 1) * (s + 1) := by
  rw [Module.finrank_tensorProduct, finrank_V, finrank_V]

instance (l s : ℕ) : Nontrivial (V l ⊗[ℂ] V s) :=
  Module.nontrivial_of_finrank_pos (R := ℂ) (by rw [finrank_term]; positivity)

theorem irreducible (l s : ℕ) : Irreducible (term l s) :=
  ⟨inferInstance, fun p hp => irreducible_lin l s p (fun _ => hp _) (fun _ => hp _)⟩

/-! ### Inequivalence -/

/-- A nonzero map that commutes with SU(2) exists only between equal spins. -/
lemma su2_schur {n m : ℕ} (f : V n →ₗ[ℂ] V m)
    (hf : ∀ (g : SU2) v, f ((spin n).op (g, 1) v) = (spin m).op (g, 1) (f v)) (h : f ≠ 0) : n = m := by
  have hk := (irreducible_su2 n (LinearMap.ker f) fun g v hv => by
    rw [LinearMap.mem_ker] at hv ⊢; rw [hf, hv, map_zero]).resolve_right
      fun q => h (LinearMap.ker_eq_top.mp q)
  have hr := (irreducible_su2 m (LinearMap.range f) fun g w hw => by
    obtain ⟨v, rfl⟩ := hw; exact ⟨_, hf g v⟩).resolve_left fun q => h (LinearMap.range_eq_bot.mp q)
  have := (LinearEquiv.ofBijective f
    ⟨LinearMap.ker_eq_bot.mp hk, LinearMap.range_eq_top.mp hr⟩).finrank_eq
  rw [finrank_V, finrank_V] at this
  omega

/-- A tensor is zero if all its contractions on the right are. -/
lemma contr_right {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [FiniteDimensional ℂ B] (x : A ⊗[ℂ] B)
    (h : ∀ φ : Module.Dual ℂ B, TensorProduct.rid ℂ A (φ.lTensor A x) = 0) : x = 0 := by
  let b := Module.finBasis ℂ B
  have e : ∀ y : A ⊗[ℂ] B, y = ∑ j, TensorProduct.rid ℂ A ((b.coord j).lTensor A y) ⊗ₜ b j := fun y => by
    induction y using TensorProduct.inductionOn with
    | add y z hy hz =>
      conv_lhs => rw [hy, hz]
      simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib]
    | tmul u w =>
      conv_lhs => rw [← b.sum_repr w, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, TensorProduct.smul_tmul]; rfl
  rw [e x]
  exact Finset.sum_eq_zero fun j _ => by rw [h, TensorProduct.zero_tmul]

/-- A nonzero map `V a ⊗ V b → V c ⊗ V d` that commutes with the rotations of the left factor. -/
lemma left_eq {a b c d : ℕ} (f : V a ⊗[ℂ] V b →ₗ[ℂ] V c ⊗[ℂ] V d)
    (hf : ∀ (g : SU2) u w, f ((spin a).op (g, 1) u ⊗ₜ w) = (term c d).op (inL g) (f (u ⊗ₜ w)))
    (h : f ≠ 0) : a = c := by
  by_contra hne
  refine h (TensorProduct.ext' fun u w => contr_right _ fun φ => ?_)
  let k : V a →ₗ[ℂ] V c := (TensorProduct.rid ℂ (V c)).toLinearMap ∘ₗ φ.lTensor (V c) ∘ₗ f ∘ₗ
    (TensorProduct.mk ℂ (V a) (V b)).flip w
  have hk : ∀ (g : SU2) v, k ((spin a).op (g, 1) v) = (spin c).op (g, 1) (k v) := fun g v => by
    change TensorProduct.rid ℂ (V c) (φ.lTensor (V c) (f ((spin a).op (g, 1) v ⊗ₜ w)))
      = (spin c).op (g, 1) (TensorProduct.rid ℂ (V c) (φ.lTensor (V c) (f (v ⊗ₜ w))))
    rw [hf]
    generalize f (v ⊗ₜ w) = x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul u z =>
      rw [term_L, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
        TensorProduct.rid_tmul, (spin c).semilinear]
      rfl
  by_contra h0
  exact hne (su2_schur k hk fun q => h0 (LinearMap.congr_fun q u))

theorem inequivalent {a b c d : ℕ} (h : (a, b) ≠ (c, d)) (f : V a ⊗[ℂ] V b →ₗ[ℂ] V c ⊗[ℂ] V d)
    (hf : Comm (term a b) (term c d) f) : f = 0 := by
  by_contra h0
  refine h (Prod.ext (left_eq f (fun g u w => by rw [← hf, term_L]) h0) ?_)
  -- the same after a swap
  let k := (TensorProduct.comm ℂ (V c) (V d)).toLinearMap ∘ₗ f ∘ₗ
    (TensorProduct.comm ℂ (V b) (V a)).toLinearMap
  refine left_eq k (fun g u w => ?_) fun q => h0 (TensorProduct.ext' fun u w => ?_)
  · change TensorProduct.comm ℂ (V c) (V d) (f (w ⊗ₜ (spin b).op (g, 1) u))
      = (term d c).op (inL g) (TensorProduct.comm ℂ (V c) (V d) (f (w ⊗ₜ u)))
    rw [← term_S, hf]
    generalize f (w ⊗ₜ u) = x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul y z => rw [term_S, TensorProduct.comm_tmul, TensorProduct.comm_tmul, term_L]
  · have := LinearMap.congr_fun q (w ⊗ₜ u)
    exact (TensorProduct.comm ℂ (V c) (V d)).injective (this.trans (map_zero _).symm)

/-- The space of the term `x = (l, s)`, with its instances fixed. -/
def T (x : ℕ × ℕ) : Type := V x.1 ⊗[ℂ] V x.2

noncomputable instance (x : ℕ × ℕ) : AddCommGroup (T x) := inferInstanceAs (AddCommGroup (V x.1 ⊗[ℂ] V x.2))
noncomputable instance (x : ℕ × ℕ) : Module ℂ (T x) := inferInstanceAs (Module ℂ (V x.1 ⊗[ℂ] V x.2))
instance (x : ℕ × ℕ) : FiniteDimensional ℂ (T x) :=
  inferInstanceAs (FiniteDimensional ℂ (V x.1 ⊗[ℂ] V x.2))
instance (x : ℕ × ℕ) : Nontrivial (T x) := inferInstanceAs (Nontrivial (V x.1 ⊗[ℂ] V x.2))

/-- The list of all terms. -/
noncomputable def terms (x : ℕ × ℕ) : Cor anti (T x) := term x.1 x.2

/-- **All terms** are irreducible and pairwise inequivalent. -/
theorem distinct : Distinct terms := ⟨fun x => irreducible x.1 x.2, fun x y h f hf hb => by
  have h0 : f = 0 := inequivalent (a := x.1) (b := x.2) (c := y.1) (d := y.2) h f hf
  obtain ⟨v, hv⟩ := exists_ne (0 : T x)
  exact hv (hb.1 (by rw [h0]; rfl))⟩

/-! ### The division algebra -/

/-- An antilinear element makes a scalar real. -/
lemma real_scalar {G E : Type*} [Group G] {a : G → Bool} [AddCommGroup E] [Module ℂ E] {ρ : Cor a E}
    {f : E →ₗ[ℂ] E} (hf : Comm ρ ρ f) {μ : ℂ} (hid : ∀ x, f x = μ • x) {g : G} (hg : a g = true)
    {v : E} (hv : v ≠ 0) : ∃ r : ℝ, (r : ℂ) = μ := by
  have hT := hf g v
  rw [hid, hid, ρ.semilinear, hg, ite_eq_left rfl, ← sub_eq_zero, ← sub_smul] at hT
  have hne : ρ.op g v ≠ 0 := fun h => hv (by
    have h1 : ρ.op (g⁻¹ * g) v = v := by rw [inv_mul_cancel, map_one]; rfl
    rw [← h1, map_mul, mul_apply_eq_comp, h, map_zero])
  obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.mp
    (sub_eq_zero.mp ((smul_eq_zero.mp hT).resolve_right hne)).symm
  exact ⟨r, hr.symm⟩

/-- **`D = ℝ`** for every term. -/
theorem endo_real {l s : ℕ} {f : V l ⊗[ℂ] V s →ₗ[ℂ] V l ⊗[ℂ] V s}
    (hf : Comm (term l s) (term l s) f) : ∃ r : ℝ, ∀ x, f x = (r : ℂ) • x := by
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (K := ℂ) (V := V l ⊗[ℂ] V s) f
  have hinv : ∀ g, anti g = false → ∀ x ∈ Module.End.eigenspace f μ,
      (term l s).op g x ∈ Module.End.eigenspace f μ := fun g hg x hx => by
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    rw [hf, hx, smul_lin hg]
  have htop := (irreducible_lin l s _ (fun g => hinv _ rfl) (fun g => hinv _ rfl)).resolve_left hμ
  have hid : ∀ x, f x = μ • x := fun x => Module.End.mem_eigenspace_iff.mp (htop ▸ Submodule.mem_top)
  obtain ⟨v, hv⟩ := exists_ne (0 : V l ⊗[ℂ] V s)
  obtain ⟨r, hr⟩ := real_scalar hf hid (g := (1, 1, Multiplicative.ofAdd 1)) rfl hv
  exact ⟨r, fun x => by rw [hid, hr]⟩

end LS
