import LeanFS.ProdOrb
import LeanFS.QuasiSpinNorm
import LeanFS.HoleCfp

/-!
# The quasi-spin factor of one step (stage 164, F4b)

A shell `E` with `N` spin-orbitals (antisymmetric nondegenerate `β`, a basis `e`, its dual `bs`) and couplings `DE n`
of its `n`-electron states. In a **seniority-adapted normalized convention** the coupling of a state of `n = m + 2k`
electrons is the quasi-spin multiplet `f_k = Lᵏ p / √(P_A(k))` (`fst`, `A = N - 2m`) over the coupling of a primitive
state `p` of `m` electrons (`H1`), and the dual maps read off the primitive part (`H2`) and vanish on the other
multiplets (`H3`). Creation `a†_φ(u)` (`hcre`) then has the reduced elements

* `cre_same` : **seniority up, `(m, k) → (m + 1, k)`: `r(k) = √((A - 2k)/A) r(0)`**;
* `cre_down` : **seniority down, `(m, k) → (m - 1, k + 1)`: `r(k) = √(k + 1) r(0)`**;

with `r(0)` the reduced element between the states of `m` and `m + 1` electrons. The dependence on the number of
electrons is the quasi-spin Clebsch–Gordan coefficient of `create_norm` (quasi-spin Wigner–Eckart).

* `Sys.orb_step_qs` : in one step of Sasaki's recursion (`orb_step_real`) **`L_j = (-1)^(p_B k) √((A - 2k)/A) r_A(0)
  r_B c`**: the number of electrons in the shell enters only through the quasi-spin factor.

The hypotheses are on the four conventions of `m`, `n`, `n + 1` and `m + 1` electrons only, and the primitive state
`q'` of `m - 1` electrons is homogeneous. Conventions with H0–H3 for all `n ≤ N/2` are `senConv` (`ShellSen`).
-/

open TensorProduct exteriorPower

namespace Corep

section Mem

variable {E : Type*} [AddCommGroup E] [Module ℂ E] {β : Bil E} {N : ℕ} (e : Module.Basis (Fin N) ℂ E)
  (bs : Fin N → E)

lemma fst_zero (A : ℝ) (p : ExteriorAlgebra ℂ E) : fst e bs A 0 p = p := by
  simp [fst, nfac, ladP]

lemma fst_of_zero (A : ℝ) (k : ℕ) : fst e bs A k (0 : ExteriorAlgebra ℂ E) = 0 := by
  rw [fst, Lpow_eq, map_zero, smul_zero]

lemma fst_mem {d : ℕ} {q : ExteriorAlgebra ℂ E} (hq : q ∈ ⋀[ℂ]^d E) (A : ℝ) (k : ℕ) :
    fst e bs A k q ∈ ⋀[ℂ]^(d + 2 * k) E :=
  Submodule.smul_mem _ _ (Lp_pow_mem e bs hq k)

/-- `p₁ = a†_v p - c L ã_v p` has `m + 1` electrons. -/
lemma p1_mem {m : ℕ} (v : E) {p : ExteriorAlgebra ℂ E} (hp : p ∈ ⋀[ℂ]^m E) (c : ℂ) :
    ExteriorAlgebra.ι ℂ v * p - c • Lp e bs (iw β v p) ∈ ⋀[ℂ]^(m + 1) E := by
  refine Submodule.sub_mem _ (ι_mul_mem v hp) (Submodule.smul_mem _ _ ?_)
  rcases m with _ | m
  · rw [(iw_mem (β := β) v hp).2 rfl, ← LpL_apply, map_zero]
    exact Submodule.zero_mem _
  · simpa using Lp_mem e bs (iw_mem (β := β) v hp).1

/-- `f_{k+1}(ã_v p)` has `m + 2k + 1` electrons. -/
lemma fst_iw_mem {m : ℕ} (v : E) {p : ExteriorAlgebra ℂ E} (hp : p ∈ ⋀[ℂ]^m E) (A : ℝ) (k : ℕ) :
    fst e bs A (k + 1) (iw β v p) ∈ ⋀[ℂ]^(m + 2 * k + 1) E := by
  rcases m with _ | m
  · rw [(iw_mem (β := β) v hp).2 rfl, fst_of_zero]
    exact Submodule.zero_mem _
  · have h := fst_mem e bs (iw_mem (β := β) v hp).1 A (k + 1)
    rwa [show m + 1 - 1 + 2 * (k + 1) = m + 1 + 2 * k + 1 by omega] at h

end Mem

end Corep

namespace Sys

open Corep

variable {E : Type*} [AddCommGroup E] [Module ℂ E] {β : Bil E} {N : ℕ}
  (e : Module.Basis (Fin N) ℂ E) (bs : Fin N → E)
  (hβ : ∀ u w, β w u = -β u w) (hn : Nondeg β) (hd : ∀ i j, β (bs i) (e j) = if i = j then 1 else 0)
variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} {X : C → Type*}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {hg : IsGrading anti} {ρ : Cor anti E}
variable {RE : ℕ → C → Type*} [∀ k x, Fintype (RE k x)] [∀ k x, DecidableEq (RE k x)] [∀ k, Fintype (Σ x, RE k x)]
variable {a : C} {φ : X a →ₗ[ℂ] E} {A : Blk (X a) E}
  (hcre : ∀ n u (x : ⋀[ℂ]^n E), (A n (n + 1) (u ⊗ₜ x) : ExteriorAlgebra ℂ E) = ExteriorAlgebra.ι ℂ (φ u) * x)

include hβ hn hd hcre

omit hβ hn hd in
/-- The two terms of `a†` on `f_k(p)` as elements of `⋀ⁿ⁺¹`. -/
lemma cre_split {m k n : ℕ} (hnk : n = m + 2 * k) (Aq : ℝ) (hAq : Aq = N - 2 * m) (hk : 2 * (k : ℝ) < Aq)
    (u : X a) (y : ⋀[ℂ]^n E) (p : ExteriorAlgebra ℂ E) (hp : p ∈ ⋀[ℂ]^m E) (hy : (y : ExteriorAlgebra ℂ E) =
      fst e bs Aq k p) :
    ∃ (h₁ : fst e bs (Aq - 2) k (ExteriorAlgebra.ι ℂ (φ u) * p -
        ((2 * m : ℂ) - 2 - N)⁻¹ • Lp e bs (iw β (φ u) p)) ∈ ⋀[ℂ]^(n + 1) E)
      (h₂ : fst e bs (Aq + 2) (k + 1) (iw β (φ u) p) ∈ ⋀[ℂ]^(n + 1) E),
      A n (n + 1) (u ⊗ₜ y) = ((Real.sqrt ((Aq - 2 * k) / Aq) : ℝ) : ℂ) • ⟨_, h₁⟩ -
        ((Real.sqrt (2 * ((k : ℝ) + 1) / (Aq + 2)) : ℝ) : ℂ) • ⟨_, h₂⟩ := by
  have h₁ := fst_mem e bs (p1_mem (β := β) e bs (φ u) hp ((2 * m : ℂ) - 2 - N)⁻¹) (Aq - 2) k
  rw [show m + 1 + 2 * k = n + 1 by omega] at h₁
  have h₂ := fst_iw_mem (β := β) e bs (φ u) hp (Aq + 2) k
  rw [show m + 2 * k + 1 = n + 1 by omega] at h₂
  refine ⟨h₁, h₂, Subtype.ext ?_⟩
  rw [hcre, hy, create_norm e bs (φ u) p Aq hAq k hk]
  rfl

/-- **Seniority up, on one product**: `a†` from `(m, k)` to `(m + 1, k)` is `√((A - 2k)/A)` times `a†` from `m` to
`m + 1`. -/
theorem cre_same_pure {m k n n' : ℕ} (hnk : n = m + 2 * k) (hn' : n' = n + 1) (Aq : ℝ) (hAq : Aq = N - 2 * m)
    (hk : 2 * (k : ℝ) < Aq) {Dm : Decomp (extCor hg ρ m) τ (RE m)} {Dn : Decomp (extCor hg ρ n) τ (RE n)}
    {Dn' : Decomp (extCor hg ρ n') τ (RE n')} {Dm1 : Decomp (extCor hg ρ (m + 1)) τ (RE (m + 1))}
    {f g : C} {s₀ : RE n f} {t₀ : RE m f} {r' : RE n' g} {r₀ : RE (m + 1) g}
    (H0 : ∀ x, Λp e bs β (Dm.b f t₀ x) = 0)
    (H1 : ∀ x, (Dn.b f s₀ x : ExteriorAlgebra ℂ E) = fst e bs Aq k (Dm.b f t₀ x))
    (H2 : ∀ (q : ⋀[ℂ]^n' E) (q₀ : ⋀[ℂ]^(m + 1) E), Λp e bs β q₀ = 0 →
      (q : ExteriorAlgebra ℂ E) = fst e bs (Aq - 2) k q₀ → Dn'.a g r' q = Dm1.a g r₀ q₀)
    (H3 : ∀ (q : ⋀[ℂ]^n' E) (q' : ExteriorAlgebra ℂ E), q' ∈ ⋀[ℂ]^(m - 1) E → Λp e bs β q' = 0 →
      (q : ExteriorAlgebra ℂ E) = fst e bs (Aq + 2) (k + 1) q' → Dn'.a g r' q = 0)
    (H3₀ : ∀ (q : ⋀[ℂ]^(m + 1) E) (q' : ExteriorAlgebra ℂ E), q' ∈ ⋀[ℂ]^(m - 1) E →
      Λp e bs β q' = 0 →
      (q : ExteriorAlgebra ℂ E) = fst e bs (Aq + 2) 1 q' → Dm1.a g r₀ q = 0)
    (u : X a) (x : X f) :
    Dn'.a g r' (A n n' (u ⊗ₜ Dn.b f s₀ x)) =
      ((Real.sqrt ((Aq - 2 * k) / Aq) : ℝ) : ℂ) • Dm1.a g r₀ (A m (m + 1) (u ⊗ₜ Dm.b f t₀ x)) := by
  subst hn'
  have hA0 : 0 < Aq := by have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith
  set p : ExteriorAlgebra ℂ E := (Dm.b f t₀ x : ExteriorAlgebra ℂ E) with hpdef
  have hp : p ∈ ⋀[ℂ]^m E := (Dm.b f t₀ x).2
  have hm : (2 * m : ℂ) - 2 - N ≠ 0 := fun h => by
    have h' : (2 * m - 2 - N : ℝ) = 0 := by exact_mod_cast h
    linarith
  have hΛ₁ := dbl_split e bs hβ hn hd (φ u) hp (H0 x) hm
  have hΛ' := prim_iw e bs (φ u) (H0 x)
  have hiw := (iw_mem (β := β) (φ u) hp).1
  -- at `k`
  obtain ⟨h₁, h₂, hsplit⟩ := cre_split e bs hcre hnk Aq hAq hk u (Dn.b f s₀ x) p hp (H1 x)
  -- at `0`
  obtain ⟨h₁', h₂', hsplit'⟩ := cre_split e bs hcre (k := 0) (by omega) Aq hAq (by simpa using hA0) u
    (Dm.b f t₀ x) p hp (by rw [fst_zero])
  rw [hsplit, hsplit', map_sub, map_sub, map_smul, map_smul, map_smul, map_smul,
    H2 ⟨_, h₁⟩ ⟨_, p1_mem (β := β) e bs (φ u) hp _⟩ hΛ₁ rfl, H3 ⟨_, h₂⟩ _ hiw hΛ' rfl, H3₀ ⟨_, h₂'⟩ _ hiw hΛ' rfl]
  have e0 : (⟨_, h₁'⟩ : ⋀[ℂ]^(m + 1) E) = ⟨_, p1_mem (β := β) e bs (φ u) hp ((2 * m : ℂ) - 2 - N)⁻¹⟩ :=
    Subtype.ext (fst_zero e bs _ _)
  simp only [Nat.cast_zero, mul_zero, sub_zero, div_self hA0.ne', Real.sqrt_one, Complex.ofReal_one, one_smul,
    smul_zero, sub_zero, e0]

/-- **Seniority down, on one product**: `a†` from `(m, k)` to `(m - 1, k + 1)` is `√(k + 1)` times `a†` from
`(m, 0)` to `(m - 1, 1)`. -/
theorem cre_down_pure {m k n n' : ℕ} (hnk : n = m + 2 * k) (hn' : n' = n + 1) (Aq : ℝ) (hAq : Aq = N - 2 * m)
    (hk : 2 * (k : ℝ) < Aq) {Dm : Decomp (extCor hg ρ m) τ (RE m)} {Dn : Decomp (extCor hg ρ n) τ (RE n)}
    {Dn' : Decomp (extCor hg ρ n') τ (RE n')} {Dm1 : Decomp (extCor hg ρ (m + 1)) τ (RE (m + 1))}
    {f g : C} {s₀ : RE n f} {t₀ : RE m f} {r' : RE n' g} {r₁ : RE (m + 1) g}
    (H0 : ∀ x, Λp e bs β (Dm.b f t₀ x) = 0)
    (H1 : ∀ x, (Dn.b f s₀ x : ExteriorAlgebra ℂ E) = fst e bs Aq k (Dm.b f t₀ x))
    (H2 : ∀ (q : ⋀[ℂ]^n' E) (q₁ : ⋀[ℂ]^(m + 1) E) (q' : ExteriorAlgebra ℂ E), q' ∈ ⋀[ℂ]^(m - 1) E →
      Λp e bs β q' = 0 →
      (q : ExteriorAlgebra ℂ E) = fst e bs (Aq + 2) (k + 1) q' → (q₁ : ExteriorAlgebra ℂ E) = fst e bs (Aq + 2) 1 q' →
      Dn'.a g r' q = Dm1.a g r₁ q₁)
    (H3 : ∀ (q : ⋀[ℂ]^n' E) (q₀ : ⋀[ℂ]^(m + 1) E), Λp e bs β q₀ = 0 →
      (q : ExteriorAlgebra ℂ E) = fst e bs (Aq - 2) k q₀ → Dn'.a g r' q = 0)
    (H3₀ : ∀ q : ⋀[ℂ]^(m + 1) E, Λp e bs β q = 0 → Dm1.a g r₁ q = 0)
    (u : X a) (x : X f) :
    Dn'.a g r' (A n n' (u ⊗ₜ Dn.b f s₀ x)) =
      ((Real.sqrt ((k : ℝ) + 1) : ℝ) : ℂ) • Dm1.a g r₁ (A m (m + 1) (u ⊗ₜ Dm.b f t₀ x)) := by
  subst hn'
  have hA0 : 0 < Aq := by have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith
  set p : ExteriorAlgebra ℂ E := (Dm.b f t₀ x : ExteriorAlgebra ℂ E) with hpdef
  have hp : p ∈ ⋀[ℂ]^m E := (Dm.b f t₀ x).2
  have hm : (2 * m : ℂ) - 2 - N ≠ 0 := fun h => by
    have h' : (2 * m - 2 - N : ℝ) = 0 := by exact_mod_cast h
    linarith
  have hΛ₁ := dbl_split e bs hβ hn hd (φ u) hp (H0 x) hm
  have hΛ' := prim_iw e bs (φ u) (H0 x)
  have hiw := (iw_mem (β := β) (φ u) hp).1
  obtain ⟨h₁, h₂, hsplit⟩ := cre_split e bs hcre hnk Aq hAq hk u (Dn.b f s₀ x) p hp (H1 x)
  obtain ⟨h₁', h₂', hsplit'⟩ := cre_split e bs hcre (k := 0) (by omega) Aq hAq (by simpa using hA0) u
    (Dm.b f t₀ x) p hp (by rw [fst_zero])
  have e0 : (⟨_, h₁'⟩ : ⋀[ℂ]^(m + 1) E) = ⟨_, p1_mem (β := β) e bs (φ u) hp ((2 * m : ℂ) - 2 - N)⁻¹⟩ :=
    Subtype.ext (fst_zero e bs _ _)
  rw [hsplit, hsplit', map_sub, map_sub, map_smul, map_smul, map_smul, map_smul,
    H3 ⟨_, h₁⟩ ⟨_, p1_mem (β := β) e bs (φ u) hp _⟩ hΛ₁ rfl, H2 ⟨_, h₂⟩ ⟨_, h₂'⟩ _ hiw hΛ' rfl rfl, e0,
    H3₀ ⟨_, p1_mem (β := β) e bs (φ u) hp ((2 * m : ℂ) - 2 - N)⁻¹⟩ hΛ₁]
  have hs : Real.sqrt (2 * ((k : ℝ) + 1) / (Aq + 2)) =
      Real.sqrt ((k : ℝ) + 1) * Real.sqrt (2 * (((0 : ℕ) : ℝ) + 1) / (Aq + 2)) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    push_cast
    ring
  rw [hs, Complex.ofReal_mul, smul_zero, smul_zero, zero_sub, zero_sub, smul_neg, mul_smul]

/-! ### The reduced elements -/

section Rmat

variable [DecidableEq C] {L : C → C → C → Type*} [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)]
variable [∀ x y, Fintype (Σ z, L x y z)] (S : Sys τ L)
variable (hA : ∀ k k', Comm ((τ a).tprod (extCor hg ρ k)) (extCor hg ρ k') (A k k'))

/-- **Seniority up**: the reduced element of `a†` from `(m, k)` to `(m + 1, k)` is `√((A - 2k)/A)` times that from
`m` to `m + 1` electrons. -/
theorem cre_same {m k n n' : ℕ} (hnk : n = m + 2 * k) (hn' : n' = n + 1) (Aq : ℝ) (hAq : Aq = N - 2 * m)
    (hk : 2 * (k : ℝ) < Aq) {Dm : Decomp (extCor hg ρ m) τ (RE m)} {Dn : Decomp (extCor hg ρ n) τ (RE n)}
    {Dn' : Decomp (extCor hg ρ n') τ (RE n')} {Dm1 : Decomp (extCor hg ρ (m + 1)) τ (RE (m + 1))}
    {f g : C} {s₀ : RE n f} {t₀ : RE m f} {r' : RE n' g} {r₀ : RE (m + 1) g}
    (H0 : ∀ x, Λp e bs β (Dm.b f t₀ x) = 0)
    (H1 : ∀ x, (Dn.b f s₀ x : ExteriorAlgebra ℂ E) = fst e bs Aq k (Dm.b f t₀ x))
    (H2 : ∀ (q : ⋀[ℂ]^n' E) (q₀ : ⋀[ℂ]^(m + 1) E), Λp e bs β q₀ = 0 →
      (q : ExteriorAlgebra ℂ E) = fst e bs (Aq - 2) k q₀ → Dn'.a g r' q = Dm1.a g r₀ q₀)
    (H3 : ∀ (q : ⋀[ℂ]^n' E) (q' : ExteriorAlgebra ℂ E), q' ∈ ⋀[ℂ]^(m - 1) E → Λp e bs β q' = 0 →
      (q : ExteriorAlgebra ℂ E) = fst e bs (Aq + 2) (k + 1) q' → Dn'.a g r' q = 0)
    (H3₀ : ∀ (q : ⋀[ℂ]^(m + 1) E) (q' : ExteriorAlgebra ℂ E), q' ∈ ⋀[ℂ]^(m - 1) E →
      Λp e bs β q' = 0 →
      (q : ExteriorAlgebra ℂ E) = fst e bs (Aq + 2) 1 q' → Dm1.a g r₀ q = 0)
    (ta : L a f g) (w : X g) :
    (rmat (Dn.rtree S.distinct fun x => S.coup a x) Dn' ⟨A n n', hA _ _⟩ g r' ⟨f, s₀, ta⟩).1 w =
      ((Real.sqrt ((Aq - 2 * k) / Aq) : ℝ) : ℂ) •
        (rmat (Dm.rtree S.distinct fun x => S.coup a x) Dm1 ⟨A m (m + 1), hA _ _⟩ g r₀
          ⟨f, t₀, ta⟩).1 w := by
  change Dn'.a g r' (A n n' ((Dn.b f s₀).lTensor (X a) ((S.coup a f).b g ta w))) =
    _ • Dm1.a g r₀ (A m (m + 1) ((Dm.b f t₀).lTensor (X a) ((S.coup a f).b g ta w)))
  generalize (S.coup a f).b g ta w = t
  induction t using TensorProduct.inductionOn with
  | tmul u x =>
    simp only [LinearMap.lTensor_tmul]
    exact cre_same_pure e bs hβ hn hd hcre hnk hn' Aq hAq hk H0 H1 H2 H3 H3₀ u x
  | add t t' ht ht' => simp only [map_add, ht, ht', smul_add]

/-- **Seniority down**: the reduced element of `a†` from `(m, k)` to `(m - 1, k + 1)` is `√(k + 1)` times that from
`(m, 0)` to `(m - 1, 1)`. -/
theorem cre_down {m k n n' : ℕ} (hnk : n = m + 2 * k) (hn' : n' = n + 1) (Aq : ℝ) (hAq : Aq = N - 2 * m)
    (hk : 2 * (k : ℝ) < Aq) {Dm : Decomp (extCor hg ρ m) τ (RE m)} {Dn : Decomp (extCor hg ρ n) τ (RE n)}
    {Dn' : Decomp (extCor hg ρ n') τ (RE n')} {Dm1 : Decomp (extCor hg ρ (m + 1)) τ (RE (m + 1))}
    {f g : C} {s₀ : RE n f} {t₀ : RE m f} {r' : RE n' g} {r₁ : RE (m + 1) g}
    (H0 : ∀ x, Λp e bs β (Dm.b f t₀ x) = 0)
    (H1 : ∀ x, (Dn.b f s₀ x : ExteriorAlgebra ℂ E) = fst e bs Aq k (Dm.b f t₀ x))
    (H2 : ∀ (q : ⋀[ℂ]^n' E) (q₁ : ⋀[ℂ]^(m + 1) E) (q' : ExteriorAlgebra ℂ E), q' ∈ ⋀[ℂ]^(m - 1) E →
      Λp e bs β q' = 0 →
      (q : ExteriorAlgebra ℂ E) = fst e bs (Aq + 2) (k + 1) q' → (q₁ : ExteriorAlgebra ℂ E) = fst e bs (Aq + 2) 1 q' →
      Dn'.a g r' q = Dm1.a g r₁ q₁)
    (H3 : ∀ (q : ⋀[ℂ]^n' E) (q₀ : ⋀[ℂ]^(m + 1) E), Λp e bs β q₀ = 0 →
      (q : ExteriorAlgebra ℂ E) = fst e bs (Aq - 2) k q₀ → Dn'.a g r' q = 0)
    (H3₀ : ∀ q : ⋀[ℂ]^(m + 1) E, Λp e bs β q = 0 → Dm1.a g r₁ q = 0)
    (ta : L a f g) (w : X g) :
    (rmat (Dn.rtree S.distinct fun x => S.coup a x) Dn' ⟨A n n', hA _ _⟩ g r' ⟨f, s₀, ta⟩).1 w =
      ((Real.sqrt ((k : ℝ) + 1) : ℝ) : ℂ) •
        (rmat (Dm.rtree S.distinct fun x => S.coup a x) Dm1 ⟨A m (m + 1), hA _ _⟩ g r₁
          ⟨f, t₀, ta⟩).1 w := by
  change Dn'.a g r' (A n n' ((Dn.b f s₀).lTensor (X a) ((S.coup a f).b g ta w))) =
    _ • Dm1.a g r₁ (A m (m + 1) ((Dm.b f t₀).lTensor (X a) ((S.coup a f).b g ta w)))
  generalize (S.coup a f).b g ta w = t
  induction t using TensorProduct.inductionOn with
  | tmul u x =>
    simp only [LinearMap.lTensor_tmul]
    exact cre_down_pure e bs hβ hn hd hcre hnk hn' Aq hAq hk H0 H1 H2 H3 H3₀ u x
  | add t t' ht ht' => simp only [map_add, ht, ht', smul_add]

end Rmat

/-! ### One step of the recursion -/

section Step

variable [DecidableEq C] {L : C → C → C → Type*} [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)]
variable [∀ x y, Fintype (Σ z, L x y z)] (S : Sys τ L) [FiniteDimensional ℂ E]
variable {F : Type*} [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F] {σ : Cor anti F}
variable {RF : ℕ → C → Type*} [∀ k x, Fintype (RF k x)] [∀ k x, DecidableEq (RF k x)] [∀ k, Fintype (Σ x, RF k x)]
variable {DE : ∀ k, Decomp (extCor hg ρ k) τ (RE k)}
variable {DF : ∀ l, Decomp (extCor hg σ l) τ (RF l)} {b : C} {B : Blk (X b) F}
variable (hA : ∀ k k', Comm ((τ a).tprod (extCor hg ρ k)) (extCor hg ρ k') (A k k'))
variable (hB : ∀ l l', Comm ((τ b).tprod (extCor hg σ l)) (extCor hg σ l') (B l l'))

/-- **One step with creation in a shell of the new orbital**: `L_j = (-1)^(p_B k) √((A - 2k)/A) r_A r_B c`, with
`r_A` the reduced element of `a†` between `m` and `m + 1` electrons, which does not depend on the number `m + 2k` of
electrons in the shell. -/
theorem orb_step_qs {θ f Φ g Ψ' Φk Ψk : C} {n n' : ℕ} (pB : ℕ) (i : Occ n) (j : Occ n') (s : L a b θ)
    (ta : L a f g) (tb : L b Φ Ψ') (tk : L f Φ Φk) (top : L θ Φk Ψk) (t' : L g Ψ' Ψk)
    (s₀ : RE i.1.1 f) (s₂ : RF i.1.2 Φ) (r' : RE j.1.1 g) (s' : RF j.1.2 Ψ')
    {m k : ℕ} (hnk : i.1.1 = m + 2 * k) (hn' : j.1.1 = i.1.1 + 1) (Aq : ℝ) (hAq : Aq = N - 2 * m)
    (hk : 2 * (k : ℝ) < Aq) {t₀ : RE m f} {r₀ : RE (m + 1) g}
    (H0 : ∀ x, Λp e bs β ((DE m).b f t₀ x) = 0)
    (H1 : ∀ x, ((DE i.1.1).b f s₀ x : ExteriorAlgebra ℂ E) = fst e bs Aq k ((DE m).b f t₀ x))
    (H2 : ∀ (q : ⋀[ℂ]^j.1.1 E) (q₀ : ⋀[ℂ]^(m + 1) E), Λp e bs β q₀ = 0 →
      (q : ExteriorAlgebra ℂ E) = fst e bs (Aq - 2) k q₀ → (DE j.1.1).a g r' q = (DE (m + 1)).a g r₀ q₀)
    (H3 : ∀ (q : ⋀[ℂ]^j.1.1 E) (q' : ExteriorAlgebra ℂ E), q' ∈ ⋀[ℂ]^(m - 1) E → Λp e bs β q' = 0 →
      (q : ExteriorAlgebra ℂ E) = fst e bs (Aq + 2) (k + 1) q' → (DE j.1.1).a g r' q = 0)
    (H3₀ : ∀ (q : ⋀[ℂ]^(m + 1) E) (q' : ExteriorAlgebra ℂ E), q' ∈ ⋀[ℂ]^(m - 1) E →
      Λp e bs β q' = 0 →
      (q : ExteriorAlgebra ℂ E) = fst e bs (Aq + 2) 1 q' → (DE (m + 1)).a g r₀ q = 0)
    {rA rB c : ℝ}
    (hrA : ∀ w, (rmat ((DE m).rtree S.distinct fun x => S.coup a x) (DE (m + 1)) ⟨A m (m + 1), hA _ _⟩ g r₀
      ⟨f, t₀, ta⟩).1 w = (rA : ℂ) • w)
    (hrB : ∀ w, (rmat ((DF i.1.2).rtree S.distinct fun x => S.coup b x) (DF j.1.2) ⟨B i.1.2 j.1.2, hB _ _⟩ Ψ' s'
      ⟨Φ, s₂, tb⟩).1 w = (rB : ℂ) • w)
    (hc : ∀ w, (nine S.distinct (S.data9 a b f Φ) Ψk ⟨g, ta, Ψ', tb, t'⟩ ⟨θ, s, Φk, tk, top⟩).1 w = (c : ℂ) • w)
    (v : X Ψk) :
    (rmat ((S.csf DE DF n).rtree S.distinct fun x => S.coup θ x) (S.csf DE DF n') (S.orbOp hA hB θ s pB n n') Ψk
      ⟨j, g, r', Ψ', s', t'⟩ ⟨Φk, ⟨i, f, s₀, Φ, s₂, tk⟩, top⟩).1 v
      = ((((-1 : ℤ) ^ (pB * i.1.1) : ℤ) : ℂ) * ((Real.sqrt ((Aq - 2 * k) / Aq) * rA * rB * c : ℝ) : ℂ)) • v :=
  S.orb_step_real hA hB pB i j s ta tb tk top t' s₀ s₂ r' s' (fun w => by
    rw [S.cre_same e bs hβ hn hd hcre hA hnk hn' Aq hAq hk H0 H1 H2 H3 H3₀ ta w, hrA, smul_smul,
      ← Complex.ofReal_mul]) hrB hc v

end Step

end Sys
