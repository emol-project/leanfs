import LeanFS.Su2Invariant

/-!
# The coupling `n₁/2 ⊗ n₂/2` of SU(2) with time reversal, and the pentagon

* `decompOf` : nonzero intertwiners from pairwise different irreducible channels, with the right
  total dimension, give a complete set of couplings (any group).
* `coup` : the complete coupling of `n₁` and `n₂`, channels `N = n₁ + n₂ - 2p`, `p ≤ min`.
* `pentagon_SU2` : the pentagon for four spins.
-/

open TensorProduct

namespace Corep

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*}
variable {X : C → Type*} [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)]
variable {τ : ∀ x, Cor anti (X x)} {W : Type*} [AddCommGroup W] [Module ℂ W] {ω : Cor anti W}
variable {I : Type*} [DecidableEq I] {c : I → C}

/-- Images of pairwise different irreducible channels are independent (Schur). -/
lemma images_independent (hτ : Distinct τ) (hc : Function.Injective c)
    (b : ∀ i, X (c i) →ₗ[ℂ] W) (hb : ∀ i, Comm (τ (c i)) ω (b i)) (h0 : ∀ i, b i ≠ 0)
    (s : Finset I) : ∀ f : ∀ i, X (c i), ∑ i ∈ s, b i (f i) = 0 → ∀ i ∈ s, f i = 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hb' : ∀ i g v, b i ((τ (c i)).op g v) = ω.op g (b i v) := fun i g v => hb i g v
    -- elements of `X (c a)` whose image lies in the span of the others
    let U : Submodule ℂ (X (c a)) :=
      { carrier := {v | ∃ f : ∀ i, X (c i), b a v = ∑ i ∈ s, b i (f i)}
        add_mem' := fun {v w} ⟨f, hf⟩ ⟨k, hk⟩ => ⟨f + k, by
          rw [map_add, hf, hk, ← Finset.sum_add_distrib]; simp⟩
        zero_mem' := ⟨0, by simp⟩
        smul_mem' := fun z v ⟨f, hf⟩ => ⟨z • f, by
          rw [map_smul, hf, Finset.smul_sum]; simp⟩ }
    have hU : ∀ g, ∀ v ∈ U, (τ (c a)).op g v ∈ U := fun g v ⟨f, hf⟩ =>
      ⟨fun i => (τ (c i)).op g (f i), by rw [hb', hf, map_sum]; simp only [hb']⟩
    have hbot : U = ⊥ := by
      refine ((hτ.1 (c a)).2 U hU).resolve_right fun htop => h0 a ?_
      choose f hf using fun v : X (c a) => (show v ∈ U by rw [htop]; trivial)
      have uniq : ∀ k l : ∀ i, X (c i), ∑ i ∈ s, b i (k i) = ∑ i ∈ s, b i (l i) →
          ∀ i ∈ s, k i = l i := fun k l h i hi => by
        refine sub_eq_zero.mp (ih (fun i => k i - l i) ?_ i hi)
        simp only [map_sub, Finset.sum_sub_distrib, h, sub_self]
      refine LinearMap.ext fun v => ?_
      rw [hf v]
      refine Finset.sum_eq_zero fun i hi => ?_
      -- `v ↦ f v i` is an intertwiner between different channels
      let φ : X (c a) →ₗ[ℂ] X (c i) :=
        { toFun := fun v => f v i
          map_add' := fun v w => uniq (f (v + w)) (fun i => f v i + f w i) (by
            simp only [map_add, Finset.sum_add_distrib, ← hf]) i hi
          map_smul' := fun z v => uniq (f (z • v)) (fun i => z • f v i) (by
            simp only [map_smul, ← Finset.smul_sum, ← hf]) i hi }
      have hφ : Comm (τ (c a)) (τ (c i)) φ := fun g v =>
        uniq (f ((τ (c a)).op g v)) (fun i => (τ (c i)).op g (f v i)) (by
          simp only [hb', ← map_sum, ← hf]) i hi
      have hne : c a ≠ c i := fun q => ha (hc q ▸ hi)
      have hz := (schur (hτ.1 _) (hτ.1 _) φ hφ).resolve_right (hτ.2 _ _ hne φ hφ)
      rw [show f v i = φ v from rfl, hz, LinearMap.zero_apply, map_zero]
    intro f hf
    rw [Finset.sum_insert ha] at hf
    have hfa : f a = 0 := by
      have : f a ∈ U := ⟨fun i => -f i, by simpa using eq_neg_of_add_eq_zero_left hf⟩
      rwa [hbot, Submodule.mem_bot] at this
    rw [hfa, map_zero, zero_add] at hf
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hfa
    · exact ih f hf i hi

variable [Fintype I]

/-- The sum of the images. -/
def total (b : ∀ i, X (c i) →ₗ[ℂ] W) : (∀ i, X (c i)) →ₗ[ℂ] W := ∑ i, b i ∘ₗ LinearMap.proj i

omit [DecidableEq I] in
lemma total_apply (b : ∀ i, X (c i) →ₗ[ℂ] W) (f : ∀ i, X (c i)) : total b f = ∑ i, b i (f i) := by
  simp [total]

/-- The total map is an equivalence if the dimensions agree. -/
lemma total_bijective [∀ x, FiniteDimensional ℂ (X x)] [FiniteDimensional ℂ W] (hτ : Distinct τ)
    (hc : Function.Injective c) (b : ∀ i, X (c i) →ₗ[ℂ] W) (hb : ∀ i, Comm (τ (c i)) ω (b i))
    (h0 : ∀ i, b i ≠ 0) (hdim : ∑ i, Module.finrank ℂ (X (c i)) = Module.finrank ℂ W) :
    Function.Bijective (total b) := by
  have hinj : Function.Injective (total b) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    rw [total_apply] at hf
    exact funext fun i => images_independent hτ hc b hb h0 Finset.univ f hf i (Finset.mem_univ i)
  refine ⟨hinj, ?_⟩
  rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
  · exact hinj
  · rw [Module.finrank_pi_fintype, hdim]

instance labelFintype [DecidableEq C] (c : I → C) : Fintype (Σ x, {i : I // c i = x}) :=
  Fintype.ofEquiv I (Equiv.sigmaFiberEquiv c).symm

/-- **A complete set of couplings** from the intertwiners `b`. -/
noncomputable def decompOf [DecidableEq C] (hc : Function.Injective c)
    (b : ∀ i, X (c i) →ₗ[ℂ] W) (hb : ∀ i, Comm (τ (c i)) ω (b i))
    (hbij : Function.Bijective (total b)) : Decomp ω τ (fun x => {i : I // c i = x}) :=
  let e := LinearEquiv.ofBijective (total b) hbij
  { a := fun x r => match x, r with | _, ⟨i, rfl⟩ => LinearMap.proj i ∘ₗ e.symm.toLinearMap
    b := fun x r => match x, r with | _, ⟨i, rfl⟩ => b i
    ha := by
      rintro x ⟨i, rfl⟩ g w
      obtain ⟨f, rfl⟩ := e.surjective w
      have h : ω.op g (e f) = e fun j => (τ (c j)).op g (f j) := by
        change ω.op g (total b f) = total b _
        rw [total_apply, total_apply, map_sum]
        exact Finset.sum_congr rfl fun j _ => (hb j g (f j)).symm
      change e.symm (ω.op g (e f)) i = (τ (c i)).op g (e.symm (e f) i)
      rw [h, e.symm_apply_apply, e.symm_apply_apply]
    hb := by
      rintro x ⟨i, rfl⟩
      exact hb i
    complete := fun w => by
      refine (Fintype.sum_equiv (Equiv.sigmaFiberEquiv c) _ (fun i => b i (e.symm w i)) ?_).trans ?_
      · rintro ⟨x, i, rfl⟩; rfl
      · rw [← total_apply]; exact e.apply_symm_apply w
    orth := by
      rintro x ⟨i, rfl⟩ ⟨j, hj⟩ v
      obtain rfl := hc hj
      rw [ite_eq_left rfl]
      have h : b j v = e (Pi.single j v) := by
        change _ = total b _
        rw [total_apply, Finset.sum_eq_single j]
        · rw [Pi.single_eq_same]
        · intro k _ hk; rw [Pi.single_eq_of_ne hk, map_zero]
        · simp
      change e.symm (b j v) j = v
      rw [h, e.symm_apply_apply, Pi.single_eq_same] }

end Corep

namespace Su2Corep

open Corep

instance (n : ℕ) : FiniteDimensional ℂ (V n) :=
  Module.finite_of_finrank_pos (by rw [finrank_V]; omega)

/-- The channels of `n₁ ⊗ n₂`: `N = n₁ + n₂ - 2p`. -/
abbrev chan (n₁ n₂ : ℕ) (p : Fin (min n₁ n₂ + 1)) : ℕ := n₁ + n₂ - 2 * p

lemma chan_inj (n₁ n₂ : ℕ) : Function.Injective (chan n₁ n₂) := fun p q h => by
  have := p.2; have := q.2
  simp only [chan] at h
  exact Fin.ext (by omega)

/-- Dimensions: `∑_p (N_p + 1) = (n₁ + 1)(n₂ + 1)`. -/
lemma gauss (s m : ℕ) (h : 2 * m ≤ s) :
    ∑ p ∈ Finset.range (m + 1), (s - 2 * p + 1) = (m + 1) * (s + 1 - m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    obtain ⟨k, rfl⟩ : ∃ k, s = 2 * (m + 1) + k := ⟨s - 2 * (m + 1), by omega⟩
    rw [show 2 * (m + 1) + k + 1 - m = m + 3 + k by omega,
      show 2 * (m + 1) + k - 2 * (m + 1) = k by omega,
      show 2 * (m + 1) + k + 1 - (m + 1) = m + 2 + k by omega]
    ring

lemma dim_count (n₁ n₂ : ℕ) : ∑ p, Module.finrank ℂ (V (chan n₁ n₂ p))
    = Module.finrank ℂ (V n₁ ⊗[ℂ] V n₂) := by
  simp only [finrank_V, Module.finrank_tensorProduct, chan]
  rw [Fin.sum_univ_eq_sum_range (fun p => n₁ + n₂ - 2 * p + 1) (min n₁ n₂ + 1),
    gauss _ _ (by omega)]
  rcases le_total n₁ n₂ with h | h
  · rw [min_eq_left h, show n₁ + n₂ + 1 - n₁ = n₂ + 1 by omega]
  · rw [min_eq_right h, show n₁ + n₂ + 1 - n₂ = n₁ + 1 by omega, mul_comm]

/-- Labels: at most one for each channel (multiplicity free). -/
abbrev Lab (n₁ n₂ N : ℕ) := {p : Fin (min n₁ n₂ + 1) // chan n₁ n₂ p = N}

/-- **The coupling of spins `n₁/2` and `n₂/2`**, complete, commuting with SU(2) and `T`. -/
noncomputable def coup (n₁ n₂ : ℕ) : Decomp ((spin n₁).tprod (spin n₂)) spin (Lab n₁ n₂) :=
  decompOf (chan_inj n₁ n₂) (fun p => emb n₁ n₂ p (chan n₁ n₂ p)) (fun p => comm_emb n₁ n₂ p _)
    (total_bijective distinct (chan_inj n₁ n₂) _ (fun p => comm_emb n₁ n₂ p _)
      (fun p => emb_ne_zero (by omega) (by omega)) (dim_count n₁ n₂))

/-- All couplings for four spins. -/
noncomputable def data (a b c d : ℕ) : Data spin (spin a) (spin b) (spin c) (spin d)
    (Lab a b) (Lab b c) (Lab c d) (fun x => Lab a x) (fun x => Lab b x) (fun x => Lab x c)
    (fun x => Lab x d) (fun x z => Lab x z) where
  A₁₂ := coup a b
  A₂₃ := coup b c
  A₃₄ := coup c d
  B₁ x := coup a x
  B₂ x := coup b x
  B₃ x := coup x c
  B₄ x := coup x d
  B₅ x z := coup x z

/-- **The pentagon for four spins of SU(2) with time reversal**: the statement of `pentagon` for
`data a b c d`, i.e. `M(T₃,T₄) M(T₂,T₃) M(T₁,T₂) = M(T₅,T₄) M(T₁,T₅)` in every target `u`. -/
theorem pentagon_SU2 (a b c d u : ℕ) : type_of% (pentagon distinct (data a b c d) u) :=
  pentagon distinct (data a b c d) u

end Su2Corep
