import LeanFS.HoweHoleSys
import LeanFS.ElectronsExist
import LeanFS.Csf
import LeanFS.SeniorityConv

/-!
# Howe duality, S6 (part 3): conventions of definite seniority

* `senPr` : **the seniority-`m` part** `∑ Lᵏ p_{m',k} ↦ ∑ₖ Lᵏ p_{m,k}` (`howeEquiv`); `senPr_sum`, `senPr_idem` : the
  parts add up to the state and are orthogonal idempotents; `senPr_map` : they commute with `g` preserving `β`.
* `senPr_mem`, `senPr_sen`, `senPr_zero` : on `n` electrons the part stays in `⋀ⁿ` and is one `Lᵏ q`, `q ∈ P_m`,
  `m + 2k = n`, or `0` when there is no such `k`.
* `senN`, `comm_senN`, `senSub` : on `⋀ⁿ` the parts are intertwiners; their images are invariant.
* **`exists_senDecomp`** : from any convention of `⋀ⁿ`, a convention whose embeddings have definite seniority
  (`HasSen`), the labels sorted by seniority (`exists_sub` in each part, `Decomp.sumOf`).
* **`Sys.exists_seniority_conv`** : hence the gauge of holes (`holeD`, `pairMat`) is diagonal in the seniority for
  a convention that always exists, without assumption.
-/

open TensorProduct exteriorPower

namespace Corep

section SenPr

variable {E : Type} [AddCommGroup E] [Module ℂ E]
variable {β : Bil E} {N : ℕ} (e : Module.Basis (Fin N) ℂ E) (bs : Fin N → E)
variable (hβ : ∀ u w, β w u = -β u w) (hn : Nondeg β) (hd : ∀ i j, β (bs i) (e j) = if i = j then 1 else 0)

/-- **The seniority-`m` part** of a state: `∑ Lᵏ p_{m',k} ↦ ∑ₖ Lᵏ p_{m,k}`. -/
noncomputable def senPr {Ωo : ℕ} (hN : N = 2 * Ωo) (m : Fin (Ωo + 1)) : Module.End ℂ (ExteriorAlgebra ℂ E) :=
  howeΦ e bs β Ωo ∘ₗ LinearMap.single ℂ (fun m : Fin (Ωo + 1) => Fin (Ωo - m + 1) → primS e bs β m) m ∘ₗ
    LinearMap.proj m ∘ₗ (howeEquiv e bs hβ hn hd hN).symm.toLinearMap

lemma howeΦ_piSingle {Ωo : ℕ} (m : Fin (Ωo + 1)) (f : Fin (Ωo - m + 1) → primS e bs β m) :
    howeΦ e bs β Ωo (Pi.single m f) = ∑ k : Fin (Ωo - m + 1), (Lp e bs)^[k] (f k : ExteriorAlgebra ℂ E) := by
  rw [howeΦ_apply, Finset.sum_eq_single m (fun b _ hb => by simp [Pi.single_eq_of_ne hb, Lpow_zero])
    (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same]

lemma senPr_howe {Ωo : ℕ} (hN : N = 2 * Ωo) (m : Fin (Ωo + 1)) (p : HDom e bs β Ωo) :
    senPr e bs hβ hn hd hN m (howeΦ e bs β Ωo p) = howeΦ e bs β Ωo (Pi.single m (p m)) := by
  have h : (howeEquiv e bs hβ hn hd hN).symm (howeΦ e bs β Ωo p) = p :=
    (howeEquiv e bs hβ hn hd hN).symm_apply_apply p
  change howeΦ e bs β Ωo (Pi.single m ((howeEquiv e bs hβ hn hd hN).symm (howeΦ e bs β Ωo p) m)) = _
  rw [h]

lemma senPr_apply {Ωo : ℕ} (hN : N = 2 * Ωo) (m : Fin (Ωo + 1)) (p : HDom e bs β Ωo) :
    senPr e bs hβ hn hd hN m (howeΦ e bs β Ωo p) = ∑ k : Fin (Ωo - m + 1), (Lp e bs)^[k] (p m k : ExteriorAlgebra ℂ E) := by
  rw [senPr_howe, howeΦ_piSingle]

/-- The parts add up to the state. -/
lemma senPr_sum {Ωo : ℕ} (hN : N = 2 * Ωo) (x : ExteriorAlgebra ℂ E) : ∑ m, senPr e bs hβ hn hd hN m x = x := by
  obtain ⟨p, rfl⟩ := howeΦ_surjective e bs hβ hn hd hN x
  simp only [senPr_howe]
  rw [← map_sum, Finset.univ_sum_single]

/-- The parts are orthogonal idempotents. -/
lemma senPr_idem {Ωo : ℕ} (hN : N = 2 * Ωo) (m m' : Fin (Ωo + 1)) (x : ExteriorAlgebra ℂ E) :
    senPr e bs hβ hn hd hN m (senPr e bs hβ hn hd hN m' x) =
      if m = m' then senPr e bs hβ hn hd hN m x else 0 := by
  obtain ⟨p, rfl⟩ := howeΦ_surjective e bs hβ hn hd hN x
  rw [senPr_howe, senPr_howe]
  split_ifs with h
  · subst h; rw [Pi.single_eq_same, senPr_howe]
  · rw [Pi.single_eq_of_ne h, Pi.single_zero, map_zero]

/-- The part of a state of `n` electrons has `n` electrons. -/
lemma senPr_mem {Ωo : ℕ} (hN : N = 2 * Ωo) (m : Fin (Ωo + 1)) {n : ℕ} {x : ExteriorAlgebra ℂ E}
    (hx : x ∈ ⋀[ℂ]^n E) : senPr e bs hβ hn hd hN m x ∈ ⋀[ℂ]^n E := by
  obtain ⟨p, ⟨hp0, rfl⟩, -⟩ := seniority_all e bs hβ hn hd hN hx
  rw [senPr_apply]
  refine Submodule.sum_mem _ fun k _ => ?_
  by_cases hmk : (m : ℕ) + 2 * k = n
  · rw [← hmk]; exact Lp_pow_mem e bs ((mem_primS e bs).mp (p m k).2).1 k
  · rw [hp0 m k hmk, Submodule.coe_zero, Lpow_zero]; exact Submodule.zero_mem _

/-- **On `n = m + 2k` electrons the part is one `Lᵏ q`**, `q ∈ P_m`. -/
lemma senPr_sen {Ωo : ℕ} (hN : N = 2 * Ωo) (m : Fin (Ωo + 1)) {n : ℕ} {x : ExteriorAlgebra ℂ E}
    (hx : x ∈ ⋀[ℂ]^n E) (k : Fin (Ωo - m + 1)) (hk : (m : ℕ) + 2 * k = n) :
    ∃ q : primS e bs β m, senPr e bs hβ hn hd hN m x = (Lp e bs)^[k] (q : ExteriorAlgebra ℂ E) := by
  obtain ⟨p, ⟨hp0, rfl⟩, -⟩ := seniority_all e bs hβ hn hd hN hx
  refine ⟨p m k, ?_⟩
  rw [senPr_apply, Finset.sum_eq_single k (fun k' _ hk' => by
    rw [hp0 m k' (fun h => hk' (Fin.ext (by omega))), Submodule.coe_zero, Lpow_zero])
    (fun h => absurd (Finset.mem_univ _) h)]

/-- The part is `0` when no `k` has `m + 2k = n`. -/
lemma senPr_zero {Ωo : ℕ} (hN : N = 2 * Ωo) (m : Fin (Ωo + 1)) {n : ℕ} {x : ExteriorAlgebra ℂ E}
    (hx : x ∈ ⋀[ℂ]^n E) (h : ∀ k : Fin (Ωo - m + 1), (m : ℕ) + 2 * k ≠ n) : senPr e bs hβ hn hd hN m x = 0 := by
  obtain ⟨p, ⟨hp0, rfl⟩, -⟩ := seniority_all e bs hβ hn hd hN hx
  rw [senPr_apply]
  exact Finset.sum_eq_zero fun k _ => by rw [hp0 m k (h k), Submodule.coe_zero, Lpow_zero]

/-- **The parts commute with `g` preserving `β`.** -/
lemma senPr_map {Ωo : ℕ} (hN : N = 2 * Ωo) (m : Fin (Ωo + 1)) (g : E ≃ₗ[ℂ] E)
    (hg : ∀ u v, β (g u) (g v) = β u v) (x : ExteriorAlgebra ℂ E) :
    senPr e bs hβ hn hd hN m (ExteriorAlgebra.map (g : E →ₗ[ℂ] E) x) =
      ExteriorAlgebra.map (g : E →ₗ[ℂ] E) (senPr e bs hβ hn hd hN m x) := by
  obtain ⟨p, rfl⟩ := howeΦ_surjective e bs hβ hn hd hN x
  have hp : ExteriorAlgebra.map (g : E →ₗ[ℂ] E) (howeΦ e bs β Ωo p) =
      howeΦ e bs β Ωo (fun m k => mapP e bs hβ hd g hg m (p m k)) := by
    simp only [howeΦ_apply, map_sum, map_Lpow e bs hβ hd g hg]; rfl
  rw [hp, senPr_apply, senPr_apply, map_sum]
  simp only [map_Lpow e bs hβ hd g hg]; rfl

end SenPr

section Conv

variable {E : Type} [AddCommGroup E] [Module ℂ E]
variable {β : Bil E} {N : ℕ} (e : Module.Basis (Fin N) ℂ E) (bs : Fin N → E)
variable (hβ : ∀ u w, β w u = -β u w) (hn : Nondeg β) (hd : ∀ i j, β (bs i) (e j) = if i = j then 1 else 0)
variable {G : Type*} [Group G] {anti : G → Bool} (hgr : IsGrading anti) (ρ : Cor anti E)
variable {Ωo : ℕ} (hN : N = 2 * Ωo) (hlin : ∀ g, anti g = false) (hinv : ∀ g u v, β (ρ.op g u) (ρ.op g v) = β u v)

/-- The seniority-`m` part on `n` electrons. -/
noncomputable def senN (n : ℕ) (m : Fin (Ωo + 1)) : Module.End ℂ (⋀[ℂ]^n E) :=
  (senPr e bs hβ hn hd hN m).restrict fun _ hx => senPr_mem e bs hβ hn hd hN m hx

lemma senN_coe (n : ℕ) (m : Fin (Ωo + 1)) (x : ⋀[ℂ]^n E) :
    (senN e bs hβ hn hd hN n m x : ExteriorAlgebra ℂ E) = senPr e bs hβ hn hd hN m x := rfl

include hlin hinv in
/-- **The parts are intertwiners** of the group of the shell. -/
theorem comm_senN (n : ℕ) (m : Fin (Ωo + 1)) :
    Comm (extCor hgr ρ n) (extCor hgr ρ n) (senN e bs hβ hn hd hN n m) := fun g x => by
  apply Subtype.ext
  have heq : (linEquiv ρ (hlin g) : E →ₗ[ℂ] E) = linG ρ g (hlin g) := LinearMap.ext fun _ => rfl
  rw [senN_coe, ext_lin hgr ρ (hlin g) n x, ext_lin hgr ρ (hlin g) n, senN_coe, ← heq,
    senPr_map e bs hβ hn hd hN m _ (hinv g)]

/-- The states of seniority `m` among `n` electrons. -/
noncomputable def senSub (n : ℕ) (m : Fin (Ωo + 1)) : Submodule ℂ (⋀[ℂ]^n E) :=
  LinearMap.range (senN e bs hβ hn hd hN n m)

include hlin hinv in
lemma senQ_inv (n : ℕ) (m : Fin (Ωo + 1)) :
    ∀ g, ∀ v ∈ senSub e bs hβ hn hd hN n m, (extCor hgr ρ n).op g v ∈ senSub e bs hβ hn hd hN n m := by
  rintro g _ ⟨x, rfl⟩
  exact ⟨_, comm_senN e bs hβ hn hd hgr ρ hN hlin hinv n m g x⟩

include hlin hinv in
/-- The group on the states of seniority `m`. -/
noncomputable def senCor (n : ℕ) (m : Fin (Ωo + 1)) : Cor anti (senSub e bs hβ hn hd hN n m) :=
  subCor (extCor hgr ρ n) _ (senQ_inv e bs hβ hn hd hgr ρ hN hlin hinv n m)

include hβ hn hd hN hlin hinv in
/-- **Conventions of definite seniority exist**: from any convention `D₀` of `⋀ⁿ`, one whose labels are sorted by
the seniority `m` and whose embeddings are `Lᵏ q`, `q ∈ P_m` (`HasSen`). -/
theorem exists_senDecomp {C : Type*} [DecidableEq C] {X : C → Type*} [∀ x, AddCommGroup (X x)]
    [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)} (hτ : Distinct τ) {R₀ : C → Type*} [∀ x, Fintype (R₀ x)]
    [∀ x, DecidableEq (R₀ x)] [Fintype (Σ x, R₀ x)] {n : ℕ} (D₀ : Decomp (extCor hgr ρ n) τ R₀) :
    ∃ (K : Fin (Ωo + 1) → ℕ) (cls : ∀ m, Fin (K m) → C)
      (D : Decomp (extCor hgr ρ n) τ fun x => Σ m, {i : Fin (K m) // cls m i = x}),
      HasSen (β := β) e bs hgr ρ D fun _ r => r.1 := by
  have : FiniteDimensional ℂ E := Module.Finite.of_basis e
  choose K cls hD using fun m => exists_sub (ω := senCor e bs hβ hn hd hgr ρ hN hlin hinv n m) D₀ hτ
    (senSub e bs hβ hn hd hN n m).subtype (fun _ _ => rfl) Subtype.val_injective
  let D := Decomp.sumOf (ω := extCor hgr ρ n) (fun m => (hD m).some) (fun m => (senSub e bs hβ hn hd hN n m).subtype)
    (fun m => (senN e bs hβ hn hd hN n m).rangeRestrict) (fun _ _ _ => rfl)
    (fun m g x => Subtype.ext (comm_senN e bs hβ hn hd hgr ρ hN hlin hinv n m g x))
    (fun v => Subtype.ext (by rw [Submodule.coe_sum]; exact senPr_sum e bs hβ hn hd hN _))
    (fun m t => by
      obtain ⟨y, hy⟩ := LinearMap.mem_range.mp t.2
      apply Subtype.ext; apply Subtype.ext
      change senPr e bs hβ hn hd hN m ((t : ⋀[ℂ]^n E) : ExteriorAlgebra ℂ E) = _
      rw [← hy, senN_coe, senPr_idem]; simp)
    (fun i j hij t => by
      obtain ⟨y, hy⟩ := LinearMap.mem_range.mp t.2
      apply Subtype.ext; apply Subtype.ext
      change senPr e bs hβ hn hd hN i ((t : ⋀[ℂ]^n E) : ExteriorAlgebra ℂ E) = 0
      rw [← hy, senN_coe, senPr_idem]; simp [hij])
  refine ⟨K, cls, D, ?_⟩
  rintro J ⟨m, j⟩ u
  have hb : ∀ u, ∃ y : ⋀[ℂ]^n E,
      ((D.b J ⟨m, j⟩ u : ⋀[ℂ]^n E) : ExteriorAlgebra ℂ E) = senPr e bs hβ hn hd hN m y := fun u => by
    obtain ⟨y, hy⟩ := LinearMap.mem_range.mp ((hD m).some.b J j u).2
    exact ⟨y, (congrArg Subtype.val hy).symm⟩
  have hk : ∃ k : Fin (Ωo - m + 1), (m : ℕ) + 2 * k = n := by
    by_contra hcon
    push Not at hcon
    have := (hτ.1 J).1
    obtain ⟨u0, hu0⟩ := exists_ne (0 : X J)
    obtain ⟨y, hy⟩ := hb u0
    have h0 : D.b J ⟨m, j⟩ u0 = 0 := Subtype.ext (by rw [hy, senPr_zero e bs hβ hn hd hN m y.2 hcon]; rfl)
    have ho := D.orth J ⟨m, j⟩ ⟨m, j⟩ u0
    rw [h0, map_zero] at ho
    exact hu0 (by simpa using ho.symm)
  obtain ⟨k, hk⟩ := hk
  obtain ⟨y, hy⟩ := hb u
  obtain ⟨q, hq⟩ := senPr_sen e bs hβ hn hd hN m y.2 k hk
  exact ⟨q, k, hk, hy.trans hq⟩

end Conv

end Corep

namespace Sys

open Corep

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} [DecidableEq C] {X : C → Type}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {L : C → C → C → Type*} [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)]
variable [∀ x y, Fintype (Σ z, L x y z)] (S : Sys τ L)
variable {hg : IsGrading anti} {c : C} {β : Bil (X c)} {N : ℕ} (eb : Module.Basis (Fin N) ℂ (X c))
variable (bs : Fin N → X c) (hβ : ∀ u w, β w u = -β u w) (hn : Nondeg β)
variable (hd : ∀ i j, β (bs i) (eb j) = if i = j then 1 else 0)

/-- **The gauge of holes is diagonal in the seniority, for a convention that exists**: from any convention `D₀`
of `⋀ᵏ`, a convention `D` of definite seniority such that the matrix `P` of the wedge product in the conventions
`D` of `⋀ᵏ` and `holeD D` of `⋀^(N-k)` is zero between different seniorities. -/
theorem exists_seniority_conv {Ωo k : ℕ} (hN : N = 2 * Ωo) (hkN : k ≤ N) (hlin : ∀ g, anti g = false)
    (hinv : ∀ g u v, β ((τ c).op g u) ((τ c).op g v) = β u v) {R₀ : C → Type*} [∀ x, Fintype (R₀ x)]
    [∀ x, DecidableEq (R₀ x)] [Fintype (Σ x, R₀ x)] (D₀ : Decomp (extCor hg (τ c) k) τ R₀) :
    ∃ (K : Fin (Ωo + 1) → ℕ) (cls : ∀ m, Fin (K m) → C)
      (D : Decomp (extCor hg (τ c) k) τ fun x => Σ m, {i : Fin (K m) // cls m i = x}),
      HasSen (β := β) eb bs hg (τ c) D (fun _ r => r.1) ∧
      ∀ {θ : ⋀[ℂ]^N (X c) →ₗ[ℂ] X S.o} {P : ∀ J, Matrix (Σ m, {i : Fin (K m) // cls m i = J})
          (Σ m, {i : Fin (K m) // cls m i = J}) ℝ},
        S.IsPair θ (Nat.add_sub_cancel' hkN) D (holeD eb bs hβ hn hd hg (τ c) hN hkN hlin hinv D) P →
        ∀ J r s, r.1 ≠ s.1 → P J r s = 0 := by
  obtain ⟨K, cls, D, hs⟩ := exists_senDecomp eb bs hβ hn hd hg (τ c) hN hlin hinv S.distinct D₀
  exact ⟨K, cls, D, hs, fun hP J r s hrs => S.pairMat_seniority eb bs hβ hn hd hN hkN hlin hinv D hP hs J r s hrs⟩

end Sys
