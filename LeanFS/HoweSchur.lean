import LeanFS.HoweHoleNorm
import LeanFS.SchurGauge

/-!
# Howe duality: the seniority conventions in the language of `SchurGauge`

The linear side of the library (`SchurGauge`, `SixJExist`, `Unitary`) uses Mathlib's `Representation`, the side with
time reversal uses `Cor`. For a group that acts linearly (`anti = false`) the two meet:

* `Cor.toRep` : **a linear `Cor` as a `Representation`**; `Comm.toInt` : a map commuting with it as an
  `IntertwiningMap`.
* **`Decomp.toSchur`** : a convention `Decomp` of `Cor`s as a `SchurGauge.Decomp` (same embeddings and projections;
  the sum over `Σ x, R x` becomes `∑ x, ∑ r`).
* `senSplit`, **`senSchur`** : **the seniority decomposition** of `⋀ⁿ` (`seniority_all`, through `senPr`): the
  channels are the states `senSub n m` of seniority `m`, one label each, as a `Decomp` and as a
  `SchurGauge.Decomp`.
* **`exists_schur_senDecomp`** : from any convention of `⋀ⁿ` into distinct channels, **a `SchurGauge.Decomp` whose
  embeddings are `Lᵏ q`, `q ∈ P_m`, `m + 2k = n`** (`exists_senDecomp`).
-/

open TensorProduct exteriorPower Representation

namespace Corep

section Bridge

variable {G : Type*} [Group G] {anti : G → Bool}
variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

/-- **A linear `Cor` as a `Representation`**. -/
noncomputable def Cor.toRep (ρ : Cor anti E) (hlin : ∀ g, anti g = false) : Representation ℂ G E where
  toFun g := linG ρ g (hlin g)
  map_one' := LinearMap.ext fun v => by
    change ρ.op 1 v = v
    rw [map_one]; rfl
  map_mul' g h := LinearMap.ext fun v => by
    change ρ.op (g * h) v = ρ.op g (ρ.op h v)
    rw [map_mul]; rfl

lemma Cor.toRep_apply (ρ : Cor anti E) (hlin : ∀ g, anti g = false) (g : G) (v : E) :
    ρ.toRep hlin g v = ρ.op g v := rfl

/-- A map commuting with linear `Cor`s as an `IntertwiningMap`. -/
noncomputable def Comm.toInt {ρ : Cor anti E} {σ : Cor anti F} (hlin : ∀ g, anti g = false) {f : E →ₗ[ℂ] F}
    (hf : Comm ρ σ f) : IntertwiningMap (ρ.toRep hlin) (σ.toRep hlin) where
  toLinearMap := f
  isIntertwining' g := LinearMap.ext fun v => hf g v

lemma Comm.toInt_apply {ρ : Cor anti E} {σ : Cor anti F} (hlin : ∀ g, anti g = false) {f : E →ₗ[ℂ] F}
    (hf : Comm ρ σ f) (v : E) : hf.toInt hlin v = f v := rfl

variable {W : Type*} [AddCommGroup W] [Module ℂ W] {C : Type*} [Fintype C] {X : C → Type*}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {ω : Cor anti W} {τ : ∀ x, Cor anti (X x)}
variable {R : C → Type*} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]

/-- **A convention of linear `Cor`s as a `SchurGauge.Decomp`**. -/
noncomputable def Decomp.toSchur (hlin : ∀ g, anti g = false) (D : Decomp ω τ R) :
    SchurGauge.Decomp (ω.toRep hlin) (fun x => (τ x).toRep hlin) R where
  a x r := (D.ha x r).toInt hlin
  b x r := (D.hb x r).toInt hlin
  complete w := by
    have h := D.complete w
    change ∑ x, ∑ r, D.b x r (D.a x r w) = w
    refine (Fintype.sum_sigma (fun i : Σ x, R x => D.b i.1 i.2 (D.a i.1 i.2 w))).symm.trans ?_
    convert h
  orth := D.orth

lemma Decomp.toSchur_b (hlin : ∀ g, anti g = false) (D : Decomp ω τ R) (x : C) (r : R x) (u : X x) :
    (D.toSchur hlin).b x r u = D.b x r u := rfl

lemma Decomp.toSchur_a (hlin : ∀ g, anti g = false) (D : Decomp ω τ R) (x : C) (r : R x) (w : W) :
    (D.toSchur hlin).a x r w = D.a x r w := rfl

end Bridge

section Sen

variable {E : Type} [AddCommGroup E] [Module ℂ E]
variable {β : Bil E} {N : ℕ} (e : Module.Basis (Fin N) ℂ E) (bs : Fin N → E)
variable (hβ : ∀ u w, β w u = -β u w) (hn : Nondeg β) (hd : ∀ i j, β (bs i) (e j) = if i = j then 1 else 0)
variable {G : Type*} [Group G] {anti : G → Bool} (hgr : IsGrading anti) (ρ : Cor anti E)
variable {Ωo : ℕ} (hN : N = 2 * Ωo) (hlin : ∀ g, anti g = false) (hinv : ∀ g u v, β (ρ.op g u) (ρ.op g v) = β u v)

/-- **The seniority decomposition** of `⋀ⁿ`: the channels are the states `senSub n m` of seniority `m`, one label
each; the projections are the parts `senN`, the embeddings the inclusions. -/
noncomputable def senSplit (n : ℕ) :
    Decomp (extCor hgr ρ n) (fun m => senCor e bs hβ hn hd hgr ρ hN hlin hinv n m) fun _ => Unit where
  a m _ := (senN e bs hβ hn hd hN n m).rangeRestrict
  b m _ := (senSub e bs hβ hn hd hN n m).subtype
  ha m _ g x := Subtype.ext (comm_senN e bs hβ hn hd hgr ρ hN hlin hinv n m g x)
  hb _ _ _ _ := rfl
  complete v := by
    rw [Fintype.sum_sigma]
    simp only [Finset.univ_unique, Finset.sum_singleton]
    exact Subtype.ext (by rw [Submodule.coe_sum]; exact senPr_sum e bs hβ hn hd hN _)
  orth m r s t := by
    obtain ⟨y, hy⟩ := LinearMap.mem_range.mp t.2
    cases r; cases s
    simp only [↓reduceIte]
    apply Subtype.ext; apply Subtype.ext
    change senPr e bs hβ hn hd hN m ((t : ⋀[ℂ]^n E) : ExteriorAlgebra ℂ E) = _
    rw [← hy, senN_coe, senPr_idem]; simp

/-- **The seniority decomposition as a `SchurGauge.Decomp`**. -/
noncomputable def senSchur (n : ℕ) :
    SchurGauge.Decomp ((extCor hgr ρ n).toRep hlin)
      (fun m => (senCor e bs hβ hn hd hgr ρ hN hlin hinv n m).toRep hlin) fun _ => Unit :=
  (senSplit e bs hβ hn hd hgr ρ hN hlin hinv n).toSchur hlin

lemma senSchur_a (n : ℕ) (m : Fin (Ωo + 1)) (x : ⋀[ℂ]^n E) :
    (((senSchur e bs hβ hn hd hgr ρ hN hlin hinv n).a m () x : ⋀[ℂ]^n E) : ExteriorAlgebra ℂ E) =
      senPr e bs hβ hn hd hN m x := rfl

include hβ hn hd hN hlin hinv in
/-- **Conventions of definite seniority, as `SchurGauge.Decomp`**: from any convention `D₀` of `⋀ⁿ` into distinct
channels, a `SchurGauge.Decomp` of the same channels whose labels are sorted by the seniority `m` and whose
embeddings are `Lᵏ q`, `q ∈ P_m`, `m + 2k = n`. -/
theorem exists_schur_senDecomp {C : Type*} [Fintype C] [DecidableEq C] {X : C → Type*} [∀ x, AddCommGroup (X x)]
    [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)} (hτ : Distinct τ) {R₀ : C → Type*} [∀ x, Fintype (R₀ x)]
    [∀ x, DecidableEq (R₀ x)] [Fintype (Σ x, R₀ x)] {n : ℕ} (D₀ : Decomp (extCor hgr ρ n) τ R₀) :
    ∃ (K : Fin (Ωo + 1) → ℕ) (cls : ∀ m, Fin (K m) → C)
      (D : SchurGauge.Decomp ((extCor hgr ρ n).toRep hlin) (fun x => (τ x).toRep hlin)
        fun x => Σ m, {i : Fin (K m) // cls m i = x}),
      ∀ J r u, ∃ (q : primS e bs β r.1) (k : Fin (Ωo - r.1 + 1)), (r.1 : ℕ) + 2 * (k : ℕ) = n ∧
        ((D.b J r u : ⋀[ℂ]^n E) : ExteriorAlgebra ℂ E) = (Lp e bs)^[k] (q : ExteriorAlgebra ℂ E) := by
  obtain ⟨K, cls, D, hs⟩ := exists_senDecomp e bs hβ hn hd hgr ρ hN hlin hinv hτ D₀
  exact ⟨K, cls, D.toSchur hlin, fun J r u => hs J r u⟩

end Sen

end Corep
