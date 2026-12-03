import LeanFS.HoweHole
import LeanFS.Shell
import LeanFS.Pentagon

/-!
# Howe duality, symplectic side S6 (part 2): holes in the conventions of a shell

For a shell whose group acts linearly and preserves `β` (`hlin`, `hinv`; time reversal is left to S7):
* `qsGrp_ext` : `SU(2)_Q` commutes with the group on `n` electrons (`ext_lin`, `qsGrp_comm`).
* `comm_holeEquiv` : the particle-hole map `ω : ⋀ⁿ ≃ ⋀^(N-n)` (`holeEquiv`) is an intertwiner.
* `holeD` : **the hole convention**: a convention `D` of `⋀ᵏ` gives one of `⋀^(N-k)`, with embeddings `ω ∘ b`.
* `HasSen` : the embeddings of `D` have definite seniority, `b_r u = Lᵃ q` with `q ∈ P_{sen r}`.
* **`pairMat_seniority`** : then the matrix `P` of `Sys.pairMat` in the conventions `D`, `holeD D` (the gauge of
  holes in `Sys.cfp_hole`) is zero between different seniorities (`hole_pair`).
-/

open TensorProduct exteriorPower ComplexConjugate

namespace Corep

section Ext

variable {E : Type} [AddCommGroup E] [Module ℂ E]
variable {β : Bil E} {N : ℕ} (e : Module.Basis (Fin N) ℂ E) (bs : Fin N → E)
variable (hβ : ∀ u w, β w u = -β u w) (hn : Nondeg β) (hd : ∀ i j, β (bs i) (e j) = if i = j then 1 else 0)
variable {G : Type*} [Group G] {anti : G → Bool} (hgr : IsGrading anti) (ρ : Cor anti E)

/-- A linear element as a linear equivalence. -/
noncomputable def linEquiv {g : G} (hg : anti g = false) : E ≃ₗ[ℂ] E :=
  LinearEquiv.ofBijective (linG ρ g hg) (Function.bijective_iff_has_inverse.mpr
    ⟨ρ.op g⁻¹, fun v => by
      change ρ.op g⁻¹ (ρ.op g v) = v
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl,
    fun v => by
      change ρ.op g (ρ.op g⁻¹ v) = v
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl⟩)

include hβ hn hd in
/-- **`SU(2)_Q` commutes with the linear elements preserving `β`, on `n` electrons.** -/
theorem qsGrp_ext {Ωo n : ℕ} (hN : N = 2 * Ωo) {g : G} (hg : anti g = false)
    (hinv : ∀ u v, β (ρ.op g u) (ρ.op g v) = β u v) (h : Su2Corep.SU2) (x : ⋀[ℂ]^n E) :
    qsGrp e bs hβ hn hd hN h (((extCor hgr ρ n).op g x : ⋀[ℂ]^n E) : ExteriorAlgebra ℂ E) =
      ExteriorAlgebra.map (linG ρ g hg) (qsGrp e bs hβ hn hd hN h (x : ExteriorAlgebra ℂ E)) := by
  have heq : (linEquiv ρ hg : E →ₗ[ℂ] E) = linG ρ g hg := LinearMap.ext fun _ => rfl
  rw [ext_lin hgr ρ hg n x, ← heq]
  exact qsGrp_comm e bs hβ hn hd (linEquiv ρ hg) (fun u v => hinv u v) hN h _

include hβ hn hd in
lemma holeEquiv_coe {Ωo n : ℕ} (hN : N = 2 * Ωo) (hnN : n ≤ N) (x : ⋀[ℂ]^n E) :
    ((holeEquiv e bs hβ hn hd hN hnN x : ⋀[ℂ]^(N - n) E) : ExteriorAlgebra ℂ E) =
      qsGrp e bs hβ hn hd hN (weylQ 1 (by simp)) (x : ExteriorAlgebra ℂ E) := rfl

include hβ hn hd in
/-- **The particle-hole map is an intertwiner** of the group of the shell. -/
theorem comm_holeEquiv {Ωo n : ℕ} (hN : N = 2 * Ωo) (hnN : n ≤ N) (hlin : ∀ g, anti g = false)
    (hinv : ∀ g u v, β (ρ.op g u) (ρ.op g v) = β u v) :
    Comm (extCor hgr ρ n) (extCor hgr ρ (N - n)) (holeEquiv e bs hβ hn hd hN hnN).toLinearMap := fun g x => by
  apply Subtype.ext
  rw [LinearEquiv.coe_coe, ext_lin hgr ρ (hlin g) (N - n), holeEquiv_coe, holeEquiv_coe,
    qsGrp_ext e bs hβ hn hd hgr ρ hN (hlin g) (hinv g)]

variable {C : Type*} {X : C → Type*} [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {R : C → Type*} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]

/-- **The hole convention**: from a convention `D` of `⋀ⁿ`, one of `⋀^(N-n)` with embeddings `ω ∘ b`. -/
noncomputable def holeD {Ωo n : ℕ} (hN : N = 2 * Ωo) (hnN : n ≤ N) (hlin : ∀ g, anti g = false)
    (hinv : ∀ g u v, β (ρ.op g u) (ρ.op g v) = β u v) (D : Decomp (extCor hgr ρ n) τ R) :
    Decomp (extCor hgr ρ (N - n)) τ R :=
  D.pull (holeEquiv e bs hβ hn hd hN hnN).symm
    (Comm.symm (f := holeEquiv e bs hβ hn hd hN hnN) (comm_holeEquiv e bs hβ hn hd hgr ρ hN hnN hlin hinv))

lemma holeD_b {Ωo n : ℕ} (hN : N = 2 * Ωo) (hnN : n ≤ N) (hlin : ∀ g, anti g = false)
    (hinv : ∀ g u v, β (ρ.op g u) (ρ.op g v) = β u v) (D : Decomp (extCor hgr ρ n) τ R) (J : C) (r : R J)
    (u : X J) : (((holeD e bs hβ hn hd hgr ρ hN hnN hlin hinv D).b J r u : ⋀[ℂ]^(N - n) E) : ExteriorAlgebra ℂ E) =
      qsGrp e bs hβ hn hd hN (weylQ 1 (by simp)) ((D.b J r u : ⋀[ℂ]^n E) : ExteriorAlgebra ℂ E) := rfl

/-- The embeddings of `D` have **definite seniority** `sen`: `b_r u = Lᵃ q` with `q ∈ P_{sen r}`, `sen r + 2a = n`. -/
def HasSen {Ωo n : ℕ} (D : Decomp (extCor hgr ρ n) τ R) (sen : ∀ J, R J → Fin (Ωo + 1)) : Prop :=
  ∀ J r u, ∃ (q : primS e bs β (sen J r)) (a : Fin (Ωo - sen J r + 1)), (sen J r : ℕ) + 2 * (a : ℕ) = n ∧
    ((D.b J r u : ⋀[ℂ]^n E) : ExteriorAlgebra ℂ E) = (Lp e bs)^[a] (q : ExteriorAlgebra ℂ E)

end Ext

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
variable {R : C → Type*} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]

/-- **The gauge of holes is diagonal in the seniority**: if the embeddings of `D` have definite seniority, the
matrix `P` of the wedge product (`pairMat`) in the conventions `D` of `⋀ᵏ` and `holeD D` of `⋀^(N-k)` is zero
between different seniorities. -/
theorem pairMat_seniority {Ωo k : ℕ} (hN : N = 2 * Ωo) (hkN : k ≤ N) (hlin : ∀ g, anti g = false)
    (hinv : ∀ g u v, β ((τ c).op g u) ((τ c).op g v) = β u v) {θ : ⋀[ℂ]^N (X c) →ₗ[ℂ] X S.o}
    (D : Decomp (extCor hg (τ c) k) τ R) {P : ∀ J, Matrix (R J) (R J) ℝ}
    (hP : S.IsPair θ (Nat.add_sub_cancel' hkN) D (holeD eb bs hβ hn hd hg (τ c) hN hkN hlin hinv D) P)
    {sen : ∀ J, R J → Fin (Ωo + 1)} (hs : HasSen (β := β) eb bs hg (τ c) D sen) (J : C) (r s : R J)
    (hrs : sen J r ≠ sen J s) : P J r s = 0 := by
  obtain ⟨u, w, hne⟩ : ∃ u w, S.form J (u ⊗ₜ w) ≠ 0 := by
    by_contra hcon
    exact S.form_ne J fun z y => by_contra fun h => hcon ⟨z, y, h⟩
  have h1 := hP.1 J r s u w
  have h0 : Su2Corep.pair (Nat.add_sub_cancel' hkN) (D.b J r u) ((holeD eb bs hβ hn hd hg (τ c) hN hkN hlin hinv D).b J s w)
      = 0 := by
    apply Subtype.ext
    obtain ⟨p, a, ha, hpa⟩ := hs J r u
    obtain ⟨q, a', ha', hqa⟩ := hs J s w
    rw [Su2Corep.pair_coe, holeD_b, hpa, hqa, hole_pair eb bs hβ hn hd hN (by simp) (sen J r) (sen J s) p q a a'
      (by omega)]
    split_ifs with hv
    · exact absurd (Fin.ext hv) hrs
    · rfl
  rw [h0, map_zero] at h1
  rcases smul_eq_zero.mp h1.symm with h | h
  · exact_mod_cast h
  · exact absurd h hne

end Sys
