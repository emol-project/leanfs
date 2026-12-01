import LeanFS.Shell
import LeanFS.LSCoupling

/-!
# The shells `jⁿ` and `lⁿ`

`sysSU2`, `sysLS` : the couplings of spins and of `LS` terms fulfil `Sys`, so all results of `Shell` hold:
for `jⁿ` (`N = 2j + 1`) and for `lⁿ` (`N = 2(2l + 1)`), with several terms of the same kind.
* `terms_jn`, `terms_ln` : equally many `J` (or `LS`) for `k` electrons and `k` holes. `terms_d4_d6`.
* `d4_d6` : fractional parentage of `d³ → d⁴` against `d⁶ → d⁷`.
-/

open TensorProduct exteriorPower Corep

namespace Su2Corep

/-- The label of `J ⊗ J → 0`. -/
def lab0 (J : ℕ) : Lab J J 0 := ⟨⟨J, by simp⟩, by simp [chan]; omega⟩

lemma eq_of_lab {J J' : ℕ} (p : Lab J J' 0) : J = J' := by
  have h1 := p.2
  have h2 := p.1.2
  simp only [chan] at h1
  omega

noncomputable def sysSU2 : Sys spin Lab where
  distinct := distinct
  real := endo_real
  coup := coup
  uniq p q := Subtype.ext (chan_inj _ _ (p.2.trans q.2.symm))
  o := 0
  lab0 := lab0
  eq_of_lab := eq_of_lab
  fin _ := inferInstance

theorem closed (m : ℕ) : sysSU2.Closed grading m (m + 1) :=
  sysSU2.closed_of (fun x h => by rw [finrank_V] at h; change x = 0; omega) grading (finrank_V m)

/-- `jᵏ` and `jᴺ⁻ᵏ`, `j = m/2`, `N = m + 1`. -/
theorem terms_jn {m k l : ℕ} (h : k + l = m + 1) {R R' : ℕ → Type*} [∀ x, Fintype (R x)]
    [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)] [∀ x, Fintype (R' x)] [∀ x, DecidableEq (R' x)]
    [Fintype (Σ x, R' x)] (D : Decomp (extCor grading (spin m) k) spin R)
    (D' : Decomp (extCor grading (spin m) l) spin R') (J : ℕ) :
    Fintype.card (R J) = Fintype.card (R' J) := sysSU2.terms_equal (finrank_V m) (closed m) h D D' J

end Su2Corep

namespace LS

noncomputable def sysLS : Sys terms LabLS where
  distinct := distinct
  real := fun {x} {_} hf => endo_real (l := x.1) (s := x.2) hf
  coup := coupLS
  uniq := lab_unique
  o := (0, 0)
  lab0 x := (Su2Corep.lab0 x.1, Su2Corep.lab0 x.2)
  eq_of_lab p := Prod.ext (Su2Corep.eq_of_lab p.1) (Su2Corep.eq_of_lab p.2)
  fin _ := inferInstance

/-- `n` electrons in the shell `l` (argument `2l`, spin 1/2). -/
noncomputable abbrev shell (l n : ℕ) := extCor grading (terms (2 * l, 1)) n

lemma finrank_shell (l : ℕ) : Module.finrank ℂ (T (2 * l, 1)) = 4 * l + 2 :=
  (finrank_term (2 * l) 1).trans (by ring)

theorem closed (l : ℕ) : sysLS.Closed grading (2 * l, 1) (4 * l + 2) := sysLS.closed_of (fun x h => by
    have h' : (x.1 + 1) * (x.2 + 1) = 1 := (finrank_term x.1 x.2).symm.trans h
    obtain ⟨h1, h2⟩ := mul_eq_one.mp h'
    exact Prod.ext (Nat.succ.inj h1) (Nat.succ.inj h2)) grading (finrank_shell l)

/-- Complete couplings of `lⁿ`, `n ≥ 1`, exist. -/
theorem shell_exists (l n : ℕ) : ∃ (m : ℕ) (cls : Fin m → ℕ × ℕ),
    Nonempty (Decomp (shell l (n + 1)) terms (fun x => {i : Fin m // cls i = x})) :=
  sysLS.exists_shell grading (2 * l, 1) n

variable {R R' U U' : ℕ × ℕ → Type*}
variable [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]
variable [∀ x, Fintype (R' x)] [∀ x, DecidableEq (R' x)] [Fintype (Σ x, R' x)]
variable [∀ x, Fintype (U x)] [∀ x, DecidableEq (U x)] [Fintype (Σ x, U x)]
variable [∀ x, Fintype (U' x)] [∀ x, DecidableEq (U' x)] [Fintype (Σ x, U' x)]

theorem terms_ln {l k k' : ℕ} (h : k + k' = 4 * l + 2) (D : Decomp (shell l k) terms R)
    (D' : Decomp (shell l k') terms R') (x : ℕ × ℕ) : Fintype.card (R x) = Fintype.card (R' x) :=
  sysLS.terms_equal (finrank_shell l) (closed l) h D D' x

/-- **`d⁴` and `d⁶` have the same terms**, equally often. -/
theorem terms_d4_d6 (D : Decomp (shell 2 4) terms R) (D' : Decomp (shell 2 6) terms R') (x : ℕ × ℕ) :
    Fintype.card (R x) = Fintype.card (R' x) := terms_ln (l := 2) (k := 4) (k' := 6) (by norm_num) D D' x

/-- **`d³ → d⁴` against `d⁶ → d⁷`**, in any convention: invertible real `P` (for `d⁴`, `d⁶`) and `P₀` (for
`d³`, `d⁷`) and a number `κ ≠ 0` that depends only on the two terms relate the two sets of
coefficients. -/
theorem d4_d6 (D₃ : Decomp (shell 2 3) terms R) (D₄ : Decomp (shell 2 4) terms R')
    (D₆ : Decomp (shell 2 6) terms U) (D₇ : Decomp (shell 2 7) terms U') :
    ∃ (P : ∀ x, Matrix (R' x) (U x) ℝ) (P₀ : ∀ x, Matrix (R x) (U' x) ℝ),
      (∀ x, ∃ Q : Matrix (U x) (R' x) ℝ, P x * Q = 1 ∧ Q * P x = 1) ∧
          (∀ x, ∃ Q : Matrix (U' x) (R x) ℝ, P₀ x * Q = 1 ∧ Q * P₀ x = 1) ∧
      ∀ (x₀ x : ℕ × ℕ) (p : LabLS (4, 1) x₀ x) (q : LabLS (4, 1) x x₀), ∃ κ : ℝ, κ ≠ 0 ∧
        ∀ c c', sysLS.IsCfp D₃ D₄ x₀ x p c → sysLS.IsCfp D₆ D₇ x x₀ q c' →
          κ • (c.transpose * P x) = -(P₀ x₀ * c') := by
  obtain ⟨θ, hθ, hi⟩ := sysLS.exists_top grading (finrank_shell 2) (closed 2)
  obtain ⟨P, hP⟩ := sysLS.pairMat hθ (show 4 + 6 = 4 * 2 + 2 by norm_num) D₄ D₆
  obtain ⟨P₀, hP₀⟩ := sysLS.pairMat hθ (show 3 + 7 = 4 * 2 + 2 by norm_num) D₃ D₇
  refine ⟨P, P₀, sysLS.pairMat_invertible (finrank_shell 2) hi _ D₄ D₆ hP,
    sysLS.pairMat_invertible (finrank_shell 2) hi _ D₃ D₇ hP₀, fun x₀ x p q => ?_⟩
  obtain ⟨κ, h0, hκ⟩ := sysLS.recouple p q
  refine ⟨κ, h0, fun c c' hc hc' => ?_⟩
  have := sysLS.cfp_hole (k := 3) (l := 6) (by norm_num) (by norm_num) D₃ D₄ D₆ D₇ hP hP₀ p q hc hc' hκ
  rwa [show (-1 : ℝ) ^ 3 = -1 by norm_num, neg_one_smul] at this

end LS
