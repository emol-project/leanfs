import LeanFS.HopSixJ

/-!
# The Coulomb interaction in one shell `jⁿ`

`∑ₐ Rₐ ∑_{i ≠ j} tₐ(i) · tₐ(j)` between orthonormal states of `jⁿ`, from `jⁿ⁻²` through any convention of `jⁿ⁻¹`.
* `create₂_shell` : the coefficients of adding a pair `coup e e` are `∑ c c W` (one-electron cfp and `W`).
* `pairMat_sp`, `comm_coulomb` : the pair matrix of `∑ R t · t` is `∑ R r r Y`.
* `coulomb_shell` : **the element `∑_π (∑ R r² Y) ∑ C C / (N N)`**, in any conventions, with time reversal.
-/

open TensorProduct exteriorPower Corep

namespace Sys

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} [DecidableEq C] {X : C → Type*}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {L : C → C → C → Type*} [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)]
variable [∀ x y, Fintype (Σ z, L x y z)] (S : Sys τ L)
variable {hg : IsGrading anti} {e : C} {n : ℕ}
variable {R R₁ R' : C → Type*} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]
variable [∀ x, Fintype (R₁ x)] [∀ x, DecidableEq (R₁ x)] [Fintype (Σ x, R₁ x)]
variable [∀ x, Fintype (R' x)] [∀ x, DecidableEq (R' x)] [Fintype (Σ x, R' x)]

/-- **A pair of one shell, added one electron after the other**: the coefficients of `create₂` for `coup e e` are
`∑ c c W`, over all states of `n + 1` electrons in between. -/
theorem create₂_shell {D₀ : Decomp (extCor hg (τ e) n) τ R} {D₁ : Decomp (extCor hg (τ e) (n + 1)) τ R₁}
    {D : Decomp (extCor hg (τ e) (n + 2)) τ R'} {z₀ z π : C} (l : L e e π) (q : L π z₀ z)
    {c₁ : ∀ z₁, L e z₁ z → Matrix (R' z) (R₁ z₁) ℝ} {c₂ : ∀ z₁, L e z₀ z₁ → Matrix (R₁ z₁) (R z₀) ℝ}
    (hc₁ : ∀ z₁ p, S.IsCfp D₁ D z₁ z p (c₁ z₁ p)) (hc₂ : ∀ z₁ p, S.IsCfp D₀ D₁ z₀ z₁ p (c₂ z₁ p))
    {W : ∀ z₁, L e z₀ z₁ → L e z₁ z → ℝ} (hW : ∀ z₁ p' p, S.IsRecW l p' p q (W z₁ p' p)) :
    S.IsCreate₂ (S.coup e e) D₀ D l z₀ z q fun t r =>
      ∑ i : Σ x, R₁ x, ∑ p' : L e z₀ i.1, ∑ p : L e i.1 z, c₁ i.1 p t i.2 * c₂ i.1 p' i.2 r * W i.1 p' p := by
  intro t r v u
  have h := S.create₂_value Comm.id Comm.id l q (fun z₁ p => hc₁ z₁ p) (fun z₁ p => hc₂ z₁ p) hW t r v u
  rwa [TensorProduct.map_id, LinearMap.id_apply] at h

variable {A : Type*} [Fintype A] {kk : A → C}

omit [Fintype A] in
include S in
lemma comm_wigner (lk : ∀ a, L (kk a) e e) {T : ∀ a, X (kk a) ⊗[ℂ] X e →ₗ[ℂ] X e} {r : A → ℝ}
    (ht : ∀ a w, T a w = (r a : ℂ) • (S.coup (kk a) e).a e (lk a) w) (a : A) :
    Comm ((τ (kk a)).tprod (τ e)) (τ e) (T a) := by
  have hT : T a = ∑ _ : Unit, (r a : ℂ) • (S.coup (kk a) e).a e (lk a) := LinearMap.ext fun w => by simp [ht]
  rw [hT]
  exact comm_real_sum _ (fun _ => (S.coup _ e).ha e (lk a)) _

/-- The Coulomb interaction `∑ₐ Rₐ Tₐ · Tₐ` is an intertwiner of pairs. -/
theorem comm_coulomb {u₀ : X S.o} (hu : ∀ g, (τ S.o).op g u₀ = u₀) (lk : ∀ a, L (kk a) e e) (Rk : A → ℝ)
    {T : ∀ a, X (kk a) ⊗[ℂ] X e →ₗ[ℂ] X e} {r : A → ℝ}
    (ht : ∀ a w, T a w = (r a : ℂ) • (S.coup (kk a) e).a e (lk a) w) :
    Comm ((τ e).tprod (τ e)) ((τ e).tprod (τ e)) (∑ a, (Rk a : ℂ) • S.sp u₀ (T a) (T a)) :=
  comm_real_sum _ (fun a => S.comm_sp hu (S.comm_wigner lk ht a) (S.comm_wigner lk ht a)) Rk

/-- **The pair matrix of `∑ₐ Rₐ Tₐ · Tₐ`** in the couplings `coup e e`: `∑ R r r Y`. -/
theorem pairMat_sp {u₀ : X S.o} (lk : ∀ a, L (kk a) e e) (Rk : A → ℝ) {T : ∀ a, X (kk a) ⊗[ℂ] X e →ₗ[ℂ] X e}
    {r : A → ℝ} (ht : ∀ a w, T a w = (r a : ℂ) • (S.coup (kk a) e).a e (lk a) w)
    {y : A → ∀ π, L e e π → ℝ} (hy : ∀ a π l, S.IsRecY u₀ (lk a) (lk a) l l (y a π l)) :
    IsPairMat (S.coup e e) (∑ a, (Rk a : ℂ) • S.sp u₀ (T a) (T a))
      fun π l _ => ∑ a, Rk a * (r a * r a * y a π l) := by
  intro π l l' v
  rw [S.uniq l' l]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, S.pair_sp (hy _ π l) (ht _) (ht _)]
  push_cast
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun a _ => by rw [smul_smul]

variable {φ : X S.o →ₗ[ℂ] ℂ}

/-- **The Coulomb interaction in one shell `jⁿ`**, between orthonormal states of `n + 2` electrons, from orthonormal
states of `n` and any convention `D₁` of `n + 1`: `∑_π (∑ₐ Rₐ rₐ² Yₐ) ∑ C C / (N N)`, with `C = ∑ c c W` the
coefficients of adding a pair (`create₂_shell`), `c` the one-electron cfp, `Tₐ = rₐ coup.a` (Wigner–Eckart). -/
theorem coulomb_shell (hφ : S.IsUnit₀ φ) (hp : ∀ x, S.NuPos φ x) {u₀ : X S.o} (hu : ∀ g, (τ S.o).op g u₀ = u₀)
    {D₀ : Decomp (extCor hg (τ e) n) τ R} {D₁ : Decomp (extCor hg (τ e) (n + 1)) τ R₁}
    {D : Decomp (extCor hg (τ e) (n + 2)) τ R'}
    (h₀ : S.IsGram φ (extForm (S.bil φ e) n) D₀ fun _ => 1) (h : S.IsGram φ (extForm (S.bil φ e) (n + 2)) D fun _ => 1)
    {N : ∀ x y J, Matrix (L x y J) (L x y J) ℝ}
    (hN : ∀ x y, S.IsGram φ (tForm (S.bil φ x) (S.bil φ y)) (S.coup x y) (N x y))
    (lk : ∀ a, L (kk a) e e) (Rk : A → ℝ) {T : ∀ a, X (kk a) ⊗[ℂ] X e →ₗ[ℂ] X e} {r : A → ℝ}
    (ht : ∀ a w, T a w = (r a : ℂ) • (S.coup (kk a) e).a e (lk a) w)
    {y : A → ∀ π, L e e π → ℝ} (hy : ∀ a π l, S.IsRecY u₀ (lk a) (lk a) l l (y a π l))
    {z : C} {c₁ : ∀ z₁, L e z₁ z → Matrix (R' z) (R₁ z₁) ℝ} {c₂ : ∀ z₀ z₁, L e z₀ z₁ → Matrix (R₁ z₁) (R z₀) ℝ}
    (hc₁ : ∀ z₁ p, S.IsCfp D₁ D z₁ z p (c₁ z₁ p)) (hc₂ : ∀ z₀ z₁ p, S.IsCfp D₀ D₁ z₀ z₁ p (c₂ z₀ z₁ p))
    {W : ∀ π z₀, L e e π → L π z₀ z → ∀ z₁, L e z₀ z₁ → L e z₁ z → ℝ}
    (hW : ∀ π z₀ l q z₁ p' p, S.IsRecW l p' p q (W π z₀ l q z₁ p' p)) (t s : R' z) (w : X z) :
    D.a z t (twoBody n (∑ a, (Rk a : ℂ) • S.sp u₀ (T a) (T a)) (D.b z s w)) =
      ((∑ i : Σ π, L e e π, (∑ a, Rk a * (r a * r a * y a i.1 i.2)) * ∑ m : Σ x, R x, ∑ q : L i.1 m.1 z,
        (∑ j : Σ x, R₁ x, ∑ p' : L e m.1 j.1, ∑ p : L e j.1 z,
            c₁ j.1 p t j.2 * c₂ m.1 j.1 p' j.2 m.2 * W i.1 m.1 i.2 q j.1 p' p) *
          (∑ j : Σ x, R₁ x, ∑ p' : L e m.1 j.1, ∑ p : L e j.1 z,
            c₁ j.1 p s j.2 * c₂ m.1 j.1 p' j.2 m.2 * W i.1 m.1 i.2 q j.1 p' p) /
          (N i.1 m.1 z q q * N e e i.1 i.2 i.2) : ℝ) : ℂ) • w := by
  have hd : (fun π => Matrix.diagonal fun l => N e e π l l) = N e e := by
    funext π
    ext l l'
    obtain rfl := S.uniq l' l
    rw [Matrix.diagonal_apply_eq]
  have hK : S.IsGram φ (tForm (S.bil φ e) (S.bil φ e)) (S.coup e e) fun π => Matrix.diagonal fun l => N e e π l l := by
    rw [hd]; exact hN e e
  rw [S.two_body_orth hφ hp (fun π l => (hp e e (N e e) (hN e e) π l).ne') hK h₀ h (S.comm_coulomb hu lk Rk ht)
    (S.pairMat_sp lk Rk ht hy) hN (fun π l z₀ q => S.create₂_shell l q hc₁ (hc₂ z₀) (hW π z₀ l q)) t s w]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i.2 (fun b _ hb => absurd (S.uniq b i.2) hb) (by simp)]

end Sys

namespace RacahGeneral

open Finset Su2Coupling Su2Corep

/-- `Y` of one shell by a 6j symbol. -/
lemma y_shell {k e π : ℕ} (lk : Lab k e e) (l : Lab e e π) :
    (-1) ^ ((k + e + e + π) / 2) * √((((e + 1) * (e + 1) : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * sixj e e π e e k *
        (mu e e l.1 * mu k k k / (mu k e lk.1 * mu k e lk.1 * mu e e l.1)) =
      (-1) ^ ((k + e + e + π) / 2) * ((e : ℝ) + 1) / √((k : ℝ) + 1) * sixj e e π e e k *
        (mu k k k / mu k e lk.1 ^ 2) := by
  have := mu_pos e e l.1; have := mu_pos k e lk.1
  push_cast
  rw [Real.sqrt_div' _ (by positivity), Real.sqrt_mul_self (by positivity)]
  field_simp

/-- The coefficient of adding a pair, with `W` by 6j symbols. -/
lemma w_shell {e π z₀ z : ℕ} (l : Lab e e π) (q : Lab π z₀ z) {B : Type*} [Fintype B] (zb : B → ℕ)
    (f : ∀ j : B, Lab e z₀ (zb j) → Lab e (zb j) z → ℝ) :
    ∑ j, ∑ p' : Lab e z₀ (zb j), ∑ p : Lab e (zb j) z, f j p' p *
        ((-1) ^ ((e + e + z₀ + z) / 2) * √(((π + 1) * (zb j + 1) : ℕ) : ℝ) * sixj e e π z₀ z (zb j) *
          (mu e e l.1 * mu π z₀ q.1 / (mu e (zb j) p.1 * mu e z₀ p'.1))) =
      (-1) ^ ((e + e + z₀ + z) / 2) * √((π : ℝ) + 1) * mu e e l.1 * mu π z₀ q.1 *
        ∑ j, ∑ p' : Lab e z₀ (zb j), ∑ p : Lab e (zb j) z, f j p' p *
          (√((zb j : ℝ) + 1) * sixj e e π z₀ z (zb j) / (mu e (zb j) p.1 * mu e z₀ p'.1)) := by
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p' _ => Finset.sum_congr rfl fun p _ => ?_
  push_cast
  rw [Real.sqrt_mul (by positivity)]
  ring

/-- Two coefficients over the Gram numbers. -/
lemma pair_shell {e π z₀ z : ℕ} (l : Lab e e π) (q : Lab π z₀ z) (X Y : ℝ) :
    (-1) ^ ((e + e + z₀ + z) / 2) * √((π : ℝ) + 1) * mu e e l.1 * mu π z₀ q.1 * X *
        ((-1) ^ ((e + e + z₀ + z) / 2) * √((π : ℝ) + 1) * mu e e l.1 * mu π z₀ q.1 * Y) / (nuJ q * nuJ l) =
      ((π : ℝ) + 1) * ((z₀ : ℝ) + 1) * ((e : ℝ) + 1) ^ 2 / ((z : ℝ) + 1) * X * Y := by
  rw [nuJ_mu, nuJ_mu]
  have := mu_pos e e l.1; have := mu_pos π z₀ q.1
  have hs : √((π : ℝ) + 1) ^ 2 = (π : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have h1 : ((-1 : ℝ) ^ ((e + e + z₀ + z) / 2)) ^ 2 = 1 := by rw [← pow_mul, pow_mul', neg_one_sq, one_pow]
  have : (0 : ℝ) < (π : ℝ) + 1 := by positivity
  have : (0 : ℝ) < (z : ℝ) + 1 := by positivity
  have : (0 : ℝ) < (z₀ : ℝ) + 1 := by positivity
  have : (0 : ℝ) < (e : ℝ) + 1 := by positivity
  generalize √((π : ℝ) + 1) = s at *
  generalize (-1 : ℝ) ^ ((e + e + z₀ + z) / 2) = σ at *
  have key : σ * s * mu e e l.1 * mu π z₀ q.1 * X * (σ * s * mu e e l.1 * mu π z₀ q.1 * Y) =
      σ ^ 2 * s ^ 2 * (mu e e l.1 * mu π z₀ q.1) ^ 2 * X * Y := by ring
  rw [key, h1, hs]
  field_simp

/-- **The Coulomb interaction in one shell `jⁿ` by 6j symbols** (`coulomb_shell` for spins, `e = 2j`):
`∑_π ∑ₐ Rₐ rₐ² (-1)^… (e+1)/√(k+1) {e e π; e e k} μ(k,k;k)/μ(k,e;e)² ∑ (π+1)(z₀+1)(e+1)²/(z+1) Ĉ Ĉ`,
`Ĉ = ∑ c c √(z₁+1) {e e π; z₀ z z₁} / (μ(e,z₁;z) μ(e,z₀;z₁))`, in any orthonormal conventions with time reversal. -/
theorem coulomb_shell_sixj {e n : ℕ} {R R₁ R' : ℕ → Type} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)]
    [Fintype (Σ x, R x)] [∀ x, Fintype (R₁ x)] [∀ x, DecidableEq (R₁ x)] [Fintype (Σ x, R₁ x)]
    [∀ x, Fintype (R' x)] [∀ x, DecidableEq (R' x)] [Fintype (Σ x, R' x)]
    {D₀ : Decomp (extCor grading (spin e) n) spin R} {D₁ : Decomp (extCor grading (spin e) (n + 1)) spin R₁}
    {D : Decomp (extCor grading (spin e) (n + 2)) spin R'}
    (h₀ : sysSU2.IsGram (co 0) (extForm (bl e) n) D₀ fun _ => 1)
    (h : sysSU2.IsGram (co 0) (extForm (bl e) (n + 2)) D fun _ => 1)
    {N : ∀ x y J, Matrix (Lab x y J) (Lab x y J) ℝ}
    (hN : ∀ x y, sysSU2.IsGram (co 0) (tForm (bl x) (bl y)) (sysSU2.coup x y) (N x y))
    {A : Type} [Fintype A] {kk : A → ℕ} (lk : ∀ a, Lab (kk a) e e) (Rk : A → ℝ)
    {T : ∀ a, V (kk a) ⊗[ℂ] V e →ₗ[ℂ] V e} {r : A → ℝ}
    (ht : ∀ a w, T a w = (r a : ℂ) • (sysSU2.coup (kk a) e).a e (lk a) w)
    {z : ℕ} {c₁ : ∀ z₁, Lab e z₁ z → Matrix (R' z) (R₁ z₁) ℝ} {c₂ : ∀ z₀ z₁, Lab e z₀ z₁ → Matrix (R₁ z₁) (R z₀) ℝ}
    (hc₁ : ∀ z₁ p, sysSU2.IsCfp D₁ D z₁ z p (c₁ z₁ p)) (hc₂ : ∀ z₀ z₁ p, sysSU2.IsCfp D₀ D₁ z₀ z₁ p (c₂ z₀ z₁ p))
    (t s : R' z) (w : V z) :
    D.a z t (twoBody n (∑ a, (Rk a : ℂ) • sysSU2.sp (mono 0 0) (T a) (T a)) (D.b z s w)) =
      ((∑ i : Σ π, Lab e e π, (∑ a, Rk a * (r a * r a * ((-1) ^ ((kk a + e + e + i.1) / 2) * ((e : ℝ) + 1) /
          √((kk a : ℝ) + 1) * sixj e e i.1 e e (kk a) * (mu (kk a) (kk a) (kk a) / mu (kk a) e (lk a).1 ^ 2)))) *
        ∑ m : Σ x, R x, ∑ _q : Lab i.1 m.1 z, ((i.1 : ℝ) + 1) * ((m.1 : ℝ) + 1) * ((e : ℝ) + 1) ^ 2 / ((z : ℝ) + 1) *
          (∑ j : Σ x, R₁ x, ∑ p' : Lab e m.1 j.1, ∑ p : Lab e j.1 z, c₁ j.1 p t j.2 * c₂ m.1 j.1 p' j.2 m.2 *
            (√((j.1 : ℝ) + 1) * sixj e e i.1 m.1 z j.1 / (mu e j.1 p.1 * mu e m.1 p'.1))) *
          (∑ j : Σ x, R₁ x, ∑ p' : Lab e m.1 j.1, ∑ p : Lab e j.1 z, c₁ j.1 p s j.2 * c₂ m.1 j.1 p' j.2 m.2 *
            (√((j.1 : ℝ) + 1) * sixj e e i.1 m.1 z j.1 / (mu e j.1 p.1 * mu e m.1 p'.1))) : ℝ) : ℂ) • w := by
  choose y hy using fun a π (l : Lab e e π) => sysSU2.exists_recY u₀_inv (lk a) (lk a) l l
  choose W hW using fun π z₀ (l : Lab e e π) (q : Lab π z₀ z) z₁ (p' : Lab e z₀ z₁) (p : Lab e z₁ z) =>
    sysSU2.exists_recW l p' p q
  rw [sysSU2.coulomb_shell unit_SU2 nuPos u₀_inv h₀ h hN lk Rk ht hy hc₁ hc₂ hW t s w]
  have hN' : ∀ x y J (p : Lab x y J), N x y J p p = nuJ p := fun x y J p => nu_SU2 (hN x y) p
  have hy' := fun a π l => recY_sixj (hy a π l)
  have hW' := fun π z₀ l q z₁ p' p => recW_sixj (hW π z₀ l q z₁ p' p)
  simp only [hN', hy', hW', y_shell]
  congr 2
  refine Finset.sum_congr rfl fun i _ => congrArg _ (Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl
    fun q _ => ?_)
  rw [w_shell i.2 q Sigma.fst, w_shell i.2 q Sigma.fst, pair_shell]

end RacahGeneral
