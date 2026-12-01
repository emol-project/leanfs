import LeanFS.TensorAdj
import LeanFS.PhysNorm
import LeanFS.SixJValue

/-!
# The adjoint number `λ` for SU(2) (stage E3, the value)

The number `λ` of `Sys.IsCoupAdj` (the Hermitian adjoint of the couplings `k ⊗ x → y` and `k ⊗ y → x` through time
reversal), which gives the reduced elements of the adjoint (`Sys.adj_red`), for spins with the physical form `hStd`.
* `hStd_conj`, `hStd_ext` : `hStd` is Hermitian and nondegenerate.
* `adjM`, `adjM_spec`, `comm_adjM` : the `hStd`-adjoint of `v ↦ f(T v ⊗ ·)` as a map `X k ⊗ X y → X x`; it commutes with
  the group when `f` does.
* `coupAdj_exists` : by Schur, **`λ` exists and is real**.
* `coupAdj_su2` : **its value** `λ = (-1)^p x! kn(k,y,q) / (y! kn(k,x,p))` (`p`, `q` the labels), from the components
  `v = mono k q`, `u = mono x 0`, `z = mono y 0`, where both sides are top components of Racah's vectors.
-/

open TensorProduct Corep ComplexConjugate

namespace RacahGeneral

open Finset Su2Coupling Su2Corep

/-! ### The physical form -/

lemma hStd_conj (e : ℕ) (u w : V e) : hStd e u w = conj (hStd e w u) := by
  rw [hStd_apply, hStd_apply, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [map_mul, map_inv₀, map_natCast, Complex.conj_conj]
  ring

lemma hStd_mono_left (e : ℕ) (a : Fin (e + 1)) (w : V e) :
    hStd e (mono e a) w = ((e.choose a : ℂ))⁻¹ * co a w := by
  rw [hStd_apply, Finset.sum_eq_single a]
  · simp [co_mono]
  · intro c _ hc
    rw [co_mono, ite_eq_right fun h => hc (Fin.ext h.symm)]
    simp
  · simp

lemma choose_inv_ne (e : ℕ) (a : Fin (e + 1)) : ((e.choose a : ℂ))⁻¹ ≠ 0 :=
  inv_ne_zero (by exact_mod_cast (Nat.choose_pos (by omega)).ne')

/-- `hStd` is nondegenerate: a vector is fixed by its products with the monomials. -/
lemma hStd_ext {e : ℕ} {w w' : V e} (h : ∀ a : Fin (e + 1), hStd e (mono e a) w = hStd e (mono e a) w') : w = w' := by
  rw [mono_expand w, mono_expand w']
  refine Finset.sum_congr rfl fun a _ => ?_
  have e := h a
  rw [hStd_mono_left, hStd_mono_left] at e
  exact congrArg (fun c : ℂ => c • mono _ a) (mul_left_cancel₀ (choose_inv_ne _ a) e)

/-! ### The adjoint of a map through time reversal -/

variable {k x y : ℕ}

/-- `hStd(f(T v ⊗ mono b), z)`, linear in `v` and `z`. -/
noncomputable def adjB (f : V k ⊗[ℂ] V x →ₗ[ℂ] V y) (b : Fin (x + 1)) : V k →ₗ[ℂ] V y →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun v z => hStd y (f ((spin k).op tr v ⊗ₜ mono x b)) z)
    (fun v v' z => by simp only [map_add, add_tmul, LinearMap.add_apply])
    (fun c v z => by
      simp only [(spin k).semilinear, anti_tr, ite_true, ← smul_tmul', map_smul, LinearMap.map_smulₛₗ₂,
        smul_eq_mul, Complex.conj_conj])
    (fun v z z' => map_add _ _ _)
    (fun c v z => map_smul _ _ _)

/-- The `hStd`-adjoint of `u ↦ f(T v ⊗ u)`, as a map of `v ⊗ z`. -/
noncomputable def adjM (f : V k ⊗[ℂ] V x →ₗ[ℂ] V y) : V k ⊗[ℂ] V y →ₗ[ℂ] V x :=
  TensorProduct.lift (∑ b : Fin (x + 1),
    ((x.choose b : ℂ)) • (adjB f b).compr₂ (LinearMap.toSpanSingleton ℂ _ (mono x b)))

lemma adjM_tmul (f : V k ⊗[ℂ] V x →ₗ[ℂ] V y) (v : V k) (z : V y) :
    adjM f (v ⊗ₜ z) =
      ∑ b : Fin (x + 1), ((x.choose b : ℂ)) • (hStd y (f ((spin k).op tr v ⊗ₜ mono x b)) z • mono x b) := by
  simp [adjM, adjB, LinearMap.sum_apply]

lemma adjM_mono (f : V k ⊗[ℂ] V x →ₗ[ℂ] V y) (v : V k) (z : V y) (a : Fin (x + 1)) :
    hStd x (mono x a) (adjM f (v ⊗ₜ z)) = hStd y (f ((spin k).op tr v ⊗ₜ mono x a)) z := by
  rw [hStd_mono_left, adjM_tmul, map_sum, Finset.sum_eq_single a]
  · rw [map_smul, map_smul, co_mono, ite_eq_left rfl, smul_eq_mul, smul_eq_mul, mul_one, ← mul_assoc,
      inv_mul_cancel₀ (by exact_mod_cast (Nat.choose_pos (by omega)).ne'), one_mul]
  · intro b _ hb
    rw [map_smul, map_smul, co_mono, ite_eq_right fun h => hb (Fin.ext h)]
    simp
  · simp

/-- **The adjoint**: `hStd(u, adjM f (v ⊗ z)) = hStd(f(T v ⊗ u), z)`. -/
lemma adjM_spec (f : V k ⊗[ℂ] V x →ₗ[ℂ] V y) (v : V k) (z : V y) (u : V x) :
    hStd x u (adjM f (v ⊗ₜ z)) = hStd y (f ((spin k).op tr v ⊗ₜ u)) z := by
  conv_lhs => rw [mono_expand u]
  conv_rhs => rw [mono_expand u]
  simp only [map_sum, LinearMap.sum_apply, LinearMap.map_smulₛₗ₂, tmul_sum, tmul_smul,
    map_smul, adjM_mono]

/-- Time reversal commutes with the group. -/
lemma tr_comm (g : Gr) (e : ℕ) (v : V e) : (spin e).op tr ((spin e).op g v) = (spin e).op g ((spin e).op tr v) := by
  have h : tr * g = g * tr := Prod.ext (by rw [Prod.fst_mul, Prod.fst_mul]; simp [tr])
    (by rw [Prod.snd_mul, Prod.snd_mul, mul_comm])
  rw [← mul_apply_eq_comp, ← map_mul, h, map_mul, mul_apply_eq_comp]

/-- The adjoint of an invariant map is invariant. -/
lemma comm_adjM {f : V k ⊗[ℂ] V x →ₗ[ℂ] V y} (hf : Comm ((spin k).tprod (spin x)) (spin y) f) :
    Comm ((spin k).tprod (spin y)) (spin x) (adjM f) := by
  refine comm_of_tmul fun g v z => hStd_ext fun a => ?_
  have h2 : f ((spin k).op g ((spin k).op tr v) ⊗ₜ mono x a) =
      (spin y).op g (f ((spin k).op tr v ⊗ₜ (spin x).op g⁻¹ (mono x a))) := by
    rw [← hf, tprod_tmul, op_inv]
  rw [adjM_spec, tr_comm, h2, hStd_inv, ← adjM_spec]
  conv_rhs => rw [← op_inv (ρ := spin x) g (mono x a), hStd_inv]

/-! ### The number `λ` -/

/-- **`λ` exists and is real** (Schur). -/
theorem coupAdj_exists (p : Lab k x y) (q : Lab k y x) : ∃ l : ℝ, sysSU2.IsCoupAdj hStd tr p q (l : ℂ) := by
  obtain ⟨c, hc⟩ := sysSU2.coup_unique q (adjM ((coup k x).a y p)) (comm_adjM ((coup k x).ha y p))
  refine ⟨c, fun v u z => ?_⟩
  have e := adjM_spec ((coup k x).a y p) v z u
  rw [hc, map_smul, smul_eq_mul] at e
  change hStd y z ((coup k x).a y p ((spin k).op tr v ⊗ₜ u)) =
    (c : ℂ) * conj (hStd x u ((coup k y).a x q (v ⊗ₜ z)))
  rw [hStd_conj, ← e, map_mul, Complex.conj_ofReal]
  rfl

lemma eq_of_sign_mul {A B l : ℚ} {c : ℝ} {n : ℕ} (hB : B ≠ 0) (hAB : (-1) ^ n * A = l * B)
    (e : (-1 : ℂ) ^ n * (A : ℂ) = (c : ℂ) * (B : ℂ)) : (c : ℂ) = (l : ℂ) := by
  have h := congrArg (fun r : ℚ => (r : ℂ)) hAB
  push_cast at h
  exact mul_right_cancel₀ (by exact_mod_cast hB : (B : ℂ) ≠ 0) (by rw [← e, h])

/-- The value of `λ`:`(-1)^p x! kn(k,y,q) / (y! kn(k,x,p))`. -/
def lamAdj (k x y p q : ℕ) : ℚ := (-1) ^ p * (x.factorial * kn k y q) / (y.factorial * kn k x p)

/-- **The adjoint number of spins**: `λ = (-1)^p x! kn(k,y,q) / (y! kn(k,x,p))`. -/
theorem coupAdj_su2 (p : Lab k x y) (q : Lab k y x) :
    sysSU2.IsCoupAdj hStd tr p q ((lamAdj k x y p.1 q.1 : ℚ) : ℂ) := by
  obtain ⟨c, hl⟩ := coupAdj_exists p q
  suffices h : (c : ℂ) = ((lamAdj k x y p.1 q.1 : ℚ) : ℂ) by rw [← h]; exact hl
  obtain ⟨hp1, hp2, hp3⟩ := lab_le p
  obtain ⟨hq1, hq2, hq3⟩ := lab_le q
  have hQ : (q.1 : ℕ) < k + 1 := by omega
  have e := hl (mono k ⟨q.1, hQ⟩) (mono x 0) (mono y 0)
  change hStd y (mono y 0) ((coup k x).a y p ((spin k).op tr (mono k ⟨q.1, hQ⟩) ⊗ₜ mono x 0)) =
    (c : ℂ) * conj (hStd x (mono x 0) ((coup k y).a x q (mono k ⟨q.1, hQ⟩ ⊗ₜ mono y 0))) at e
  rw [tr_mono, ← smul_tmul', map_smul, map_smul, hStd_mono_left, hStd_mono_left] at e
  simp only [Fin.val_zero] at e
  rw [co_coup p (Nat.zero_le _), co_coup q (Nat.zero_le _)] at e
  simp only [Nat.choose_zero_right, Nat.cast_one, inv_one, one_mul, smul_eq_mul, map_ratCast] at e
  refine eq_of_sign_mul ?_ ?_ e
  · rw [racahV_top hq1 hq2 _ (by simp)]
    simp [fa, Nat.factorial_ne_zero, (kf_pos k y q.1).ne', (normK_pos k y q.1).ne']
  have hrev : ((Fin.rev ⟨q.1, hQ⟩ : Fin (k + 1)) : ℕ) = p.1 := by rw [Fin.val_rev]; simp; omega
  rw [racahV_top hp1 hp2 _ (by simp; omega), racahV_top hq1 hq2 _ (by simp)]
  simp only [fa, hrev, Fin.val_zero, Nat.choose_self, Nat.sub_zero, Nat.factorial_zero]
  rw [show k - (p.1 : ℕ) = q.1 by omega, show k - (q.1 : ℕ) = p.1 by omega,
    show y - (q.1 : ℕ) = x - p.1 by omega, lamAdj, kn, kn]
  have := (kf_pos k x p.1).ne'
  have := (kf_pos k y q.1).ne'
  have := (normK_pos k x p.1).ne'
  have := (normK_pos k y q.1).ne'
  field_simp
  push_cast
  ring

/-- The size of `λ`: `q! x! (y+1) / (p! y! (x+1))`. -/
def lamAbs (x y p q : ℕ) : ℚ := q.factorial * x.factorial * (y + 1 : ℕ) / (p.factorial * y.factorial * (x + 1 : ℕ))

/-- **`λ` in factorials**: `λ = (-1)^p q! x! (y+1) / (p! y! (x+1))`. -/
lemma lamAdj_eq (p : Lab k x y) (q : Lab k y x) : lamAdj k x y p.1 q.1 = (-1) ^ (p.1 : ℕ) * lamAbs x y p.1 q.1 := by
  obtain ⟨hp1, hp2, hp3⟩ := lab_le p
  obtain ⟨hq1, hq2, hq3⟩ := lab_le q
  unfold lamAdj lamAbs kn kf normK
  rw [show k + x - 2 * (p.1 : ℕ) = y by omega, show k + y - 2 * (q.1 : ℕ) = x by omega,
    show k - (p.1 : ℕ) = q.1 by omega, show k - (q.1 : ℕ) = p.1 by omega, show y - (q.1 : ℕ) = x - p.1 by omega,
    show k + y - (q.1 : ℕ) = k + x - p.1 by omega]
  push_cast
  field_simp

/-- `λ² (x+1) μ(k,x;p)² = (y+1) μ(k,y;q)²`, without square roots. -/
lemma lamAbs_sq (p : Lab k x y) (q : Lab k y x) :
    lamAbs x y p.1 q.1 ^ 2 * ((x + 1 : ℕ) * (kf k x p.1 ^ 2 * normK k x p.1)) =
      (y + 1 : ℕ) * (kf k y q.1 ^ 2 * normK k y q.1) := by
  obtain ⟨hp1, hp2, hp3⟩ := lab_le p
  obtain ⟨hq1, hq2, hq3⟩ := lab_le q
  unfold lamAbs kf normK
  rw [show k + x - 2 * (p.1 : ℕ) = y by omega, show k + y - 2 * (q.1 : ℕ) = x by omega,
    show k - (p.1 : ℕ) = q.1 by omega, show k - (q.1 : ℕ) = p.1 by omega, show y - (q.1 : ℕ) = x - p.1 by omega,
    show k + y - (q.1 : ℕ) = k + x - p.1 by omega]
  push_cast
  field_simp

/-- **`λ` through the norms `μ` of the couplings** (`coup.b = μ CG`): `λ μ(k,x;p) = (-1)^p √((y+1)/(x+1)) μ(k,y;q)`.
With unitary couplings the number is `(-1)^p √([y]/[x])`, the symmetry of Clebsch–Gordan coefficients. -/
theorem lamAdj_mu (p : Lab k x y) (q : Lab k y x) :
    ((lamAdj k x y p.1 q.1 : ℚ) : ℝ) * mu k x p.1 =
      (-1) ^ (p.1 : ℕ) * (√(((y + 1 : ℕ) : ℝ) / ((x + 1 : ℕ) : ℝ)) * mu k y q.1) := by
  rw [lamAdj_eq p q]
  push_cast
  rw [mul_assoc]
  congr 1
  have h0 : (0 : ℝ) ≤ lamAbs x y p.1 q.1 := by unfold lamAbs; positivity
  refine (sq_eq_sq₀ (mul_nonneg h0 (mu_pos _ _ _).le) (mul_nonneg (Real.sqrt_nonneg _) (mu_pos _ _ _).le)).1 ?_
  rw [mul_pow, mul_pow, mu_sq, mu_sq, Real.sq_sqrt (by positivity)]
  have h := congrArg (fun r : ℚ => (r : ℝ)) (lamAbs_sq p q)
  push_cast at h ⊢
  field_simp
  linear_combination h

/-! ### The reduced elements of the adjoint for SU(2) -/

lemma top_ne (q : Lab k y x) :
    hStd x (mono x 0) ((coup k y).a x q (mono k ⟨q.1, by have := lab_le q; omega⟩ ⊗ₜ mono y 0)) ≠ 0 := by
  obtain ⟨hq1, hq2, -⟩ := lab_le q
  rw [hStd_mono_left]
  simp only [Fin.val_zero]
  rw [co_coup q (Nat.zero_le _), racahV_top hq1 hq2 _ (by simp)]
  simp [fa, Nat.factorial_ne_zero, (kf_pos k y q.1).ne', (normK_pos k y q.1).ne']

variable {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W'] {ω : Cor anti W}
  {ω' : Cor anti W'} {R R' : ℕ → Type*} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]
  [∀ x, Fintype (R' x)] [∀ x, DecidableEq (R' x)] [Fintype (Σ x, R' x)]

/-- **The reduced element of the adjoint for spins**: `r̃ = λ r`, `λ = (-1)^p x! kn(k,y,q) / (y! kn(k,x,p))`, between
conventions orthonormal for the physical forms (`IsON`). -/
theorem adj_red_su2 {hW : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ} {hW' : W' →ₗ⋆[ℂ] W' →ₗ[ℂ] ℂ} {T : TOp spin k ω ω'}
    {T' : TOp spin k ω' ω} (hT : Sys.IsAdj (τ := spin) (k := k) hW hW' tr T T') {D : Decomp ω spin R}
    {D' : Decomp ω' spin R'} (hD : Sys.IsON hW hStd D) (hD' : Sys.IsON hW' hStd D')
    (herm : ∀ a b, hW a b = conj (hW b a)) {s : R x} {s' : R' y} (p : Lab k x y) (q : Lab k y x) {r r' : ℝ}
    (hr : D'.a y s' ∘ₗ T.1 ∘ₗ (D.b x s).lTensor (V k) = (r : ℂ) • (coup k x).a y p)
    (hr' : D.a x s ∘ₗ T'.1 ∘ₗ (D'.b y s').lTensor (V k) = (r' : ℂ) • (coup k y).a x q) :
    (r' : ℂ) = ((lamAdj k x y p.1 q.1 : ℚ) : ℂ) * r :=
  sysSU2.adj_red hT hD hD' herm hr hr' (coupAdj_su2 p q) ⟨_, _, _, top_ne q⟩
