import LeanFS.Su2Irreducible
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Intertwiners from spin `N/2` to `n₁/2 ⊗ n₂/2`

In the algebra `P ⊗ P`: the coproduct `X i ↦ X i ⊗ 1 + 1 ⊗ X i` and the invariant
`del = x ⊗ y - y ⊗ x` commute with SU(2) and with time reversal. The intertwiner is
`f ↦ ` the part of degree `(n₁, n₂)` of `del^p * coproduct f`, with `N = n₁ + n₂ - 2p`.
That its coefficients are the ones of Racah's formula (`Su2Coupling.racahV`) is not proved here.
-/

open MvPolynomial Matrix TensorProduct

namespace Su2Corep

open Corep

/-- All polynomials, as a corepresentation. -/
noncomputable def poly : Cor anti P where
  op :=
    { toFun := fun g =>
        { toFun := act g
          map_add' := map_add _
          map_smul' := fun r p => by
            change act g ((r : ℂ) • p) = (r : ℂ) • act g p
            rw [act_smul, Complex.conj_ofReal, ite_self] }
      map_one' := LinearMap.ext fun p => by
        change act 1 p = p
        rw [map_one]; rfl
      map_mul' := fun g h => LinearMap.ext fun p => by
        change act (g * h) p = act g (act h p)
        rw [map_mul]; rfl }
  semilinear := act_smul

lemma comm_incl (n : ℕ) : Comm (spin n) poly (V n).subtype := fun _ _ => rfl

/-- The homogeneous part of degree `n`. -/
noncomputable def part (n : ℕ) : P →ₗ[ℂ] V n :=
  (homogeneousComponent n).codRestrict (V n) fun p => homogeneousComponent_isHomogeneous n p

lemma part_of_hom {m n : ℕ} {p : P} (hp : p.IsHomogeneous m) :
    (part n p).1 = if n = m then p else 0 := homogeneousComponent_of_mem hp

lemma comm_part (n : ℕ) : Comm poly (spin n) (part n) := fun g p => by
  apply Subtype.ext
  change homogeneousComponent n (act g p) = act g (homogeneousComponent n p)
  conv_lhs => rw [← sum_homogeneousComponent p]
  rw [map_sum, map_sum]
  have h : ∀ i, homogeneousComponent n (act g (homogeneousComponent i p))
      = if n = i then act g (homogeneousComponent i p) else 0 := fun i =>
    homogeneousComponent_of_mem (act_hom g (homogeneousComponent_isHomogeneous i p))
  simp only [h, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hn
  · rfl
  · rw [homogeneousComponent_eq_zero n p (by omega), map_zero]

abbrev PP := P ⊗[ℂ] P

/-- The group acts on the algebra `P ⊗ P` by ring homomorphisms. -/
noncomputable def opR (g : Gr) : PP →+* PP where
  toFun := (poly.tprod poly).op g
  map_zero' := map_zero _
  map_add' := map_add _
  map_one' := by
    rw [Algebra.TensorProduct.one_def, tprod_tmul]
    change act g 1 ⊗ₜ act g 1 = _
    rw [map_one]
  map_mul' s t := by
    induction s using TensorProduct.inductionOn with
    | tmul a b =>
      induction t using TensorProduct.inductionOn with
      | tmul c d =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, tprod_tmul, tprod_tmul, tprod_tmul,
          Algebra.TensorProduct.tmul_mul_tmul]
        change act g (a * c) ⊗ₜ act g (b * d) = _
        rw [map_mul, map_mul]; rfl
      | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]
    | add x y hx hy => rw [add_mul, map_add, hx, hy, map_add, add_mul]

lemma opR_tmul (g : Gr) (a b : P) : opR g (a ⊗ₜ b) = act g a ⊗ₜ act g b := tprod_tmul _ _ _ _ _

/-- The coproduct. -/
noncomputable def cop : P →ₐ[ℂ] PP := aeval fun i => X i ⊗ₜ[ℂ] (1 : P) + (1 : P) ⊗ₜ[ℂ] X i

lemma cop_X (i : Fin 2) : cop (X i) = X i ⊗ₜ (1 : P) + (1 : P) ⊗ₜ X i := aeval_X _ _

/-- Linear forms are primitive. -/
lemma cop_lin {l : P} (hl : l.IsHomogeneous 1) : cop l = l ⊗ₜ (1 : P) + (1 : P) ⊗ₜ l := by
  have h : l ∈ Submodule.span ℂ (Set.range (X : Fin 2 → P)) := by
    rw [← homogeneousSubmodule_one_eq_span_X]; exact hl
  clear hl
  induction h using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact cop_X i
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, hx, hy, TensorProduct.add_tmul, TensorProduct.tmul_add]; abel
  | smul a x _ hx =>
    rw [map_smul, hx, smul_add, TensorProduct.smul_tmul', TensorProduct.tmul_smul]

lemma comm_cop : Comm poly (poly.tprod poly) cop.toLinearMap := fun g p => by
  have h : (cop.toRingHom).comp (act g) = (opR g).comp cop.toRingHom := by
    refine ringHom_ext (fun c => ?_) (fun i => ?_)
    · have hc : ∀ z : ℂ, cop (C z) = C z ⊗ₜ (1 : P) := fun z => by
        rw [cop, aeval_C]; rfl
      change cop (act g (C c)) = opR g (cop (C c))
      rw [act_C, hc, hc, opR_tmul, act_C, map_one]
    · change cop (act g (X i)) = opR g (cop (X i))
      rw [cop_X, map_add, opR_tmul, opR_tmul, map_one]
      exact cop_lin (act_hom g (isHomogeneous_X ℂ i))
  exact RingHom.congr_fun h p

/-- The invariant of two spins 1/2. -/
noncomputable def del : PP := X 0 ⊗ₜ X 1 - X 1 ⊗ₜ X 0

lemma del_sub (M : Matrix (Fin 2) (Fin 2) ℂ) :
    sub M (X 0) ⊗ₜ[ℂ] sub M (X 1) - sub M (X 1) ⊗ₜ[ℂ] sub M (X 0) = M.det • del := by
  simp only [sub_X, Fin.sum_univ_two, ← smul_eq_C_mul, TensorProduct.add_tmul,
    TensorProduct.tmul_add, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, del,
    Matrix.det_fin_two]
  module

lemma opR_mul (g h : Gr) (t : PP) : opR (g * h) t = opR g (opR h t) := by
  change (poly.tprod poly).op (g * h) t = _
  rw [map_mul]; rfl

lemma opR_del (g : Gr) : opR g del = del := by
  have hsu : ∀ h : SU2, opR (h, 1) del = del := fun h => by
    rw [del, map_sub, opR_tmul, opR_tmul, act_su2, act_su2, del_sub,
      (Matrix.mem_specialUnitaryGroup_iff.mp h.2).2, one_smul, del]
  have htr : opR tr del = del := by
    have hX : ∀ i, T (X i) = sub eps (X i) := fun i => by
      change sub eps (kap (X i)) = _
      rw [kap, map_X]
    rw [del, map_sub, opR_tmul, opR_tmul, act_tr, act_tr, hX, hX, del_sub]
    have : eps.det = 1 := by simp [eps, Matrix.det_fin_two]
    rw [this, one_smul, del]
  have hpow : ∀ k : ℕ, opR (tr ^ k) del = del := fun k => by
    induction k with
    | zero => rw [pow_zero]; exact hsu 1
    | succ k ih => rw [pow_succ, opR_mul, htr, ih]
  have hg : g = (g.1, 1) * tr ^ (Multiplicative.toAdd g.2).val := by
    refine Prod.ext ?_ ?_
    · simp [tr]
    · simp [tr, ← ofAdd_nsmul]
  rw [hg, opR_mul, hpow, hsu]

/-- The degree `(n₁, n₂)` part. -/
noncomputable def part₂ (n₁ n₂ : ℕ) : PP →ₗ[ℂ] V n₁ ⊗[ℂ] V n₂ := TensorProduct.map (part n₁) (part n₂)

lemma comm_part₂ (n₁ n₂ : ℕ) : Comm (poly.tprod poly) ((spin n₁).tprod (spin n₂)) (part₂ n₁ n₂) :=
  comm_of_tmul fun g a b => by
    change part n₁ (poly.op g a) ⊗ₜ part n₂ (poly.op g b)
      = ((spin n₁).tprod (spin n₂)).op g (part n₁ a ⊗ₜ part n₂ b)
    rw [tprod_tmul, comm_part, comm_part]

/-- **The intertwiner** `spin N → spin n₁ ⊗ spin n₂` (useful for `N = n₁ + n₂ - 2p`). -/
noncomputable def emb (n₁ n₂ p N : ℕ) : V N →ₗ[ℂ] V n₁ ⊗[ℂ] V n₂ :=
  part₂ n₁ n₂ ∘ₗ LinearMap.mulLeft ℂ (del ^ p) ∘ₗ cop.toLinearMap ∘ₗ (V N).subtype

theorem comm_emb (n₁ n₂ p N : ℕ) : Comm (spin N) ((spin n₁).tprod (spin n₂)) (emb n₁ n₂ p N) := by
  have hm : Comm (poly.tprod poly) (poly.tprod poly) (LinearMap.mulLeft ℂ (del ^ p)) := fun g t => by
    change del ^ p * opR g t = opR g (del ^ p * t)
    rw [map_mul, map_pow, opR_del]
  exact Comm.comp (comm_part₂ n₁ n₂) (Comm.comp hm (Comm.comp comm_cop (comm_incl N)))

/-! ### The intertwiner is not zero -/

/-- The substitution `y = 0`. -/
noncomputable def ky : P →ₐ[ℂ] P := aeval ![X 0, 0]

lemma part_ky (n : ℕ) (p : P) : (part n (ky p)).1 = ky (part n p).1 := by
  have hk : ∀ {i : ℕ} {q : P}, q.IsHomogeneous i → (ky q).IsHomogeneous i := fun {i q} hq => by
    have hF : ∀ j, ((![X 0, 0] : Fin 2 → P) j).IsHomogeneous 1 := fun j => by
      fin_cases j
      · exact isHomogeneous_X ℂ 0
      · exact isHomogeneous_zero _ _ _
    have h : (aeval (![X 0, 0] : Fin 2 → P) q : P).IsHomogeneous (1 * i) := hq.aeval _ hF
    rwa [one_mul] at h
  change homogeneousComponent n (ky p) = ky (homogeneousComponent n p)
  conv_lhs => rw [← sum_homogeneousComponent p]
  rw [map_sum, map_sum]
  have h : ∀ i, homogeneousComponent n (ky (homogeneousComponent i p))
      = if n = i then ky (homogeneousComponent i p) else 0 := fun i =>
    homogeneousComponent_of_mem (hk (homogeneousComponent_isHomogeneous i p))
  simp only [h, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hn
  · rfl
  · rw [homogeneousComponent_eq_zero n p (by omega), map_zero]

/-- Values at `(1, 0)` and `(1, 1)`. -/
noncomputable def val₂ (n₁ n₂ : ℕ) : V n₁ ⊗[ℂ] V n₂ →ₗ[ℂ] ℂ :=
  LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map
    ((aeval ![1, 0] : P →ₐ[ℂ] ℂ).toLinearMap ∘ₗ (V n₁).subtype)
    ((aeval ![1, 1] : P →ₐ[ℂ] ℂ).toLinearMap ∘ₗ (V n₂).subtype)

lemma val₂_part₂ (n₁ n₂ : ℕ) (a b : P) : val₂ n₁ n₂ (part₂ n₁ n₂ (a ⊗ₜ b))
    = aeval ![(1 : ℂ), 0] (part n₁ a).1 * aeval ![(1 : ℂ), 1] (part n₂ b).1 := rfl

/-- `y = 0` in the first factor does not change the value. -/
lemma val₂_ky (n₁ n₂ : ℕ) (t : PP) : val₂ n₁ n₂ (part₂ n₁ n₂
    (Algebra.TensorProduct.map ky (AlgHom.id ℂ P) t)) = val₂ n₁ n₂ (part₂ n₁ n₂ t) := by
  have hv : ∀ q : P, aeval ![(1 : ℂ), 0] (ky q) = aeval ![(1 : ℂ), 0] q := fun q => by
    have : (aeval ![(1 : ℂ), 0]).comp ky = (aeval ![(1 : ℂ), 0] : P →ₐ[ℂ] ℂ) :=
      algHom_ext fun i => by fin_cases i <;> simp [ky]
    exact AlgHom.congr_fun this q
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    rw [Algebra.TensorProduct.map_tmul, val₂_part₂, val₂_part₂, part_ky, hv]; rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **The intertwiner is not zero.** -/
theorem emb_ne_zero {n₁ n₂ p : ℕ} (h₁ : p ≤ n₁) (h₂ : p ≤ n₂) : emb n₁ n₂ p (n₁ + n₂ - 2 * p) ≠ 0 := by
  set N := n₁ + n₂ - 2 * p with hN
  intro h0
  have hx : (X 0 ^ N : P) ∈ V N := isHomogeneous_X_pow 0 N
  have h := congrArg (val₂ n₁ n₂) (LinearMap.congr_fun h0 ⟨_, hx⟩)
  rw [LinearMap.zero_apply, map_zero] at h
  change val₂ n₁ n₂ (part₂ n₁ n₂ (del ^ p * cop (X 0 ^ N))) = 0 at h
  rw [← val₂_ky, map_mul, map_pow, map_pow, map_pow, cop_X] at h
  have hd : Algebra.TensorProduct.map ky (AlgHom.id ℂ P) del = X 0 ⊗ₜ X 1 := by
    simp [del, ky]
  have hc : Algebra.TensorProduct.map ky (AlgHom.id ℂ P) (X 0 ⊗ₜ (1 : P) + (1 : P) ⊗ₜ X 0)
      = X 0 ⊗ₜ (1 : P) + (1 : P) ⊗ₜ X 0 := by
    simp [ky]
  rw [hd, hc, add_pow, Finset.mul_sum, map_sum, map_sum] at h
  have hterm : ∀ m ∈ Finset.range (N + 1), val₂ n₁ n₂ (part₂ n₁ n₂ ((X 0 ⊗ₜ X 1 : PP) ^ p *
      ((X 0 ⊗ₜ (1 : P)) ^ m * ((1 : P) ⊗ₜ X 0) ^ (N - m) * (N.choose m : PP))))
      = if m = n₁ - p then (N.choose m : ℂ) else 0 := fun m hm => by
    have e : ((X 0 ⊗ₜ X 1 : PP) ^ p * ((X 0 ⊗ₜ (1 : P)) ^ m * ((1 : P) ⊗ₜ X 0) ^ (N - m) *
        (N.choose m : PP))) = (N.choose m : ℂ) • ((X 0 ^ (p + m)) ⊗ₜ (X 1 ^ p * X 0 ^ (N - m))) := by
      simp only [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_mul_tmul, one_pow,
        one_mul, mul_one]
      rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_comm _ (N.choose m : PP),
        ← pow_add, ← nsmul_eq_mul, Nat.cast_smul_eq_nsmul]
    have hm' := Finset.mem_range.mp hm
    rw [e, map_smul, map_smul, val₂_part₂, part_of_hom (isHomogeneous_X_pow 0 (p + m)),
      part_of_hom ((isHomogeneous_X_pow (R := ℂ) 1 p).mul (isHomogeneous_X_pow 0 (N - m)))]
    by_cases hmn : m = n₁ - p
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left hmn]
      simp
    · rw [ite_eq_right (by omega), ite_eq_right hmn]
      simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr (by omega))] at h
  exact Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne' h

end Su2Corep
