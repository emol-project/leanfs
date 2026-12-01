import LeanFS.ThreeJm
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic

/-!
# Spin `n/2` of SU(2) with time reversal as a corepresentation

`V n` = homogeneous polynomials of degree `n` in `x = X 0`, `y = X 1`. A matrix acts by linear
substitution. Time reversal is complex conjugation of the coefficients followed by
`x ↦ y, y ↦ -x`; it commutes with SU(2) and its square is `(-1)^n`.
The group is `SU(2) × Z₄`, with `T` the generator of `Z₄` (so `T⁴ = 1` for all spins together).

* `spin n` : the corepresentation; `T_sq` : `T² = (-1)^n`.
* `extract` : an invariant subspace contains the weight components of its elements (the first
  half of irreducibility; irreducibility itself is not proved here).
* `finrank_V`, `inequivalent` : `spin n` has dimension `n + 1`; different spins are inequivalent.
-/

open MvPolynomial Matrix ComplexConjugate

namespace Su2Corep

open Corep

abbrev P := MvPolynomial (Fin 2) ℂ
abbrev SU2 := Matrix.specialUnitaryGroup (Fin 2) ℂ
/-- SU(2) with time reversal (`T` = generator of `Z₄`). -/
abbrev Gr := SU2 × Multiplicative (ZMod 4)

/-- Linear substitution by a matrix. -/
noncomputable def sub (M : Matrix (Fin 2) (Fin 2) ℂ) : P →+* P :=
  (aeval fun i => ∑ j, C (M j i) * X j : P →ₐ[ℂ] P).toRingHom

lemma sub_X (M : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 2) : sub M (X i) = ∑ j, C (M j i) * X j := by
  change aeval _ (X i) = _
  rw [aeval_X]

lemma sub_C (M : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ) : sub M (C c) = C c :=
  aeval_C (fun i => ∑ j, C (M j i) * X j : Fin 2 → P) c

lemma sub_mul (M N : Matrix (Fin 2) (Fin 2) ℂ) : sub (M * N) = (sub M).comp (sub N) := by
  refine ringHom_ext (fun c => ?_) (fun i => ?_)
  · rw [RingHom.comp_apply, sub_C, sub_C, sub_C]
  · rw [RingHom.comp_apply, sub_X, sub_X]
    simp only [Fin.sum_univ_two, map_add, map_mul, sub_C, sub_X, Matrix.mul_apply]
    ring

lemma sub_one : sub 1 = RingHom.id P := by
  refine ringHom_ext (fun c => sub_C 1 c) (fun i => ?_)
  rw [sub_X]
  fin_cases i <;> simp [Matrix.one_apply]

/-- Complex conjugation of the coefficients. -/
noncomputable def kap : P →+* P := MvPolynomial.map (starRingEnd ℂ)

lemma kap_sub (M : Matrix (Fin 2) (Fin 2) ℂ) :
    kap.comp (sub M) = (sub (M.map (starRingEnd ℂ))).comp kap := by
  refine ringHom_ext (fun c => ?_) (fun i => ?_)
  · simp [kap, sub_C]
  · simp [kap, sub_X, Fin.sum_univ_two]

/-- `x ↦ y`, `y ↦ -x`. -/
def eps : Matrix (Fin 2) (Fin 2) ℂ := !![0, -1; 1, 0]

/-- Time reversal. -/
noncomputable def T : P →+* P := (sub eps).comp kap

lemma eps_conj : eps.map (starRingEnd ℂ) = eps := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [eps]

lemma kap_kap : kap.comp kap = RingHom.id P := by
  refine ringHom_ext (fun c => ?_) (fun i => ?_) <;> simp [kap]

lemma T_T : T.comp T = sub (-1) := by
  have h : eps * eps = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [eps]
  have e : T.comp T = (sub eps).comp ((kap.comp (sub eps)).comp kap) := rfl
  rw [e, kap_sub, eps_conj, RingHom.comp_assoc, kap_kap, RingHom.comp_id, ← sub_mul, h]

/-- An SU(2) matrix is `(a, -b̄; b, ā)`. -/
lemma su2_form (g : SU2) : g.1 0 1 = -conj (g.1 1 0) ∧ g.1 1 1 = conj (g.1 0 0) := by
  have h := (Matrix.mem_specialUnitaryGroup_iff.mp g.2)
  have hu : star g.1 * g.1 = 1 := (Matrix.mem_unitaryGroup_iff').mp h.1
  have hd := h.2
  have hadj : star g.1 = g.1.adjugate := by
    calc star g.1 = star g.1 * (g.1 * g.1.adjugate) := by
          rw [Matrix.mul_adjugate, hd, one_smul, Matrix.mul_one]
      _ = g.1.adjugate := by rw [← Matrix.mul_assoc, hu, Matrix.one_mul]
  rw [Matrix.adjugate_fin_two] at hadj
  have h1 := congrFun (congrFun hadj 0) 0
  have h2 := congrFun (congrFun hadj 0) 1
  simp [Matrix.star_apply] at h1 h2
  exact ⟨by rw [h2]; simp, h1.symm⟩

lemma T_sub (g : SU2) : T.comp (sub g.1) = (sub g.1).comp T := by
  obtain ⟨h1, h2⟩ := su2_form g
  have h : eps * g.1.map (starRingEnd ℂ) = g.1 * eps := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [eps, Matrix.mul_apply, Fin.sum_univ_two, h1, h2]
  rw [T, RingHom.comp_assoc, kap_sub, ← RingHom.comp_assoc, ← sub_mul, h, sub_mul]
  rfl

/-- The action of SU(2) on polynomials. -/
noncomputable def subHom : SU2 →* (P →+* P) where
  toFun g := sub g.1
  map_one' := sub_one
  map_mul' g h := sub_mul g.1 h.1

lemma T_four : (T ^ 4 : P →+* P) = 1 := by
  have h2 : (T ^ 2 : P →+* P) = sub (-1) := by rw [pow_two]; exact T_T
  have h4 : (T ^ 4 : P →+* P) = T ^ 2 * T ^ 2 := by rw [← pow_add]
  rw [h4, h2]
  change (sub (-1)).comp (sub (-1)) = RingHom.id P
  rw [← sub_mul, neg_mul_neg, Matrix.mul_one, sub_one]

/-- The action of the whole group. -/
noncomputable def act : Gr →* (P →+* P) where
  toFun g := subHom g.1 * T ^ (Multiplicative.toAdd g.2).val
  map_one' := by
    change subHom 1 * T ^ (0 : ZMod 4).val = 1
    rw [map_one, ZMod.val_zero, pow_zero, mul_one]
  map_mul' g h := by
    have hT : T ^ (Multiplicative.toAdd (g.2 * h.2)).val
        = T ^ (Multiplicative.toAdd g.2).val * T ^ (Multiplicative.toAdd h.2).val := by
      rw [← pow_add, toAdd_mul, ZMod.val_add]
      conv_rhs => rw [← Nat.div_add_mod ((Multiplicative.toAdd g.2).val
        + (Multiplicative.toAdd h.2).val) 4, pow_add, pow_mul, T_four, one_pow, one_mul]
    have hc : Commute T (subHom h.1) := T_sub h.1
    have hc' := (hc.pow_left (Multiplicative.toAdd g.2).val).eq
    change subHom (g.1 * h.1) * T ^ (Multiplicative.toAdd (g.2 * h.2)).val = _
    rw [map_mul, hT, mul_assoc, ← mul_assoc (subHom h.1), ← hc']
    simp only [mul_assoc]

/-- Odd powers of `T` are antilinear. -/
def anti (g : Gr) : Bool := decide ((Multiplicative.toAdd g.2).val % 2 = 1)

theorem grading : IsGrading anti := by
  intro g h
  have : ∀ a b : ZMod 4, decide ((a + b).val % 2 = 1)
      = xor (decide (a.val % 2 = 1)) (decide (b.val % 2 = 1)) := by decide
  exact this _ _

lemma T_pow_C (k : ℕ) (c : ℂ) : (T ^ k : P →+* P) (C c) = C (if k % 2 = 1 then conj c else c) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    change T ((T ^ k : P →+* P) (C c)) = _
    rw [ih]
    have hT : ∀ z : ℂ, T (C z) = C (conj z) := fun z => by
      change sub eps (kap (C z)) = _
      rw [kap, map_C, sub_C]
    rw [hT]
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · have : (k + 1) % 2 = 1 := by omega
      simp [h, this]
    · have : (k + 1) % 2 = 0 := by omega
      simp [h, this]

lemma act_C (g : Gr) (c : ℂ) : act g (C c) = C (if anti g then conj c else c) := by
  change sub g.1.1 ((T ^ (Multiplicative.toAdd g.2).val : P →+* P) (C c)) = _
  rw [T_pow_C, sub_C]
  simp [anti]

/-! ### Degree -/

/-- Homogeneous polynomials of degree `n`. -/
abbrev V (n : ℕ) := homogeneousSubmodule (Fin 2) ℂ n

lemma sub_hom (M : Matrix (Fin 2) (Fin 2) ℂ) {n : ℕ} {p : P} (hp : p.IsHomogeneous n) :
    (sub M p).IsHomogeneous n := by
  have hf : ∀ i, ((fun i => ∑ j, C (M j i) * X j : Fin 2 → P) i).IsHomogeneous 1 := fun i =>
    IsHomogeneous.sum Finset.univ (fun j => C (M j i) * X j) 1
      fun j _ => isHomogeneous_C_mul_X (M j i) j
  generalize hF : (fun i => ∑ j, C (M j i) * X j : Fin 2 → P) = F at hf
  have h : (aeval F p : P).IsHomogeneous (1 * n) := IsHomogeneous.aeval hp F hf
  rw [one_mul] at h
  have e : sub M p = aeval F p := by rw [← hF]; rfl
  rw [e]
  exact h

lemma T_hom {n : ℕ} {p : P} (hp : p.IsHomogeneous n) : (T p).IsHomogeneous n :=
  sub_hom eps (hp.map _)

lemma T_pow_hom {n : ℕ} {p : P} (hp : p.IsHomogeneous n) (k : ℕ) :
    ((T ^ k : P →+* P) p).IsHomogeneous n := by
  induction k with
  | zero => rw [pow_zero]; exact hp
  | succ k ih =>
    rw [pow_succ', RingHom.mul_def, RingHom.comp_apply]
    exact T_hom ih

lemma act_eq (g : Gr) (p : P) :
    act g p = sub g.1.1 ((T ^ (Multiplicative.toAdd g.2).val : P →+* P) p) := rfl

lemma act_hom (g : Gr) {n : ℕ} {p : P} (hp : p.IsHomogeneous n) : (act g p).IsHomogeneous n := by
  rw [act_eq]
  exact sub_hom _ (T_pow_hom hp _)

lemma act_smul (g : Gr) (c : ℂ) (p : P) :
    act g (c • p) = (if anti g then conj c else c) • act g p := by
  rw [smul_eq_C_mul, map_mul, act_C, smul_eq_C_mul]

/-- **Spin `n/2`** with time reversal. -/
noncomputable def spin (n : ℕ) : Cor anti (V n) where
  op :=
    { toFun := fun g =>
        { toFun := fun p => ⟨act g p.1, act_hom g p.2⟩
          map_add' := fun p q => Subtype.ext (map_add (act g) p.1 q.1)
          map_smul' := fun r p => Subtype.ext (by
            change act g ((r : ℂ) • p.1) = (r : ℂ) • act g p.1
            rw [act_smul, Complex.conj_ofReal, ite_self]) }
      map_one' := LinearMap.ext fun p => Subtype.ext (by
        change act 1 p.1 = p.1
        rw [map_one]; rfl)
      map_mul' := fun g h => LinearMap.ext fun p => Subtype.ext (by
        change act (g * h) p.1 = act g (act h p.1)
        rw [map_mul]; rfl) }
  semilinear g c p := Subtype.ext (act_smul g c p.1)

lemma spin_op (n : ℕ) (g : Gr) (p : V n) : ((spin n).op g p).1 = act g p.1 := rfl

lemma sub_neg_one {n : ℕ} {p : P} (hp : p.IsHomogeneous n) : sub (-1) p = (-1 : ℂ) ^ n • p := by
  have hs : sub (-1) = (aeval ((-1 : ℂ) • (X : Fin 2 → P)) : P →ₐ[ℂ] P).toRingHom := by
    refine ringHom_ext (fun c => ?_) (fun i => ?_)
    · rw [sub_C]; exact (aeval_C _ c).symm
    · rw [sub_X]
      change _ = aeval ((-1 : ℂ) • (X : Fin 2 → P)) (X i)
      rw [aeval_X]
      fin_cases i <;> simp [Matrix.one_apply]
  rw [hs]
  refine (hp.aeval_smul (-1 : ℂ) (X : Fin 2 → P)).trans ?_
  rw [aeval_X_left]; rfl

/-- The element `T` of the group, and `T² = (-1)^n` on spin `n/2`. -/
def tr : Gr := (1, Multiplicative.ofAdd 1)

lemma act_tr (q : P) : act tr q = T q := by
  have h : act tr = T := by
    change subHom 1 * T ^ 1 = T
    rw [map_one, one_mul, pow_one]
  rw [h]

theorem T_sq (n : ℕ) (p : V n) : (spin n).op tr ((spin n).op tr p) = (-1 : ℂ) ^ n • p := by
  apply Subtype.ext
  rw [spin_op, spin_op, act_tr, act_tr]
  refine (RingHom.congr_fun T_T p.1).trans ?_
  exact sub_neg_one p.2

/-! ### Irreducible and pairwise inequivalent -/

/-- `x^(n-k) y^k`. -/
noncomputable def mono (n : ℕ) (k : Fin (n + 1)) : V n :=
  ⟨X 0 ^ (n - k) * X 1 ^ (k : ℕ), by
    have h := (isHomogeneous_X_pow (R := ℂ) (0 : Fin 2) (n - k)).mul
      (isHomogeneous_X_pow (R := ℂ) (1 : Fin 2) (k : ℕ))
    rwa [Nat.sub_add_cancel (by omega : (k : ℕ) ≤ n)] at h⟩

/-- The monomials span. -/
lemma mono_span (n : ℕ) (p : V n) : p ∈ Submodule.span ℂ (Set.range (mono n)) := by
  have h : p.1 ∈ (Submodule.span ℂ (Set.range (mono n))).map (V n).subtype := by
    rw [p.1.as_sum]
    refine Submodule.sum_mem _ fun d hd => ?_
    have hdeg : d 0 + d 1 = n := by
      have := IsHomogeneous.degree_eq_sum_deg_support p.2 hd
      rw [this, Finset.sum_subset (Finset.subset_univ d.support) (fun i _ hi => by
        simpa using hi), Fin.sum_univ_two]
    refine ⟨p.1.coeff d • mono n ⟨d 1, by omega⟩,
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩), ?_⟩
    change p.1.coeff d • (X 0 ^ (n - d 1) * X 1 ^ (d 1) : P) = monomial d (p.1.coeff d)
    rw [monomial_eq, smul_eq_C_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
      Fin.prod_univ_two, show n - d 1 = d 0 by omega]
  obtain ⟨q, hq, he⟩ := h
  rwa [← Subtype.ext he]

/-- A diagonal element with `n + 1` different eigenvalues. -/
noncomputable def zz (n : ℕ) : ℂ := Complex.exp (Real.pi * Complex.I / (n + 1))

lemma zz_conj (n : ℕ) : zz n * conj (zz n) = 1 := by
  rw [zz, ← Complex.exp_conj, ← Complex.exp_add]
  have : (Real.pi * Complex.I / (n + 1) : ℂ) + conj (Real.pi * Complex.I / (n + 1) : ℂ) = 0 := by
    simp [map_div₀]; ring
  rw [this, Complex.exp_zero]

/-- The eigenvalues `z^(n-k) z̄^k`. -/
noncomputable def ev (n : ℕ) (k : Fin (n + 1)) : ℂ := zz n ^ (n - k) * conj (zz n) ^ (k : ℕ)

lemma ev_inj (n : ℕ) : Function.Injective (ev n) := by
  have hz : zz n ≠ 0 := Complex.exp_ne_zero _
  have hz' : conj (zz n) = (zz n)⁻¹ := eq_inv_of_mul_eq_one_right (zz_conj n)
  have hp : IsPrimitiveRoot (zz n ^ 2) (n + 1) := by
    have h := Complex.isPrimitiveRoot_exp (n + 1) (by omega)
    have e : zz n ^ 2 = Complex.exp (2 * Real.pi * Complex.I / ((n + 1 : ℕ) : ℂ)) := by
      rw [zz, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rwa [e]
  have he : ∀ k, ev n k * (zz n ^ 2) ^ (k : ℕ) = zz n ^ n := by
    intro k
    rw [ev, hz', ← pow_mul, inv_pow]
    have : zz n ^ n = zz n ^ (n - k) * zz n ^ (k : ℕ) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [this, two_mul, pow_add]
    field_simp
  intro k l hkl
  have h1 := he k
  rw [hkl, ← he l] at h1
  have hne : ev n l ≠ 0 := by
    rw [ev]
    exact mul_ne_zero (pow_ne_zero _ hz) (pow_ne_zero _ (by rw [hz']; exact inv_ne_zero hz))
  exact Fin.ext (hp.pow_inj k.2 l.2 (mul_left_cancel₀ hne h1))

/-- An SU(2) matrix from its first column. -/
def mk (a b : ℂ) (h : a * conj a + b * conj b = 1) : SU2 :=
  ⟨!![a, -conj b; b, conj a], by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff']
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] <;>
        first | linear_combination h | ring
    · rw [Matrix.det_fin_two_of]; linear_combination h⟩

lemma act_su2 (g : SU2) (p : P) : act (g, 1) p = sub g.1 p := by
  have h : act (g, 1) = sub g.1 := by
    change subHom g * T ^ (0 : ZMod 4).val = _
    rw [ZMod.val_zero, pow_zero, mul_one]; rfl
  rw [h]

/-- The diagonal element acts on monomials by `ev`. -/
noncomputable def tor (n : ℕ) : Gr := (mk (zz n) 0 (by simp [zz_conj]), 1)

lemma tor_mono (n : ℕ) (k : Fin (n + 1)) : (spin n).op (tor n) (mono n k) = ev n k • mono n k := by
  apply Subtype.ext
  rw [spin_op, tor, act_su2]
  change sub _ (X 0 ^ (n - k) * X 1 ^ (k : ℕ)) = ev n k • (X 0 ^ (n - k) * X 1 ^ (k : ℕ) : P)
  rw [map_mul, map_pow, map_pow, sub_X, sub_X, smul_eq_C_mul, ev]
  simp [mk, Fin.sum_univ_two, mul_pow]
  ring

/-- An invariant subspace contains each weight component of its elements. -/
lemma extract {n : ℕ} (W : Submodule ℂ (V n)) (hW : ∀ v ∈ W, (spin n).op (tor n) v ∈ W)
    (s : Finset (Fin (n + 1))) : ∀ c : Fin (n + 1) → ℂ, ∑ k ∈ s, c k • mono n k ∈ W →
      ∀ k ∈ s, c k • mono n k ∈ W := by
  have hop : ∀ (c : ℂ) k, (spin n).op (tor n) (c • mono n k) = (c * ev n k) • mono n k := by
    intro c k
    have ha : anti (tor n) = false := rfl
    rw [(spin n).semilinear, ha, tor_mono, smul_smul]; rfl
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    intro c hc
    have h1 := W.sub_mem (hW _ hc) (W.smul_mem (ev n a) hc)
    rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.sum_insert has] at h1
    simp only [hop, smul_smul, mul_comm (ev n a), sub_self, zero_add] at h1
    have h2 : ∀ k ∈ s, c k • mono n k ∈ W := fun k hk => by
      have h3 := ih (fun k => c k * ev n k - c k * ev n a) 
        (by rw [Finset.sum_congr rfl fun k _ => sub_smul (c k * ev n k) (c k * ev n a) (mono n k)]
            exact h1) k hk
      have hne : ev n k - ev n a ≠ 0 := sub_ne_zero.mpr fun q => has (ev_inj n q ▸ hk)
      have h4 := W.smul_mem (ev n k - ev n a)⁻¹ h3
      rwa [smul_smul, show (ev n k - ev n a)⁻¹ * (c k * ev n k - c k * ev n a) = c k by
        field_simp] at h4
    rw [Finset.sum_insert has] at hc
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · simpa using W.sub_mem hc (W.sum_mem h2)
    · exact h2 k hk

lemma mono_ne (n : ℕ) (k : Fin (n + 1)) : mono n k ≠ 0 := fun h =>
  mul_ne_zero (pow_ne_zero _ (X_ne_zero 0)) (pow_ne_zero _ (X_ne_zero 1)) (congrArg Subtype.val h)

/-- The monomials are a basis, so `V n` has dimension `n + 1`. -/
lemma finrank_V (n : ℕ) : Module.finrank ℂ (V n) = n + 1 := by
  have hli : LinearIndependent ℂ (mono n) := Fintype.linearIndependent_iff.mpr fun g hg k =>
    (smul_eq_zero.mp ((Submodule.mem_bot ℂ).mp (extract ⊥ (fun v hv => by
      rw [(Submodule.mem_bot ℂ).mp hv, map_zero]; exact Submodule.zero_mem _) Finset.univ g
        ((Submodule.mem_bot ℂ).mpr hg) k (Finset.mem_univ k)))).resolve_right (mono_ne n k)
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hli fun p _ => mono_span n p), Fintype.card_fin]

/-- Different spins are inequivalent, also for an infinite list of channels. -/
theorem inequivalent {n m : ℕ} (h : n ≠ m) (f : V n →ₗ[ℂ] V m) : ¬ Function.Bijective f := by
  intro hb
  have := (LinearEquiv.ofBijective f hb).finrank_eq
  rw [finrank_V, finrank_V] at this
  omega

end Su2Corep
