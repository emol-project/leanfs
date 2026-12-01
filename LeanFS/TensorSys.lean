import LeanFS.TensorMany
import LeanFS.NinePath

/-!
# Reduced matrix elements of tensor operators in one shell (stage C4)

For multiplicity free couplings with `D = ℝ` (`Sys`), a one-electron tensor operator `t` of the channel `k` on the
shell `e` is `r_t` times the coupling `k ⊗ e → e` (Wigner–Eckart for one orbital). Its reduced matrix element between
CSFs of `n + 1` electrons, with the operator coupled to the ket by `S.coup k`, is a sum over the parents:
`r_t ∑_(parents z₀ r) ∑_(p, p') c · κ_L · a`, with `c` the cfp of `create` (`IsCfp`), `a` those of `split`
(`IsSplit₂`), and `κ_L` the recoupling number of `k, e, z₀` (`IsRecL`): Racah's formula in any convention, for any
group. It is `oneBodyT_any` with the three factors evaluated:
* `create_entry`, `lift_entry`, `lift_zero`, `split_entry` : the entries of the three matrices.
* `oneBodyT_inner` : the last two together; `oneBodyT_reduced` : **the reduced matrix element**.
-/

open TensorProduct exteriorPower Corep

namespace Corep

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} {X : C → Type*}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {W W' U U' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
variable [AddCommGroup U] [Module ℂ U] [AddCommGroup U'] [Module ℂ U']
variable {ω : Cor anti W} {ω' : Cor anti W'} {k : C}

/-- `liftT` acts on the first two factors: it commutes with maps of the third. -/
lemma liftT_lTensor (f : TOp τ k ω ω') (g : U →ₗ[ℂ] U') (y : X k ⊗[ℂ] (W ⊗[ℂ] U)) :
    g.lTensor W' (liftT f U y) = liftT f U' ((g.lTensor W).lTensor (X k) y) := by
  induction y using TensorProduct.inductionOn with
  | add y y' h h' => simp only [map_add, h, h']
  | tmul v x =>
    induction x using TensorProduct.inductionOn with
    | add x x' h h' => simp only [TensorProduct.tmul_add, map_add, h, h']
    | tmul w u => rfl

end Corep

namespace Sys

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} [DecidableEq C] {X : C → Type*}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {L : C → C → C → Type*} [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)]
variable [∀ x y, Fintype (Σ z, L x y z)] (S : Sys τ L)
variable {hg : IsGrading anti} {e k : C} {n : ℕ}
variable {R R' : C → Type*} [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]
variable [∀ x, Fintype (R' x)] [∀ x, DecidableEq (R' x)] [Fintype (Σ x, R' x)]
variable (D₀ : Decomp (extCor hg (τ e) n) τ R) (D : Decomp (extCor hg (τ e) (n + 1)) τ R')

/-- The parent convention `e ⊗ (n electrons)`, from `D₀` and the couplings `e ⊗ z₀ → x`. -/
noncomputable abbrev parK : Decomp ((τ e).tprod (extCor hg (τ e) n)) τ (fun x => Σ z₀, R z₀ × L e z₀ x) :=
  D₀.rtree S.distinct fun z₀ => S.coup e z₀

variable {S D₀ D}

/-- The cfp of `create`. -/
lemma create_entry {z z₀ : C} {p' : L e z₀ z} {c : Matrix (R' z) (R z₀) ℝ} (hc : S.IsCfp D₀ D z₀ z p' c)
    (t' : R' z) (r : R z₀) (u : X z) :
    (rmat (S.parK D₀) D ⟨create (X e) n, comm_create n⟩ z t' ⟨z₀, r, p'⟩).1 u = (c t' r : ℂ) • u := by
  change D.a z t' (create (X e) n ((D₀.b z₀ r).lTensor (X e) ((S.coup e z₀).b z p' u))) = _
  rw [hc.apply, (S.coup e z₀).orth, ite_eq_left rfl]

/-- The cfp of `split`, carried through the coupling of the operator. -/
lemma split_entry {z z' z₀ : C} {p : L e z₀ z'} {a : Matrix (R z₀) (R' z') ℝ}
    (ha : S.IsSplit₂ LinearMap.id D₀ D z₀ z' p a) (r : R z₀) (s : R' z') (q q' : L k z' z) (v : X z) :
    (rmat (D.rtree S.distinct fun x => S.coup k x) ((S.parK D₀).rtree S.distinct fun x => S.coup k x)
      ⟨(split (X e) n).lTensor (X k), comm_lTensor (τ k) (comm_split n)⟩ z ⟨z', ⟨z₀, r, p⟩, q'⟩ ⟨z', s, q⟩).1 v
      = (a r s : ℂ) • v := by
  obtain rfl := S.uniq q' q
  have h : (rmat D (S.parK D₀) ⟨split (X e) n, comm_split n⟩ z' ⟨z₀, r, p⟩ s).1 = (a r s : ℂ) • LinearMap.id :=
    LinearMap.ext fun w => ha r s w
  rw [oneBodyT_split, h, LinearMap.lTensor_smul, LinearMap.lTensor_id, LinearMap.smul_apply, LinearMap.id_apply,
    map_smul, (S.coup k z').orth, ite_eq_left rfl]

/-- `t ⊗ 1` between the parent trees: `r_t κ_L` for the same parent. -/
lemma lift_entry {t : TOp τ k (τ e) (τ e)} {rt : ℝ} {l : L k e e} (ht : t.1 = (rt : ℂ) • (S.coup k e).a e l)
    {z z' z₀ : C} {p : L e z₀ z'} {p' : L e z₀ z} {q : L k z' z} {κ : ℝ} (hκ : S.IsRecL l p' p q κ) (r : R z₀)
    (v : X z) :
    (rmat ((S.parK D₀).rtree S.distinct fun x => S.coup k x) (S.parK D₀) (liftTH t (extCor hg (τ e) n)) z
      ⟨z₀, r, p'⟩ ⟨z', ⟨z₀, r, p⟩, q⟩).1 v = ((rt * κ : ℝ) : ℂ) • v := by
  change (S.coup e z₀).a z p' ((D₀.a z₀ r).lTensor (X e) (liftT t _ ((((D₀.b z₀ r).lTensor (X e)) ∘ₗ
    (S.coup e z₀).b z' p).lTensor (X k) ((S.coup k z').b z q v)))) = _
  rw [liftT_lTensor, ← LinearMap.lTensor_comp_apply, ← LinearMap.comp_assoc, ← LinearMap.lTensor_comp,
    Decomp.ab_same, LinearMap.lTensor_id, LinearMap.id_comp, liftT, LinearMap.comp_apply, ht,
    LinearMap.rTensor_smul, LinearMap.smul_apply, map_smul, LinearEquiv.coe_coe, hκ.map, (S.coup k z').orth,
    ite_eq_left rfl, smul_smul, Complex.ofReal_mul]

lemma lift_zero (t : TOp τ k (τ e) (τ e)) {z z' z₀ z₁ : C} (p : L e z₀ z') (p' : L e z₁ z) (q : L k z' z)
    (r : R z₀) (r' : R z₁) (h : (⟨z₁, r'⟩ : Σ x, R x) ≠ ⟨z₀, r⟩) (v : X z) :
    (rmat ((S.parK D₀).rtree S.distinct fun x => S.coup k x) (S.parK D₀) (liftTH t (extCor hg (τ e) n)) z
      ⟨z₁, r', p'⟩ ⟨z', ⟨z₀, r, p⟩, q⟩).1 v = 0 := by
  change (S.coup e z₁).a z p' ((D₀.a z₁ r').lTensor (X e) (liftT t _ ((((D₀.b z₀ r).lTensor (X e)) ∘ₗ
    (S.coup e z₀).b z' p).lTensor (X k) ((S.coup k z').b z q v)))) = 0
  have h0 : D₀.a z₁ r' ∘ₗ D₀.b z₀ r = 0 := D₀.ab_zero S.distinct h
  rw [liftT_lTensor, ← LinearMap.lTensor_comp_apply, ← LinearMap.comp_assoc, ← LinearMap.lTensor_comp, h0]
  simp

/-- The operator and the cfp of `split` together, for one parent `(z₀, r)` of the bra. -/
lemma oneBodyT_inner {t : TOp τ k (τ e) (τ e)} {rt : ℝ} {l : L k e e} (ht : t.1 = (rt : ℂ) • (S.coup k e).a e l)
    {z z' z₀ : C} {q : L k z' z} {p' : L e z₀ z} {κ : L e z₀ z' → ℝ} (hκ : ∀ p, S.IsRecL l p' p q (κ p))
    {a : L e z₀ z' → Matrix (R z₀) (R' z') ℝ} (ha : ∀ p, S.IsSplit₂ LinearMap.id D₀ D z₀ z' p (a p))
    (r : R z₀) (s : R' z') (v : X z) :
    ((rmat ((S.parK D₀).rtree S.distinct fun x => S.coup k x) (S.parK D₀) (liftTH t (extCor hg (τ e) n)) z *
      rmat (D.rtree S.distinct fun x => S.coup k x) ((S.parK D₀).rtree S.distinct fun x => S.coup k x)
        ⟨(split (X e) n).lTensor (X k), comm_lTensor (τ k) (comm_split n)⟩ z) ⟨z₀, r, p'⟩ ⟨z', s, q⟩).1 v
      = ((∑ p, rt * κ p * a p r s : ℝ) : ℂ) • v := by
  rw [endo_mul_apply, sum_lab, sum_channel z']
  · dsimp only
    rw [sum_lab, Finset.sum_eq_single ⟨z₀, r⟩]
    · dsimp only
      rw [Complex.ofReal_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_eq_single q (fun b _ hb => absurd (S.uniq b q) hb) (by simp), split_entry (ha p),
        map_smul, lift_entry ht (hκ p), smul_smul]
      congr 1
      push_cast
      ring
    · intro i _ hi
      exact Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q' _ => by
        rw [lift_zero t _ _ _ _ _ (Ne.symm hi)]
    · simp
  · rintro ⟨x, i⟩ hx
    exact Finset.sum_eq_zero fun q' _ => by
      rw [rmat_lTensor_zero S.distinct D (S.parK D₀) (fun x => S.coup k x) ⟨split (X e) n, comm_split n⟩ z
        (Ne.symm hx)]
      simp only [ZeroMemClass.coe_zero, LinearMap.zero_apply, map_zero]

/-- **The reduced matrix element of a one-electron tensor operator in one shell**, in any convention: for
`t = r_t · (k ⊗ e → e)`, between the ket `(z', s)` coupled with the operator to `z` and the bra `(z, t')`,
`r_t ∑_(parents (z₀, r)) ∑_(p', p) c_{p'}(t', r) κ_L(p', p) a_p(r, s)`. -/
theorem oneBodyT_reduced {t : TOp τ k (τ e) (τ e)} {rt : ℝ} {l : L k e e} (ht : t.1 = (rt : ℂ) • (S.coup k e).a e l)
    {z z' : C} (q : L k z' z) {c : ∀ z₀, L e z₀ z → Matrix (R' z) (R z₀) ℝ}
    (hc : ∀ z₀ p', S.IsCfp D₀ D z₀ z p' (c z₀ p')) {κ : ∀ z₀, L e z₀ z → L e z₀ z' → ℝ}
    (hκ : ∀ z₀ p' p, S.IsRecL l p' p q (κ z₀ p' p)) {a : ∀ z₀, L e z₀ z' → Matrix (R z₀) (R' z') ℝ}
    (ha : ∀ z₀ p, S.IsSplit₂ LinearMap.id D₀ D z₀ z' p (a z₀ p)) (t' : R' z) (s : R' z') (v : X z) :
    (rmat (D.rtree S.distinct fun x => S.coup k x) D (oneBodyTH hg n t) z t' ⟨z', s, q⟩).1 v
      = ((rt * ∑ i : Σ x, R x, ∑ p' : L e i.1 z, ∑ p : L e i.1 z',
          c i.1 p' t' i.2 * κ i.1 p' p * a i.1 p i.2 s : ℝ) : ℂ) • v := by
  rw [oneBodyT_any S.distinct t D D (fun x => S.coup k x) (S.parK D₀) z, endo_mul_apply, sum_lab]
  simp only [oneBodyT_inner ht (hκ _ _) (ha _), create_entry (hc _ _), smul_smul, ← Finset.sum_smul]
  congr 1
  push_cast
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p' _ => Finset.sum_congr rfl fun p _ => by ring

end Sys
