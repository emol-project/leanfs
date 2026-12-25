import LeanFS.TabSysSpin
import LeanFS.TabSysTime

/-!
# Products with spin for systems with multiplicity; `T² = ±1` channel by channel (relativistic stage, step 3)

`Sys.outer` makes the product of two multiplicity-free systems one, when `T²` is **one** number `c` on all channels of
the first family (`distinct_outer`). A double group has channels with `T² = 1` (the vector irreps) and with `T² = -1`
(the spinor irreps), and `I`, `Ih` and the double groups have multiplicity. Here:
* `Corep.tsq_eq_of_lin` : **two channels whose linear parts are isomorphic have the same `T²`** when `T² = ±1` on
  each: from `T' L = λ L T` (Schur on the linear elements) `|λ|² c = c'`, and `|λ|² > 0`;
* `Corep.distinct_outer_pm` : the outer products of distinct channels are distinct, with `T² = ±1` channel by
  channel on the first family;
* **`MSys.outer`** : the product of two systems with multiplicity and `D = ℝ` is one (the couplings the products,
  the copy labels the pairs);
* `TabSys.Irr.irrLin`, `TabSys.TIrr.irrLin` : the irreps of the tables are irreducible on the linear elements;
  `TabSys.TIrr.tsq_pm` : **`T² = ±1` on every channel of a table with time-reversal matrices** (`A Ā` commutes with
  the group, so it is a number by Schur, and `(A Ā)² = 1`);
* **`TabSys.MTable.sysSpin`** (`I`, `Ih`) and **`TabSys.TMTable.sysSpin`** (the 13 double groups): the tables with
  spin, `G × SU(2)` and `G* × SU(2)`, as an `MSys`.
-/

open ComplexConjugate TensorProduct

namespace Corep

section Lin

variable {G₀ : Type*} [Group G₀] {E E' : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup E'] [Module ℂ E']
variable {ρ : Cor (antiT (G₀ := G₀)) E} {ρ' : Cor (antiT (G₀ := G₀)) E'}

/-- **Isomorphic linear parts give the same `T² = ±1`.** -/
theorem tsq_eq_of_lin [FiniteDimensional ℂ E] (h : IrrLin ρ) {c c' : ℂ}
    (hc : ∀ v, ρ.op trT (ρ.op trT v) = c • v) (hc' : ∀ v, ρ'.op trT (ρ'.op trT v) = c' • v)
    (hcr : c = 1 ∨ c = -1) (hcr' : c' = 1 ∨ c' = -1)
    (L : E →ₗ[ℂ] E') (hL : ∀ g v, L (ρ.op (g, 1) v) = ρ'.op (g, 1) (L v)) (hb : Function.Bijective L) : c = c' := by
  have := h.1
  let e := LinearEquiv.ofBijective L hb
  let N : Module.End ℂ E :=
    { toFun := fun v => e.symm (ρ'.op trT (L (ρ.op trT⁻¹ v)))
      map_add' := fun u v => by simp only [map_add]
      map_smul' := fun a v => by
        rw [trT_inv_smul, map_smul, trT_smul, Complex.conj_conj]; exact map_smul e.symm a _ }
  have hN : ∀ g v, N (ρ.op (g, 1) v) = ρ.op (g, 1) (N v) := by
    intro g v
    change e.symm (ρ'.op trT (L (ρ.op trT⁻¹ (ρ.op (g, 1) v)))) = ρ.op (g, 1) (e.symm (ρ'.op trT (L (ρ.op trT⁻¹ v))))
    have hcomm : (trT⁻¹ : G₀ × Multiplicative (ZMod 4)) * (g, 1) = (g, 1) * trT⁻¹ :=
      Prod.ext (by simp [trT]) (by simp [trT])
    have h1 : ρ.op trT⁻¹ (ρ.op (g, 1) v) = ρ.op (g, 1) (ρ.op trT⁻¹ v) := by
      rw [← mul_apply_eq_comp, ← map_mul, hcomm, map_mul, mul_apply_eq_comp]
    have h2 : ∀ u, ρ'.op trT (ρ'.op (g, 1) u) = ρ'.op (g, 1) (ρ'.op trT u) := fun u => by
      rw [← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul, trT_comm]
    have h3 : ∀ u, e.symm (ρ'.op (g, 1) u) = ρ.op (g, 1) (e.symm u) := fun u =>
      e.injective (by rw [LinearEquiv.apply_symm_apply]; exact (by
        change ρ'.op (g, 1) u = L (ρ.op (g, 1) (e.symm u))
        rw [hL]; congr 1; exact (e.apply_symm_apply u).symm))
    rw [h1, hL, h2, h3]
  obtain ⟨lam, hlam⟩ := h.scalar N hN
  have hTL : ∀ u, ρ'.op trT (L u) = lam • L (ρ.op trT u) := by
    intro u
    have := hlam (ρ.op trT u)
    change e.symm (ρ'.op trT (L (ρ.op trT⁻¹ (ρ.op trT u)))) = _ at this
    rw [op_inv_trT] at this
    have := congrArg e this
    rw [LinearEquiv.apply_symm_apply, map_smul] at this
    exact this
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : E)
  have hLu : L u₀ ≠ 0 := fun h0 => hu₀ (hb.1 (h0.trans (map_zero L).symm))
  have habs : conj lam * lam * c = c' := by
    have e1 := hTL (ρ.op trT u₀)
    rw [hc] at e1
    have e2 : ρ'.op trT (ρ'.op trT (L u₀)) = c' • L u₀ := hc' _
    rw [hTL, trT_smul, e1, map_smul, smul_smul, smul_smul] at e2
    have : (conj lam * lam * c - c') • L u₀ = 0 := by rw [sub_smul, e2, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hLu)
  have hn : conj lam * lam = (Complex.normSq lam : ℂ) := by rw [mul_comm, Complex.mul_conj]
  rw [hn] at habs
  have h0 := Complex.normSq_nonneg lam
  rcases hcr with rfl | rfl <;> rcases hcr' with rfl | rfl
  · rfl
  · exfalso
    have := congrArg Complex.re habs
    simp at this
    linarith
  · exfalso
    have := congrArg Complex.re habs
    simp at this
    linarith
  · rfl

end Lin

section Distinct

variable {G₀ H₀ : Type*} [Group G₀] [Group H₀]
variable {C C' : Type*} {X : C → Type*} [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)]
  [∀ x, FiniteDimensional ℂ (X x)] {Y : C' → Type*} [∀ s, AddCommGroup (Y s)] [∀ s, Module ℂ (Y s)]
  [∀ s, FiniteDimensional ℂ (Y s)]

/-- **The outer products of distinct channels are distinct** when `T² = ±1` on each channel of the first family
(the vector and the spinor irreps of a double group) and `T²` is a nonzero number on each channel of the second. -/
theorem distinct_outer_pm (τ : ∀ x, Cor (antiT (G₀ := G₀)) (X x)) (σ : ∀ s, Cor (antiT (G₀ := H₀)) (Y s))
    (hτ : Distinct τ) (hσ : Distinct σ) (hτl : ∀ x, IrrLin (τ x)) (hσl : ∀ s, IrrLin (σ s))
    (c : C → ℂ) (hc : ∀ x, c x = 1 ∨ c x = -1) (hcτ : ∀ x v, (τ x).op trT ((τ x).op trT v) = c x • v)
    (ε : C' → ℂ) (hε0 : ∀ s, ε s ≠ 0) (hεσ : ∀ s w, (σ s).op trT ((σ s).op trT w) = ε s • w) :
    Distinct (fun p : C × C' => (τ p.1).outer (σ p.2)) := by
  refine ⟨fun p => irreducible_outer (hτl p.1) (hσl p.2), fun p q hpq f hf hb => hpq ?_⟩
  have := nontrivial_outer (hτl p.1) (hσl p.2)
  have hne : f ≠ 0 := by
    obtain ⟨x, hx⟩ := exists_ne (0 : X p.1 ⊗[ℂ] Y p.2)
    intro h0
    exact hx (hb.1 (by rw [h0, LinearMap.zero_apply, map_zero]))
  have hc0 : ∀ x, c x ≠ 0 := fun x => by rcases hc x with h | h <;> rw [h] <;> norm_num
  have h1 : p.1 = q.1 := by
    by_contra hne1
    obtain ⟨L, hL0, hL⟩ := slice_left (fun g x => hf (inl g) x) hne
    have hbL := (hτl p.1).bij (hτl q.1) L hL hL0
    have hcq : c p.1 = c q.1 := tsq_eq_of_lin (hτl p.1) (hcτ p.1) (hcτ q.1) (hc p.1) (hc q.1) L hL hbL
    obtain ⟨M, hM, hMb⟩ := cor_of_lin (hτl p.1) (c p.1) (hcτ p.1) (hcq ▸ hcτ q.1) (hc0 p.1) L hL hbL
    exact hτ.2 _ _ hne1 M hM hMb
  have hε : ε p.2 = ε q.2 := by
    obtain ⟨x, hx⟩ := exists_ne (0 : X p.1 ⊗[ℂ] Y p.2)
    have hfx : f x ≠ 0 := fun h0 => hx (hb.1 (h0.trans (map_zero f).symm))
    have e := hf trP ((τ p.1).outer (σ p.2) |>.op trP x)
    rw [hf trP x, outer_tr_sq (τ p.1) (σ p.2) (c p.1) (ε p.2) (hcτ p.1) (hεσ p.2),
      outer_tr_sq (τ q.1) (σ q.2) (c q.1) (ε q.2) (hcτ q.1) (hεσ q.2), map_smul] at e
    have hcq : c q.1 = c p.1 := by rw [h1]
    rw [hcq] at e
    have : (c p.1 * ε p.2 - c p.1 * ε q.2) • f x = 0 := by rw [sub_smul, e, sub_self]
    have h0 := (smul_eq_zero.mp this).resolve_right hfx
    rw [← mul_sub] at h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (hc0 p.1))
  have h2 : p.2 = q.2 := by
    by_contra hne2
    obtain ⟨L, hL0, hL⟩ := slice_right (fun h x => hf (inr h) x) hne
    obtain ⟨M, hM, hMb⟩ := cor_of_lin (hσl p.2) (ε p.2) (hεσ p.2) (hε ▸ hεσ q.2) (hε0 p.2) L hL
      ((hσl p.2).bij (hσl q.2) L hL hL0)
    exact hσ.2 _ _ hne2 M hM hMb
  exact Prod.ext h1 h2

end Distinct

end Corep

/-! ### Products of systems with multiplicity -/

namespace MSys

open Corep

variable {G₀ H₀ : Type*} [Group G₀] [Group H₀]
variable {C C' : Type*} [DecidableEq C] [DecidableEq C']
variable {X : C → Type*} [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)]
  {Y : C' → Type*} [∀ s, AddCommGroup (Y s)] [∀ s, Module ℂ (Y s)]
  {τ : ∀ x, Cor (antiT (G₀ := G₀)) (X x)} {σ : ∀ s, Cor (antiT (G₀ := H₀)) (Y s)}
variable {L : C → C → C → Type*} [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)]
  [∀ x y, Fintype (Σ z, L x y z)]
  {L' : C' → C' → C' → Type*} [∀ x y z, Fintype (L' x y z)] [∀ x y z, DecidableEq (L' x y z)]
  [∀ x y, Fintype (Σ z, L' x y z)]

/-- **The product of two systems with multiplicity and `D = ℝ`** is again one, when the channels are irreducible
already on the linear elements, `T² = ±1` on each channel of the first family and `T²` is a nonzero number on each
channel of the second. The copy labels of the product are the pairs of copy labels. -/
noncomputable def outer (hX : ∀ x, FiniteDimensional ℂ (X x)) (hY : ∀ s, FiniteDimensional ℂ (Y s))
    (S : MSys τ L) (S' : MSys σ L') (hτl : ∀ x, IrrLin (τ x)) (hσl : ∀ s, IrrLin (σ s))
    (c : C → ℂ) (hc : ∀ x, c x = 1 ∨ c x = -1) (hcτ : ∀ x v, (τ x).op trT ((τ x).op trT v) = c x • v)
    (ε : C' → ℂ) (hε0 : ∀ s, ε s ≠ 0) (hεσ : ∀ s w, (σ s).op trT ((σ s).op trT w) = ε s • w) :
    MSys (fun p : C × C' => (τ p.1).outer (σ p.2)) (fun x y => PL (L x.1 y.1) (L' x.2 y.2)) where
  distinct := distinct_outer_pm τ σ S.distinct S'.distinct hτl hσl c hc hcτ ε hε0 hεσ
  real {x} f hf := by
    have := hX x.1
    have := hY x.2
    exact endo_real_outer (hτl x.1) (hσl x.2) hf
  coup x y := ((S.coup x.1 y.1).outer (S'.coup x.2 y.2)).pull
    (tensorTensorTensorComm ℂ (X x.1) (Y x.2) (X y.1) (Y y.2)) (comm_mid (τ x.1) (σ x.2) (τ y.1) (σ y.2))

end MSys

/-! ### The tables with spin -/

namespace TabSys

open Corep Su2Corep Matrix

namespace Irr

variable (T : Irr)

/-- **Irreducible on the linear elements** (Burnside). -/
theorem irrLin (x : Fin T.n) : IrrLin (T.τ x) :=
  ⟨(T.irr x).1, fun p hp => T.stable_bot_top x p fun g w hw => by rw [← T.τ_lin x g w]; exact hp g w hw⟩

/-- `T² = 1`. -/
theorem Tsq (x : Fin T.n) (v : Fin (T.d x) → ℂ) : (T.τ x).op trT ((T.τ x).op trT v) = (1 : ℂ) • v := by
  change (T.τ x).op (1, Multiplicative.ofAdd 1) ((T.τ x).op (1, Multiplicative.ofAdd 1) v) = _
  rw [T.τ_T, T.τ_T, star_star, one_smul]

end Irr

namespace TIrr

variable (T : TIrr)

/-- **Irreducible on the linear elements** (Burnside). -/
theorem irrLin (x : Fin T.n) : IrrLin (T.τ x) :=
  ⟨(T.irr x).1, fun p hp => T.stable_bot_top x p fun g w hw => by rw [← T.τ_lin x g w]; exact hp g w hw⟩

/-- `A Ā` commutes with the group. -/
lemma tsq_comm (x : Fin T.n) (g : T.G) :
    (T.A x * (T.A x).map conj) * T.r x g = T.r x g * (T.A x * (T.A x).map conj) := by
  have h1 : (T.A x).map conj * T.r x g = (T.r x g).map conj * (T.A x).map conj := by
    have := congrArg (fun M => M.map conj) (T.r_tcomm x g)
    simp only [Matrix.map_mul, Matrix.map_map] at this
    have hc : (fun z : ℂ => conj (conj z)) = id := funext fun z => Complex.conj_conj z
    rw [show ((fun z : ℂ => conj z) ∘ (fun z : ℂ => conj z)) = id from hc, Matrix.map_id] at this
    exact this
  rw [Matrix.mul_assoc, h1, ← Matrix.mul_assoc, T.r_tcomm, Matrix.mul_assoc]

/-- **`T² = ±1` on every channel**: `A Ā` is a number by Schur, and `(A Ā)² = 1`. -/
theorem tsq_pm (x : Fin T.n) : ∃ c : ℂ, (c = 1 ∨ c = -1) ∧
    ∀ v : Fin (T.d x) → ℂ, (T.τ x).op trT ((T.τ x).op trT v) = c • v := by
  obtain ⟨c, hc⟩ := T.scalar_of_comm (f := Matrix.mulVecLin (T.A x * (T.A x).map conj)) fun g v => by
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, T.tsq_comm]
  have hT : ∀ v : Fin (T.d x) → ℂ, (T.τ x).op trT ((T.τ x).op trT v) = (T.A x * (T.A x).map conj) *ᵥ v :=
    fun v => by
      change (T.τ x).op (1, Multiplicative.ofAdd 1) ((T.τ x).op (1, Multiplicative.ofAdd 1) v) = _
      rw [T.τ_T, T.τ_T]
      exact T.Θ_Θ x v
  refine ⟨c, ?_, fun v => (hT v).trans (hc v)⟩
  have i0 : Fin (T.d x) := ⟨0, T.d_pos x⟩
  have e := congrArg (fun M => M *ᵥ (Pi.single i0 (1 : ℂ))) (T.tsq x)
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec] at e
  have h1 := hc (Pi.single i0 1)
  simp only [Matrix.mulVecLin_apply] at h1
  rw [h1, Matrix.mulVec_smul, h1, smul_smul] at e
  have h2 := congrFun e i0
  simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at h2
  exact mul_self_eq_one_iff.mp h2

end TIrr

namespace MTable

variable (T : MTable)

/-- **A table with multiplicity times spin is a system of couplings with multiplicity**: `G × SU(2)`, channels
`(x, 2S)`, the copies the pairs of the copies of the table and of SU(2) (`I`, `Ih`). -/
noncomputable def sysSpin : MSys (fun p : Fin T.n × ℕ => (T.τ p.1).outer (spinS p.2))
    (fun x y => PL (T.L x.1 y.1) (Lab x.2 y.2)) :=
  T.msys.outer (fun _ => inferInstance) sysS.fin sysS.toM T.toIrr.irrLin irrLin_spinS (fun _ => 1)
    (fun _ => Or.inl rfl) T.toIrr.Tsq (fun n => (-1 : ℂ) ^ n) (fun n => pow_ne_zero _ (by norm_num)) Tsq_spinS

end MTable

namespace TMTable

variable (T : TMTable)

/-- `T²` on the channel `x`, `±1`. -/
noncomputable def tsqC (x : Fin T.n) : ℂ := Classical.choose (T.tsq_pm x)

/-- **A table with time-reversal matrices times spin is a system of couplings with multiplicity**: `G* × SU(2)`,
channels `(x, 2S)` (the 13 double groups of `TabSysTime`). -/
noncomputable def sysSpin : MSys (fun p : Fin T.n × ℕ => (T.τ p.1).outer (spinS p.2))
    (fun x y => PL (T.L x.1 y.1) (Lab x.2 y.2)) :=
  T.msys.outer (fun _ => inferInstance) sysS.fin sysS.toM T.toTIrr.irrLin irrLin_spinS T.tsqC
    (fun x => (Classical.choose_spec (T.tsq_pm x)).1) (fun x => (Classical.choose_spec (T.tsq_pm x)).2)
    (fun n => (-1 : ℂ) ^ n) (fun n => pow_ne_zero _ (by norm_num)) Tsq_spinS

end TMTable

end TabSys
