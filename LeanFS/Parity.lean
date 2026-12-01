import LeanFS.Transfer

/-!
# Parity

* `Sys.par` : for any couplings `S`, channels with parity, for the group with inversion. Parities add.
* `par_unit₀`, `par_unit₁`, `par_nuPos`, `par_closed` : the assumptions of the previous theorems hold again. A closed
  shell is the trivial channel if its parity is even or the number of its orbitals is even.
* `nk` : the orbitals `nκ`. `orthonormal_nk`, `nk_normalized`, `csf_nk` : orthonormal conventions, fractional
  parentage of
  holes, and orthonormal CSFs of two shells `nκ`, `n'κ'`, with parity and time reversal.
-/

open TensorProduct exteriorPower Corep

namespace Corep

/-- The sign of a parity. -/
def sg (a : ZMod 2) : ℝ := if a = 0 then 1 else -1

@[simp] lemma sg_zero : sg 0 = 1 := ite_eq_left rfl
lemma sg_one : sg 1 = -1 := ite_eq_right (by decide)
lemma sg_sq (a : ZMod 2) : sg a * sg a = 1 := by unfold sg; split_ifs <;> norm_num
lemma two_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide
lemma sg_add (a b : ZMod 2) : sg (a + b) = sg a * sg b := by
  rcases two_cases a with rfl | rfl <;> rcases two_cases b with rfl | rfl
  · rw [add_zero, sg_zero, one_mul]
  · rw [zero_add, sg_zero, one_mul]
  · rw [add_zero, sg_zero, mul_one]
  · rw [show (1 + 1 : ZMod 2) = 0 by decide, sg_zero, sg_one]; norm_num

variable {G : Type*} [Group G] {anti : G → Bool}
variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

/-- The group with the inversion. -/
abbrev Inv₂ (G : Type*) := G × Multiplicative (ZMod 2)

/-- The antilinear elements. -/
def antiP (anti : G → Bool) (g : Inv₂ G) : Bool := anti g.1

lemma gradingP (hg : IsGrading anti) : IsGrading (antiP anti) := fun g h => hg g.1 h.1

/-- **A corepresentation with parity.** -/
def par (π : ZMod 2) (ρ : Cor anti E) : Cor (antiP anti) E where
  op :=
    { toFun := fun g => sg (π * g.2.toAdd) • ρ.op g.1
      map_one' := by
        change sg (π * 0) • ρ.op 1 = 1
        rw [mul_zero, sg_zero, one_smul, map_one]
      map_mul' := fun g h => by
        change sg (π * (g.2.toAdd + h.2.toAdd)) • ρ.op (g.1 * h.1) = _
        rw [mul_add, sg_add, map_mul, smul_mul_smul_comm] }
  semilinear g c v := by
    change sg _ • ρ.op g.1 (c • v) = _ • sg _ • ρ.op g.1 v
    rw [ρ.semilinear, smul_comm]; rfl

lemma par_op (π : ZMod 2) (ρ : Cor anti E) (g : Inv₂ G) (v : E) :
    (par π ρ).op g v = ((sg (π * g.2.toAdd) : ℝ) : ℂ) • ρ.op g.1 v := rfl

lemma par_rot (π : ZMod 2) (ρ : Cor anti E) (g : G) (v : E) : (par π ρ).op (g, 1) v = ρ.op g v := by
  rw [par_op]; change ((sg (π * 0) : ℝ) : ℂ) • _ = _
  rw [mul_zero, sg_zero, Complex.ofReal_one, one_smul]

lemma par_inv (π : ZMod 2) (ρ : Cor anti E) (v : E) :
    (par π ρ).op (1, Multiplicative.ofAdd 1) v = ((sg π : ℝ) : ℂ) • v := by
  rw [par_op]; change ((sg (π * 1) : ℝ) : ℂ) • ρ.op 1 v = _
  rw [mul_one, map_one]; rfl

variable {ρ : Cor anti E} {σ : Cor anti F} {f : E →ₗ[ℂ] F}

lemma Comm.par (hf : Comm ρ σ f) {π π' : ZMod 2} (h : π = π') : Comm (par π ρ) (par π' σ) f := fun g v => by
  subst h; rw [par_op, par_op, map_smul, hf]

lemma Comm.unpar {π π' : ZMod 2} (hf : Comm (Corep.par π ρ) (Corep.par π' σ) f) : Comm ρ σ f := fun g v => by
  have := hf (g, 1) v
  rwa [par_rot, par_rot] at this

lemma Comm.par_ne {π π' : ZMod 2} (h : π ≠ π') (hf : Comm (Corep.par π ρ) (Corep.par π' σ) f) : f = 0 :=
  LinearMap.ext fun v => by
    have e := hf (1, Multiplicative.ofAdd 1) v
    rw [par_inv, par_inv, map_smul, ← sub_eq_zero, ← sub_smul] at e
    refine (smul_eq_zero.mp e).resolve_left ?_
    rcases two_cases π with rfl | rfl <;> rcases two_cases π' with rfl | rfl <;>
      first | exact absurd rfl h | (rw [sg_zero, sg_one]; norm_num)

lemma par_tprod (π π' : ZMod 2) (ρ : Cor anti E) (σ : Cor anti F) (g : Inv₂ G) (t : E ⊗[ℂ] F) :
    ((par π ρ).tprod (par π' σ)).op g t = (par (π + π') (ρ.tprod σ)).op g t := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul u v =>
    rw [tprod_tmul, par_op, par_op, par_op, tprod_tmul, TensorProduct.smul_tmul_smul, add_mul, sg_add,
      Complex.ofReal_mul]

lemma par_irreducible (π : ZMod 2) (h : Irreducible ρ) : Irreducible (par π ρ) :=
  ⟨h.1, fun p hp => h.2 p fun g v hv => by simpa only [par_rot] using hp (g, 1) v hv⟩

/-- `n` electrons with parity. -/
lemma par_ext (hg : IsGrading anti) (π : ZMod 2) (ρ : Cor anti E) (n : ℕ) (g : Inv₂ G) (x : ⋀[ℂ]^n E) :
    (extCor (gradingP hg) (par π ρ) n).op g x = ((sg (π * g.2.toAdd) ^ n : ℝ) : ℂ) • (extCor hg ρ n).op g.1 x := by
  refine det_induction (P := fun x => (extCor (gradingP hg) (par π ρ) n).op g x
    = ((sg (π * g.2.toAdd) ^ n : ℝ) : ℂ) • (extCor hg ρ n).op g.1 x) (fun a => ?_)
    (fun x y hx hy => by rw [map_add, map_add, hx, hy, smul_add])
    (fun c x hx => by rw [op_cj, op_cj, hx, smul_comm]; rfl) x
  rw [ext_det, ext_det]
  have e := (ιMulti ℂ n).map_smul_univ (fun _ => ((sg (π * g.2.toAdd) : ℝ) : ℂ)) fun i => ρ.op g.1 (a i)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e
  rw [Complex.ofReal_pow, ← e]
  rfl

end Corep

namespace Sys

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} [DecidableEq C] {X : C → Type*}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {L : C → C → C → Type*} [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)]
variable [∀ x y, Fintype (Σ z, L x y z)] (S : Sys τ L)

/-- The channels with parity. -/
def parτ (τ : ∀ x, Cor anti (X x)) (x : C × ZMod 2) : Cor (antiP anti) (X x.1) := par x.2 (τ x.1)

/-- Labels: the parities add. -/
abbrev LP (L : C → C → C → Type*) (x y z : C × ZMod 2) := {_l : L x.1 y.1 z.1 // z.2 = x.2 + y.2}

/-- The same labels. -/
def lpEquiv (L : C → C → C → Type*) (x y : C × ZMod 2) : (Σ z, L x.1 y.1 z) ≃ Σ z : C × ZMod 2, LP L x y z where
  toFun i := ⟨(i.1, x.2 + y.2), i.2, rfl⟩
  invFun j := ⟨j.1.1, j.2.1⟩
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨z, π⟩, l, h⟩; obtain rfl : π = x.2 + y.2 := h; rfl

instance (x y : C × ZMod 2) : Fintype (Σ z : C × ZMod 2, LP L x y z) := Fintype.ofEquiv _ (lpEquiv L x y)

/-- The couplings with parity. -/
noncomputable def parCoup (x y : C × ZMod 2) :
    Decomp (X := fun z : C × ZMod 2 => X z.1) ((parτ τ x).tprod (parτ τ y)) (parτ τ) (LP L x y) where
  a z l := (S.coup x.1 y.1).a z.1 l.1
  b z l := (S.coup x.1 y.1).b z.1 l.1
  ha z l g t := by
    change (S.coup x.1 y.1).a z.1 l.1 (((par x.2 _).tprod (par y.2 _)).op g t) = _
    rw [par_tprod]
    exact Comm.par ((S.coup x.1 y.1).ha z.1 l.1) l.2.symm g t
  hb z l g v := by
    change _ = ((par x.2 _).tprod (par y.2 _)).op g _
    rw [par_tprod]
    exact Comm.par ((S.coup x.1 y.1).hb z.1 l.1) l.2 g v
  complete w := by
    rw [← (lpEquiv L x y).sum_comp]
    exact (S.coup x.1 y.1).complete w
  orth z l l' v := by
    refine ((S.coup x.1 y.1).orth z.1 l.1 l'.1 v).trans ?_
    by_cases h : l = l'
    · rw [ite_eq_left h, ite_eq_left (congrArg Subtype.val h)]
    · rw [ite_eq_right h, ite_eq_right fun q => h (Subtype.ext q)]

/-- **The couplings with parity.** -/
noncomputable def par : Sys (X := fun x : C × ZMod 2 => X x.1) (parτ τ) (LP L) where
  distinct := by
    refine ⟨fun x => par_irreducible x.2 (S.distinct.1 x.1), fun x y h f hf hb => ?_⟩
    by_cases hp : x.2 = y.2
    · exact S.distinct.2 x.1 y.1 (fun q => h (Prod.ext q hp)) f (Comm.unpar hf) hb
    · have h0 := Comm.par_ne hp hf
      obtain ⟨v, hv⟩ := S.exists_v x.1
      exact hv (hb.1 (by rw [h0]; rfl))
  real hf := S.real (Comm.unpar hf)
  coup := S.parCoup
  uniq p q := Subtype.ext (S.uniq p.1 q.1)
  o := (S.o, 0)
  lab0 x := ⟨S.lab0 x.1, show (0 : ZMod 2) = x.2 + x.2 by rcases two_cases x.2 with h | h <;> rw [h] <;> decide⟩
  eq_of_lab {x y} p := Prod.ext (S.eq_of_lab p.1) (by
    have h : (0 : ZMod 2) = x.2 + y.2 := p.2
    revert h
    rcases two_cases x.2 with h1 | h1 <;> rcases two_cases y.2 with h2 | h2 <;> rw [h1, h2] <;> decide)
  fin x := S.fin x.1

variable {φ : X S.o →ₗ[ℂ] ℂ}

theorem par_unit₀ (hφ : S.IsUnit₀ φ) : S.par.IsUnit₀ φ := by
  refine ⟨fun g v => ?_, hφ.2⟩
  have e : ∀ v : X S.o, (Corep.par 0 (τ S.o)).op g v = (τ S.o).op g.1 v := fun v => by
    rw [par_op, zero_mul, sg_zero, Complex.ofReal_one, one_smul]
  exact (congrArg φ (e v)).trans (hφ.1 g.1 v)

theorem par_unit₁ (h : S.IsUnit₁ φ) : S.par.IsUnit₁ φ := h

lemma par_bil (x : C × ZMod 2) : S.par.bil φ x = S.bil φ x.1 := rfl

theorem par_nuPos (hφ : S.IsUnit₀ φ) {e : C} (hp : S.NuPos φ e) (π : ZMod 2) : S.par.NuPos φ (e, π) := by
  intro J₀ N hN J p
  obtain ⟨N', hN'⟩ := S.exists_gram hφ (tForm_inv (S.bil_inv hφ e) (S.bil_inv hφ J₀.1)) (S.coup e J₀.1)
  obtain ⟨u, w, hne⟩ : ∃ u w, S.bil φ J.1 u w ≠ 0 := by
    by_contra! h
    exact S.form_ne J.1 fun x w => hφ.2 _ (h x w)
  have e1 := (hN.1 J p p u w).symm.trans (hN'.1 J.1 p.1 p.1 u w)
  have e2 := mul_right_cancel₀ hne e1
  have e3 : N J p p = N' J.1 p.1 p.1 := by exact_mod_cast e2
  exact e3 ▸ hp J₀.1 N' hN' J.1 p.1

/-- **The closed shell with parity.** -/
theorem par_closed {hg : IsGrading anti} {e : C} {N : ℕ} (hc : S.Closed hg e N) (π : ZMod 2) (h : π = 0 ∨ Even N) :
    S.par.Closed (gradingP hg) (e, π) N := fun x b hb hi => by
  have hs : ∀ a : ZMod 2, sg (π * a) ^ N = 1 := fun a => by
    rcases h with rfl | h
    · rw [zero_mul, sg_zero, one_pow]
    · obtain ⟨m, rfl⟩ := h
      rw [pow_add, ← mul_pow, sg_sq, one_pow]
  have h1 : Comm (Corep.par x.2 (τ x.1)) (Corep.par 0 (extCor hg (τ e) N)) b := fun g v => by
    refine (hb g v).trans ((par_ext hg π (τ e) N g (b v)).trans ?_)
    rw [hs, par_op, zero_mul, sg_zero]
  refine Prod.ext (hc x.1 b (Comm.unpar h1) hi) ?_
  by_contra hx
  obtain ⟨v, hv⟩ := S.exists_v x.1
  exact hv (hi (by rw [Comm.par_ne hx h1]; rfl))

end Sys

namespace Su2Corep

/-- The couplings of `J^π`. -/
noncomputable abbrev sysJP := sysSU2.par

/-- **The orbitals `nκ`**: `(2j, parity of ℓ)`, `j = |κ| - 1/2`, `ℓ = κ` or `-κ - 1`. -/
def nk (κ : ℤ) : ℕ × ZMod 2 := (2 * κ.natAbs - 1, if 0 < κ then (κ : ZMod 2) else ((-κ - 1 : ℤ) : ZMod 2))

/-- Time reversal and inversion. -/
lemma gradP : IsGrading (antiP anti) := gradingP grading

/-- **Orthonormal conventions of `(nκ)ᵏ`**, with parity. -/
theorem orthonormal_nk (x : ℕ × ZMod 2) (k : ℕ) : ∃ (r : ℕ) (cls : Fin r → ℕ × ZMod 2)
    (D : Decomp (extCor gradP (Sys.parτ spin x) k) (Sys.parτ spin) fun y => {i : Fin r // cls i = y}),
      sysJP.IsGram (co 0) (extForm (bl x.1) k) D fun _ => 1 :=
  Sys.exists_orthonormal₀ sysJP (sysSU2.par_unit₀ unit_SU2) (sysSU2.par_unit₁ unit₁)
    (sysSU2.par_nuPos unit_SU2 (nuPos x.1) x.2) gradP k

/-- The closed shell of `2j + 1` electrons, `2j` odd, has even parity and `J = 0`. -/
theorem closed_nk (m : ℕ) (hm : Odd m) (π : ZMod 2) : sysJP.Closed gradP (m, π) (m + 1) :=
  sysSU2.par_closed (closed m) π (Or.inr hm.add_one)

/-- **Fractional parentage of holes with parity**, for `j = m/2`, `m` odd. -/
theorem nk_normalized {m : ℕ} (hm : Odd m) (π : ZMod 2) {k l : ℕ} (h : k + 1 + l = m + 1)
    {R R' U U' : ℕ × ZMod 2 → Type}
    [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] [Fintype (Σ x, R x)]
    [∀ x, Fintype (R' x)] [∀ x, DecidableEq (R' x)] [Fintype (Σ x, R' x)]
    [∀ x, Fintype (U x)] [∀ x, DecidableEq (U x)] [Fintype (Σ x, U x)]
    [∀ x, Fintype (U' x)] [∀ x, DecidableEq (U' x)] [Fintype (Σ x, U' x)]
    {D₀ : Decomp (extCor gradP (Sys.parτ spin (m, π)) k) (Sys.parτ spin) R}
    {D : Decomp (extCor gradP (Sys.parτ spin (m, π)) (k + 1)) (Sys.parτ spin) R'}
    {D' : Decomp (extCor gradP (Sys.parτ spin (m, π)) l) (Sys.parτ spin) U}
    {D₀' : Decomp (extCor gradP (Sys.parτ spin (m, π)) (l + 1)) (Sys.parτ spin) U'}
    (g₀ : sysJP.IsGram (co 0) (extForm (bl m) k) D₀ fun _ => 1)
    (g : sysJP.IsGram (co 0) (extForm (bl m) (k + 1)) D fun _ => 1)
    (g' : sysJP.IsGram (co 0) (extForm (bl m) l) D' fun _ => 1)
    (g₀' : sysJP.IsGram (co 0) (extForm (bl m) (l + 1)) D₀' fun _ => 1) :
    ∃ (θ : _) (lam : ℝ) (P :∀ x, Matrix (R' x) (U x) ℝ) (P₀ : ∀ x, Matrix (R x) (U' x) ℝ),
      Comm (extCor gradP (Sys.parτ spin (m, π)) (m + 1)) (Sys.parτ spin sysJP.o) θ ∧ Function.Injective θ ∧
      sysJP.IsPair θ h D D' P ∧ sysJP.IsPair θ (show k + (l + 1) = m + 1 by omega) D₀ D₀' P₀ ∧
      (∀ x, ((√lam)⁻¹ • P x).transpose * ((√lam)⁻¹ • P x) = 1) ∧
      (∀ x, ((√lam)⁻¹ • P₀ x).transpose * ((√lam)⁻¹ • P₀ x) = 1) ∧
      ∀ (x₀ x : ℕ × ZMod 2) (p : Sys.LP Lab (m, π) x₀ x) (q : Sys.LP Lab (m, π) x x₀) c c', sysJP.IsCfp D₀ D x₀ x p c →
        sysJP.IsCfp D' D₀' x x₀ q c' →
        √((k + 1) * (x.1 + 1)) • (((√(nuJ p.1 * (k + 1)))⁻¹ • c).transpose * ((√lam)⁻¹ • P x))
          = ((-1) ^ k * (-1) ^ (x.1 + x₀.1 + q.1.1) * √((l + 1) * (x₀.1 + 1))) •
            (((√lam)⁻¹ • P₀ x₀) * ((√(nuJ q.1 * (l + 1)))⁻¹ • c')) := by
  obtain ⟨θ, lam, P, P₀, hθ, hi, hP, hP₀, o, o₀, hr⟩ := Sys.hole_normalized sysJP (e := (m, π))
    (sysSU2.par_unit₀ unit_SU2) (finrank_V m) (closed_nk m hm π) h (by omega) g₀ g g' g₀'
  refine ⟨θ, lam, P, P₀, hθ, hi, hP, hP₀, o, o₀, fun x₀ x p q c c' hc hc' => ?_⟩
  rw [← sign_kapJ p.1 q.1]
  exact hr x₀ x p q c c' _ _ _ _ _ hc hc' (recouple_kap p.1 q.1) (nuJ_pos p.1) (nuJ_pos q.1) (by positivity)
    (by positivity) (kap_nu p.1 q.1)

/-- **Orthonormal CSFs of two shells `nκ₁`, `n'κ₂`**, with parity and time reversal, for any number of electrons. -/
theorem csf_nk (κ₁ κ₂ : ℤ) (n : ℕ) : ∃ (R : ℕ × ZMod 2 → Type) (_ : ∀ x, Fintype (R x)) (_ : ∀ x, DecidableEq (R x))
    (_ : Fintype (Σ x, R x)) (D : Decomp (extCor gradP (sumCor (Sys.parτ spin (nk κ₁)) (Sys.parτ spin (nk κ₂))) n)
      (Sys.parτ spin) R),
      sysJP.IsGram (co 0) (extForm (prodForm (bl (nk κ₁).1) (bl (nk κ₂).1)) n) D fun _ => 1 := by
  choose r₁ c₁ D₁ h₁ using orthonormal_nk (nk κ₁)
  choose r₂ c₂ D₂ h₂ using orthonormal_nk (nk κ₂)
  obtain ⟨ν, -, D, hD, -⟩ := Sys.exists_csf sysJP (sysSU2.par_unit₀ unit_SU2)
    (fun x => sysSU2.par_nuPos unit_SU2 (nuPos x.1) x.2) h₁ h₂ n
  exact ⟨_, _, _, _, D, hD⟩

end Su2Corep
