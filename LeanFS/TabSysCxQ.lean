import LeanFS.TabSysTimeQ
import LeanFS.TabSysCx

/-!
# A complex system of couplings from the certificates of a group with complex irreps (hexpr R30, step 2)

The certificates `TabCertQ.<G>` of a group with complex pairs (`C3`, `T`, `C3v*`, …) hold the irreps and the
couplings over `ℤ[√2, √3, √5, i]` times a scale `s`. With them come the pairing `σ` of the irreps (`partner` in
`tables/lf/<G>.json`, or the irrep itself) and unitary matrices `b x` (times `s`) with `b_x r̄_{σ x}(g) = r_x(g) b_x`:
the matrix `T` of the table where there is one, `1` for a real irrep and for a complex pair whose matrices are
conjugate, and a solution of the equation for the other pairs.
* `MCQTab` : an `MQTab` (irreps, copies, norms) with `σ` and `b`; the checks `σCheck` (`σ σ x = x`),
  `bUnitCheck` (`b bᴴ = bᴴ b = s²`), `bCheck` (`b r̄_{σ x}(g) = r_x(g) b`); the irreps need not be real
  (`QIrr.CFacts`);
* **`MCQTab.toCTTable`**, **`MCQTab.cmsys`** (the `CMSys`), **`MCQTab.cmsysT`** (its conjugate by time reversal).
-/

open TabCertQ TabLin Matrix ComplexConjugate

namespace TabSys

/-- The data of a group with complex irreps and time reversal, times the scale `s`. -/
structure MCQTab extends MQTab where
  /-- The conjugate irrep. -/
  σ : Fin n → Fin n
  /-- Time reversal from `σ x` to `x`, times `s`. -/
  b : ∀ x, MV (d x) (d (σ x))

namespace MCQTab

open QIrr

variable (Q : MCQTab)

/-! ### The checks of time reversal -/

/-- `σ` is an involution. -/
def σCheck : Bool := allF Q.n fun x => decide (Q.σ (Q.σ x) = x)

/-- `b bᴴ = s²` and `bᴴ b = s²`. -/
def bUnitCheck : Bool := allF Q.n fun x =>
  eqW (mmW (Q.b x) (adjW (Q.b x))) (scW (Q.s ^ 2) oneW) && eqW (mmW (adjW (Q.b x)) (Q.b x)) (scW (Q.s ^ 2) oneW)

/-- `b r̄_{σ x}(g) = r_x(g) b`. -/
def bCheck : Bool := allF Q.n fun x => allF Q.N fun g =>
  eqW (mmW (Q.b x) (cjW (Q.r (Q.σ x) g))) (mmW (Q.r x g) (Q.b x))

/-- The row `x` of `bCheck`. -/
def bRow (x : Fin Q.n) : Bool := allF Q.N fun g => eqW (mmW (Q.b x) (cjW (Q.r (Q.σ x) g))) (mmW (Q.r x g) (Q.b x))

lemma b_of_rows (h : ∀ x, Q.bRow x = true) : Q.bCheck = true := allF_of_forall h

/-- What the certificates prove and the kernel checks, for a group with complex irreps and time reversal. -/
structure Facts : Prop extends QIrr.CFacts Q.toQIrr where
  cg : ∀ x y z (k : Fin (Q.m x y z)) g,
    QTab.CGP (Mof (Q.r x g)) (Mof (Q.r y g)) (Mof (Q.c x y z k)) (Mof (Q.r z g)) Q.s
  iso : Q.isoCheck = true
  nu : Q.nuCheck = true
  dim : Q.dimCheck = true
  σσ : Q.σCheck = true
  bUnit : Q.bUnitCheck = true
  bc : Q.bCheck = true

variable {Q}

/-- Time reversal over `ℂ`. -/
noncomputable def BC (Q : MCQTab) (x : Fin Q.n) : Matrix (Fin (Q.d x)) (Fin (Q.d (Q.σ x))) ℂ :=
  (Q.s : ℂ)⁻¹ • C (Q.b x)

variable (h : Q.Facts)
include h

lemma unit_lC (x : Fin Q.n) : BC Q x * (BC Q x)ᴴ = 1 := by
  have hs := s_ne' h.toCFacts
  have e := C_eq (and_l (allF_sound h.bUnit x))
  rw [C_mm, C_adj, C_one] at e
  rw [BC, Matrix.conjTranspose_smul, star_sinv, Matrix.smul_mul, Matrix.mul_smul, smul_smul, e, smul_smul]
  push_cast
  rw [show (Q.s : ℂ)⁻¹ * (Q.s : ℂ)⁻¹ * (Q.s : ℂ) ^ 2 = 1 by field_simp, one_smul]

lemma unit_rC (x : Fin Q.n) : (BC Q x)ᴴ * BC Q x = 1 := by
  have hs := s_ne' h.toCFacts
  have e := C_eq (and_r (allF_sound h.bUnit x))
  rw [C_mm, C_adj, C_one] at e
  rw [BC, Matrix.conjTranspose_smul, star_sinv, Matrix.smul_mul, Matrix.mul_smul, smul_smul, e, smul_smul]
  push_cast
  rw [show (Q.s : ℂ)⁻¹ * (Q.s : ℂ)⁻¹ * (Q.s : ℂ) ^ 2 = 1 by field_simp, one_smul]

lemma tc_C (x : Fin Q.n) (g : Fin Q.N) :
    BC Q x * (ρC Q.toQIrr (Q.σ x) g).map conj = ρC Q.toQIrr x g * BC Q x := by
  have e := C_eq (allF_sound (allF_sound h.bc x) g)
  rw [C_mm, C_mm, C_cj] at e
  simp only [BC, ρC, map_conj_sinv, Matrix.smul_mul, Matrix.mul_smul, smul_smul, e]

lemma σσ_C (x : Fin Q.n) : Q.σ (Q.σ x) = x := of_decide_eq_true (allF_sound h.σσ x)

/-- **The table with complex irreps and time reversal over `ℂ`.** -/
noncomputable def toCTTable : CTTable :=
  { QIrr.toCIrr h.toCFacts (fun x => of_decide_eq_true (and_l (allF_sound h.dim x))) with
    m := Q.m
    C := MQTab.CC Q.toMQTab
    nrm := MQTab.nrmC Q.toMQTab
    nrm_ne := MQTab.nrmC_ne h.s_ne h.nu
    cg := fun x y z k g => cg_of h.toCFacts (Q.c x y z k) (h.cg x y z k) g
    cg_iso := MQTab.iso_C h.iso
    dim := fun x y => of_decide_eq_true (allF_sound (and_r (allF_sound h.dim x)) y)
    σ := Q.σ
    σσ := σσ_C h
    A := BC Q
    unit_l := unit_lC h
    unit_r := unit_rC h
    tc := fun x g => tc_C h x g }

end MCQTab

/-- **The `CMSys` of a certified group with complex irreps** (no time reversal, `D = ℂ`). -/
noncomputable def MCQTab.cmsys {Q : MCQTab} (h : Q.Facts) :=
  (MCQTab.toCTTable h).cmsys

/-- **Its conjugate by time reversal** (`TimeConj`): the recoupling numbers and the 9-Γ are the complex conjugates. -/
noncomputable def MCQTab.cmsysT {Q : MCQTab} (h : Q.Facts) :=
  (MCQTab.toCTTable h).cmsysT

end TabSys
