import LeanFS.TabSysQ
import LeanFS.TabSysTime

/-!
# A system of couplings from the certificates of a double group (hexpr R30, step 2)

The certificates of the double groups `G*` (`TabCertQ.<G>Star`) hold the irreps and the couplings over
`ℤ[√2, √3, √5, i]` times a scale `s`; the time-reversal matrices `A_x` of `tables/lf/<G>_double.json` (entries
`0, ±1`) are given with them, times `s`. This file turns such data into a `TabSys.TMTable`, so that
`TMTable.msys` applies:
* `MTQTab` : an `MQTab` (irreps, copies, norms) with the matrices `a x` (times `s`);
* the checks `tcommCheck` (`a r̄(g) = r(g) a`), `tsqCheck` (`(a ā)² = s⁴`), `cgTCheck` (the real form of every copy,
  `cᴴ (a_x ⊗ a_y) = s a_z cᵀ`); the irreps need not be real (`QIrr.CFacts`);
* **`MTQTab.toTMTable`**, **`MTQTab.msys`** : the `MSys`.
-/

open TabCertQ TabLin Matrix ComplexConjugate

namespace TabSys

/-- The entrywise conjugate of a matrix of the certificates. -/
def cjW {m n : ℕ} (A : MV m n) : MV m n := fun i j => cjV (A i j)

/-- The transpose. -/
def tpW {m n : ℕ} (A : MV m n) : MV n m := fun i j => A j i

lemma C_cj {m n : ℕ} (A : MV m n) : C (cjW A) = (C A).map conj := by
  ext i j
  simp only [C, Matrix.map_apply, Mof, cjW, dq_cj, emb_cj]

lemma C_tp {m n : ℕ} (A : MV m n) : C (tpW A) = (C A)ᵀ := by
  ext i j
  rfl

lemma map_conj_sinv {k l : Type*} (s : ℤ) (M : Matrix k l ℂ) : ((s : ℂ)⁻¹ • M).map conj = (s : ℂ)⁻¹ • M.map conj := by
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  exact QIrr.conj_sinv s _

/-- The row `x` of `MQTab.isoCheck`. -/
def MQTab.isoRow (Q : MQTab) (x : Fin Q.n) : Bool := allF Q.n fun y => allF Q.n fun z => allF (Q.m x y z) fun k =>
  allF (Q.m x y z) fun l =>
    eqW (mmW (adjW (Q.c x y z k)) (Q.c x y z l)) (dgW (if k = l then Q.nu x y z k else V.z))

lemma MQTab.iso_of_rows {Q : MQTab} (h : ∀ x, Q.isoRow x = true) : Q.isoCheck = true := allF_of_forall h

/-- The row `x` of `MQTab.nuCheck`. -/
def MQTab.nuRow (Q : MQTab) (x : Fin Q.n) : Bool := allF Q.n fun y => allF Q.n fun z => allF (Q.m x y z) fun k =>
  OQ.eq (OQ.mul (Q.nu x y z k) (Q.nw x y z k)) (OQ.lit (Q.nN x y z k)) && decide (Q.nN x y z k ≠ 0)

lemma MQTab.nu_of_rows {Q : MQTab} (h : ∀ x, Q.nuRow x = true) : Q.nuCheck = true := allF_of_forall h

/-- The row `x` of `MQTab.dimCheck`. -/
def MQTab.dimRow (Q : MQTab) (x : Fin Q.n) : Bool := decide (0 < Q.d x) && allF Q.n fun y =>
  decide (∑ z, Q.m x y z * Q.d z = Q.d x * Q.d y)

lemma MQTab.dim_of_rows {Q : MQTab} (h : ∀ x, Q.dimRow x = true) : Q.dimCheck = true := allF_of_forall h

/-- The data of a double group with time-reversal matrices, times the scale `s`. -/
structure MTQTab extends MQTab where
  /-- The time-reversal matrices, times `s`. -/
  a : ∀ x, MV (d x) (d x)

namespace MTQTab

open QIrr

variable (Q : MTQTab)

/-! ### The checks of time reversal -/

/-- `a r̄(g) = r(g) a`. -/
def tcommCheck : Bool := allF Q.n fun x => allF Q.N fun g =>
  eqW (mmW (Q.a x) (cjW (Q.r x g))) (mmW (Q.r x g) (Q.a x))

/-- `(a ā)² = s⁴`. -/
def tsqCheck : Bool := allF Q.n fun x =>
  eqW (mmW (mmW (Q.a x) (cjW (Q.a x))) (mmW (Q.a x) (cjW (Q.a x)))) (scW (Q.s ^ 4) oneW)

/-- The real form of every copy: `cᴴ (a_x ⊗ a_y) = s a_z cᵀ`. -/
def cgTCheck : Bool := allF Q.n fun x => allF Q.n fun y => allF Q.n fun z => allF (Q.m x y z) fun k =>
  eqW (mmW (adjW (Q.c x y z k)) (krW (Q.a x) (Q.a y))) (scW Q.s (mmW (Q.a z) (tpW (Q.c x y z k))))

/-! ### The checks by rows, so that a large table can be checked in several modules -/

/-- The row `x` of `tcommCheck`. -/
def tcommRow (x : Fin Q.n) : Bool := allF Q.N fun g => eqW (mmW (Q.a x) (cjW (Q.r x g))) (mmW (Q.r x g) (Q.a x))

/-- The row `x` of `cgTCheck`. -/
def cgTRow (x : Fin Q.n) : Bool := allF Q.n fun y => allF Q.n fun z => allF (Q.m x y z) fun k =>
  eqW (mmW (adjW (Q.c x y z k)) (krW (Q.a x) (Q.a y))) (scW Q.s (mmW (Q.a z) (tpW (Q.c x y z k))))

lemma tcomm_of_rows (h : ∀ x, Q.tcommRow x = true) : Q.tcommCheck = true := allF_of_forall h

lemma cgT_of_rows (h : ∀ x, Q.cgTRow x = true) : Q.cgTCheck = true := allF_of_forall h

/-- What the certificates prove and the kernel checks, for a table with time-reversal matrices. -/
structure Facts : Prop extends QIrr.CFacts Q.toQIrr where
  cg : ∀ x y z (k : Fin (Q.m x y z)) g,
    QTab.CGP (Mof (Q.r x g)) (Mof (Q.r y g)) (Mof (Q.c x y z k)) (Mof (Q.r z g)) Q.s
  tcomm : Q.tcommCheck = true
  tsq : Q.tsqCheck = true
  cgT : Q.cgTCheck = true
  iso : Q.isoCheck = true
  nu : Q.nuCheck = true
  dim : Q.dimCheck = true

variable {Q}

/-- The time-reversal matrices over `ℂ`. -/
noncomputable def AC (Q : MTQTab) (x : Fin Q.n) : Matrix (Fin (Q.d x)) (Fin (Q.d x)) ℂ :=
  (Q.s : ℂ)⁻¹ • C (Q.a x)

variable (h : Q.Facts)
include h

lemma tcomm_C (x : Fin Q.n) (g : Fin Q.N) : AC Q x * (ρC Q.toQIrr x g).map conj = ρC Q.toQIrr x g * AC Q x := by
  have e := C_eq (allF_sound (allF_sound h.tcomm x) g)
  rw [C_mm, C_mm, C_cj] at e
  simp only [AC, ρC, map_conj_sinv, Matrix.smul_mul, Matrix.mul_smul, smul_smul, e]

lemma tsq_C (x : Fin Q.n) : (AC Q x * (AC Q x).map conj) * (AC Q x * (AC Q x).map conj) = 1 := by
  have hs := s_ne' h.toCFacts
  have e := C_eq (allF_sound h.tsq x)
  simp only [C_mm, C_cj, C_one] at e
  simp only [AC, map_conj_sinv, Matrix.smul_mul, Matrix.mul_smul, smul_smul, e]
  push_cast
  rw [show (Q.s : ℂ)⁻¹ * (Q.s : ℂ)⁻¹ * ((Q.s : ℂ)⁻¹ * (Q.s : ℂ)⁻¹ * (Q.s : ℂ) ^ 4) = 1 by field_simp, one_smul]

lemma cgT_C (x y z : Fin Q.n) (k : Fin (Q.m x y z)) :
    (MQTab.CC Q.toMQTab x y z k)ᴴ * kronecker (AC Q x) (AC Q y) = AC Q z * (MQTab.CC Q.toMQTab x y z k)ᵀ := by
  have hs := s_ne' h.toCFacts
  have e := C_eq (allF_sound (allF_sound (allF_sound (allF_sound h.cgT x) y) z) k)
  rw [C_mm, C_adj, C_kr, C_sc, C_mm, C_tp] at e
  unfold MQTab.CC
  rw [CCof_H, CCof, Matrix.transpose_submatrix, QIrr.mul_sub, kron_kc, Matrix.submatrix_mul_equiv]
  refine congrArg (fun M : Matrix (Fin (Q.d z)) (Fin (Q.d x * Q.d y)) ℂ => M.submatrix id finProdFinEquiv) ?_
  simp only [AC, kc_smul, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [e, smul_smul]
  congr 1
  field_simp

/-- **The table with time-reversal matrices over `ℂ`.** -/
noncomputable def toTMTable : TMTable :=
  { QIrr.toCIrr h.toCFacts (fun x => of_decide_eq_true (and_l (allF_sound h.dim x))) with
    A := AC Q
    tcomm := fun x g => tcomm_C h x g
    tsq := tsq_C h
    m := Q.m
    C := MQTab.CC Q.toMQTab
    nrm := MQTab.nrmC Q.toMQTab
    nrm_ne := MQTab.nrmC_ne h.s_ne h.nu
    cg := fun x y z k g => cg_of h.toCFacts (Q.c x y z k) (h.cg x y z k) g
    cg_T := cgT_C h
    cg_iso := MQTab.iso_C h.iso
    dim := fun x y => of_decide_eq_true (allF_sound (and_r (allF_sound h.dim x)) y) }

end MTQTab

/-- **The `MSys` of a certified double group with time reversal.** -/
noncomputable def MTQTab.msys {Q : MTQTab} (h : Q.Facts) : MSys (MTQTab.toTMTable h).τ (MTQTab.toTMTable h).L :=
  (MTQTab.toTMTable h).msys

end TabSys
