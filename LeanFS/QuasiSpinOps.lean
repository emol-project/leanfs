import LeanFS.QuasiSpinNorm

/-!
# One- and two-body operators as quasi-spin tensors (stage 160, Q4)

Commutators `cm a x = a x - x a` with `L` and `Λ` act as derivations (`cm_mul`). A **quasi-spin triplet** (`Trip`)
is `(p, z, m)` with `[L, m] = -2z`, `[L, z] = -4p`, `[L, p] = 0`, `[Λ, p] = 2z`, `[Λ, z] = 4m`, `[Λ, m] = 0`.

* Abstractly, for two triplets `T`, `U` in any ring: `T.p U.p` heads the rank-2 multiplet (`top2_L`, `top2_Λ`,
  `mid2_Λ`, middle component `r2`), `T.p U.z - T.z U.p` the rank-1 multiplet (`top1_L`, `top1_Λ`, middle `r1`),
  and `c0 = 2 T.p U.m - T.z U.z + 2 T.m U.p` is a quasi-spin scalar (`c0_L`, `c0_Λ`);
  **`6 T.p U.m = r2 + 3 r1 + c0`** (`decomp_pm`): a two-body operator splits into ranks 2, 1, 0.
* In a shell: the generators `cre v = a†_v`, `ann v = ã_v` with `[L, a†] = 0`, `[L, ã_v] = -2 a†_v`,
  `[Λ, a†_v] = 2 ã_v`, `[Λ, ã] = 0` (`cre_L`, `ann_L`, `cre_Λ`, `ann_Λ`) and the anticommutators (`car`,
  `cre_anti`, `ann_anti`).
* `PairGen`, `PairGen.trip` : from these relations in any ring, **`(c_u c_w, c_u a_w - c_w a_u + b, a_u a_w)` is a
  triplet** and `c_u a_w + c_w a_u` a scalar; `shellGen`, `pairTrip u w` : so **`(a†_u a†_w, a†_u ã_w - a†_w ã_u +
  β(u, w), ã_u ã_w)` is a triplet**, and **`a†_u ã_w + a†_w ã_u` is a quasi-spin scalar** (`scal_comm`);
  **`2 a†_u ã_w = scalar + triplet middle - β(u, w)`** (`decomp_one`): a one-body operator splits into ranks 0
  and 1. With `decomp_pm` for two triplets,
  `a†_u a†_w ã_y ã_z` splits into ranks 2, 1, 0.
-/

open TensorProduct

namespace Corep

/-! ### Commutators and triplets in any ring -/

section Abstract

variable {R : Type*} [Ring R]

/-- The commutator `a x - x a`. -/
def cm (a x : R) : R := a * x - x * a

lemma cm_mul (a x y : R) : cm a (x * y) = cm a x * y + x * cm a y := by unfold cm; noncomm_ring

lemma cm_add (a x y : R) : cm a (x + y) = cm a x + cm a y := by unfold cm; noncomm_ring

lemma cm_sub (a x y : R) : cm a (x - y) = cm a x - cm a y := by unfold cm; noncomm_ring

/-- **A quasi-spin triplet** `(p, z, m)`. -/
structure Trip (Lr Λr : R) where
  p : R
  z : R
  m : R
  Lp : cm Lr p = 0
  Lz : cm Lr z = -(4 • p)
  Lm : cm Lr m = -(2 • z)
  Λp : cm Λr p = 2 • z
  Λz : cm Λr z = 4 • m
  Λm : cm Λr m = 0

variable {Lr Λr : R} (T U : Trip Lr Λr)

/-- The rank-0 combination. -/
def Trip.c0 : R := 2 • (T.p * U.m) - T.z * U.z + 2 • (T.m * U.p)

/-- The middle of the rank-2 multiplet (`1/8` of `[Λ, [Λ, T.p U.p]]`). -/
def Trip.r2 : R := T.p * U.m + T.z * U.z + T.m * U.p

/-- The middle of the rank-1 multiplet (`1/4` of `[Λ, T.p U.z - T.z U.p]`). -/
def Trip.r1 : R := T.p * U.m - T.m * U.p

/-- **`c0` commutes with `L`.** -/
theorem c0_L : cm Lr (T.c0 U) = 0 := by
  have h : cm Lr (T.c0 U) = 2 • (cm Lr T.p * U.m + T.p * cm Lr U.m) - (cm Lr T.z * U.z + T.z * cm Lr U.z) +
      2 • (cm Lr T.m * U.p + T.m * cm Lr U.p) := by unfold Trip.c0 cm; noncomm_ring
  rw [h, T.Lp, U.Lm, T.Lz, U.Lz, T.Lm, U.Lp]
  noncomm_ring

/-- **`c0` commutes with `Λ`: a quasi-spin scalar.** -/
theorem c0_Λ : cm Λr (T.c0 U) = 0 := by
  have h : cm Λr (T.c0 U) = 2 • (cm Λr T.p * U.m + T.p * cm Λr U.m) - (cm Λr T.z * U.z + T.z * cm Λr U.z) +
      2 • (cm Λr T.m * U.p + T.m * cm Λr U.p) := by unfold Trip.c0 cm; noncomm_ring
  rw [h, T.Λp, U.Λm, T.Λz, U.Λz, T.Λm, U.Λp]
  noncomm_ring

/-- The top of the rank-2 multiplet. -/
theorem top2_L : cm Lr (T.p * U.p) = 0 := by
  rw [cm_mul, T.Lp, U.Lp, zero_mul, mul_zero, add_zero]

theorem top2_Λ : cm Λr (T.p * U.p) = 2 • (T.z * U.p + T.p * U.z) := by
  rw [cm_mul, T.Λp, U.Λp]; noncomm_ring

theorem mid2_Λ : cm Λr (T.z * U.p + T.p * U.z) = 4 • T.r2 U := by
  rw [cm_add, cm_mul, cm_mul, T.Λz, U.Λp, T.Λp, U.Λz, Trip.r2]; noncomm_ring

/-- The top of the rank-1 multiplet. -/
theorem top1_L : cm Lr (T.p * U.z - T.z * U.p) = 0 := by
  rw [cm_sub, cm_mul, cm_mul, T.Lp, U.Lz, T.Lz, U.Lp]; noncomm_ring

theorem top1_Λ : cm Λr (T.p * U.z - T.z * U.p) = 4 • T.r1 U := by
  rw [cm_sub, cm_mul, cm_mul, T.Λp, U.Λz, T.Λz, U.Λp, Trip.r1]; noncomm_ring

/-- **A product of two triplets splits into ranks 2, 1, 0**: `6 T.p U.m = r2 + 3 r1 + c0`. -/
theorem decomp_pm : 6 • (T.p * U.m) = T.r2 U + 3 • T.r1 U + T.c0 U := by
  unfold Trip.r2 Trip.r1 Trip.c0; noncomm_ring

/-- Two creations and two annihilations with their commutators and anticommutators (a central `b = β(u, w)`). -/
structure PairGen (Lr Λr : R) where
  cu : R
  cw : R
  au : R
  aw : R
  b : R
  cuL : cm Lr cu = 0
  cwL : cm Lr cw = 0
  auL : cm Lr au = -(cu + cu)
  awL : cm Lr aw = -(cw + cw)
  cuΛ : cm Λr cu = au + au
  cwΛ : cm Λr cw = aw + aw
  auΛ : cm Λr au = 0
  awΛ : cm Λr aw = 0
  bL : cm Lr b = 0
  bΛ : cm Λr b = 0
  car : au * cw + cw * au - b = 0
  cre_anti : cw * cu + cu * cw = 0
  ann_anti : aw * au + au * aw = 0

variable (G : PairGen Lr Λr)

/-- **The pair triplet** `(c_u c_w, c_u a_w - c_w a_u + b, a_u a_w)`. -/
def PairGen.trip : Trip Lr Λr where
  p := G.cu * G.cw
  z := G.cu * G.aw - G.cw * G.au + G.b
  m := G.au * G.aw
  Lp := by rw [cm_mul, G.cuL, G.cwL, zero_mul, mul_zero, add_zero]
  Lz := by
    rw [cm_add, cm_sub, cm_mul, cm_mul, G.cuL, G.cwL, G.auL, G.awL, G.bL, ← sub_eq_zero]
    calc _ = 2 • (G.cw * G.cu + G.cu * G.cw) := by noncomm_ring
      _ = 0 := by rw [G.cre_anti, smul_zero]
  Lm := by
    rw [cm_mul, G.auL, G.awL, ← sub_eq_zero]
    calc _ = -(2 • (G.au * G.cw + G.cw * G.au - G.b)) := by noncomm_ring
      _ = 0 := by rw [G.car, smul_zero, neg_zero]
  Λp := by
    rw [cm_mul, G.cuΛ, G.cwΛ, ← sub_eq_zero]
    calc _ = 2 • (G.au * G.cw + G.cw * G.au - G.b) := by noncomm_ring
      _ = 0 := by rw [G.car, smul_zero]
  Λz := by
    rw [cm_add, cm_sub, cm_mul, cm_mul, G.cuΛ, G.cwΛ, G.auΛ, G.awΛ, G.bΛ, ← sub_eq_zero]
    calc _ = -(2 • (G.aw * G.au + G.au * G.aw)) := by noncomm_ring
      _ = 0 := by rw [G.ann_anti, smul_zero, neg_zero]
  Λm := by rw [cm_mul, G.auΛ, G.awΛ, zero_mul, mul_zero, add_zero]

/-- The scalar `c_u a_w + c_w a_u`. -/
def PairGen.scal : R := G.cu * G.aw + G.cw * G.au

theorem PairGen.scal_L : cm Lr G.scal = 0 := by
  rw [PairGen.scal, cm_add, cm_mul, cm_mul, G.cuL, G.cwL, G.auL, G.awL]
  calc _ = -(2 • (G.cw * G.cu + G.cu * G.cw)) := by noncomm_ring
    _ = 0 := by rw [G.cre_anti, smul_zero, neg_zero]

theorem PairGen.scal_Λ : cm Λr G.scal = 0 := by
  rw [PairGen.scal, cm_add, cm_mul, cm_mul, G.cuΛ, G.cwΛ, G.auΛ, G.awΛ]
  calc _ = 2 • (G.aw * G.au + G.au * G.aw) := by noncomm_ring
    _ = 0 := by rw [G.ann_anti, smul_zero]

/-- `2 c_u a_w = scalar + triplet middle - b`. -/
theorem PairGen.decomp : 2 • (G.cu * G.aw) = G.scal + G.trip.z - G.b := by
  simp only [PairGen.scal, PairGen.trip]; noncomm_ring

end Abstract

/-! ### The operators of a shell -/

section Shell

variable {E : Type*} [AddCommGroup E] [Module ℂ E] {β : Bil E} {N : ℕ} (e : Module.Basis (Fin N) ℂ E)
  (bs : Fin N → E)

/-- Creation `a†_v`. -/
noncomputable def cre (v : E) : Module.End ℂ (ExteriorAlgebra ℂ E) := LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ v)

/-- Annihilation `ã_v = ι(v)`. -/
noncomputable def ann (β : Bil E) (v : E) : Module.End ℂ (ExteriorAlgebra ℂ E) := iw β v

lemma cre_apply (v : E) (x : ExteriorAlgebra ℂ E) : cre v x = ExteriorAlgebra.ι ℂ v * x := rfl

lemma ann_apply (v : E) (x : ExteriorAlgebra ℂ E) : ann β v x = iw β v x := rfl

/-- A number times the identity commutes. -/
lemma cm_scal (a : Module.End ℂ (ExteriorAlgebra ℂ E)) (c : ℂ) : cm a (c • 1) = 0 := by
  unfold cm; rw [mul_smul_comm, mul_one, smul_mul_assoc, one_mul, sub_self]

/-- `[L, a†] = 0`. -/
lemma cre_L (v : E) : cm (LpL e bs) (cre v) = 0 := LinearMap.ext fun x => by
  simp only [cm, LinearMap.sub_apply, mul_apply_eq_comp, LpL_apply, cre_apply, Lp_ι, sub_self, LinearMap.zero_apply]

/-- `[Λ, ã] = 0`. -/
lemma ann_Λ (v : E) : cm (ΛpL e bs β) (ann β v) = 0 := LinearMap.ext fun x => by
  simp only [cm, LinearMap.sub_apply, mul_apply_eq_comp, ΛpL_apply, ann_apply, Λp_iw, sub_self,
    LinearMap.zero_apply]

/-- Anticommutation of creations. -/
lemma cre_anti (u w : E) : cre w * cre u + cre u * cre w = 0 := LinearMap.ext fun x => by
  simp only [LinearMap.add_apply, mul_apply_eq_comp, cre_apply, LinearMap.zero_apply, ← mul_assoc, ← add_mul,
    ExteriorAlgebra.ι_add_mul_swap, zero_mul]

/-- Anticommutation of annihilations. -/
lemma ann_anti (u w : E) : ann β w * ann β u + ann β u * ann β w = 0 := LinearMap.ext fun x => by
  simp only [LinearMap.add_apply, mul_apply_eq_comp, ann_apply, LinearMap.zero_apply]
  rw [iw_comm, neg_add_cancel]

/-- **The anticommutator** `ã_u a†_w + a†_w ã_u = β(u, w)`. -/
lemma car (u w : E) : ann β u * cre w + cre w * ann β u - β u w • 1 = 0 := LinearMap.ext fun x => by
  simp only [LinearMap.sub_apply, LinearMap.add_apply, mul_apply_eq_comp, ann_apply, cre_apply,
    LinearMap.smul_apply, one_apply_eq_self, LinearMap.zero_apply, iw_ι_mul]
  abel

variable (hβ : ∀ u w, β w u = -β u w) (hn : Nondeg β) (hd : ∀ i j, β (bs i) (e j) = if i = j then 1 else 0)
include hβ hn hd

/-- `[L, ã_v] = -2 a†_v`. -/
lemma ann_L (v : E) : cm (LpL e bs) (ann β v) = -(cre v + cre v) := LinearMap.ext fun x => by
  simp only [cm, LinearMap.sub_apply, mul_apply_eq_comp, LpL_apply, ann_apply, cre_apply, LinearMap.neg_apply,
    LinearMap.add_apply]
  rw [iw_Lp hβ hn e bs hd, two_smul]
  abel

/-- `[Λ, a†_v] = 2 ã_v`. -/
lemma cre_Λ (v : E) : cm (ΛpL e bs β) (cre v) = ann β v + ann β v := LinearMap.ext fun x => by
  simp only [cm, LinearMap.sub_apply, mul_apply_eq_comp, ΛpL_apply, ann_apply, cre_apply, LinearMap.add_apply]
  rw [Λp_ι hβ hn e bs hd, two_smul]
  abel

/-- The generators of a pair of orbitals `u`, `w` of the shell. -/
noncomputable def shellGen (u w : E) : PairGen (LpL e bs) (ΛpL e bs β) where
  cu := cre u
  cw := cre w
  au := ann β u
  aw := ann β w
  b := β u w • 1
  cuL := cre_L e bs u
  cwL := cre_L e bs w
  auL := ann_L e bs hβ hn hd u
  awL := ann_L e bs hβ hn hd w
  cuΛ := cre_Λ e bs hβ hn hd u
  cwΛ := cre_Λ e bs hβ hn hd w
  auΛ := ann_Λ e bs u
  awΛ := ann_Λ e bs w
  bL := cm_scal _ _
  bΛ := cm_scal _ _
  car := car u w
  cre_anti := cre_anti u w
  ann_anti := ann_anti u w

/-- **The pair triplet of the shell**: `(a†_u a†_w, a†_u ã_w - a†_w ã_u + β(u, w), ã_u ã_w)`. -/
noncomputable def pairTrip (u w : E) : Trip (LpL e bs) (ΛpL e bs β) := (shellGen e bs hβ hn hd u w).trip

/-- **`a†_u ã_w + a†_w ã_u` commutes with `L` and `Λ`: a quasi-spin scalar.** -/
theorem scal_comm (u w : E) :
    cm (LpL e bs) (shellGen e bs hβ hn hd u w).scal = 0 ∧ cm (ΛpL e bs β) (shellGen e bs hβ hn hd u w).scal = 0 :=
  ⟨(shellGen e bs hβ hn hd u w).scal_L, (shellGen e bs hβ hn hd u w).scal_Λ⟩

/-- **A one-body operator splits into ranks 0 and 1**: `2 a†_u ã_w = scalar + triplet middle - β(u, w)`. -/
theorem decomp_one (u w : E) :
    2 • (cre u * ann β w) = (shellGen e bs hβ hn hd u w).scal + (pairTrip e bs hβ hn hd u w).z - β u w • 1 :=
  (shellGen e bs hβ hn hd u w).decomp

end Shell

end Corep
