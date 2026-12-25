import LeanFS.HexprCgTab

/-!
# hexpr's operators and chains on the basis (stage H5)

* `opM`, `rep_op` : hexpr's ten one-orbital operators on the four states of an orbital, computed from creation and
  annihilation by the couplings (`rep_comp`).
* `opT`, `rep_opT`, `cgT`, `cgT_eq` : the same as data (`HexprCgTab`), for speed.
* `fbS` : the states of `m + 1` orbitals (one of the four states for each orbital).
* `Chain.model`, `rep_chain` : **the operator of a chain** (`towerOp`, as in `reduce_correct`) on these states, computed
  orbital by orbital (`rep_prod`).
-/

open TensorProduct exteriorPower Corep

namespace Hexpr

open Su2Corep Su2Coupling RacahGeneral

lemma cplU_comp {a b z : ℕ} (O₁ : Blk (V a) (V 1)) (O₂ : Blk (V b) (V 1)) (d : ℤ) (p : Lab a b z) :
    cplU O₁ O₂ d p = fun k k' => compBlk O₁ O₂ d k k' ∘ₗ ((sysU.coup a b).b z p).rTensor _ := by
  funext k k'
  exact TensorProduct.ext' fun e x => cplU_tmul O₁ O₂ d p k k' e x

theorem rep_cplU {a b z : ℕ} {O₁ : Blk (V a) (V 1)} {O₂ : Blk (V b) (V 1)} {f₁ : Fin (a + 1) → St → List (St × Q4)}
    {f₂ : Fin (b + 1) → St → List (St × Q4)} (h₁ : Rep FB1 O₁ f₁) (h₂ : Rep FB1 O₂ f₂) (d : ℤ) (p : Lab a b z)
    (hs : Q4.IsSq (Q4.sq (normK a b p.1)) (normK a b p.1)) :
    Rep FB1 (cplU O₁ O₂ d p) (compM cnt1 d (fun q q1 q2 => cgK a b p.1 q q1 q2) f₁ f₂) := by
  rw [cplU_comp]
  exact rep_comp h₁ h₂ d (isCg_coup p hs)

/-- hexpr's `ã`. -/
def mAt (q : Fin 2) (s : St) : List (St × Q4) := scaleL (Q4.ofQ 2) (mAb q s)

/-- `[a†a†]⁰`, `[ãã]⁰`. -/
def mCC0 : Fin 1 → St → List (St × Q4) := compM cnt1 1 (fun q q1 q2 => cgK 1 1 1 q q1 q2) mC mC
def mAA0 : Fin 1 → St → List (St × Q4) := compM cnt1 (-1) (fun q q1 q2 => cgK 1 1 1 q q1 q2) mAt mAt

/-- **hexpr's one-orbital operators on the four states.** -/
def opM : (o : Op) → Fin (o.rank + 1) → St → List (St × Q4)
  | .I => fun _ s => [(s, Q4.ofQ 1)]
  | .C => mC
  | .A => mAt
  | .CAS => compM cnt1 (-1) (fun q q1 q2 => cgK 1 1 1 q q1 q2) mC mAt
  | .CAT => compM cnt1 (-1) (fun q q1 q2 => cgK 1 1 0 q q1 q2) mC mAt
  | .CCS => fun q s => scaleL (Q4.ofQ (-1)) (mCC0 q s)
  | .AAS => mAA0
  | .CCA => fun q s => scaleL (Q4.ofQ (-1 / 2)) (compM cnt1 (-1) (fun q q1 q2 => cgK 0 1 0 q q1 q2) mCC0 mAt q s)
  | .CAA => fun q s => scaleL (Q4.ofQ (-1 / 2)) (compM cnt1 (-2) (fun q q1 q2 => cgK 1 0 0 q q1 q2) mC mAA0 q s)
  | .CCAA => fun q s => scaleL (Q4.ofQ (-1 / 2)) (compM cnt1 (-2) (fun q q1 q2 => cgK 0 0 0 q q1 q2) mCC0 mAA0 q s)

lemma sq111 : Q4.IsSq (Q4.sq (normK 1 1 1)) (normK 1 1 1) := by decide +kernel
lemma sq110 : Q4.IsSq (Q4.sq (normK 1 1 0)) (normK 1 1 0) := by decide +kernel
lemma sq010 : Q4.IsSq (Q4.sq (normK 0 1 0)) (normK 0 1 0) := by decide +kernel
lemma sq100 : Q4.IsSq (Q4.sq (normK 1 0 0)) (normK 1 0 0) := by decide +kernel
lemma sq000 : Q4.IsSq (Q4.sq (normK 0 0 0)) (normK 0 0 0) := by decide +kernel

lemma rep_CC0 : Rep FB1 CC0 mCC0 := rep_cplU rep_C rep_C 1 pS sq111
lemma rep_AA0 : Rep FB1 AA0 mAA0 := rep_cplU rep_At rep_At (-1) pS sq111

lemma evm1 : (Q4.ofQ (-1)).eval = (-1 : ℝ) := by rw [Q4.eval_ofQ]; norm_num
lemma evmh : (Q4.ofQ (-1 / 2)).eval = (-1 / 2 : ℝ) := by rw [Q4.eval_ofQ]; norm_num

theorem rep_op : ∀ o : Op, Rep FB1 o.blk (opM o)
  | .I => rep_I
  | .C => rep_C
  | .A => rep_At
  | .CAS => rep_cplU rep_C rep_At (-1) pS sq111
  | .CAT => rep_cplU rep_C rep_At (-1) pT sq110
  | .CCS => rep_smul rep_CC0 (Q4.ofQ (-1)) evm1
  | .AAS => rep_AA0
  | .CCA => rep_smul (rep_cplU rep_CC0 rep_At (-1) p01 sq010) (Q4.ofQ (-1 / 2)) evmh
  | .CAA => rep_smul (rep_cplU rep_C rep_AA0 (-2) p10 sq100) (Q4.ofQ (-1 / 2)) evmh
  | .CCAA => rep_smul (rep_cplU rep_CC0 rep_AA0 (-2) p00 sq000) (Q4.ofQ (-1 / 2)) evmh

/-! ### The tables -/

/-- Other lists for the same operator. -/
lemma rep_congr {F : Type} [AddCommGroup F] [Module ℂ F] {B : FB F} {n : ℕ} {O : Blk (V n) F}
    {f f' : Fin (n + 1) → B.S → List (B.S × Q4)} (h : Rep B O f)
    (hz : ∀ q s, isZero (f q s ++ scaleL (Q4.ofQ (-1)) (f' q s)) = true) : Rep B O f' := fun q s l' => by
  rw [h q s l', ← sub_eq_zero]
  have := B.sem_isZero l' (hz q s)
  rw [FB.sem_append, FB.sem_scale, Q4.eval_ofQ] at this
  rw [← this]
  push_cast
  module

/-- **hexpr's one-orbital operators by the table `opT`.** -/
theorem rep_opT (o : Op) : Rep FB1 o.blk (fun q s => opT o q s) := by
  cases o <;> exact rep_congr (rep_op _) (by decide +kernel)

/-- The unitary couplings: the table where it applies. -/
def cgT (a b p q : ℕ) (q1 : Fin (a + 1)) (q2 : Fin (b + 1)) : Q4 :=
  if cgIn a b p q then cgTab a b p q q1 q2 else cgK a b p q q1 q2

lemma cgTab_eq : ∀ a < 3, ∀ b < 5, ∀ p < 3, ∀ q < 7, ∀ (q1 : Fin (a + 1)) (q2 : Fin (b + 1)), cgIn a b p q →
    cgTab a b p q q1 q2 = cgK a b p q q1 q2 := by
  decide +kernel

theorem cgT_eq (a b p q : ℕ) (q1 : Fin (a + 1)) (q2 : Fin (b + 1)) : cgT a b p q q1 q2 = cgK a b p q q1 q2 := by
  unfold cgT
  split_ifs with h
  · have h' := h
    obtain ⟨h1, h2, h3, h4, -⟩ := h'
    exact cgTab_eq a (by omega) b (by omega) p (by omega) q (by omega) q1 q2 h
  · rfl

lemma isCg_coupT {a b θ : ℕ} (p : Lab a b θ) (hs : Q4.IsSq (Q4.sq (normK a b p.1)) (normK a b p.1)) :
    IsCg ((sysU.coup a b).b θ p) (fun q q1 q2 => cgT a b p.1 q q1 q2) := fun q => by
  rw [isCg_coup p hs q]
  simp only [cgT_eq]

/-! ### Many orbitals -/

/-- **The states of `m + 1` orbitals**: a state for each orbital, the highest orbital first. -/
noncomputable def fbS : ∀ m, FB (Sys.Sp (V 1) m)
  | 0 => FB1
  | m + 1 => FB1.prod (fbS m)

namespace Chain

/-- The label of the coupling at the orbital `m + 1`. -/
def pOf (c : Chain) (m : ℕ) : ℕ := ((c.op (m + 1)).rank + c.θ m - c.θ (m + 1)) / 2

/-- **The operator of a chain on the states**, orbital by orbital. -/
noncomputable def model (c : Chain) : ∀ m, Fin (c.θ m + 1) → (fbS m).S → List ((fbS m).S × Q4)
  | 0 => fun q s => opT (c.op 0) q s
  | m + 1 => prodM cnt1 (c.pB m) (fun q q1 q2 => cgT (c.op (m + 1)).rank (c.θ m) (c.pOf m) q q1 q2)
      (fun q s => opT (c.op (m + 1)) q s) (c.model m)

/-- The square roots of the norms of the couplings of the chain are in `Q4`. -/
def SqOk (c : Chain) (m : ℕ) : Prop :=
  ∀ j < m, Q4.IsSq (Q4.sq (normK (c.op (j + 1)).rank (c.θ j) (c.pOf j))) (normK (c.op (j + 1)).rank (c.θ j) (c.pOf j))

end Chain

/-- **The operator of a chain on the states of `m + 1` orbitals** is given by the lists `c.model m`. -/
theorem rep_chain (c : Chain) (h : c.Ok) : ∀ m, c.SqOk m →
    Rep (fbS m) (sysU.towerOp (a := fun j => (c.op j).rank) (A := fun j => (c.op j).blk) (fun j => (c.op j).comm)
      (θ := c.θ) (B₀ := (c.op 0).blk) (c.op 0).comm (c.lab h) c.pB m).1 (c.model m)
  | 0, _ => rep_opT (c.op 0)
  | m + 1, hs =>
    rep_prod (rep_opT (c.op (m + 1))) (rep_chain c h m fun j hj => hs j (Nat.lt_succ_of_lt hj)) (c.pB m)
      (isCg_coupT (c.lab h m) (hs m (Nat.lt_succ_self m)))

end Hexpr
