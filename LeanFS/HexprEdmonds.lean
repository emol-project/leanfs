import LeanFS.HexprFock
import LeanFS.TensorSwap

/-!
# From the table to the reduced elements between CSFs (stage H7)

* `chainBlk_red` : the reduced element of the operator of a chain (`chainBlk`) between hexpr's CSFs is `redQ`
  (`reduce_correct` with the rank written as `K`).
* `Row.red` : **for a row that holds as an identity of operators, the reduced element of the two-electron spin tensor
  `O^{(k₁k₂)K}(ijkl)` between two CSFs is the combination `∑_c coef_c redQ(chain c)`** of the table (`Row.redR`).
* `swapU`, `commU_b` : the exchange of a unitary coupling is `(-1)^p`, `p = (x + y - z)/2`.
* `Row.red_ket_first`, `Row.edmR`, `Row.edmonds` : with the ket coupled first, `S ⊗ K → S'`, the reduced element takes
  the sign `(-1)^{(S + K - S')}`, and `√(2S'+1)` times it is `edmR`. For an integer rank `K` this is the reduced element
  of Edmonds (5.4.1), `⟨S'M'|T^K_q|SM⟩ = ⟨S M K q|S'M'⟩ ⟨S'‖T^K‖S⟩ / √(2S'+1)`, when the unitary couplings are read
  as Clebsch–Gordan coefficients of Condon and Shortley (their values: `cgK`, `isCg_coup`).
-/

open TensorProduct exteriorPower Corep

namespace Sys

variable {G : Type*} [Group G] {anti : G → Bool} {C : Type*} [DecidableEq C] {X : C → Type*}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)] {τ : ∀ x, Cor anti (X x)}
variable {L : C → C → C → Type*} [∀ x y z, Fintype (L x y z)] [∀ x y z, DecidableEq (L x y z)]
variable [∀ x y, Fintype (Σ z, L x y z)] (S : Sys τ L)

/-- The exchange on the embeddings of the couplings. -/
lemma comm_b_swap {a b c : C} (s : L a b c) (s' : L b a c) {sw : ℝ} (hs : S.IsSwap s s' sw) (v : X c) :
    TensorProduct.comm ℂ (X a) (X b) ((S.coup a b).b c s v) = (sw : ℂ) • (S.coup b a).b c s' v := by
  rw [IsSwap.comm_b (s := fun _ => sw) (fun q => by rw [S.uniq q s']; exact hs) v,
    Finset.sum_eq_single s' (fun q _ hq => absurd (S.uniq q s') hq) (by simp)]

end Sys

namespace Hexpr

open Su2Corep Su2Coupling RacahGeneral

/-! ### The exchange of a unitary coupling -/

lemma lab_val_swap {x y z : ℕ} (p : Lab x y z) (q : Lab y x z) : (q.1 : ℕ) = p.1 := by
  have := lab_le q; have := lab_le p; have := p.2; have := q.2; simp [chan] at *; omega

/-- **The exchange of a unitary coupling is `(-1)^p`.** -/
theorem swapU {x y z : ℕ} (p : Lab x y z) (q : Lab y x z) : sysU.IsSwap p q ((-1) ^ (p.1 : ℕ)) := by
  obtain ⟨s, hs⟩ := sysSU2.exists_swap p q
  have hv := swap_value p q hs
  intro v
  have ha : (sysU.coup y x).a z q = ((mu y x q.1 : ℝ) : ℂ) • (sysSU2.coup y x).a z q := sysSU2.scale_a _ _ y x z q
  have hb : (sysU.coup x y).b z p = (((mu x y p.1)⁻¹ : ℝ) : ℂ) • (sysSU2.coup x y).b z p := sysSU2.scale_b _ _ x y z p
  rw [ha, hb, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, map_smul, hs v, smul_smul, smul_smul,
    lab_val_swap p q, mu_comm y x, hv]
  congr 1
  have h0 := (mu_pos x y p.1).ne'
  push_cast
  field_simp
  exact div_self (by exact_mod_cast h0)

lemma commU_b {x y z : ℕ} (p : Lab x y z) (q : Lab y x z) (v : V z) :
    TensorProduct.comm ℂ (V x) (V y) ((sysU.coup x y).b z p v)
      = (((-1 : ℝ) ^ (p.1 : ℕ) : ℝ) : ℂ) • (sysU.coup y x).b z q v :=
  sysU.comm_b_swap p q (swapU p q) v

/-! ### The reduced elements -/

section Red

variable {m l l' y x : ℕ}

/-- The reduced element of the operator of a chain, the rank written as `K`. -/
theorem chainBlk_red (c : Chain) (hok : c.Ok) {K : ℕ} (hθ : c.θ m = K) (r' : Sys.RS (L := Lab) ROrb m l' y)
    (r : Sys.RS (L := Lab) ROrb m l x) (top : Lab K x y) (w : V y) :
    (sysU.DS (physD DOrbN) m l').a y r' (chainBlk c m K l l'
      (((sysU.DS (physD DOrbN) m l).b x r).lTensor (V K) ((sysU.coup K x).b y top w)))
      = (((redQ c m l l' y r' x r).eval : ℝ) : ℂ) • w := by
  subst hθ
  have h := reduce_correct c hok m l l' y r' x r top w
  rw [rmat_apply] at h
  unfold chainBlk
  rw [dite_eq_left ⟨hok, rfl⟩]
  exact h

/-- The combination of the reduced elements of the chains of a row. -/
noncomputable def Row.redR (rw : Row) (l l' y : ℕ) (r' : Sys.RS (L := Lab) ROrb rw.m l' y) (x : ℕ)
    (r : Sys.RS (L := Lab) ROrb rw.m l x) : ℝ :=
  (rw.chs.map fun c => (coefQ c.1).eval * (redQ (mkChain c.2.1 c.2.2 rw.K) rw.m l l' y r' x r).eval).sum

/-- **The reduced element of the two-electron spin tensor of a row** between two CSFs is the combination of the
table. -/
theorem Row.red (rw : Row) (hv : rw.Valid) (he : tgtBlk rw.m rw.k1 rw.k2 rw.K rw.i rw.j rw.k rw.l = rw.rhsBlk)
    (r' : Sys.RS (L := Lab) ROrb rw.m l' y) (r : Sys.RS (L := Lab) ROrb rw.m l x) (top : Lab rw.K x y) (w : V y) :
    (sysU.DS (physD DOrbN) rw.m l').a y r' (tgtBlk rw.m rw.k1 rw.k2 rw.K rw.i rw.j rw.k rw.l l l'
      (((sysU.DS (physD DOrbN) rw.m l).b x r).lTensor (V rw.K) ((sysU.coup rw.K x).b y top w)))
      = ((rw.redR l l' y r' x r : ℝ) : ℂ) • w := by
  rw [he]
  obtain ⟨-, -, -, -, -, -, hc⟩ := hv
  unfold Row.rhsBlk Row.redR
  have key : ∀ L : List ((ℤ × ℕ × ℕ) × List Op × List ℕ), (∀ c ∈ L, Row.ChOk rw.m rw.K c) →
      (sysU.DS (physD DOrbN) rw.m l').a y r' ((L.map fun c => (((coefQ c.1).eval : ℝ) : ℂ) •
        chainBlk (mkChain c.2.1 c.2.2 rw.K) rw.m rw.K l l').sum
          (((sysU.DS (physD DOrbN) rw.m l).b x r).lTensor (V rw.K) ((sysU.coup rw.K x).b y top w)))
        = (((L.map fun c => (coefQ c.1).eval *
            (redQ (mkChain c.2.1 c.2.2 rw.K) rw.m l l' y r' x r).eval).sum : ℝ) : ℂ) • w := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons c L ih =>
      intro hL
      obtain ⟨hO, hT, hK, hT', -, -⟩ := hL c List.mem_cons_self
      rw [List.map_cons, List.sum_cons, LinearMap.add_apply, map_add, LinearMap.smul_apply, map_smul,
        chainBlk_red _ (mkChain_ok hO hT hK hT') hK r' r top w, ih fun d hd => hL d (List.mem_cons_of_mem _ hd),
        List.map_cons, List.sum_cons, smul_smul, ← add_smul]
      push_cast
      rfl
  exact key rw.chs hc

/-- The same with the ket coupled first, `S ⊗ K → S'`: the sign `(-1)^p`, `p = (S + K - S')` (not doubled). -/
theorem Row.red_ket_first (rw : Row) (hv : rw.Valid)
    (he : tgtBlk rw.m rw.k1 rw.k2 rw.K rw.i rw.j rw.k rw.l = rw.rhsBlk) (r' : Sys.RS (L := Lab) ROrb rw.m l' y)
    (r : Sys.RS (L := Lab) ROrb rw.m l x) (top : Lab x rw.K y) (w : V y) :
    (sysU.DS (physD DOrbN) rw.m l').a y r' (tgtBlk rw.m rw.k1 rw.k2 rw.K rw.i rw.j rw.k rw.l l l'
      (((sysU.DS (physD DOrbN) rw.m l).b x r).lTensor (V rw.K)
        (TensorProduct.comm ℂ (V x) (V rw.K) ((sysU.coup x rw.K).b y top w))))
      = (((-1) ^ (top.1 : ℕ) * rw.redR l l' y r' x r : ℝ) : ℂ) • w := by
  have ht : IsTri rw.K x y := by
    have := isTri_of_lab top
    unfold IsTri at this ⊢
    omega
  rw [commU_b top (labOfIsTri ht) w, map_smul, map_smul, map_smul, Row.red rw hv he r' r (labOfIsTri ht) w, smul_smul]
  push_cast
  rfl

/-- `(-1)^{S + K - S'} √(2S'+1)` times the combination of the table: for an integer rank, **the reduced element of
Edmonds**. -/
noncomputable def Row.edmR (rw : Row) (l l' y : ℕ) (r' : Sys.RS (L := Lab) ROrb rw.m l' y) (x : ℕ)
    (r : Sys.RS (L := Lab) ROrb rw.m l x) : ℝ :=
  (-1) ^ ((x + rw.K - y) / 2) * √((y + 1 : ℕ) : ℝ) * rw.redR l l' y r' x r

theorem Row.edmonds (rw : Row) (hv : rw.Valid)
    (he : tgtBlk rw.m rw.k1 rw.k2 rw.K rw.i rw.j rw.k rw.l = rw.rhsBlk) (r' : Sys.RS (L := Lab) ROrb rw.m l' y)
    (r : Sys.RS (L := Lab) ROrb rw.m l x) (top : Lab x rw.K y) (w : V y) :
    ((√((y + 1 : ℕ) : ℝ) : ℝ) : ℂ) • (sysU.DS (physD DOrbN) rw.m l').a y r'
      (tgtBlk rw.m rw.k1 rw.k2 rw.K rw.i rw.j rw.k rw.l l l'
        (((sysU.DS (physD DOrbN) rw.m l).b x r).lTensor (V rw.K)
          (TensorProduct.comm ℂ (V x) (V rw.K) ((sysU.coup x rw.K).b y top w))))
      = ((rw.edmR l l' y r' x r : ℝ) : ℂ) • w := by
  have hp : (top.1 : ℕ) = (x + rw.K - y) / 2 := by
    have := lab_le top; have := top.2; simp [chan] at *; omega
  rw [Row.red_ket_first rw hv he r' r top w, smul_smul, Row.edmR, hp]
  congr 1
  push_cast
  ring

end Red

end Hexpr
