import LeanFS.HexprOpsU
import LeanFS.NineQ

/-!
# hexpr's reduction, computed (stage H3)

Sasaki's recursion (`tower_hexpr`) with hexpr's one-orbital operators (`HexprOpsU`) and the 9j as a rational number times
a square root (`NineQ`) gives the reduced elements of an operator chain between hexpr's CSFs as numbers `q √r` with `q`,
`r` rational, by a function that Lean can run:
* `SqQ` : the numbers `q √r` (`SqQ.eval`), with their product (`SqQ.eval_mul`).
* `Op` : hexpr's ten one-orbital operators, with their rank (`Op.rank`), the number of `a†`, `ã` (`Op.n`), the blocks
  (`Op.blk`) and the reduced elements `Op.valQ` (`Op.red`).
* `Chain` : an operator chain `Θ_k = (h_k Θ_{k-1})^{θ_k}`: the operators and the ranks.
* `redQ` : **the reduced element between two CSFs**, computed orbital by orbital:
  `(-1)^(n(Θ_{k-1}) n(f_k)) · r(g_k, h_k, f_k) · √([θ_k][Φ_k][g_k][Ψ_{k-1}]) {9j} ·` (the value below).
* `towerVal_eq`, `reduce_correct` : **`redQ` is the reduced element** of the chain between hexpr's orthonormal CSFs
  (`tower_phys`, `tower_orthonormal`), for every number of orbitals.
-/

open TensorProduct exteriorPower Corep

namespace Hexpr

open Su2Corep Su2Coupling RacahGeneral

/-- A number `q √r`. -/
structure SqQ where
  q : ℚ
  r : ℚ
deriving DecidableEq

namespace SqQ

noncomputable def eval (x : SqQ) : ℝ := x.q * √(x.r : ℝ)

def mul (x y : SqQ) : SqQ := ⟨x.q * y.q, x.r * y.r⟩

lemma eval_mul (x y : SqQ) (hx : 0 ≤ x.r) : (x.mul y).eval = x.eval * y.eval := by
  have h : (0 : ℝ) ≤ (x.r : ℝ) := by exact_mod_cast hx
  simp only [eval, mul]
  push_cast
  rw [Real.sqrt_mul h]
  ring

lemma eval_zero (r : ℚ) : (⟨0, r⟩ : SqQ).eval = 0 := by simp [eval]

lemma eval_one : (⟨1, 1⟩ : SqQ).eval = 1 := by simp [eval]

end SqQ

/-- hexpr's one-orbital operators. -/
inductive Op
  | I | C | A | CAS | CAT | CCS | AAS | CCA | CAA | CCAA
deriving DecidableEq

namespace Op

/-- The rank, doubled. -/
def rank : Op → ℕ
  | I => 0 | C => 1 | A => 1 | CAS => 0 | CAT => 2 | CCS => 0 | AAS => 0 | CCA => 1 | CAA => 1 | CCAA => 0

/-- The number of `a†` and `ã`. -/
def n : Op → ℕ
  | I => 0 | C => 1 | A => 1 | CAS => 2 | CAT => 2 | CCS => 2 | AAS => 2 | CCA => 3 | CAA => 3 | CCAA => 4

/-- The blocks. -/
noncomputable def blk : (o : Op) → Blk (V o.rank) (V 1)
  | I => Iop | C => Cb | A => At | CAS => xCAS | CAT => xCAT | CCS => xCCS | AAS => xAAS | CCA => xCCA | CAA => xCAA
  | CCAA => xCCAA

lemma comm : ∀ (o : Op) (k k' : ℕ), Comm ((spin o.rank).tprod (ext1 k)) (ext1 k') (o.blk k k')
  | I => comm_Iop | C => hCb | A => comm_xA | CAS => comm_xCAS | CAT => comm_xCAT | CCS => comm_xCCS
  | AAS => comm_xAAS | CCA => comm_xCCA | CAA => comm_xCAA | CCAA => comm_xCCAA

/-- **The reduced elements** between the states of `l` and `l'` electrons. -/
def valQ : Op → ℕ → ℕ → SqQ
  | I, l, l' => if l' = l then ⟨1, 1⟩ else ⟨0, 1⟩
  | C, l, l' => if l = 0 ∧ l' = 1 then ⟨1, 1⟩ else if l = 1 ∧ l' = 2 then ⟨1, 2⟩ else ⟨0, 1⟩
  | A, l, l' => if l = 1 ∧ l' = 0 then ⟨1, 2⟩ else if l = 2 ∧ l' = 1 then ⟨-1, 1⟩ else ⟨0, 1⟩
  | CAS, l, l' => if l = 1 ∧ l' = 1 then ⟨-1 / 2, 2⟩ else if l = 2 ∧ l' = 2 then ⟨-1, 2⟩ else ⟨0, 1⟩
  | CAT, l, l' => if l = 1 ∧ l' = 1 then ⟨1 / 2, 6⟩ else ⟨0, 1⟩
  | CCS, l, l' => if l = 0 ∧ l' = 2 then ⟨-1, 2⟩ else ⟨0, 1⟩
  | AAS, l, l' => if l = 2 ∧ l' = 0 then ⟨-1, 2⟩ else ⟨0, 1⟩
  | CCA, l, l' => if l = 1 ∧ l' = 2 then ⟨-1, 1⟩ else ⟨0, 1⟩
  | CAA, l, l' => if l = 2 ∧ l' = 1 then ⟨1 / 2, 2⟩ else ⟨0, 1⟩
  | CCAA, l, l' => if l = 2 ∧ l' = 2 then ⟨1, 1⟩ else ⟨0, 1⟩

lemma valQ_nonneg (o : Op) (l l' : ℕ) : 0 ≤ (o.valQ l l').r := by
  cases o <;> simp only [valQ] <;> split_ifs <;> norm_num


/-- **The reduced elements of hexpr's one-orbital operators.** -/
theorem red (o : Op) : sysU.RedIs (physD DOrbN) o.comm (fun l l' _ _ _ _ _ => (o.valQ l l').eval) := by
  cases o
  · intro l l' y r' x s t w
    have h := red_I l l' y r' x s t w
    refine h.trans ?_
    congr 2
    simp only [valQ]
    split_ifs <;> simp [SqQ.eval]
  · intro l l' y r' x s t w
    have h := red_C l l' y r' x s t w
    refine h.trans ?_
    congr 2
    simp only [valQ]
    split_ifs <;> simp [SqQ.eval]
  · intro l l' y r' x s t w
    have h := red_xA l l' y r' x s t w
    refine h.trans ?_
    congr 2
    simp only [valQ]
    split_ifs <;> simp [SqQ.eval]
  · intro l l' y r' x s t w
    have h := red_xCAS l l' y r' x s t w
    refine h.trans ?_
    congr 2
    simp only [valQ]
    split_ifs <;> simp [SqQ.eval]
    ring
  · intro l l' y r' x s t w
    have h := red_xCAT l l' y r' x s t w
    refine h.trans ?_
    congr 2
    simp only [valQ]
    split_ifs <;> simp [SqQ.eval]
    ring
  · intro l l' y r' x s t w
    have h := red_xCCS l l' y r' x s t w
    refine h.trans ?_
    congr 2
    simp only [valQ]
    split_ifs <;> simp [SqQ.eval]
  · intro l l' y r' x s t w
    have h := red_xAAS l l' y r' x s t w
    refine h.trans ?_
    congr 2
    simp only [valQ]
    split_ifs <;> simp [SqQ.eval]
  · intro l l' y r' x s t w
    have h := red_xCCA l l' y r' x s t w
    refine h.trans ?_
    congr 2
    simp only [valQ]
    split_ifs <;> simp [SqQ.eval]
  · intro l l' y r' x s t w
    have h := red_xCAA l l' y r' x s t w
    refine h.trans ?_
    congr 2
    simp only [valQ]
    split_ifs <;> simp [SqQ.eval]
    ring
  · intro l l' y r' x s t w
    have h := red_xCCAA l l' y r' x s t w
    refine h.trans ?_
    congr 2
    simp only [valQ]
    split_ifs <;> simp [SqQ.eval]

end Op

end Hexpr

/-! ### Chains and the reduction -/

namespace Hexpr

open Su2Corep Su2Coupling RacahGeneral

/-- **An operator chain** `Θ_k = (h_k Θ_{k-1})^{θ_k}`: the operator `op k` on the orbital `k` (from `0`), and the rank
`th k` after the orbital `k + 1`. -/
structure Chain where
  op : ℕ → Op
  th : ℕ → ℕ

namespace Chain

/-- The rank after the orbital `m`. -/
def θ (c : Chain) : ℕ → ℕ
  | 0 => (c.op 0).rank
  | m + 1 => c.th m

/-- The number of `a†` and `ã` on the orbitals `0, …, m`. -/
def pB (c : Chain) : ℕ → ℕ
  | 0 => (c.op 0).n
  | m + 1 => c.pB m + (c.op (m + 1)).n

/-- The couplings of the chain exist. -/
def Ok (c : Chain) : Prop := ∀ m, IsTri (c.op (m + 1)).rank (c.θ m) (c.θ (m + 1))

end Chain

/-- **The reduced element of a chain between two CSFs**, computed orbital by orbital. -/
def redQ (c : Chain) : ∀ (m l l' y : ℕ), Sys.RS (L := Lab) ROrb m l' y → ∀ x : ℕ, Sys.RS (L := Lab) ROrb m l x → SqQ
  | 0, l, l', _, _, _, _ => (c.op 0).valQ l l'
  | m + 1, _, _, Ψk, ⟨j, g, _, Ψ', s', _⟩, Φk, ⟨i, f, _, Φ, s₂, _⟩ =>
    (((⟨(-1) ^ (c.pB m * i.1.1), 1⟩ : SqQ).mul ((c.op (m + 1)).valQ i.1.1 j.1.1)).mul
      (redQ c m i.1.2 j.1.2 Ψ' s' Φ s₂)).mul
      ⟨ninejQ (c.op (m + 1)).rank (c.θ m) (c.θ (m + 1)) f Φ Φk g Ψ' Ψk,
        ((c.θ (m + 1) + 1) * (Φk + 1) * (g + 1) * (Ψ' + 1) : ℕ) *
          ninejRad (c.op (m + 1)).rank (c.θ m) (c.θ (m + 1)) f Φ Φk g Ψ' Ψk⟩

end Hexpr

/-! ### The reduction is right -/

namespace RacahGeneral

lemma ninejQ_zero_col1 {a b c d e f g h i : ℕ} (hn : ¬ IsTri a d g) : ninejQ a b c d e f g h i = 0 := by
  refine Finset.sum_eq_zero fun k _ => ?_
  have z : racah6T g h i k a d = 0 := by
    rw [racah6T, ite_eq_right]
    rintro ⟨-, h2, -, -⟩
    exact hn (by unfold IsTri at h2 ⊢; omega)
  rw [z]
  ring

lemma ninejQ_zero_col2 {a b c d e f g h i : ℕ} (hn : ¬ IsTri b e h) : ninejQ a b c d e f g h i = 0 := by
  refine Finset.sum_eq_zero fun k _ => ?_
  have z : racah6T d e f b k h = 0 := by
    rw [racah6T, ite_eq_right]
    rintro ⟨-, -, h3, -⟩
    exact hn h3
  rw [z]
  ring

lemma ninejRad_nonneg (a b c d e f g h i : ℕ) : 0 ≤ ninejRad a b c d e f g h i :=
  mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (tri_nonneg _ _ _) (tri_nonneg _ _ _)) (tri_nonneg _ _ _))
    (tri_nonneg _ _ _)) (tri_nonneg _ _ _)) (tri_nonneg _ _ _)

end RacahGeneral

namespace Hexpr

open Su2Corep Su2Coupling RacahGeneral

lemma redQ_nonneg (c : Chain) : ∀ (m l l' y : ℕ) (r' : Sys.RS (L := Lab) ROrb m l' y) (x : ℕ)
    (r : Sys.RS (L := Lab) ROrb m l x), 0 ≤ (redQ c m l l' y r' x r).r
  | 0, l, l', _, _, _, _ => (c.op 0).valQ_nonneg l l'
  | m + 1, _, _, _, ⟨_, _, _, _, s', _⟩, _, ⟨_, _, _, _, s₂, _⟩ =>
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_one ((c.op (m + 1)).valQ_nonneg _ _)) (redQ_nonneg c m _ _ _ s' _ s₂))
      (mul_nonneg (Nat.cast_nonneg _) (ninejRad_nonneg _ _ _ _ _ _ _ _ _))

/-- **`redQ` is the product of the factors of Sasaki's recursion** for the unitary couplings. -/
theorem towerVal_eq (c : Chain) (s : ∀ m, Lab (c.op (m + 1)).rank (c.θ m) (c.θ (m + 1))) :
    ∀ (m l l' y : ℕ) (r' : Sys.RS (L := Lab) ROrb m l' y) (x : ℕ) (r : Sys.RS (L := Lab) ROrb m l x)
      (top : Lab (c.θ m) x y),
      sysU.towerVal (a := fun j => (c.op j).rank) (θ := c.θ) s c.pB
          (fun j l l' _ _ _ _ _ => ((c.op j).valQ l l').eval) (fun l l' _ _ _ _ _ => ((c.op 0).valQ l l').eval)
          m l l' y r' x r top = (redQ c m l l' y r' x r).eval := by
  intro m
  induction m with
  | zero => intro l l' y r' x r top; rfl
  | succ m ih =>
    rintro n n' Ψk ⟨j, g, r', Ψ', s', t'⟩ Φk ⟨i, f, s₀, Φ, s₂, tk⟩ top
    change sysU.stepVal (s m) (c.pB m) _ _ n n' Ψk ⟨j, g, r', Ψ', s', t'⟩ Φk ⟨i, f, s₀, Φ, s₂, tk⟩ top = _
    rw [stepU]
    simp only [ih]
    have hv := (c.op (m + 1)).valQ_nonneg i.1.1 j.1.1
    have hp := redQ_nonneg c m i.1.2 j.1.2 Ψ' s' Φ s₂
    have eR : (redQ c (m + 1) n n' Ψk ⟨j, g, r', Ψ', s', t'⟩ Φk ⟨i, f, s₀, Φ, s₂, tk⟩).eval =
        (-1) ^ (c.pB m * i.1.1) * ((c.op (m + 1)).valQ i.1.1 j.1.1).eval * (redQ c m i.1.2 j.1.2 Ψ' s' Φ s₂).eval *
          ((ninejQ (c.op (m + 1)).rank (c.θ m) (c.θ (m + 1)) f Φ Φk g Ψ' Ψk : ℝ) *
            √((((c.θ (m + 1) + 1) * (Φk + 1) * (g + 1) * (Ψ' + 1) : ℕ) : ℝ) *
              (ninejRad (c.op (m + 1)).rank (c.θ m) (c.θ (m + 1)) f Φ Φk g Ψ' Ψk : ℝ))) := by
      rw [redQ, SqQ.eval_mul _ _ (mul_nonneg (mul_nonneg zero_le_one hv) hp),
        SqQ.eval_mul _ _ (mul_nonneg zero_le_one hv), SqQ.eval_mul _ _ zero_le_one]
      simp [SqQ.eval]
    rw [eR]
    by_cases hta : IsTri (c.op (m + 1)).rank f g
    · by_cases htb : IsTri (c.θ m) Φ Ψ'
      · have ta := labOfIsTri hta
        have tb := labOfIsTri htb
        rw [Fintype.sum_eq_single ta (fun q hq => absurd (sysSU2.uniq q ta) hq),
          Fintype.sum_eq_single tb (fun q hq => absurd (sysSU2.uniq q tb) hq), nineSum_eq (s m) tk top ta tb t',
          ninej_eq_Q (isTri_of_lab (s m)) (isTri_of_lab tk) (isTri_of_lab t') hta htb (isTri_of_lab top),
          Real.sqrt_mul (Nat.cast_nonneg _)]
        ring
      · have : IsEmpty (Lab (c.θ m) Φ Ψ') := ⟨fun q => htb (isTri_of_lab q)⟩
        rw [ninejQ_zero_col2 htb]
        simp
    · have : IsEmpty (Lab (c.op (m + 1)).rank f g) := ⟨fun q => hta (isTri_of_lab q)⟩
      rw [ninejQ_zero_col1 hta]
      simp

end Hexpr

/-! ### The theorem, and an example -/

namespace Hexpr

open Su2Corep Su2Coupling RacahGeneral

/-- The couplings of a chain. -/
def Chain.lab (c : Chain) (h : c.Ok) (m : ℕ) : Lab (c.op (m + 1)).rank (c.θ m) (c.θ (m + 1)) := labOfIsTri (h m)

/-- Sasaki's recursion for a chain of hexpr's operators (`tower_hexpr`). -/
theorem tower_chain (c : Chain) (h : c.Ok) (m : ℕ) :
    sysU.RedIs (sysU.DS (physD DOrbN) m)
      (sysU.towerOp (a := fun j => (c.op j).rank) (A := fun j => (c.op j).blk) (fun j => (c.op j).comm) (θ := c.θ)
        (B₀ := (c.op 0).blk) (c.op 0).comm (c.lab h) c.pB m).2
      (sysU.towerVal (a := fun j => (c.op j).rank) (θ := c.θ) (c.lab h) c.pB
        (fun j l l' _ _ _ _ _ => ((c.op j).valQ l l').eval) (fun l l' _ _ _ _ _ => ((c.op 0).valQ l l').eval) m) :=
  tower_hexpr (physD DOrbN) (a := fun j => (c.op j).rank) (A := fun j => (c.op j).blk)
    (fun j => (c.op j).comm) (θ := c.θ) (B₀ := (c.op 0).blk) (c.op 0).comm (c.lab h) c.pB
    (vA := fun j l l' _ _ _ _ _ => ((c.op j).valQ l l').eval) (vB₀ := fun l l' _ _ _ _ _ => ((c.op 0).valQ l l').eval)
    (fun j => (c.op j).red) (c.op 0).red m

/-- **hexpr's reduction is right**: for every number of orbitals, the reduced elements of the operator chain
(`towerOp`: the operators `c.op` on the orbitals, coupled to the ranks `c.θ` with the unitary couplings) between hexpr's
orthonormal CSFs (`tower_phys`, `tower_orthonormal`) are the numbers `redQ`. -/
theorem reduce_correct (c : Chain) (h : c.Ok) (m : ℕ) :
    sysU.RedIs (sysU.DS (physD DOrbN) m)
      (sysU.towerOp (a := fun j => (c.op j).rank) (A := fun j => (c.op j).blk) (fun j => (c.op j).comm) (θ := c.θ)
        (B₀ := (c.op 0).blk) (c.op 0).comm (c.lab h) c.pB m).2
      (fun l l' y r' x r _ => (redQ c m l l' y r' x r).eval) := by
  intro l l' y r' x r top w
  refine (tower_chain c h m l l' y r' x r top w).trans ?_
  rw [towerVal_eq c (c.lab h) m l l' y r' x r top]

/-- The state of one orbital with `k` electrons. -/
def st (k : ℕ) (hk : k ≤ 2) : Sys.RS (L := Lab) ROrb 0 k (chOrb k) := r0 k (cnt_pos hk)

/-- One more orbital with `k` electrons, coupled to the spin `z/2`. -/
def stp {m n₀ y : ℕ} (k : ℕ) (hk : k ≤ 2) (prev : Sys.RS (L := Lab) ROrb m n₀ y) (z : ℕ) (h : IsTri (chOrb k) y z) :
    Sys.RS (L := Lab) ROrb (m + 1) (k + n₀) z :=
  ⟨⟨(k, n₀), by simp⟩, chOrb k, r0 k (cnt_pos hk), y, prev, labOfIsTri h⟩

/-- The spin density on the lowest of three orbitals (the second worked example of the paper on the spin-dependent
operators): `⟨(u,u,u) 3/2 ‖ [a†ã]¹ on orbital 1 ‖ (u,d,u) 1/2⟩`. Here `redQ = q √r` with `q > 0`, `q² r = 1/2`; the
reduced element of Edmonds is `(-1)^(k+S'-S) √[S']` times it, `√2`. -/
def exChain : Chain := ⟨fun j => if j = 0 then Op.CAT else Op.I, fun _ => 2⟩

def exBra : Sys.RS (L := Lab) ROrb 2 3 3 :=
  stp 1 (by decide) (stp 1 (by decide) (st 1 (by decide)) 2 (by decide)) 3 (by decide)

def exKet : Sys.RS (L := Lab) ROrb 2 3 1 :=
  stp 1 (by decide) (stp 1 (by decide) (st 1 (by decide)) 0 (by decide)) 1 (by decide)

example : 0 < (redQ exChain 2 3 3 3 exBra 1 exKet).q ∧
    (redQ exChain 2 3 3 3 exBra 1 exKet).q ^ 2 * (redQ exChain 2 3 3 3 exBra 1 exKet).r = 1 / 2 := by
  decide +kernel

/-- The first worked example of the same paper: `⟨(u,d,f) 0 ‖ (a†₃ ã₁)¹ ‖ (f,u,u) 1⟩`, the chain `ã, 1, a†` with the
ranks `1/2, 1/2, 1`. Here `redQ = √(3/2)`, and the reduced element of Edmonds is `(-1)^(1+0-1) √1` times it. -/
def exChain1 : Chain := ⟨fun j => if j = 0 then Op.A else if j = 2 then Op.C else Op.I, fun m => if m = 0 then 1 else 2⟩

def exBraUDF : Sys.RS (L := Lab) ROrb 2 4 0 :=
  stp 2 (by decide) (stp 1 (by decide) (st 1 (by decide)) 0 (by decide)) 0 (by decide)

def exKetFUU : Sys.RS (L := Lab) ROrb 2 4 2 :=
  stp 1 (by decide) (stp 1 (by decide) (st 2 (by decide)) 1 (by decide)) 2 (by decide)

example : 0 < (redQ exChain1 2 4 4 0 exBraUDF 2 exKetFUU).q ∧
    (redQ exChain1 2 4 4 0 exBraUDF 2 exKetFUU).q ^ 2 * (redQ exChain1 2 4 4 0 exBraUDF 2 exKetFUU).r = 3 / 2 := by
  decide +kernel

/-- The three-orbital example of the paper on hexpr: `⟨(u,d,f) ‖ (a†₃ ã₁)⁰ ‖ (f,u,d)⟩`, the chain `ã, 1, a†` with the
ranks `1/2, 1/2, 0`. The product of the three factors `L_k` is `1/√2` (with the factor `-√2` of `Ĥ₁` the coefficient of
`h₃₁` is `-1`). -/
def exChain0 : Chain := ⟨fun j => if j = 0 then Op.A else if j = 2 then Op.C else Op.I, fun m => if m = 0 then 1 else 0⟩

def exKetFUD : Sys.RS (L := Lab) ROrb 2 4 0 :=
  stp 1 (by decide) (stp 1 (by decide) (st 2 (by decide)) 1 (by decide)) 0 (by decide)

example : 0 < (redQ exChain0 2 4 4 0 exBraUDF 0 exKetFUD).q ∧
    (redQ exChain0 2 4 4 0 exBraUDF 0 exKetFUD).q ^ 2 * (redQ exChain0 2 4 4 0 exBraUDF 0 exKetFUD).r = 1 / 2 := by
  decide +kernel

/-- The second pair of that section: `⟨(u,e,u) ‖ (a†₃ ã₂)⁰ ‖ (u,u,e)⟩` (triplets), orbital 1 outside the loop:
`L₁ = L₂ = 1`, `L₃ = -1/√2`. -/
def exChain32 : Chain := ⟨fun j => if j = 1 then Op.A else if j = 2 then Op.C else Op.I, fun m => if m = 0 then 1 else 0⟩

def exBraUEU : Sys.RS (L := Lab) ROrb 2 2 2 :=
  stp 1 (by decide) (stp 0 (by decide) (st 1 (by decide)) 1 (by decide)) 2 (by decide)

def exKetUUE : Sys.RS (L := Lab) ROrb 2 2 2 :=
  stp 0 (by decide) (stp 1 (by decide) (st 1 (by decide)) 2 (by decide)) 2 (by decide)

example : (redQ exChain32 2 2 2 2 exBraUEU 2 exKetUUE).q < 0 ∧
    (redQ exChain32 2 2 2 2 exBraUEU 2 exKetUUE).q ^ 2 * (redQ exChain32 2 2 2 2 exBraUEU 2 exKetUUE).r = 1 / 2 := by
  decide +kernel

end Hexpr
