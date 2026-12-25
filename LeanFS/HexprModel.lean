import LeanFS.HexprReduce

/-!
# Operators on the Fock space, computed (stage H5, the frame)

To compare operators built in different ways (hexpr's chain table) their action on a basis of the Fock space is
computed by functions that Lean can run:
* `Q4` : the numbers `a + b√2 + c√3 + d√6` with rational `a, b, c, d` (`Q4.eval`, a ring homomorphism on these).
* `FB` : a basis of the exterior powers of a space, by states with a number of electrons (`FB.vec`); `FB.prod` : the
  states of two sets of orbitals together.
* `Rep B O f` : the blocks `O` act on the basis as the lists `f` say: `O (v_q ⊗ e_s) = ∑ c e_s'` over `(s', c) ∈ f q s`.
* `rep_prod` : the operator of two sets of orbitals with a coupling (`orbProd`, a step of the tower);
  `rep_comp` : a product on the same orbitals (`compBlk`); `rep_smul` : a multiple.
* `rep_ext` : **operators with the same lists are equal** (the lists compared by `isZero`, which Lean can decide).
-/

open TensorProduct exteriorPower Corep

namespace Hexpr

open Su2Corep Su2Coupling RacahGeneral

/-- A number `a + b√2 + c√3 + d√6`. -/
structure Q4 where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
deriving DecidableEq

namespace Q4

def zero : Q4 := ⟨0, 0, 0, 0⟩

def ofQ (x : ℚ) : Q4 := ⟨x, 0, 0, 0⟩

def add (x y : Q4) : Q4 := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩

def neg (x : Q4) : Q4 := ⟨-x.a, -x.b, -x.c, -x.d⟩

def mul (x y : Q4) : Q4 :=
  ⟨x.a * y.a + 2 * (x.b * y.b) + 3 * (x.c * y.c) + 6 * (x.d * y.d),
    x.a * y.b + x.b * y.a + 3 * (x.c * y.d + x.d * y.c),
    x.a * y.c + x.c * y.a + 2 * (x.b * y.d + x.d * y.b),
    x.a * y.d + x.d * y.a + x.b * y.c + x.c * y.b⟩

noncomputable def eval (x : Q4) : ℝ := x.a + x.b * √2 + x.c * √3 + x.d * (√2 * √3)

@[simp] lemma eval_zero : zero.eval = 0 := by simp [eval, zero]

@[simp] lemma eval_ofQ (x : ℚ) : (ofQ x).eval = x := by simp [eval, ofQ]

lemma eval_add (x y : Q4) : (x.add y).eval = x.eval + y.eval := by
  simp only [eval, add]
  push_cast
  ring

lemma eval_neg (x : Q4) : x.neg.eval = -x.eval := by
  simp only [eval, neg]
  push_cast
  ring

lemma eval_mul (x y : Q4) : (x.mul y).eval = x.eval * y.eval := by
  have h2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  simp only [eval, mul]
  push_cast
  linear_combination (-(x.b * y.b : ℝ) - 3 * x.d * y.d - √3 * (x.b * y.d + x.d * y.b)) * h2 +
    (-(x.c * y.c : ℝ) - √2 ^ 2 * x.d * y.d - √2 * (x.c * y.d + x.d * y.c)) * h3

lemma mul_one (x : Q4) : x.mul (ofQ 1) = x := by
  cases x
  simp [mul, ofQ]

lemma one_mul (x : Q4) : (ofQ 1).mul x = x := by
  cases x
  simp [mul, ofQ]

/-- A candidate for `√r`: one of `t`, `t√2`, `t√3`, `t√6` with `t` rational. -/
def sq (r : ℚ) : Q4 :=
  let m := r.num.toNat * r.den
  let t (u : ℕ) : ℚ := match (List.range (m + 1)).find? (fun t => u * t * t = m) with
    | some t => (t : ℚ) / r.den
    | none => 0
  if t 1 ≠ 0 then ⟨t 1, 0, 0, 0⟩ else if t 2 ≠ 0 then ⟨0, t 2, 0, 0⟩ else if t 3 ≠ 0 then ⟨0, 0, t 3, 0⟩
  else ⟨0, 0, 0, t 6⟩

/-- `x` is `√r`, in a form that can be decided. -/
def IsSq (x : Q4) (r : ℚ) : Prop := 0 ≤ x.a ∧ 0 ≤ x.b ∧ 0 ≤ x.c ∧ 0 ≤ x.d ∧ x.mul x = ofQ r

instance (x : Q4) (r : ℚ) : Decidable (IsSq x r) := by unfold IsSq; infer_instance

lemma eval_sq {x : Q4} {r : ℚ} (h : IsSq x r) : x.eval = √(r : ℝ) := by
  obtain ⟨ha, hb, hc, hd, hm⟩ := h
  have h0 : 0 ≤ x.eval := by
    have ha' : (0 : ℝ) ≤ x.a := by exact_mod_cast ha
    have hb' : (0 : ℝ) ≤ x.b := by exact_mod_cast hb
    have hc' : (0 : ℝ) ≤ x.c := by exact_mod_cast hc
    have hd' : (0 : ℝ) ≤ x.d := by exact_mod_cast hd
    unfold eval
    positivity
  have h1 : x.eval * x.eval = (r : ℝ) := by rw [← eval_mul, hm, eval_ofQ]
  rw [← h1, Real.sqrt_mul_self h0]

end Q4

/-! ### Bases of the exterior powers -/

/-- **A basis of the exterior powers of `F`**: states `s` with `cnt s` electrons. -/
structure FB (F : Type) [AddCommGroup F] [Module ℂ F] where
  S : Type
  ft : Fintype S
  de : DecidableEq S
  cnt : S → ℕ
  vec : ∀ s, ⋀[ℂ]^(cnt s) F
  ext : ∀ {W : Type} [AddCommGroup W] [Module ℂ W] (l : ℕ) (f g : ⋀[ℂ]^l F →ₗ[ℂ] W),
    (∀ s (h : cnt s = l), f (h ▸ vec s) = g (h ▸ vec s)) → f = g

attribute [instance] FB.ft FB.de

section Sem

variable {F : Type} [AddCommGroup F] [Module ℂ F] (B : FB F)

/-- The basis vector of `s` among the states of `l` electrons (zero if `s` has another number). -/
noncomputable def FB.vecAt (l : ℕ) (s : B.S) : ⋀[ℂ]^l F := if h : B.cnt s = l then h ▸ B.vec s else 0

lemma FB.vecAt_self (s : B.S) : B.vecAt (B.cnt s) s = B.vec s := by simp [FB.vecAt]

lemma FB.vecAt_ne {l : ℕ} {s : B.S} (h : B.cnt s ≠ l) : B.vecAt l s = 0 := by simp [FB.vecAt, h]

/-- The vector of a list of states with coefficients. -/
noncomputable def FB.sem (l : ℕ) (L : List (B.S × Q4)) : ⋀[ℂ]^l F :=
  (L.map fun p => ((p.2.eval : ℝ) : ℂ) • B.vecAt l p.1).sum

@[simp] lemma FB.sem_nil (l : ℕ) : B.sem l [] = 0 := rfl

@[simp] lemma FB.sem_cons (l : ℕ) (p : B.S × Q4) (L : List (B.S × Q4)) :
    B.sem l (p :: L) = ((p.2.eval : ℝ) : ℂ) • B.vecAt l p.1 + B.sem l L := by
  simp [FB.sem]

lemma FB.sem_append (l : ℕ) (L L' : List (B.S × Q4)) : B.sem l (L ++ L') = B.sem l L + B.sem l L' := by
  simp [FB.sem]

lemma FB.sem_flatMap {ι : Type} (l : ℕ) (L : List ι) (g : ι → List (B.S × Q4)) :
    B.sem l (L.flatMap g) = (L.map fun i => B.sem l (g i)).sum := by
  induction L with
  | nil => simp
  | cons i L ih => rw [List.flatMap_cons, FB.sem_append, ih, List.map_cons, List.sum_cons]

lemma FB.sem_finRange (l n : ℕ) (g : Fin n → List (B.S × Q4)) :
    B.sem l ((List.finRange n).flatMap g) = ∑ i, B.sem l (g i) := by
  rw [FB.sem_flatMap, Fin.sum_univ_def]

/-- A list with its coefficients multiplied by `c`. -/
def scaleL {S : Type} (c : Q4) (L : List (S × Q4)) : List (S × Q4) := L.map fun p => (p.1, c.mul p.2)

lemma FB.sem_scale (l : ℕ) (c : Q4) (L : List (B.S × Q4)) :
    B.sem l (scaleL c L) = ((c.eval : ℝ) : ℂ) • B.sem l L := by
  induction L with
  | nil => simp [scaleL]
  | cons p L ih =>
    rw [scaleL, List.map_cons, FB.sem_cons, FB.sem_cons, smul_add, smul_smul]
    change _ + B.sem l (scaleL c L) = _
    rw [ih, Q4.eval_mul]
    push_cast
    rfl

/-- The coefficient of a state in a list. -/
def coef {S : Type} [DecidableEq S] (L : List (S × Q4)) (s : S) : Q4 :=
  L.foldr (fun p x => if p.1 = s then p.2.add x else x) Q4.zero

/-- Every state of the list has the coefficient zero. -/
def isZero {S : Type} [DecidableEq S] (L : List (S × Q4)) : Bool := L.all fun p => decide (coef L p.1 = Q4.zero)

lemma coef_not_mem {S : Type} [DecidableEq S] (L : List (S × Q4)) (s : S) (h : ∀ p ∈ L, p.1 ≠ s) :
    coef L s = Q4.zero := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rw [coef, List.foldr_cons, ite_eq_right (h p (List.mem_cons_self))]
    exact ih fun p' hp' => h p' (List.mem_cons_of_mem _ hp')

lemma FB.sem_eq_sum (l : ℕ) (L : List (B.S × Q4)) :
    B.sem l L = ∑ s, (((coef L s).eval : ℝ) : ℂ) • B.vecAt l s := by
  induction L with
  | nil => simp [coef]
  | cons p L ih =>
    rw [FB.sem_cons, ih, ← Finset.sum_erase_add _ _ (Finset.mem_univ p.1), ← Finset.sum_erase_add _ _ (Finset.mem_univ p.1),
      add_comm, add_assoc]
    have h1 : ∀ s ∈ Finset.univ.erase p.1, (((coef (p :: L) s).eval : ℝ) : ℂ) • B.vecAt l s =
        (((coef L s).eval : ℝ) : ℂ) • B.vecAt l s := fun s hs => by
      rw [coef, List.foldr_cons, ite_eq_right (Finset.ne_of_mem_erase hs).symm]
      rfl
    rw [Finset.sum_congr rfl h1]
    congr 1
    have hc : coef (p :: L) p.1 = p.2.add (coef L p.1) := by simp [coef]
    rw [hc, Q4.eval_add]
    push_cast
    rw [add_smul, add_comm]

lemma FB.sem_isZero (l : ℕ) {L : List (B.S × Q4)} (h : isZero L = true) : B.sem l L = 0 := by
  rw [FB.sem_eq_sum]
  refine Finset.sum_eq_zero fun s _ => ?_
  have hz : coef L s = Q4.zero := by
    by_cases hm : ∃ p ∈ L, p.1 = s
    · obtain ⟨p, hp, rfl⟩ := hm
      exact of_decide_eq_true (List.all_eq_true.mp h p hp)
    · exact coef_not_mem L s fun p hp hps => hm ⟨p, hp, hps⟩
  rw [hz]
  simp

lemma FB.sem_eq_zero (l : ℕ) {L : List (B.S × Q4)} (h : ∀ p ∈ L, B.cnt p.1 ≠ l) : B.sem l L = 0 := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rw [FB.sem_cons, FB.vecAt_ne B (h p List.mem_cons_self), smul_zero, zero_add]
    exact ih fun p' hp' => h p' (List.mem_cons_of_mem _ hp')

end Sem

/-! ### Operators by their lists -/

section Rep

variable {F : Type} [AddCommGroup F] [Module ℂ F] (B : FB F)

/-- **The blocks `O` act on the basis as the lists `f` say.** -/
def Rep {n : ℕ} (O : Blk (V n) F) (f : Fin (n + 1) → B.S → List (B.S × Q4)) : Prop :=
  ∀ (q : Fin (n + 1)) (s : B.S) (l' : ℕ), O (B.cnt s) l' (vk n q ⊗ₜ B.vec s) = B.sem l' (f q s)

variable {B}

lemma Rep.at {n : ℕ} {O : Blk (V n) F} {f : Fin (n + 1) → B.S → List (B.S × Q4)} (h : Rep B O f) (q : Fin (n + 1))
    (s : B.S) (l l' : ℕ) : O l l' (vk n q ⊗ₜ B.vecAt l s) = if B.cnt s = l then B.sem l' (f q s) else 0 := by
  by_cases hl : B.cnt s = l
  · subst hl
    rw [ite_eq_left rfl, FB.vecAt_self, h q s l']
  · rw [ite_eq_right hl, FB.vecAt_ne B hl, tmul_zero, map_zero]

lemma vk_ext {n : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W] (f g : V n →ₗ[ℂ] W)
    (h : ∀ q, f (vk n q) = g (vk n q)) : f = g := by
  refine LinearMap.ext fun p => ?_
  have hp := mono_span n p
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨q, rfl⟩ := hx
    have hc : ((n.choose q : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by have := q.2; omega)).ne'
    have := h q
    rw [vk, map_smul, map_smul] at this
    exact smul_right_injective W hc this
  | zero => rw [map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul c x _ hx => rw [map_smul, map_smul, hx]

/-- **Operators with the same lists are equal.** -/
theorem rep_ext {n : ℕ} {O O' : Blk (V n) F} {f f' : Fin (n + 1) → B.S → List (B.S × Q4)} (h : Rep B O f)
    (h' : Rep B O' f') (hz : ∀ q s, isZero (f q s ++ scaleL (Q4.ofQ (-1)) (f' q s)) = true) : O = O' := by
  funext k k'
  refine TensorProduct.ext' fun y x => ?_
  have e1 : (TensorProduct.mk ℂ (V n) (⋀[ℂ]^k F)).compr₂ (O k k') =
      (TensorProduct.mk ℂ (V n) (⋀[ℂ]^k F)).compr₂ (O' k k') := by
    refine vk_ext (W := ⋀[ℂ]^k F →ₗ[ℂ] ⋀[ℂ]^k' F) _ _ fun q => ?_
    refine B.ext (W := ⋀[ℂ]^k' F) k _ _ fun s hs => ?_
    subst hs
    change O (B.cnt s) k' (vk n q ⊗ₜ B.vec s) = O' (B.cnt s) k' (vk n q ⊗ₜ B.vec s)
    rw [h q s k', h' q s k', ← sub_eq_zero]
    have := B.sem_isZero k' (hz q s)
    rw [FB.sem_append, FB.sem_scale, Q4.eval_ofQ] at this
    rw [← this]
    push_cast
    module
  exact LinearMap.congr_fun (LinearMap.congr_fun e1 y) x

/-- A multiple of an operator. -/
lemma rep_smul {n : ℕ} {O : Blk (V n) F} {f : Fin (n + 1) → B.S → List (B.S × Q4)} (h : Rep B O f) (c : Q4) {r : ℝ}
    (hr : c.eval = r) : Rep B (fun k k' => (r : ℂ) • O k k') (fun q s => scaleL c (f q s)) := fun q s l' => by
  rw [LinearMap.smul_apply, h q s l', FB.sem_scale, hr]

/-- For blocks that change the number of electrons by `d` only the blocks `k → k + d` have to be looked at. -/
lemma rep_of_shift {n : ℕ} {O : Blk (V n) F} {f : Fin (n + 1) → B.S → List (B.S × Q4)} (d : ℤ) (hO : IsShift O d)
    (hf : ∀ q s, ∀ p ∈ f q s, (B.cnt p.1 : ℤ) = B.cnt s + d)
    (h : ∀ q s (l' : ℕ), (l' : ℤ) = B.cnt s + d → O (B.cnt s) l' (vk n q ⊗ₜ B.vec s) = B.sem l' (f q s)) : Rep B O f :=
  fun q s l' => by
    by_cases hl : (l' : ℤ) = B.cnt s + d
    · exact h q s l' hl
    · rw [hO _ _ hl, LinearMap.zero_apply, FB.sem_eq_zero]
      intro p hp hc
      exact hl (by rw [← hc]; exact hf q s p hp)

/-- The lists of `O` applied to a list of states of `l` electrons. -/
def app {S : Type} (cnt : S → ℕ) {n : ℕ} (f : Fin (n + 1) → S → List (S × Q4)) (q : Fin (n + 1)) (l : ℕ)
    (L : List (S × Q4)) : List (S × Q4) :=
  L.flatMap fun p => if cnt p.1 = l then scaleL p.2 (f q p.1) else []

lemma Rep.app {n : ℕ} {O : Blk (V n) F} {f : Fin (n + 1) → B.S → List (B.S × Q4)} (h : Rep B O f) (q : Fin (n + 1))
    (l l' : ℕ) (L : List (B.S × Q4)) :
    O l l' (vk n q ⊗ₜ B.sem l L) = B.sem l' (Hexpr.app B.cnt f q l L) := by
  induction L with
  | nil => simp [Hexpr.app]
  | cons p L ih =>
    have e : Hexpr.app B.cnt f q l (p :: L) =
        (if B.cnt p.1 = l then scaleL p.2 (f q p.1) else []) ++ Hexpr.app B.cnt f q l L := by
      unfold Hexpr.app
      exact List.flatMap_cons
    rw [FB.sem_cons, tmul_add, map_add, ih, e, FB.sem_append, tmul_smul, map_smul, h.at]
    congr 1
    split_ifs with hp
    · rw [FB.sem_scale]
    · simp

/-- A coupling by its coefficients in the bases `v_q`. -/
def IsCg {θ a b : ℕ} (cb : V θ →ₗ[ℂ] V a ⊗[ℂ] V b) (cg : Fin (θ + 1) → Fin (a + 1) → Fin (b + 1) → Q4) : Prop :=
  ∀ q, cb (vk θ q) = ∑ q1, ∑ q2, (((cg q q1 q2).eval : ℝ) : ℂ) • (vk a q1 ⊗ₜ[ℂ] vk b q2)

/-- The lists of a product on the same orbitals, `A` after `A'` through the degree `k + d`, with a coupling. -/
def compM {S : Type} (cnt : S → ℕ) {θ a b : ℕ} (d : ℤ) (cg : Fin (θ + 1) → Fin (a + 1) → Fin (b + 1) → Q4)
    (fA : Fin (a + 1) → S → List (S × Q4)) (fA' : Fin (b + 1) → S → List (S × Q4)) (q : Fin (θ + 1)) (s : S) :
    List (S × Q4) :=
  (List.finRange (a + 1)).flatMap fun q1 => (List.finRange (b + 1)).flatMap fun q2 =>
    if cg q q1 q2 = Q4.zero then [] else
      scaleL (cg q q1 q2) (app cnt fA q1 ((cnt s : ℤ) + d).toNat (fA' q2 s))

theorem rep_comp {θ a b : ℕ} {A : Blk (V a) F} {A' : Blk (V b) F} {fA : Fin (a + 1) → B.S → List (B.S × Q4)}
    {fA' : Fin (b + 1) → B.S → List (B.S × Q4)} (hA : Rep B A fA) (hA' : Rep B A' fA') (d : ℤ)
    {cb : V θ →ₗ[ℂ] V a ⊗[ℂ] V b} {cg : Fin (θ + 1) → Fin (a + 1) → Fin (b + 1) → Q4} (hc : IsCg cb cg) :
    Rep B (fun k k' => compBlk A A' d k k' ∘ₗ cb.rTensor _) (compM B.cnt d cg fA fA') := fun q s l' => by
  rw [LinearMap.comp_apply, LinearMap.rTensor_tmul, hc q, compM, FB.sem_finRange, sum_tmul, map_sum]
  refine Finset.sum_congr rfl fun q1 _ => ?_
  rw [FB.sem_finRange, sum_tmul, map_sum]
  refine Finset.sum_congr rfl fun q2 _ => ?_
  rw [← smul_tmul', map_smul, compBlk_tmul, hA' q2 s, hA.app]
  split_ifs with hz
  · rw [hz]
    simp
  · rw [FB.sem_scale]

end Rep

/-! ### Two sets of orbitals -/

section Prod

variable {E F : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

/-- The states of the orbitals `E` and `F` together. -/
noncomputable def FB.prod (BE : FB E) (BF : FB F) : FB (E × F) where
  S := BE.S × BF.S
  ft := inferInstance
  de := inferInstance
  cnt s := BE.cnt s.1 + BF.cnt s.2
  vec s := wed E F rfl (BE.vec s.1 ⊗ₜ BF.vec s.2)
  ext := fun {W} _ _ l f g h => by
    refine orbProd_ext f g fun i x z => ?_
    obtain ⟨⟨k, m⟩, hi⟩ := i
    have hkm : k + m = l := Finset.mem_antidiagonal.mp hi
    subst hkm
    have e1 : (TensorProduct.mk ℂ (⋀[ℂ]^k E) (⋀[ℂ]^m F)).compr₂ (f ∘ₗ wed E F rfl) =
        (TensorProduct.mk ℂ (⋀[ℂ]^k E) (⋀[ℂ]^m F)).compr₂ (g ∘ₗ wed E F rfl) := by
      refine BE.ext k _ _ fun o ho => ?_
      subst ho
      refine BF.ext m _ _ fun s hs => ?_
      subst hs
      exact h (o, s) rfl
    exact LinearMap.congr_fun (LinearMap.congr_fun e1 x) z

variable (BE : FB E) (BF : FB F)

lemma wed_vecAt (l' : ℕ) (o : BE.S) (s : BF.S) :
    ∑ j : Occ l', wed E F j.h (BE.vecAt j.1.1 o ⊗ₜ BF.vecAt j.1.2 s) = (BE.prod BF).vecAt l' (o, s) := by
  by_cases h : BE.cnt o + BF.cnt s = l'
  · subst h
    rw [Finset.sum_eq_single ⟨(BE.cnt o, BF.cnt s), Finset.mem_antidiagonal.mpr rfl⟩]
    · rw [FB.vecAt_self, FB.vecAt_self]
      exact ((BE.prod BF).vecAt_self (o, s)).symm
    · rintro ⟨⟨k, m⟩, hj⟩ - hne
      by_cases hk : BE.cnt o = k
      · have hm : BF.cnt s ≠ m := fun hm => hne (by subst hk hm; rfl)
        rw [FB.vecAt_ne BF hm, tmul_zero, map_zero]
      · rw [FB.vecAt_ne BE hk, zero_tmul, map_zero]
    · simp
  · rw [FB.vecAt_ne (BE.prod BF) (s := (o, s)) h]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hk : BE.cnt o = j.1.1
    · have hm : BF.cnt s ≠ j.1.2 := fun hm => h (by rw [hk, hm]; exact j.h)
      rw [FB.vecAt_ne BF hm, tmul_zero, map_zero]
    · rw [FB.vecAt_ne BE hk, zero_tmul, map_zero]

/-- The pairs of two lists. -/
def pairL {S T : Type} (L1 : List (S × Q4)) (L2 : List (T × Q4)) : List ((S × T) × Q4) :=
  L1.flatMap fun p1 => L2.map fun p2 => ((p1.1, p2.1), p1.2.mul p2.2)

lemma wed_sem1 (l' : ℕ) (p1 : BE.S × Q4) (L2 : List (BF.S × Q4)) :
    ∑ j : Occ l', wed E F j.h ((((p1.2.eval : ℝ) : ℂ) • BE.vecAt j.1.1 p1.1) ⊗ₜ BF.sem j.1.2 L2) =
      (BE.prod BF).sem l' (L2.map fun p2 => ((p1.1, p2.1), p1.2.mul p2.2)) := by
  induction L2 with
  | nil => simp
  | cons p2 L2 ih2 =>
    rw [List.map_cons]
    refine Eq.trans ?_ (FB.sem_cons (BE.prod BF) l' ((p1.1, p2.1), p1.2.mul p2.2) _).symm
    rw [← ih2]
    simp only [FB.sem_cons, tmul_add, map_add, Finset.sum_add_distrib]
    congr 1
    simp only [smul_tmul_smul, map_smul, ← Finset.smul_sum, wed_vecAt, Q4.eval_mul]
    push_cast
    rfl

lemma wed_sem (l' : ℕ) (L1 : List (BE.S × Q4)) (L2 : List (BF.S × Q4)) :
    ∑ j : Occ l', wed E F j.h (BE.sem j.1.1 L1 ⊗ₜ BF.sem j.1.2 L2) = (BE.prod BF).sem l' (pairL L1 L2) := by
  induction L1 with
  | nil =>
    simp only [FB.sem_nil, zero_tmul, map_zero, Finset.sum_const_zero]
    rfl
  | cons p1 L1 ih =>
    refine Eq.trans ?_ (FB.sem_append (BE.prod BF) l' (L2.map fun p2 => ((p1.1, p2.1), p1.2.mul p2.2))
      (pairL L1 L2)).symm
    rw [← ih, ← wed_sem1]
    simp only [FB.sem_cons, add_tmul, map_add, Finset.sum_add_distrib]

/-- The lists of the operator of two sets of orbitals with a coupling: a step of the tower. -/
def prodM {S T : Type} (cntE : S → ℕ) {θ a b : ℕ} (pB : ℕ) (cg : Fin (θ + 1) → Fin (a + 1) → Fin (b + 1) → Q4)
    (fA : Fin (a + 1) → S → List (S × Q4)) (fB : Fin (b + 1) → T → List (T × Q4)) (q : Fin (θ + 1)) (s : S × T) :
    List ((S × T) × Q4) :=
  (List.finRange (a + 1)).flatMap fun q1 => (List.finRange (b + 1)).flatMap fun q2 =>
    if cg q q1 q2 = Q4.zero then [] else
      scaleL ((Q4.ofQ ((-1) ^ (pB * cntE s.1))).mul (cg q q1 q2)) (pairL (fA q1 s.1) (fB q2 s.2))

variable {BE BF}

theorem rep_prod {θ a b : ℕ} {A : Blk (V a) E} {B : Blk (V b) F} {fA : Fin (a + 1) → BE.S → List (BE.S × Q4)}
    {fB : Fin (b + 1) → BF.S → List (BF.S × Q4)} (hA : Rep BE A fA) (hB : Rep BF B fB) (pB : ℕ)
    {cb : V θ →ₗ[ℂ] V a ⊗[ℂ] V b} {cg : Fin (θ + 1) → Fin (a + 1) → Fin (b + 1) → Q4} (hc : IsCg cb cg) :
    Rep (BE.prod BF) (fun n n' => orbProd pB A B n n' ∘ₗ cb.rTensor _) (prodM BE.cnt pB cg fA fB) := by
  rintro q ⟨o, s⟩ l'
  change (orbProd pB A B (BE.cnt o + BF.cnt s) l' ∘ₗ cb.rTensor _) (vk θ q ⊗ₜ wed E F rfl (BE.vec o ⊗ₜ BF.vec s)) = _
  refine Eq.trans ?_ ((FB.sem_finRange (BE.prod BF) l' _ _).trans
    (Finset.sum_congr rfl fun q1 _ => FB.sem_finRange (BE.prod BF) l' _ _)).symm
  rw [LinearMap.comp_apply, LinearMap.rTensor_tmul, hc q, sum_tmul, map_sum]
  refine Finset.sum_congr rfl fun q1 _ => ?_
  rw [sum_tmul, map_sum]
  refine Finset.sum_congr rfl fun q2 _ => ?_
  rw [← smul_tmul', map_smul]
  by_cases hz : cg q q1 q2 = Q4.zero
  · rw [ite_eq_left hz, hz]
    simp only [Q4.eval_zero, Complex.ofReal_zero, zero_smul]
    exact (FB.sem_nil (BE.prod BF) l').symm
  rw [ite_eq_right hz]
  refine Eq.trans ?_ (FB.sem_scale (BE.prod BF) l' _ _).symm
  have h := orbProd_wed pB A B l' ⟨(BE.cnt o, BF.cnt s), Finset.mem_antidiagonal.mpr rfl⟩ (vk a q1) (vk b q2)
    (BE.vec o) (BF.vec s)
  rw [h, Q4.eval_mul, Q4.eval_ofQ]
  have h2 : ∀ j : Occ l', wed E F j.h (A (BE.cnt o) j.1.1 (vk a q1 ⊗ₜ BE.vec o) ⊗ₜ B (BF.cnt s) j.1.2 (vk b q2 ⊗ₜ BF.vec s))
      = wed E F j.h (BE.sem j.1.1 (fA q1 o) ⊗ₜ BF.sem j.1.2 (fB q2 s)) := fun j => by rw [hA q1 o, hB q2 s]
  rw [Finset.sum_congr rfl fun j _ => h2 j, wed_sem]
  generalize (BE.prod BF).sem l' (pairL (fA q1 o) (fB q2 s)) = X
  rw [← Int.cast_smul_eq_zsmul ℂ, smul_smul]
  congr 1
  push_cast
  ring

/-! ### An operator of one of the two sets of orbitals -/

/-- **An operator of the orbitals `E`** on the orbitals `E` and `F` (for creation: `create_left_orb`). -/
noncomputable def embT {Y : Type} [AddCommGroup Y] [Module ℂ Y] (X : Blk Y E) : Blk Y (E × F) := fun n n' =>
  orbProd 0 X (idBlk F) n n' ∘ₗ (TensorProduct.rid ℂ Y).symm.toLinearMap.rTensor _

/-- **An operator of the orbitals `F`**, of parity `pX`, on the orbitals `E` and `F`: the sign `(-1)^(pX k)` for `k`
electrons in `E` (for creation: `create_right_orb`). -/
noncomputable def embL {Y : Type} [AddCommGroup Y] [Module ℂ Y] (pX : ℕ) (X : Blk Y F) : Blk Y (E × F) := fun n n' =>
  orbProd pX (idBlk E) X n n' ∘ₗ (TensorProduct.lid ℂ Y).symm.toLinearMap.rTensor _

lemma pairL_one_right {S T : Type} (L : List (S × Q4)) (t : T) :
    pairL L [(t, Q4.ofQ 1)] = L.map fun p => ((p.1, t), p.2) := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    change ((p.1, t), p.2.mul (Q4.ofQ 1)) :: pairL L [(t, Q4.ofQ 1)] = _
    rw [ih, Q4.mul_one]
    rfl

lemma idBlk_vec {G : Type} [AddCommGroup G] [Module ℂ G] (BG : FB G) (s : BG.S) (l' : ℕ) :
    idBlk G (BG.cnt s) l' (1 ⊗ₜ BG.vec s) = BG.sem l' [(s, Q4.ofQ 1)] := by
  rw [FB.sem_cons, FB.sem_nil, add_zero, Q4.eval_ofQ]
  by_cases h : BG.cnt s = l'
  · subst h
    rw [idBlk_same, FB.vecAt_self]
    simp
  · rw [idBlk_ne h, FB.vecAt_ne BG h]
    simp

theorem rep_embT {n : ℕ} {X : Blk (V n) E} {f : Fin (n + 1) → BE.S → List (BE.S × Q4)} (h : Rep BE X f) :
    Rep (BE.prod BF) (embT X) (fun q s => (f q s.1).map fun p => ((p.1, s.2), p.2)) := by
  rintro q ⟨o, s⟩ l'
  have h1 := orbProd_wed 0 X (idBlk F) l' ⟨(BE.cnt o, BF.cnt s), Finset.mem_antidiagonal.mpr rfl⟩ (vk n q) (1 : ℂ)
    (BE.vec o) (BF.vec s)
  have h2 : ∀ j : Occ l', wed E F j.h (X (BE.cnt o) j.1.1 (vk n q ⊗ₜ BE.vec o) ⊗ₜ idBlk F (BF.cnt s) j.1.2 (1 ⊗ₜ BF.vec s))
      = wed E F j.h (BE.sem j.1.1 (f q o) ⊗ₜ BF.sem j.1.2 [(s, Q4.ofQ 1)]) := fun j => by rw [h q o, idBlk_vec]
  refine (h1.trans ?_)
  rw [Finset.sum_congr rfl fun j _ => h2 j, wed_sem, zero_mul, pow_zero, one_smul]
  exact congrArg ((BE.prod BF).sem l') (pairL_one_right (f q o) s)

theorem rep_embL {n : ℕ} {X : Blk (V n) F} {f : Fin (n + 1) → BF.S → List (BF.S × Q4)} (h : Rep BF X f) (pX : ℕ) :
    Rep (BE.prod BF) (embL pX X)
      (fun q s => (f q s.2).map fun p => ((s.1, p.1), (Q4.ofQ ((-1) ^ (pX * BE.cnt s.1))).mul p.2)) := by
  rintro q ⟨o, s⟩ l'
  have h1 := orbProd_wed pX (idBlk E) X l' ⟨(BE.cnt o, BF.cnt s), Finset.mem_antidiagonal.mpr rfl⟩ (1 : ℂ) (vk n q)
    (BE.vec o) (BF.vec s)
  have h2 : ∀ j : Occ l', wed E F j.h (idBlk E (BE.cnt o) j.1.1 (1 ⊗ₜ BE.vec o) ⊗ₜ X (BF.cnt s) j.1.2 (vk n q ⊗ₜ BF.vec s))
      = wed E F j.h (BE.sem j.1.1 [(o, Q4.ofQ 1)] ⊗ₜ BF.sem j.1.2 (f q s)) := fun j => by rw [h q s, idBlk_vec]
  refine (h1.trans ?_)
  rw [Finset.sum_congr rfl fun j _ => h2 j, wed_sem]
  have e : (f q s).map (fun p => (((o, p.1), (Q4.ofQ ((-1) ^ (pX * BE.cnt o))).mul p.2) : (BE.prod BF).S × Q4)) =
      scaleL (Q4.ofQ ((-1) ^ (pX * BE.cnt o))) (pairL [(o, Q4.ofQ 1)] (f q s)) := by
    change _ = scaleL _ ((f q s).map (fun p => ((o, p.1), (Q4.ofQ 1).mul p.2)) ++ [])
    rw [List.append_nil, scaleL, List.map_map]
    refine List.map_congr_left fun p _ => ?_
    change _ = ((o, p.1), (Q4.ofQ ((-1) ^ (pX * BE.cnt o))).mul ((Q4.ofQ 1).mul p.2))
    rw [Q4.one_mul]
    rfl
  refine Eq.trans ?_ (congrArg ((BE.prod BF).sem l') e).symm
  refine Eq.trans ?_ (FB.sem_scale (BE.prod BF) l' _ _).symm
  rw [Q4.eval_ofQ, ← Int.cast_smul_eq_zsmul ℂ]
  push_cast
  rfl

end Prod

end Hexpr
